import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056427) (lf 57349) (lf 57349)) (node (lf 4362330137) (lf 1409068) (lf 4362330137) (lf 4362330137)) (node (lf 516147) (lf 1130531059349127182) (lf 516147) (lf 516147)) (node (lf 761931) (lf 1153051256375050252) (lf 761931) (lf 761931))) (node (node (lf 9740205152083657170948) (lf 3359007) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447402121) (lf 7084360455804573614104) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940561512800755716) (lf 1130531060825522212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892581) (lf 7674584207470803320854) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3440973) (lf 14161191059) (lf 14161191059)) (node (lf 131404458746023) (lf 9298113868637915480104) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 1062963871671484496) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 1153049058962374692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782145159) (lf 3473789) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772796967) (lf 17181925403) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 9002749773083725561864) (lf 16309199059) (lf 16309199059)) (node (lf 17248952559) (lf 1153051260133146692) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1409392645) (lf 9335178535360133824700) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923201055662084) (lf 1474612) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 2056363) (lf 1130511268542185492) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 8560036925811680657422) (lf 1728715) (lf 1728715))) (node (node (lf 9597722763) (lf 3309863) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 117661167575174) (lf 1130531060959739942) (lf 117661167575174) (lf 117661167575174)) (node (lf 7852564517) (lf 8560181045397803286550) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237060) (lf 3490135) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131954281660588) (lf 138550008840236) (lf 131954281660588) (lf 131954281660588)) (node (lf 130305886822541) (lf 1130534364192292972) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 8707908129171172032550) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107859607) (lf 891797947497889800) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 9076626821371245559816) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 1153051260267364422) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 131954818023496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12685058221) (lf 1130494776001740822) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1153003977911222292) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479093893) (lf 3522869) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218155) (lf 8855247890182446678046) (lf 15906218155) (lf 15906218155)) (node (lf 114912455614661) (lf 1062950677531951160) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1153056754604359702) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 5033746447) (lf 140754334679156) (lf 5033746447) (lf 5033746447)) (node (lf 9298240007368016167116) (lf 8560226100085774745656) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 253979) (lf 92369580261406) (lf 253979) (lf 253979)) (node (lf 35737953558553) (lf 1130484879725854732) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 1153030365385375752) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 9076897076931306881104) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 7379400274593406222360) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 140747891458070) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8707754996888236507156) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911367) (lf 3506497) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637770711055) (lf 7084369471799921393704) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399305) (lf 1130538759554515012) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266164902) (lf 1153029267752779812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517438318590189256710) (lf 3506545) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 9298113888429124780108) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 9002677715489687502856) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 8707755023276515573828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 990878240020267148) (lf 105564391079976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974297) (lf 1130538755796418572) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255893) (lf 9076897037348888281096) (lf 15101255893) (lf 15101255893)) (node (lf 135805122822326) (lf 1153056760509939822) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1106053) (lf 14020088513050675216444) (lf 1106053) (lf 1106053)) (node (lf 6509797401) (lf 116559910174766) (lf 6509797401) (lf 6509797401)) (node (lf 1548467) (lf 1071934784895041550) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 9076473702282449567758) (lf 680011) (lf 680011))) (node (node (lf 110511187370117) (lf 3522847) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 7379517368183718068248) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840344261) (lf 1130537657895387172) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7305658333195195957270) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3457359) (lf 1220629) (lf 1220629)) (node (lf 12953444525) (lf 131952670539816) (lf 12953444525) (lf 12953444525)) (node (lf 114912724082885) (lf 1130538760359821392) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 8560118003799113007142) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 1130481580922486792) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771796639890) (lf 7674593206973476683784) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16175177961) (lf 1153056757691367492) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4630683653) (lf 141303419248833) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 117659958689846) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575917) (lf 1130517865612050452) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 8560181040999756775438) (lf 1663131) (lf 1663131))) (node (node (lf 13624270987) (lf 3440941) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 7822338307344378200092) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 1130537658029604902) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 8707800033984021921814) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339626131) (lf 3440987) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 8265096203806836424750) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 1108015258624950299) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 9076861025044543668262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 101715094462613) (lf 92369446043676) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 1044920334828765192) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 8560172030501967134728) (lf 14832804037) (lf 14832804037)) (node (lf 16577880243) (lf 1153056757825585222) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 127004935774343) (lf 138552156323916) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980091053) (lf 891797948437413910) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 8560027921910960783380) (lf 15101304989) (lf 15101304989))) (node (node (lf 918820095354028164) (lf 3522871) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12684992677) (lf 8855392005370522796062) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035271) (lf 1130537659237564472) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 8560036937906308562980) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309060) (lf 3211625) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538661720085) (lf 131953610063926) (lf 33538661720085) (lf 33538661720085)) (node (lf 7449665551) (lf 1152998479547695112) (lf 7449665551) (lf 7449665551)) (node (lf 9298226494919463764140) (lf 9076734934150581715000) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 100066161770526) (lf 1302683) (lf 1302683)) (node (lf 3825655833) (lf 1130504670935449612) (lf 3825655833) (lf 3825655833)) (node (lf 14430134471) (lf 9002947931467330224136) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513849524) (lf 9003083092232709718120) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13355901063) (lf 3522835) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 9297870665461944008728) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 828752501791981604) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 8781587009179482718228) (lf 14967038111) (lf 14967038111))) (node (node (lf 95668115988618) (lf 3195205) (lf 95668115988618) (lf 95668115988618)) (node (lf 11745452199) (lf 8855256902879259574312) (lf 11745452199) (lf 11745452199)) (node (lf 1663051) (lf 1130531063107223622) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 8781541981979301953572) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834835) (lf 3375481) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 123159530176596) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 7231799291609604079624) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 8560226106682844512324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 738675560569667598) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101255833) (lf 1153003977374351372) (lf 15101255833) (lf 15101255833)) (lf 7986815033)))) (node (node (node (node (lf 1204359) (lf 141304224719069) (lf 1204359) (lf 1204359)) (node (lf 1297089471254331416) (lf 1425454) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564851) (lf 140747018821646) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7231862345302922264590) (lf 1810643) (lf 1810643))) (node (node (lf 900803497552822404) (lf 3195173) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15637881001) (lf 8855337958876459368472) (lf 15637881001) (lf 15637881001)) (node (lf 954875284611965060) (lf 828753601303609382) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315726437) (lf 9076626829067826954262) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817455) (lf 100067101294636) (lf 16174817455) (lf 16174817455)) (node (lf 112713566560397) (lf 1071984265065775208) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 7674728331454972461094) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910037) (lf 95667712540696) (lf 1677910037) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 1130485978969063432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158293) (lf 1153012773199069192) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419314385) (lf 9002947965552190685254) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074084997) (lf 1157563658807279808) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284316102788) (lf 1490998) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8389107765) (lf 1130533258775068692) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 8781587005880947834894) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217805837) (lf 3359023) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 6715371534432717832222) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 882806692436803640) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8707908120375079010326) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 5436432455) (lf 140754334613612) (lf 5436432455) (lf 5436432455)) (node (lf 139104396091621) (lf 7674728341350577111096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12416393367) (lf 105563585773596) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 1071941932593037320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 9076680864566774104072) (lf 14295802005) (lf 14295802005)) (node (lf 7852679253) (lf 9076843033735778336848) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 4764852231) (lf 4764852231)) (node (lf 819750800968704134) (lf 1736788) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4362592303) (lf 1130531059885998102) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 8560117993903508357140) (lf 16980353229) (lf 16980353229))) (node (node (lf 918828892453707908) (lf 3473723) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906349229) (lf 138549069316126) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147913) (lf 1130517868833275972) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7305739405685070168100) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447000599) (lf 3195245) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 8559928836122088685576) (lf 5436448841) (lf 5436448841)) (node (lf 7584210991) (lf 9076843020541638803512) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946329101) (lf 116558836432926) (lf 1946329101) (lf 1946329101)) (node (lf 3825639449) (lf 1130512367516958732) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 9003056017858387312648) (lf 16577650887) (lf 16577650887)) (node (lf 7986896983) (lf 1153055660595642472) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 22541666164741) (lf 3293461) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342766245) (lf 7527028270378879615000) (lf 11342766245) (lf 11342766245)) (node (lf 12953559225) (lf 891802896575283236) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 9076843000750429503508) (lf 15101321425) (lf 15101321425))) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 11745419407) (lf 7822320299542938452008) (lf 11745419407) (lf 11745419407)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 8560226089090658467876) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118208171548823) (lf 3506553) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 123159664394326) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 8781325793804024987656) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792527921232) (lf 9076734940747651481668) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 855771350710796430) (lf 95669054717996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992488) (lf 828747553117241358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14295834777) (lf 1153012773467504652) (lf 14295834777) (lf 14295834777)) (lf 1693418338862825528)))) (node (node (node (node (lf 872488965) (lf 9445872513900345131228) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466539) (lf 747682760227078164) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8781388847497343172622) (lf 1827027) (lf 1827027))) (node (node (lf 900812294652502148) (lf 3326245) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3154485291) (lf 6198817663272125448220) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8560172038198548529174) (lf 7852630117) (lf 7852630117))) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817449) (lf 8265060173910305767468) (lf 16174817449) (lf 16174817449)) (node (lf 114912724033677) (lf 1108013062084804712) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8560226090190170095654) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 109961363914776) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669491) (lf 828747552714588168) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 8560117987306438590472) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 9003056051943247773766) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 131954281152576) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559221) (lf 140747891441684) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 9003056021156922195982) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121271134789636) (lf 3522863) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 90673421238057828838834188) (lf 94568603549726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120437257) (lf 936849887965347896) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1153051257046138902) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3473761) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308920467) (lf 116560312827956) (lf 16308920467) (lf 16308920467)) (node (lf 5436399631) (lf 140754334629998) (lf 5436399631) (lf 5436399631)) (node (lf 132507057627309) (lf 7674737348549831868472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416393353) (lf 123155772080156) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 1130538755527983112) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 8707754990291166740488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1153051260938453072) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 1835104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228243487) (lf 1130537656955863062) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 7674728321559367811092) (lf 6510338135) (lf 6510338135))) (node (node (lf 3154239499) (lf 3375425) (lf 3154239499) (lf 3154239499)) (node (lf 130303739076749) (lf 7084360464600666636328) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 1130533261996294212) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1153022670682914852) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371463) (lf 3375473) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702591025331) (lf 8855355999663247949896) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 7305577260705321746440) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 1153055657374416952) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 51129237020685) (lf 1294366) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825541145) (lf 1062934733606715404) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 9003074032256896827400) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928259798) (lf 9076897092324469669996) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 9740205143286557491204) (lf 3375385) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766217) (lf 92369177608216) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 936838892849070116) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 1153056754470141972) (lf 17248821457) (lf 17248821457))) (node (node (lf 5570224147) (lf 3293511) (lf 5570224147) (lf 5570224147)) (node (lf 16040452239) (lf 8855355982071061905448) (lf 16040452239) (lf 16040452239)) (node (lf 59928551710789) (lf 1130538759688732742) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 9076734923155465437220) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171532435) (lf 3375485) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 138554572243056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 6789140484234552836104) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363561) (lf 9076843027138708570180) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 8191210140077751713934) (lf 112161729380396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845361676440) (lf 1130512367651176462) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 117661972889752) (lf 1153035863212032012) (lf 117661972889752) (lf 117661972889752)) (lf 1024123))))) (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 6509813785) (lf 105564793733166) (lf 6509813785) (lf 6509813785)) (node (lf 417835) (lf 1062934733740933134) (lf 417835) (lf 417835)) (node (lf 761883) (lf 6051198666989325418510) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 3408159) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524453) (lf 7379508360984463310872) (lf 12416524453) (lf 12416524453)) (node (lf 11953940565910847266820) (lf 1062939682415673380) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1925349) (lf 8560027923010472411158) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3457357) (lf 12013723795) (lf 12013723795)) (node (lf 131403384938639) (lf 116559507521576) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1130533262801600592) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 9076861023945032040484) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 698134917183275016) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 1153011673687425032) (lf 14295916691) (lf 14295916691)) (node (lf 16175194321) (lf 1153052359644790852) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 2483134469) (lf 141304224686305) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599102173188) (lf 105565330604086) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 2056347) (lf 891797948303196180) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 7674674275065304383502) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 3326247) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 15772016811) (lf 15772016811)) (node (lf 126457260597382) (lf 1062940781927301158) (lf 126457260597382) (lf 126457260597382)) (node (lf 6778560549) (lf 9076689879462610255894) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321931657363) (lf 3539287) (lf 86321931657363) (lf 86321931657363)) (node (lf 131954281660584) (lf 100067235512366) (lf 131954281660584) (lf 131954281660584)) (node (lf 130306960629901) (lf 1099008059235991579) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 9003056034351061729318) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410057) (lf 138548666662936) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669479) (lf 1130512367248523272) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416787) (lf 1153022668803866632) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 1153052359779008582) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 1638472) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058205) (lf 828747553654112278) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 6789140490831622602772) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 100066161770526) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 1130533261190987832) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 6789149506826970382372) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 3309923) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 7896107283534492270646) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698319) (lf 140753998405750) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368016167084) (lf 8707800052675719594040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 221203) (lf 94568603549726) (lf 221203) (lf 221203)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (node (lf 12618104422856248672278) (lf 8560226073697495678984) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 8781713156148537688168) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 7526974227183351070744) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292319) (lf 140747555692566) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 1153030366190682132) (lf 778271) (lf 778271))) (node (node (lf 783713206178758790) (lf 3522881) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 7379517376979811090472) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 140754334285892) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7674737337554715590692) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 8855446073854818779212) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 9076464691784659927048) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 9002902928456405270596) (lf 1974385) (lf 1974385))) (node (node (lf 990895282651873428) (lf 109962437656616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719529) (lf 140754333827084) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430150857) (lf 1153055654153191432) (lf 14430150857) (lf 14430150857)) (node (lf 1112522164304265398) (lf 1153056760912593012) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 1138821) (lf 1138821)) (node (lf 6510092317) (lf 123156980039726) (lf 6510092317) (lf 6510092317)) (node (lf 1548459) (lf 1130534357884059662) (lf 1548459) (lf 1548459)) (node (lf 1007699) (lf 1153003977508569102) (lf 1007699) (lf 1007699))) (node (node (lf 110512261111941) (lf 3244321) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 7379562404179991855128) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111747289221) (lf 1130538757407031332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1153012774138593302) (lf 1990891) (lf 1990891))) (node (node (lf 15944596496403) (lf 3490127) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174669997) (lf 138549740404776) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323595) (lf 140754334384208) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261412394) (lf 8707691956389057855526) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026205551489900678) (lf 86871619387416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 698139315229851656) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 8560226107782356140102) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630814725) (lf 141304157569248) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389140541) (lf 1044920335634071572) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1153030365788028942) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 116558702215196) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 1130538757541249062) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8781587010278994346006) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525670547) (lf 3473755) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187603) (lf 138550143057966) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 1108015261108060268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 1153055656166457382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268893333) (lf 95667980976156) (lf 10268893333) (lf 10268893333)) (node (lf 135801968320663) (lf 1130531058946473992) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482325) (lf 8707745983091911983112) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 8707908152260916215888) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 1671244) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091037) (lf 1130512368188047382) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 7231952420594004721684) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891447050372) (lf 3277113) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611185293) (lf 116558836432926) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614601) (lf 1130538758749208632) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8707610890496253411364) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 6051171642093026263048) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298240007367613317292) (lf 1153035866164822072) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 882790748511567884) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 9076734907762302648328) (lf 14430134423) (lf 14430134423)) (node (lf 1103514964915290292) (lf 9076870068527682142312) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 6641584554839210524696) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 1130504672546062372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 9076734914359372414996) (lf 1843297) (lf 1843297))) (node (node (lf 95668115988614) (lf 3227973) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745452175) (lf 100066832859176) (lf 11745452175) (lf 11745452175)) (node (lf 630859) (lf 1062958374113345606) (lf 630859) (lf 630859)) (node (lf 108807456308923179341512744) (lf 9002902910864219226148) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118207768879251) (lf 3408249) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 9298239993616737894484) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 7305586267904576503816) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 8707800059272789360708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563215) (lf 131952670539816) (lf 2080563215) (lf 2080563215)) (node (lf 106115288703129) (lf 1130493675953225742) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430052505) (lf 7305649320498383061004) (lf 14430052505) (lf 14430052505)) (lf 7852597305)))) (node (node (node (node (lf 1204363) (lf 141304224719037) (lf 1204363) (lf 1204363)) (node (lf 1297089473536049176) (lf 100067638165556) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1564843) (lf 140754333843470) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 7305649321597894688782) (lf 1810635) (lf 1810635))) (node (node (lf 900812293645844612) (lf 3227941) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15637749897) (lf 7822338305145354944536) (lf 15637749897) (lf 15637749897)) (node (lf 1026932878649892996) (lf 1130504672680280102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852597349) (lf 1153022669743390742) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953428137) (lf 105564659515436) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871693) (lf 1130534363923857512) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1153029267886997542) (lf 16040943819) (lf 16040943819))) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 738675560167014408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045637) (lf 7231952413996934955016) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 9076734941847163109446) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 13221568645) (lf 141303352131776) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682362613892) (lf 112163071557696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4094009373) (lf 1130534358286712852) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 9002947934765865107470) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887652997285959254020) (lf 3408175) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532865973856059428) (lf 7527028273677414498334) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453641) (lf 1130511270958104632) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 9076843001849941131286) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 9298023803242437673012) (lf 16308936883) (lf 16308936883)) (node (lf 5436432399) (lf 1130537662861443182) (lf 5436432399) (lf 5436432399)) (node (lf 132507057823949) (lf 8560172056890246201400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 109961632350236) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 1130534357481406472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416725) (lf 1153029265873731592) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 1153049061915164752) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531660455) (lf 1753174) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362592287) (lf 1062934734277804054) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 8781478922788425629716) (lf 14832738461) (lf 14832738461))) (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 7379472340983537303592) (lf 15906218125) (lf 15906218125)) (node (lf 14027399365) (lf 1044942876092203076) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 7674674287159932289060) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650327059) (lf 3244397) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 123158187999296) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 1152999579059339272) (lf 6510223437) (lf 6510223437)) (node (lf 7449960495) (lf 1153049060304551992) (lf 7449960495) (lf 7449960495))) (node (node (lf 4093878285) (lf 123155906297886) (lf 4093878285) (lf 4093878285)) (node (lf 35737953443865) (lf 1130517865075179532) (lf 35737953443865) (lf 35737953443865)) (node (lf 14430036119) (lf 9076842994153359736840) (lf 14430036119) (lf 14430036119)) (node (lf 7986896951) (lf 1153056760107286632) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 40134925950981) (lf 3162391) (lf 40134925950981) (lf 40134925950981)) (node (lf 92919941079177) (lf 7895963151853741735960) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 891802894427799588) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821471) (lf 9076861015148939018260) (lf 17248821471) (lf 17248821471))) (node (node (lf 3422724115) (lf 3162439) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 9298059825442386935848) (lf 16040452263) (lf 16040452263)) (node (lf 128656552321162) (lf 1098987171132375110) (lf 128656552321162) (lf 128656552321162)) (node (lf 132506789388489) (lf 8707800041680603316260) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615582834823) (lf 3539321) (lf 100615582834823) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 9076473698983914684424) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107241) (lf 1153035866970128452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999886538786652302) (lf 98967589650476) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495992472) (lf 1130504671069667342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101141145) (lf 9076680866765797359628) (lf 15101141145) (lf 15101141145)) (lf 206716105719864)))) (node (node (node (node (lf 1409359877) (lf 9445872513900345131196) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 123157382692916) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466523) (lf 1130494775867523092) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 9002749776382260445198) (lf 1827019) (lf 1827019))) (node (node (lf 1138699) (lf 3162407) (lf 1138699) (lf 1138699)) (node (lf 3154468875) (lf 86871887822876) (lf 3154468875) (lf 3154468875)) (node (lf 5839069255) (lf 936839992360697894) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 8707745990788493377558) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105564794618024) (lf 116559775957036) (lf 105564794618024) (lf 105564794618024)) (node (lf 121510062301325) (lf 1130538761970434152) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722712141) (lf 8707800042780114944038) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 31337759301641) (lf 112160387203096) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091751) (lf 1130504670667014152) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 8707691939896383438856) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1990771) (lf 9076843028238220197958) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 11074183301) (lf 11074183301)) (node (lf 10846928735012546469894) (lf 138551351017536) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953559213) (lf 140754333892628) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 9076861011850404134926) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049483) (lf 3375413) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 8264925058224903012382) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 1130517868027969592) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 9076870023447705403414) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670533) (lf 3490145) (lf 117108525670533) (lf 117108525670533)) (node (lf 1089971177462849682) (lf 131953475846196) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 6376005647) (lf 1108019659154571380) (lf 6376005647) (lf 6376005647)) (node (lf 139104127590605) (lf 8560181064089500958776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828746454143238280) (lf 131951865233436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 140747891343368) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 8781541966586139164680) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 9003083079038570184784) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (node (lf 12953575607) (lf 1107967979960582166) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 8560172037099036901396) (lf 794719) (lf 794719))) (node (node (lf 3154370575) (lf 3408193) (lf 3154370575) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 7379508369780556333096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 1130534361507938372) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 7305793448880598712356) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 9298077857433082495048) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 7674512142180183867400) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 1153056756886061112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 85837127663780156267462668) (lf 94569274638376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94298575369917379513745432) (lf 1130533258238197772) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804653068487) (lf 9076861008551869251592) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928259766) (lf 1153055660864077932) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 9740205152082650513412) (lf 3522841) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15637749927) (lf 94568200896536) (lf 15637749927) (lf 15637749927)) (node (lf 46734412161093) (lf 936838890701586468) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 6789140491931134230550) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 82814444134824463330082835) (lf 3342663) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 9298077839840896450600) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 140754334302278) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1153035864822644772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615985488007) (lf 3391869) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 137997836312584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 7674584199774221926408) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1153049061109858372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080612377) (lf 123156845821996) (lf 2080612377) (lf 2080612377)) (node (lf 499763) (lf 936833944174329870) (lf 499763) (lf 499763)) (node (lf 123159665246360) (lf 8707908114877520871436) (lf 123159665246360) (lf 123159665246360)) (lf 1007731))))) (node (node (node (node (node (lf 155659) (lf 14020088513050675347548) (lf 155659) (lf 155659)) (node (lf 6510092319) (lf 109962840309806) (lf 6510092319) (lf 6510092319)) (node (lf 94905178124558540946620442) (lf 1130533258372415502) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 6051207674188580175886) (lf 778323) (lf 778323))) (node (node (lf 110511187370119) (lf 3473695) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342749833) (lf 98966247473176) (lf 11342749833) (lf 11342749833)) (node (lf 11953940565911115702276) (lf 1071946881670430756) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990885) (lf 9076536757075279380502) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3490125) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 117659019165736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 1130534362313244752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992018976014504) (lf 1153056755543883812) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 1130480481410842632) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 6789149491433807593480) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 9076897070334237114436) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 4630618117) (lf 141304224686273) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 109963377180726) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227824150015983770) (lf 1130512368053829652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1153029266276384782) (lf 1728667) (lf 1728667))) (node (node (lf 13624254603) (lf 3375405) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 98966515908636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575462789254) (lf 1130533259983028262) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906709733) (lf 1153030366324899862) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190675) (lf 3359067) (lf 99516071190675) (lf 99516071190675)) (node (lf 131954281644200) (lf 8265006131814288850990) (lf 131954281644200) (lf 131954281644200)) (node (lf 8707854109071898132676) (lf 1099008061853302892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 9076843010646034153510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330428896601853558792) (lf 1245208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802102669463) (lf 936833943771676680) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916693) (lf 7305793433487435923464) (lf 14295916693) (lf 14295916693)) (node (lf 16443662515) (lf 9076897071433748742214) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 116561923440716) (lf 96218610196615) (lf 96218610196615)) (node (lf 16980091061) (lf 1130504671606538262) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 7305649324896429572116) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1071957876786708536) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 7305658340891777351716) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 3342691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449862215) (lf 140754334695542) (lf 7449862215) (lf 7449862215)) (node (lf 8855504637150434525356) (lf 8781587028970692018232) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 221195) (lf 95668115193886) (lf 221195) (lf 221195)) (node (lf 31339772715033) (lf 1130494775330652172) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104419007622332438) (lf 8707800026287440527368) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041812513980628) (lf 9076861061328427384936) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355835527) (lf 3260685) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7822122132363240767512) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819226783) (lf 140754333909014) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 8560226080294565445652) (lf 15101321431) (lf 15101321431))) (node (node (lf 86871016292486) (lf 3547567) (lf 86871016292486) (lf 86871016292486)) (node (lf 11142112669538808283150) (lf 7527091329569755938856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15638012041) (lf 1130517868967493702) (lf 15638012041) (lf 15638012041)) (node (lf 7584161865) (lf 8560181053094384680996) (lf 7584161865) (lf 7584161865))) (node (node (lf 84023517546408279848181766) (lf 3424627) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702859493557) (lf 9298167931624653324364) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078755400) (lf 1153002877594271752) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 9076689904751377694788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282651873420) (lf 112161460944936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719513) (lf 698139315632504846) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430150809) (lf 1153056753664835592) (lf 14430150809) (lf 14430150809)) (lf 7986913385)))) (node (node (node (node (lf 1204357) (lf 114852565098911132447113276) (lf 1204357) (lf 1204357)) (node (lf 6510092313) (lf 131953073193006) (lf 6510092313) (lf 6510092313)) (node (lf 1548443) (lf 1130537656418992142) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 6125057700878335901710) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 7896107267041817853976) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840311429) (lf 140748495478820) (lf 125907840311429) (lf 125907840311429)) (node (lf 133056612319460) (lf 7674674279463350894614) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 29139004465171) (lf 3211601) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953444521) (lf 7527082324569524437036) (lf 12953444521) (lf 12953444521)) (node (lf 114912724082829) (lf 1062977065811017832) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 9076626837863919976486) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 92369177608216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 1130484879457419272) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 8707610875103090622472) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952557) (lf 8707800060372300988486) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 9463472261) (lf 141304157569216) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 131953610063926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4094074925) (lf 1130531059751780372) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 8560226076996030562318) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3506477) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 131951865233436) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259987013) (lf 140748629696550) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 9076734915458884042774) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 3490139) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 7084369478396991160372) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 1108015258960576620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 1153056755678101542) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094462601) (lf 98966515908636) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 1062934733338279944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 8781532959386884407304) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 8781695128555888640080) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 123159530176596) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 1130517865746268182) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 7305739396888977145876) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453707914) (lf 3359035) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15906218149) (lf 123155906297886) (lf 15906218149) (lf 15906218149)) (node (lf 15638012103) (lf 140754334187576) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 9002758795676143108132) (lf 16040927463) (lf 16040927463))) (node (node (lf 30238650343447) (lf 3342697) (lf 30238650343447) (lf 30238650343447)) (node (lf 93089501971846011145191444) (lf 112163071557696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 6124958618387998687240) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1957999) (lf 8707908139066776682552) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 31339638497305) (lf 1130511268005314572) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038151) (lf 1153035862943596552) (lf 14967038151) (lf 14967038151)) (node (lf 1135041811574325428) (lf 1153052362060709992) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7305658333200028598407) (lf 3195157) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 6715371531134182948888) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 882795697320525860) (lf 12953575609) (lf 12953575609)) (node (lf 6510321745) (lf 8707908119275567382548) (lf 6510321745) (lf 6510321745))) (node (node (lf 783713206178758790) (lf 3260741) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452267) (lf 105564391079976) (lf 16040452267) (lf 16040452267)) (node (lf 614411) (lf 1130533262130511942) (lf 614411) (lf 614411)) (node (lf 132506789404873) (lf 9076689887159191650340) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 87421443301511) (lf 3424633) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 7674521149379438624776) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 8781587035567761784900) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 86441664369572064459407374) (lf 138549740404776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101716973658265) (lf 747682759824424974) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101239497) (lf 7674584201973245181964) (lf 15101239497) (lf 15101239497)) (lf 206716105818216)))) (node (node (node (node (lf 80273610948740) (lf 141304224653501) (lf 80273610948740) (lf 80273610948740)) (node (lf 1297089473536032792) (lf 105565196386356) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1564827) (lf 698140415546802196) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 7674584203072756809742) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 112160387203096) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026937276696404100) (lf 1130511269750145062) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 7305793441184017317910) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801155093) (lf 3424597) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174653609) (lf 7527172396562072010796) (lf 16174653609) (lf 16174653609)) (node (lf 121510062301381) (lf 1099005862830047336) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 7674737338654227218470) (lf 16040943787) (lf 16040943787))) (node (node (lf 31337759301653) (lf 100065759117336) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 747682759421771784) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995510293) (lf 7305739390291907379208) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175145169) (lf 1153035867104346182) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 10000375941) (lf 1157563658807279808) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049348) (lf 116561118134336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8389107757) (lf 1130537656821645332) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 9076734911060837531662) (lf 6510321693) (lf 6510321693))) (node (node (lf 9887797112474035109892) (lf 3457327) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11068532857727317475340) (lf 92369580261406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 891813891691561016) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1153049058022850582) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 7527172400960118521908) (lf 12282388627) (lf 12282388627)) (node (lf 6376005703) (lf 1130538762373087342) (lf 6376005703) (lf 6376005703)) (node (lf 139104396091597) (lf 9076680890955053170744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876937) (lf 112160655638556) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651826838) (lf 1098963530357309448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 7674737322161552801800) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 9003074071839315427408) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764917767) (lf 3227913) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583082487942) (lf 131956428636256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4228309039) (lf 1071941933532561430) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 9002839851673342902292) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603750411) (lf 3522875) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460010125) (lf 8264916056523206393896) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 1130531062973005892) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 8560118002699601379364) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836371475) (lf 3309933) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 131954281152576) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 6789068426640514777096) (lf 7583965261) (lf 7583965261)) (node (lf 7449927727) (lf 9003074058645175894072) (lf 7449927727) (lf 7449927727))) (node (node (lf 6241361933) (lf 131951999451166) (lf 6241361933) (lf 6241361933)) (node (lf 4362543145) (lf 1044920335097200652) (lf 4362543145) (lf 4362543145)) (node (lf 16577650839) (lf 1153049057083326472) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 9076870070726705397868) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 40134926082057) (lf 3211543) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 8264898033328603856920) (lf 128104447402149) (lf 128104447402149)) (node (lf 17248559289) (lf 1130512369127571492) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1153051256911921172) (lf 15101305041) (lf 15101305041))) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 12819226767) (lf 109962437656616) (lf 12819226767) (lf 12819226767)) (node (lf 1679437) (lf 1130537660177088582) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 8781587017975575740452) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118207768879239) (lf 3187075) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 9298240000213807661152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 1153003977105915912) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419363565) (lf 8707908145663846449220) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552459926) (lf 100067101294636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 833265998702641304) (lf 1130511268139532302) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159665344712) (lf 1153030365653811212) (lf 123159665344712) (lf 123159665344712)) (lf 206715971502136)))) (node (node (node (node (lf 2483101701) (lf 9445872513900345000124) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056371) (lf 828747553519894548) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 9076536752677232869390) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3211559) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 6641584557038233780252) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858438) (lf 1130517866820010022) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315693605) (lf 1153029266813255702) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237074) (lf 3408215) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475363537064) (lf 8855446056262632734764) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 130306155323533) (lf 140754334580840) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 9002947947960004640806) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1677893641) (lf 116558433779736) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091735) (lf 882790748243132424) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 8781478916191355863048) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913395) (lf 1153049061244076102) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253702) (lf 1572928) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953559197) (lf 738675561106538518) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 9076897040647423164430) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093899) (lf 3391797) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234469) (lf 95668115193886) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 1044936279022436408) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1153052356557783062) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 1130538762775740532) (lf 7449747471) (lf 7449747471)) (node (lf 139104127590573) (lf 9076689898154307928120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 140754333794312) (lf 31339772813337) (lf 31339772813337)) (node (lf 47834326425623) (lf 9002902895471056437256) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 9076870055333542608976) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208302727) (lf 3391755) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 1966192) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 1130538756467507222) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 7674737328758622568468) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961448981879698046982) (lf 3440961) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1433647) (lf 7822230227550390878248) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1130537660042870852) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 7674728330355460833316) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832446984199) (lf 3457393) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702322573477) (lf 112163608428616) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 8559955857719852957704) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957436268718) (lf 7674737355146901635140) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 103914386137229) (lf 98967321215016) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 1130534357749841932) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1153051256106614792) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928128694) (lf 1153056760375722092) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 79791760605869319544422404) (lf 3490077) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 7379481339386699038744) (lf 101716168335497) (lf 101716168335497)) (node (lf 55531042086981) (lf 1130517866685792292) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 7231862349700968775702) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971431) (lf 112161460944936) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1044949473161969744) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 8707908128071660404772) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 118208171532423) (lf 3416479) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 129752774959212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 8560027915313891016712) (lf 7718215763) (lf 7718215763)) (node (lf 16175194345) (lf 9003074065242245660740) (lf 16175194345) (lf 16175194345))) (node (node (lf 4362330141) (lf 131952938975276) (lf 4362330141) (lf 4362330141)) (node (lf 499755) (lf 1130517865209397262) (lf 499755) (lf 499755)) (node (lf 123159531028632) (lf 9003056020057410568204) (lf 123159531028632) (lf 123159531028632)) (lf 2072827))))) (node (node (node (node (node (lf 1161938600137375748) (lf 14020088513050675347516) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362313753) (lf 112161863598126) (lf 4362313753) (lf 4362313753)) (node (lf 1564861) (lf 1071941932995690510) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 7674521152677973508110) (lf 778315) (lf 778315))) (node (node (lf 110512261111943) (lf 3490079) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 7084369463003828371480) (lf 15637749925) (lf 15637749925)) (node (lf 117111747322053) (lf 1130534359360454692) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1153011674626949142) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3359055) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745468585) (lf 123156577386536) (lf 11745468585) (lf 11745468585)) (node (lf 100344827939109294114947084) (lf 1130537660848177232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 7674674288259443916838) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551489900690) (lf 3383707) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 698136016694919176) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 7305658325498614562824) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856721) (lf 1153055658179723332) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 2483200005) (lf 141304224555201) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 112162400469046) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 936833944576983060) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 7674737325460087685134) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3391789) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 1130534359494672422) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443580645) (lf 8560226081394077073430) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108257235091) (lf 3391835) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 8265060175009817395246) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 1130537662727225452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630988) (lf 1153049059096592422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84122774184073) (lf 86871887822876) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 1130517864806744072) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 7674728314962298044424) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 1153055658313941062) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 100616656707719) (lf 131955086458956) (lf 100616656707719) (lf 100616656707719)) (node (lf 12684992669) (lf 1130511268676403222) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 7674584206371291693076) (lf 16980386013) (lf 16980386013))) (node (node (lf 774704907278172292) (lf 3506487) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125901) (lf 9298077834343338311710) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399367) (lf 1130534360702631992) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 7674593222366639472676) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3178857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 123157516910646) (lf 64325255864341) (lf 64325255864341)) (node (lf 6375923727) (lf 8707493781512778776584) (lf 6375923727) (lf 6375923727)) (node (lf 9298240007368015970476) (lf 9002947957855609290808) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286299) (lf 98966650126366) (lf 1286299) (lf 1286299)) (node (lf 3825655849) (lf 828747552983023628) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248573974) (lf 8781587002582412951560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980596) (lf 1153051262549065832) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 864796144030826654) (lf 747687708499165220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 8707800032884510294036) (lf 15101321375) (lf 15101321375))) (node (node (lf 95667109314694) (lf 3178821) (lf 95667109314694) (lf 95667109314694)) (node (lf 11142328850567594852366) (lf 7896026211044618059816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 1044943975603830854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161833) (lf 8707755005684329529380) (lf 7584161833) (lf 7584161833))) (node (node (lf 87421443301523) (lf 3252619) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 6124994647185017716744) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 1153030369411907652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8117414155484147122316) (lf 116559507521576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107875993) (lf 698140415144149006) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101255881) (lf 6051171644292049518604) (lf 15101255881) (lf 15101255881)) (lf 7986913337)))) (node (node (node (node (lf 1138823) (lf 141304224719085) (lf 1138823) (lf 1138823)) (node (lf 1297071879068287000) (lf 138550143057966) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 2056381) (lf 1130538755930636302) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 6789140487533087719438) (lf 1827037) (lf 1827037))) (node (node (lf 756688309476966532) (lf 3178789) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12416524425) (lf 8265042148516679974936) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964864197) (lf 140754334023716) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1876069) (lf 8781478923887937257494) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3244369) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174669993) (lf 98967589650476) (lf 16174669993) (lf 16174669993)) (node (lf 130305886871749) (lf 1130533264412213352) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1153022670817132582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 698140414741495816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 9002758780282980319240) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177937) (lf 8781587036667273412678) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 10000343173) (lf 141304157438144) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631073957) (lf 138550679928886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4094074909) (lf 1062934734143586324) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 8707800029585975410702) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143932939) (lf 3522861) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 140754334040102) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1153035863883120662) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 3539291) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 1130538762238869612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 7305793459875714990136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268893321) (lf 100066027552796) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925158) (lf 1130533257969762312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 9002893888271801679880) (lf 16443416773) (lf 16443416773)) (node (lf 8389566579) (lf 9003056057440805912656) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 127005875298439) (lf 138552693194836) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592311) (lf 1044920335768289302) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 7674674278363839266836) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980775231620) (lf 3391803) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12684992653) (lf 131951999451166) (lf 12684992653) (lf 12684992653)) (node (lf 13490512009) (lf 1130512371275055172) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836387863) (lf 3359083) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 9298113881832055013440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 7305550239107557474312) (lf 1712209) (lf 1712209)) (node (lf 62129856929839) (lf 9003056044246666379320) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1286173) (lf 112160789856286) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 891797947766325260) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 8707908112678497615880) (lf 14967038103) (lf 14967038103)) (node (lf 2023543) (lf 9076897090125446414440) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 7084306412609045069848) (lf 57728185999369) (lf 57728185999369)) (node (lf 17248559295) (lf 891802890870751259) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 9003056024455457079316) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 7527172394363048755240) (lf 12819226791) (lf 12819226791)) (node (lf 15772262603) (lf 1071965573368102982) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 1153030367264423972) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702859460773) (lf 138552693194836) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080987069898653896) (lf 8707538817509052563464) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792662138960) (lf 9002947964452679057476) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 105014031999119) (lf 1376296) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288604825) (lf 1130494775464869902) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101239449) (lf 8560027917512914272268) (lf 15101239449) (lf 15101239449)) (lf 206716105818168)))) (node (node (node (node (lf 1089541) (lf 139104664527037) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 2056383) (lf 738675560972320788) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 8560027918612425900046) (lf 1810587) (lf 1810587))) (node (node (lf 900812294652502150) (lf 3309861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026937276964839556) (lf 891803996086911014) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258149) (lf 7674728322658879438870) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817453) (lf 7822338316140471222316) (lf 16174817453) (lf 16174817453)) (node (lf 130306155323589) (lf 1130537662458789992) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1153030367398641702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910025) (lf 105563317338136) (lf 1677910025) (lf 1677910025)) (node (lf 101717107957911) (lf 1130494775062216712) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045589) (lf 7674674271766769500168) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248952529) (lf 8707908146763358076998) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 8389107741) (lf 1130538756333289492) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 8707908115977032499214) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797121270128132100) (lf 3506479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11068532865973856059404) (lf 7822194193255813709854) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874309) (lf 1130512370469748792) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9076861016248450646038) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 140753461534830) (lf 7449747527) (lf 7449747527)) (node (lf 139104396091565) (lf 1153029269094957112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12416393365) (lf 116558702215196) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 1130537656016338952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 8560181037701221892104) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 9076861048134287851600) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981128999046) (lf 138553498501216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4228309023) (lf 1130534358420930582) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 7305793440084505690132) (lf 1826911) (lf 1826911))) (node (node (lf 2080497675) (lf 3350935) (lf 2080497675) (lf 2080497675)) (node (lf 130304812884133) (lf 6715425583125804515368) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1062957274601717828) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 9002839860469435924516) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 7231790284410349322248) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 9076861034940148318264) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 33537050976269) (lf 138549069316126) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 1130531059214909452) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164807) (lf 8781713103371979554824) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 1153052362329145452) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9740061028098481635332) (lf 3277079) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524455) (lf 8855193843688383250456) (lf 12416524455) (lf 12416524455)) (node (lf 1153027620231151800) (lf 936838887815544859) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 1153055654958497812) (lf 17248821469) (lf 17248821469))) (node (node (lf 3422740499) (lf 3260743) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 7822338313941447966760) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 1107994368239648838) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 9002947946860493013028) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 100615985488019) (lf 3219847) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 6125057697579801018376) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194349) (lf 9003056050843736145988) (lf 16175194349) (lf 16175194349))) (node (node (lf 999903581552459918) (lf 105564659515436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495894168) (lf 891797947900542990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123159665344664) (lf 8707800028486463782924) (lf 123159665344664) (lf 123159665344664)) (lf 2056315)))) (node (node (node (node (lf 4630585349) (lf 9445872513899808129212) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418941878276) (lf 138550545711156) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1400987) (lf 1130504671472320532) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1153011674090078222) (lf 1826971) (lf 1826971))) (node (node (lf 80396297311661228071944203) (lf 3260711) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 7527028272577902870556) (lf 11611234443) (lf 11611234443)) (node (lf 126458200129735) (lf 1044926383417786406) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852564549) (lf 7674737329858134196246) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3424599) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131953073684648) (lf 9298167914032467279916) (lf 131953073684648) (lf 131953073684648)) (node (lf 121509793800333) (lf 1071986464089030764) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 9076734924254977064998) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3825410069) (lf 123155503644696) (lf 3825410069) (lf 3825410069)) (node (lf 135802505339063) (lf 1130511267736879112) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 9002839845076273135624) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395719213236274) (lf 9076861042636729712710) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192706764806) (lf 112163608428616) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16980123837) (lf 747682760361295894) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 8707538824106122330132) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293049477) (lf 3424565) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234445) (lf 6715425577628246376478) (lf 11611234445) (lf 11611234445)) (node (lf 12101532530700077006856) (lf 1130531062167699512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274567) (lf 1153055655092715542) (lf 7047274567) (lf 7047274567))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 7379562420672666271798) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449698375) (lf 140753863868443) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 1153030368606601272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 237595) (lf 1277980) (lf 237595) (lf 237595)) (node (lf 3825655861) (lf 1130481581190922252) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 9076689871766028861448) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664461525) (lf 1153052360450097232) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 2064508) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 140747554906134) (lf 12953575583) (lf 12953575583)) (node (lf 778327) (lf 8560181044298291658772) (lf 778327) (lf 778327))) (node (node (lf 96217938911371) (lf 3473729) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 9297969753449839362088) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077641) (lf 1107993270875504708) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 8560172045895129923620) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 3482023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573461) (lf 131954818023496) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418185) (lf 8707529810309797806088) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235950) (lf 8560181070686570725444) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 846763051944411276) (lf 100066832859176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974313) (lf 1130537656284774412) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798001593970114710) (lf 1153052355618258952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 1153055660998295662) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9740205152083657170950) (lf 3522845) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128105521160359) (lf 6715425574329711493144) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940565911115726917) (lf 1044925283906158628) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1594336947366314084) (lf 7305649325995941199894) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 12013707411) (lf 3391821) (lf 12013707411) (lf 12013707411)) (node (lf 131403384971407) (lf 8855392010868080934952) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1130531063778312272) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 9003056033251550101540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 138005084799003) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 8707601867903835865096) (lf 7718232147) (lf 7718232147)) (node (lf 141303419363537) (lf 9076861041537218084932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6509813789) (lf 138550008840236) (lf 6509813789) (lf 6509813789)) (node (lf 499739) (lf 1044920335231418382) (lf 499739) (lf 499739)) (node (lf 761939) (lf 9076861010750892507148) (lf 761939) (lf 761939)) (lf 2056435))))))
set_option maxRecDepth 524288 in
private def p36959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459c8b48162a2eb1acc2d790daa2e7011c0b1800300f945c60cb807ca2df0e348a8516d8d2a3b728b5c49d02c245a68a588f6a2cf1b1c2e0849ca2cb24c442c5163835e016c04a51618db60ed602f84a487670ecc20883b4a2bf00b488d515d809a07ac0b0515b8d4e1c028acc5d30949455e0068009030545560048184a2a7098c11e90f500f945463608053047d453e0788195070a08fc0b1914d913e452e4ab8876a2930a54272809686fb0194251437986fa10241bc504f80d6413a8a3c5d1093d451626a86a90df5062e016808f001e032a0c3c18b0022061a8a1c037045945061ec83d515011f3607e813e8f931f3434287c88e97004c05e90048e8f1d2c3418746a27f138433d513d8c8e15b4411867aa2772604455c95f11552d3e3da87b7169d44e60f080fd200922be4c2901311ca22ba89bc29905cd44d635b8234a267169c31551318142031a897c7a10f8d44b635987c683ef1034203866703ed0966231846504b144ae23083aca25303f40c251278d0244963418758a247235c4a6512180460abc110511f81fa051288ec0a101cd446e05080caa2331ff441747e18c3a10923eec7dd0d121f8280fc1c9203e18aa095c12b2231235620288e511a944663278fe883cb071c0f251178142032288ac1cd038e0322889c0a101c90a7e14f8014a223262c4c481ff133d443e05284f2a21b1b343ab510b870e08fa884c2f30db21d6a17bc2f70eb1441e249800b09e5441636b8756a207015c24e510185f21d7287fc32f084943f61bd83f8a14f06bc85350fb807a050287cc197071a01dc87bc23f21eb1d7c42850f3820a172c2c450f189664392877c19d131143b613e86d900ba0952875d0eb143e1ecc50c50eb8f6a1edc52750e980f6224644890e792ee214a872d0d500f625d442850e38022004c07250e1897a12c45d150df8b3643764bf891592de24527f9c7f91fe5436e26d90d98066125286bc68d0ffe1e9c31550d5913623cc11f87d50939434e26c86faa1a31b3437e4b3f87920f5c59f50cf8bda20d253ac55b14e94336228846a92db25fc3f78847908e25b2865c633100943264ba88f2a18f185c3148526a18b0e1c57148078ff2201a861c05b012143060e889a8a17f26341eb89e0a17b262c0fe8996900b1fe440250bb982a2e3c0c88b8a982b06740cb8c14a1731fe42188806a16f1b3437d50b18ffe42c285ac695096e1202859c2c1084942c63d1862aa15f0d0c34b8027044542b607e814081a313ac3188504819b033400580d09fff118c7ff50ab8f7e1eec34650a9886a1c9440541f5839207d240fc63d0e3e3fca0a4c651103d050e0a1800d02910a26002800309fe02d204cc0310d6a0da41448232812f02640048096a14f016c04b50a5807a124241ec007107a20ea389c71309e51436052850d0195428e03485dd20c14286354848ea13f0e8413f8256a0bb1a5c11040eba0ba1b7c075817f094d21c62d985f69087225c08c884310e142763c1875ca1371e542648702a133174425250978da609ec12a5095875641f2849c3370849424619783aea11f00f40a2508d854e0c82845c0fd0311232e4ab88caa11300fc00a508786ba0dbc212508592ee21b2603cc0b180e18aa841c6b7007e124a840c93111dd3ff63ca8ffca0ff25dc448507d8f421f7a83dc5d3098e128283cc4c920ef1b4425150758ba6131c252507381fe1092838c03b06e2051244cc5d10fbd2116422889881570734055506f85de0ba4212506d90922212835c6df094541a636e825690fb192443e5067888e078a832c13b02560052831c127026a00520f1c64f03c5418636d84a6a0bf1b7c253504b838e412a82ec6df04b1416e32285670a4d218e4b3886290df21bc08f5049838e4122483c987120d4166476905792ae21ba4a9c96712a541563d087c491831914293484d909a2302829c7fd103d41464bb88e8a09f1b7c12b491b92a6259c4754909930e246a424c8491211229e4be88a6a09b25ec49a4921927a2482463c921127a231a822c1c72089412e3299049887a07927f5c6531fd5411e33f8fed9fda239a822c655207d410e4748977129141060e481cd01c940fe22581e4a07b1ed42188808a0771b3c37d47058d021f6a381c7030d021c1281cc6890d161d5a81bc6810d061d5a81ac84b130540ce36a87da92bb21244ae5031876e1064182502f81820792816c4f10c5540ae3fe84490e7e2082814c6e70edd40063fc9000a04f0164049800b01c9409603080e4909f213c461838ea047402c235502181c207da80fc10503e9407646d88bd92fa22f280dc57b0b3d40662bd85c2a02f030c11582daa02b01a425150138e420ada808c32f201f0a742208424a01b1fe41e587b508d6201c805c97b11b54026221812f1fd1401e06d89cca00b07940f084430289400e194838ea00319044044fff839205bc0fa4ffd85220c8a7fdc6a70df53fe63598494927f223c3afc97511351d763ae86870ebd03a6074800f01d5238e42688e29173213445c4839907224fc33f48b592be22d2458c98711613fde07e80149feb07240fb4ff38eda202c4adc95b12f725f44bd4ff180b20392440c9871101221e49e88869fdf18042a64fed92ea24fa7f5c1c7018a21f622381e49097212c43e41e3838e04c40f14fe9838e078a7f3c4ef0a493f9638b841f0c55) (ReplayFast.packedGroup 6 0x21444bb88d7126225d441d88fb114221cc24e85bb208e3b1c8d687a12165411e8f4868f23be46cc347904721673bdc34f8edd23b2434a823c68f0f421f7c1bf824307563a040cd91b901e2391c2d991db1df51b1e779869b1dba1b1c36891d28d8f19f4771804b0d8e23be36986cf1d8e3be48d990e48d8f3bcc34d8edd0d323bdc347867d009646cc26c90d30b5e01ec24a90a110b600e446b88fb093a16ec2fa86450a56186c3c9867a80e33bc403891ae8427131437f407180e21a9412d82130da2477a109c071208e3b8c84f86870da61b34763825b04c63b4c77c82130d8e0e3474081b1231d1b1e47791a884271e2438184d91dba46cc77c86c700961a9463e8c7906fe46a410982dd08c2090444e88a312ee235c47488fb0902459c27a8e810e8a0e5c16890b28427084c77d481792ee250433f431d8e821d1440b90b28427063c63e8c7908ea0c741fc82d105820cbc212839d042546a68d98ef51df21b1c02591f700f2216449888a10ea60902867c80f219e1f1284fc6a504b6477a823c6a504b61b3c4a8c7890df91ca636884c502ab1aa43804071a39e3b8c0258ef304b646a4769909f1d8e055436686cf1dea1c248fb818f00e21ca4477c18f231d1ca677986cd1dea1c243678ef90d021a24365837f11de23d447c8977126225444a088e9114219fc120879d05ba3bdc8238edd0906162c8e587c507ba200c191831b0ec60a9c39450478f3a3bdc63e84d90b5e1c0c8e587c521421e4c1b2814891df1b3477a87090d9e3be434386890d9612742dd91f91dba23bc37685f90b16120c3e8904691df1b2c24e85bb23f23b7477a8ef922ce3a041bf8efb0e061c243658475237623bc474893112ee255445091f1048237b416e87510a060c74153872aa37731f463c91bb090217b4339867709ea140c879862b221e37b28fcc4d905ef0bdc38151f79df21b2c02591b300f2214c42d897711ae250447d91f882ab096c0aa51ef8dfa0bde3c98efa82ab3bcc0aa818f05ee463e8c783f685ef3bcc0aa818f2366427c76386cb00960dfc8f78ef923ee1a0c35486a71dba3bdc3ce82f711de24c44a188a10cfe090438491fa85ef3be477b879d06fe3b1c3658ef30902120c28185991bda391c17b867f128225dc44e91f1048247ee77a82dd0efa1d6a17bcef318fa31e43848ef50efa3bec01a82f708ea0fe41978363076e109407e80a3002947de779909f1d8e05548f78ef90d96012c37e877d1dea1c248fb88ef11ce24c44ba894311e647e633f87d1093947de77986fd0efa3bd4384909f1d8e05548f78ef90e02136476e837f23661b2c02584810906140c2c58ded23e225dc4a0867f0f3a472c77b91f586d647ce0ce8e46a3e31b2c44e824105ba0b8c88e8e14a3df0e94109c1971d0105568d9909f1d8e1b2c025807910a6216c42c885110aa25dc46b893112ea259c4a088e9107623ec4508873111612742dd815523561f7c77c91671d0206c41fb8187237611a40f4866b042546ae342879b0dfa19fc3be91aa82ab0dfc12082dd02aa3a041d28ef923de1bf434186a70eb63bdc77a879d0e1219fa8f7cef90efa3bd438487d10cfd05562dd91b901de03c40aa8e47036e46f48dd85f90cd6136476e84810a0637b401a8141039e084284fc04b0da6427c12b8e8107463be48b388f312ea214402591b3032e01e2067c013019d46a6771825b04c63b1c36991a8a3db1c3477a510b80920206364910a80ff01fc0008080a3d7131437d51e99da609fc8f3c3a304ad479600f8482835306a484551e38ee61b343ad51e1913625d442891b300f5477e8ec86fca3bb476413d86fca3b71e8440787c4a3b31e1477d51af9de2473c8d751d78efa1c0a8eac23f04761b1416e8ef50ef21d728e9c4c50945439e87388e8a3a31b241c6823ea39f1b448e6c4cd0945472e3cd879d1dee1a9c3e551afa35e3b8a8e2d0370df946be0258ef1236601ec42c8931114246bc1bf91bf238a3b1a8ddc5f70bf6162c26c91baa38b3bc436991c5235309548d482f123933bd48e3c5491c29471613d8ef0a3873bdc8e0c7a10fb146c601e91b0a37f1b2c11f51af809646cc03d885b11ae23ec8df8e8122ce3be48d78ec70d9646da8dfc85112ea46fa42ec6d3213d027e42e809ea37f46d477c86c721aa3b1c369827b04ad46f62c585b12377120c76e51b982be001c0f4809b01ae03b470a51af8da63bec8d791b70d863bd43bc9038a36f467c24e51b58baa1f728d9c017003e006c7238edd0b621aa48d8c4d9092943de0cd838521ee01fa8d7c7df206616ec77a86c3093946b6365823f093a0dfc2dd87dea3571c2477a51a985e6425a8d2d1752349469e26d8096a34b3bdc3f58ed3234706e48d0c28f012d467e2dd87dca33b00248cdc6b3233316bc24a51978b62050215fc2cf057e10928cad05111e9464e0048011232316cc1b58144a29b06641c2826502be453411f518f88ea3bea8c6c9311141462e30d8524a31312b437587630eca3bd48c4889d114625dc46b894111d223ec240849d22ce1c6c2dd8ef90cfe1b543cd87d8a31308fc8b7823d06fe3be416e91878daa40cc8c2c68b0eb1173e36a87e30d161d822e5c5cf0b9618aa8c1c5491de9460616781dd226145fe360867ea2fb203c8bdc7430d161f128bcc33d0f9541ae035906aa2ef015425685c122d3)) (q (ReplayFast.packedGroup 6 0x3a028f6c0690bba12928eccef10d321b4403884a923b23b1a8a7c053229d475614991d4a35b1a6477886d100e212a48d691dd80be128a8d6d1ad1d8e3b4c6bd826300921a6477891dd00d23a048f686a91dba007c8fd8ef90d9243e28fdc0711de21a6436884a9228d47b67698d7b0d3247740348e81033646b4763838504c6012477886d100e212a437d877d1dea1b1411f889b113e25d44ab885110ee127c2dd8163000601da8eec69900e212a483b8ef0a3b301ac25151d58efa1bfa34cd1d50d31219e4ba8866a3ab3bc403884a923b1411e0d891fa8d3301c42548ef10d32411c6bd51b3836a00bc04a46999dc601c477884af1dba1a648d5c6a923551a6677191ad1d8e3bc476982632366015c72381a10d321b3c77c91c5a362020234ccee3235a3b1c8e28e811de201c42578edd0d523b4c13191b300ae12a437d877d0f123bd4779870900ee1b2c02b885310b225dc4988941114202048df8ef906fe17543ef879b0f4219fc34c8ef6a38b3bc476982632366015c90e819b2363226c4ba885100ed0016002815ea35b3bc403884a904f60bda8d5c5b1236123364c388cd0809091643b895710ad01c67788071048a4774034805f00d635ec0218ec71da6098c740819b070a09fc3628ef50efa42cc76e801f00fa216449888a123aa3bea859c6d1216509fe13190f6848b01c4778824504fe45260dc914892a3254486d8edc84ff3bc413f80709fdb1a1c37e427f84fe018470a82451dc6152477a86cd05221df48e2427f9af63a040cb91ed1af646cc13f806d1d0246ac7718ec70d96010c004801100f2214c42d885910a221544bb88d7126225d44b388e911f62284439888b22ce127477c85bb1fda391c8d681410bee073c335821103d2056c07482dd04813fb68d986cb24120dfc7f651ed852209128d5c24503623b8c13f8ec71af60914021806d031e46cc8f680789fdb1b3c83e87df1dee1a1438086fd09b21e2476e8ef30b321a7c8d58fed090547b60db8e4723663a040c786cb10a6216c42c885112ee235c498897511d223ec450887322ce127477c85bb0d9e47b4904837f20fa1f7c77b86850e0213649148edca41303c4365824102be0b740f480e8a3db3a0442d88d711f6459c77c86cb093a16ec1f387dc84ff35ec122804300ce018c8f680671d02065c12291b300c638540338e8104fe1b4c771804318fa31e403c885b11ae23ec8b385491df23bd41d183f507ee094c21c845d05fa10941ab83331c8e1f7c2dd8a7ca3db38547408d7b23da3b8a53ec01b01e229f403c51ed831e46cc0db8e4701e201e453e85bb0b823be48dec3a30fb909169058244a3070a4c04b504785260bda122cee31af6460c7698043048a019c0308ec71c2a46cc0d186cb04c6411a122d1b31da6010c74091bd048a3b1a8dec19b244509167698e81033646cc02180090022018c70a81eb00f2214c42a824512ee259c474888b235a15240a08ef5039e083c10884690cd63bec3be8832a35b25448de486d868e166408f42459c8e03c40318e150da63b4c021885310b621444bb88d712ea23a441d886d11f621cc8b38ef9048a136476e8a7d0b7648942c58483023e0d1c347869b1dee3bcc3d0854923da1a3253ec85112ea21cc42989771076058406b8006848b391c07880631c2a1b4c0219213000e456c3d08247048a1f7c53e85bb01aa05828c1cee30086460c03380611d8e3b4c6bd8e150d96098c0c791b3208f454c03e82dd05c6216c42c8ef511ae24c482386cd0efa23ec4508ef9230a46b28b4c5c1071245a28c1cee300863b4c6bd8e8124423b1c0318e150da6487c8c180631c2a1b4c12585492411460e12982f32305489672392251dee48a634f92278b32120a912c6a70f421f2c3e287df065e11141b9522384c601f487a921ca443098c36590f6a43f096c740818f1af63b4c02191b300fa216449888a1243a09ec763521d870a46fa90dc1b5243300bc04852178da21344251521583d63852909ce471da63bdc1bc8347150548460c88e4680e33bc4038920b1af5483e3ee8ef8a4170a4c905520d8c9e0782905c4e505ed482677a877d224a1bf2903c6cf0df948168ed8ef2a4071c0434287d882ab13740aa520192ea21ca8ffc67d23fb0e1411f50e5807243924a8c5b10b66254476e51fb8baa0e940c351f986d647de2d987caa3e30bac21251ef86c60d5c21251eb8e121caa8f4d059090547860788162a3bf0cf41b183651c8e3bdc2cc80f1023d477626691d985220bda8e9c6d1099a45628e5c2f1212d46ee16e80e6a35f0e348b391bf231b463447c50e58a42124a28fc51f0a2218aa859c6a923d5175e2eb862aa13f01f400d8e46a133068c03e46c78d9e133484c40719de201c436390b31d8e096c872909f0d12096c1318ed321ca1e24381868f09b23b7434f8ef7219e3bea8d4c2eb0582029c15250cf88ea433a872c68f18fa3bcc34c869b1dee3b748f7868909b216bc38187cb21421f143c98445029142ce363825b0d1e1b4c37e870109b23b7434d91d91de5411e024838723c208fa4a8c69f1ded1b1e8e786c691df1e9421246c78cfa3b8c02588ef1dc6411c77c804b0d8e1a3c8d9807b10b224c445090b31d8e46fc1c38950a1671b1c34791dca08f411c77149519da60a444a8504780961b1c347867d236601ec429885b10b2) (q (ReplayFast.packedGroup 6 0x3a021abcd7b032e01c477186bf1af612d41ab85bb093a23dc4ab887711e625d442882d104ce3b1c3e980631c2a01e4001915c8fa701c477186bf1af612d41ab85bb093a23dc4ab887705a2099c763825b0fa6000c0b1837f14f91f4e77180710d7e35ec25a83570b761f4c24e435780e235ec77182d104ce3b1c1378ed304b60d5c546c3a100ce29f691c825086af35ec740819700e23a0453e8e471af60b441378ed322b206dc8c98ef70022099c763825b18fa31e454685b1211e0d5c1b1906f2442466e1d190d58dba094a546cd7b00e20b441378ed31d0229f472381b71dc612d437184e7151a43542e08ef8a2b33a046bd819722b1461612b8255072a41ba8accd7b00e20b441378ed314fa391c0db8ee3096a096c1338ec723ce3be48b388f712ae21dc2e086e318f22a3427385b1007a456412a82510d020dfc24b816301de00540a0874b8ca61d2a8accee300e235ec168826724723b1a53ecee322b229f486a8ef894fb01c46bd82d104ce3b1c0318e15032612d42e08a7ca1ab01c46bd82d104ce3b1c1378ed304b643528accd7b0326006c0388ee3096a0b441338ec704de3b4c12d91e71df2459c3e9c8f312ea214403c42d19af601c416884a9096a3b8c3e980430092011c7638e810dbe45623e9cd7b00e20b4425d8edd096a3b8c25487d30b6200f424a86810d663bdc24f85d124411f4e6bd807105a212d477184a90fa644ce2e992308fa735ec723801b226601c416884b51dc612a474080f1032646142dd85d11df21f4c0b1887712ae227c8a8906b1d8d46160388d7b05a212d477184a9228e3be48c2806b1d8e46c48b7518580e235ec16884b51dc645f625484a0a28f1b6c8a351339da635ec16884a900e212ec76e84b522663b8a8b6c935122725f4489513380e21fac3f48ef71df246742e886db0949448e3b286eaa13f01a482f507da16218ac81fc1050b113bc6178911c94e701ac82f4859820218aa409d1850fb116d62da91328fa70dfc1c68ec704ee413a168c0711af60b442dd8a730ba23be42e98e810fd23b4c63e8c790fca3bec77b87d31d8e45bc1c6889b113e25d44ab885110ee065c8b947d388ea01ac36f8277209e09541ca906f06ca204c1fc85e50f910b465398d7b213e0b44024922504ee3b1a35ec2e304790b4616886bd1d02427c6bd807118f21f4c77c87e51df63bdc89181b101fa16cc1b585f7028a050c3e48677006a40fa3e9c2d114e61af47408069213e35ec1d291bd23b10b4653986bd1d0201a484f81b11af601c4429885b10b20b444bb88d712623b1c4a088e9129a2284360823f06fe06a40c48e47001a006c83e8ef900e21f4c3f28efb1dee1c6c76e84c323351c6e0388695090219fc37584f50e0e1d8c38d8ef30d5a3bc283ec0690352391c03886db23da41f42618ef71dba1a4c91346bd9af61af40cb91d88d7b01c442c893111420b44763916f24124542168c85b11ae2534429897711d2427c5398d7b00e231f463c806b0dbe09dc252904f04aa130c1d1839505e641bc76e8ef91dea1a5400f84830d7a1bac2c587630eca1f947798efb1dee1ab4168917ca13f3b4c84f8a72a1ef1b048fe509f80e21fa477c86db238529ce6bd8ee3009643dc03886bf14e616ec24e88f312ea214484f88f9126222848b685d523b23be43f28ef71df611d48f98ec7047e0dfc8fa83f2a2db3a046bd8ee314e616ec0cb916ca3531c448d4516d80e21afc6bd804b093a23cc4ba885100fd427e0c781b7213d43561d186dd04ae094c031923694e73b8c87b8a731d0206c48b68ef91af6012c03886bf0dc61f9477d8ef708ea47cc76390d512ea21448ec819d1c8e0dac07e85b30bf2423c27351f384ee0e841fb4a73a2da3be477190f71af6012c8d791670b823b1c479827712ea21440cb807d14e6006c0db8e46a2db3b8c87b916d074a1f728dec1a923e545b677190f7237a3b1c7408d7b032e3a048ec807110b224c4450920522a143de0388ed324663b1c87b8e8122da17548fd516da4663b1c7698d7b009648d442c916d12623be44508080a46b3b4c6bd81a323b301fc6bd516d80e21afc42d885911ae24c44a688a1047e08f41bf80710fd648d477b86d51dea1d448ec86eb0b5e45b287bcd7b009601c435f90f6a4673b4c03891fb00e21afc6bd804b246616ec24e88f312ea214476985d5247e3a02919ced300e247ec9198ed2a47f066c03f523d834601fa91dc3ab246948e6178923785e6472291ac0710fd61f7c3d08ef6a4671b748e1c0710fd6470a8edc6ad23b548c603484a0a45f16c40db85f8a45b1fac77b522b8c1a247e48f896f1251489602480471d8e3a04911c3a1209d48863f28ef8a43f0e948da52099df248161bf87dca3cf1b748f351fb8fd23be28ecc0710dd61fac34786911dee481477d51ad8dba1f62891ce470036439e0ce807c9de3203c3a0469990b6448c37545dba246216a17bd0e700f901c677886990da201c425482f723ba35ea17bcef100e212a42ed825b05ed176e77886990da201c42549209235a47641c691fb1df1175e2ed85d6a35b47640248ef10d321b4403884a9235a456c38187011dee1a3c3528ef323b23bc434c86d100e212a43be8ef5228e1b143848ef9047e1e74451867f11ae2512905c4a9094546b68d682911de1474e03491d28b4b16943155209a02a) (ReplayFast.packedGroup 6 0x3bdc168828f1df611d41fc836507ee0e5c1ce8ee318fa31e4476870714f90d5e1cf814b01ae01c477186bf05a231ec63b87eb0fd20f641e48ef7114645d476e87d31d8e0d5c8df85951c8d1f4e41d8070873f035c740839f24211c1e168805918fa31e421282eb241d0e7e77182d100e21f4c168802f1d02035c0c78ee312a23b1c1ab8ed3051e1c1c77c8efb08ea0fdc1fc832f073e3b8c1688c7d18f2023c476805914fb1e048e4495185a200bc06b818f129b017413c808e928316cc8ed48f38d5e4392476c323201e0c92469c6670bf50d662309010860324f446942fd84fa017487686d905fa0c041ac48e9867a0512451c2d100e21a4c34a8ef722ea3b7244dc25b012d035e77182d100e2035c3e9c4a9095a469476e41a980ba09f48f340d781ae0b440da802f00e23b8c35f87d31d8e0d5c76981a91d021c1c77c8efb051e11d41fb837f011e016470a889b11f224c4450824105ba0b8c19187811de9226e03886bf093a15242dd8ef510ef1e6c3c0903890df235c451470780e21f948d78efb1dee096c1b5847507f106a616881b5005e01c402d80fd23223bdc3f28ef9074a17540d4435786ae01c435f87eb0fd2099477b8ef91df616cc3d091db1de61c1c74090f71146235c47d894d093a1bac2dd87650f363bd2383c35705a206d403886bf00b603f42ea87070f3625d477a894722451f4e16880d7036a00bc771807100ba21bc74087d31da609f48f391b31df2136c3f28edd1dee16cc1b583f5028a0dfc07791768fa70b4402e80710fd23be413c87d290df01c48da8ed310771fa477c86dd0baa48ea38dc26521ed1c1e44d88f3047e12741bf85bb03110e66278852a86b3095c1ca842486af0b44038868f0d2a254218ec47507ed035e1ab82d101ae12a48d140d786ae46f47638e4700e23b8c18e8e8123ea035c77b87e51df23bec77b82d10372391c23a83f707f20e641bd8359234e3b721acc0710d2600a42cc91e923bd035e8fa80f105a206e403886bf18fa31e438d80d706fe0e3411c83f507ee3be41b2835908da1094383916b03d63854175899081af0b448ba8edd005203c40dc80710d7e45dc77c899507320e7c4378241113a227c4bb8957107621dc003815f013607a406b8ff11c2921be16881b905ba21bc77a82e31c2a21ce02c906890df01c416891751dba03c48bb8ef9005206e463e8c790daa21cc1fc847110dd21ce03880f122ee3be436a802918fa31e41b2886f884a1c5416e80710d2a0b443ad87771de621bc24088e712ea20dc4398007237203648ec486f85a231f463c84f50a062a346f6479b8daa1f6238dc2d123ea06e44c6470786fe467a18ec2d10372391c038805b23ea471c76e869500520c7477b87e50b323be424183a50baa23b41fa818912ae0cf4077886e863b391c16891f5238e3b7401480710d7e1c1c24e88f512ee0b448e38edd00e21a5447484830b16120427a81b918fa31e438d839d072e2a346f68efb0a060c743cd8ef28e370b440dc918e8e0f16ec8f985bb05a247d48e38edd0052016c0a581b900e21afc63e8c7914fa0e941ce83971df21f4477d871b0dce11d41fc8365084a0c744bb889d2412090218ec0710d2a0b4463e8c79128223a48bf84810e0e13d45468ded0a063bcc356878d0639482616e92091dea0b8c70a920f814e039a904c781152d1c6e03886bf0e3608fa53ec2d100b629f2902d21f1df147d614782d08f371ab4407879b0f8947ce1bf87d5241d1c6e16891751dba00a403886950d7e31ec63b889d114616544bb88d70fa22504474894d0e363bea8ecc0591c29471e01984db22c5470e0c4801301cd46f6168835704fa01747718071037246f425484ad012a00cc76e51bd85a20d5c0dc827d00ba479c77c8e4700e23b8c35f8c7d18f21f9477b91751dba46d474080f10b8245ac8bb837f04a20fd41fb843906b2117421282fb242946d603882d104fa01748f38ef90fca3bdc0dc8ee318fa31e41d0825104ae0fd41fb86d908720d6422e8ef5084a0bec8e34a7d8312003404743638152039a1abced300e23b8c1688357095a3b748ba922c86af3b4c72380711dc61afc1688c7b18ee0d5c74081af06c63b7434a8a7d1d8e09943f48ef9231316548b4c23f06fe46d22cac029113a228c4bb88d711d223ec2ca5159805225244a3897712ea23a447985958902120c24e85950b1e197c275891f8c1a247c2e14a7d85a20d5c740807100b63b4c47b8a7d23f541a60478d7b8016039a546c2bf031529f61d5906891ef09e4168436385a245d426d921286af3b4c7238ee305a203c48b48ef906ae3b1c02e83630fa50d5e038826506ad1f4e77186dd247209521b1ce471da63b8c168825b06ae09e4763425984b207c21abc0710d7e0b448d790f70fd63be444e88a31dee25dc46b917511d2253476e8695005246242418ef30b16476c77d42d180e235ec168825b04de3b4c1ab804b244a3b8a1abcd7b00e20b441378ed304b6099c763835724463a040cb80711af60b441338ec704b60d5c03586df04de3b4c63c8c7d230a11c43e98363036e0fe23e9c0711af60b441338ec706ae01ac36f8e47241635ec03882d104de3b4c12d82671d8e0d5c9118e8100d61b7c12a82f11c2a413c1bf80f1003607ac0af824500f10d5e0388ee31af60b441338ec704de3b4c12d8357151a)))) (q (q (ReplayFast.packedGroup 6 0x480a50dd18d1dbe06e40da919f06f2155c29c8edb1c8a3b4477583470b3228642f78a1aa33f1a9c4a79020a32b1de437d518580e246148ca91391c263864354894ea32b017c77d919ea3270a0402e8092a3231b3c8e0518582aa001c01688d300e206e48ba91850d5212542f786a9111a00b424984950c9623cc0f5919303e2101c231845f10421f7441791911db146168ba807102aa06e48c2914ca323155c29c8a2b07123bb28c2ce490962464242fc335020d08460168092800f063c4698071000e06d4108885f1bce384470184ff03a228fc4d990ed8ca6078242fc07102aa217c29c8dea90bf01c44698007036a0554876888d009a027401284ff0a7239148d380f1016a20dc42f50ed8a723b6a73ed18521e1223629c8e7e8423084489190f9231908460aa8e7d0a723b6c6f591a7004a13fc04e81eb016a21944468557042139f673f84ab1cf9400601286bf21e23a168ca849c9d0709e402e900e9cf7243c4754b35870a2892551ce831cf61fa474240078066001c59a8de7036a06e48ba8e031c1e386c1bc81d1068e2a8c77a81e10ca6124259ac007006601c40aa81b5037245d429c83791bd63b447228eeb21da40041a381e10ca62cd28d7c66703e5469e6f581d11c8946962db8ff882ab017c25040078066001c354849502aa379c0da81b922ea380c77a83791c1e386c0e88347135943e602f8efa82ab001c03890f90106017c0aa86cd2041464e2ab89d2a04314e481050f9806643e4003c8d300e2464c02f805d000e44e28c9d193233f385c0dc91751c1e1fac70d5193a33e234c03884a1000e403c72484b12041392629c8ee49bdf13c40554c7598e231d431540519d0612c473f4007837245340da818f232612c40288e831bde3b24724838501e207ac04e802102be452c003503188c240c255fc3c7079e2afa8cfc071233e126429c9138a33f01c414784a123273b948a6917523231fac775518f89fe1202469c05b202600340d781850312118c4698ff4a31b384c2558e1083b314e4299853b1dca31bc6398deb1db63914762809d21e2013c47388eb106e219c43180f501e60a2406e81d903ae0b7c1708300a30b20dc473517fa086454a76fcedf1dca12dc76d517ba2a61a54014894922d7414424151538d2a1baa8a6ced509623b4289cce170962384a892ceeb0fca3bb2891ce17096e3842890d18d1db943e61498092a1ef1df489250f189fe42d276fc4b109563b7a876c4f509fe140476d8ee721cb1abc24950d38f561a3285bc7790e0542be3c98702a0030ee41bc8e451bd6400477550a9a06e42da83dd0390f3541d6339862aa07b199c7fa4215813a074401080b5042a2234432502f8c920782815d02b1c3314e429b8e18a057384c810c53d1dd1404e02d81af01214046322867aa01f0bcc802c6d904a940060e8834715453f9636f84a49df71b4425240d581aa20f277cc6c921e1261e02390f892fb09dc8c249778d8245324bac04922a525be0e39138903f1fe440f4967838e401212cc1c904b1204e36a881292cb20047f24963886a404a4afc06318ed228e02c88a292af06dc8c8494f8d9a47524a2c05323fd250e02b91ae927b015c90e493b8ff242a2068c55301a124c635490d2925f194c817480d8ff220320edc1bf03b507b60e081ec925b119481048e58ff240f2404c7f91011202e3fc880a81f7239407d48c991ca2322444c8e5111121fe472887e90f7239443d48cf927a233a48bc93d1275242e49e8916920b24f448548d7927a241242dc8d710b52106498884091f324c447c490392be240a495c96f125522fe4b788be90d325f4434483f92fa20fa04fc97d013d23fe4be88fe8f3f261c3cf470b930e1c2a468c98711a1230e4c388c2911b255c446490f92ce243a445c967111521864bb8860906f25d441b479f92c61e7a495c9650f3d1c2e4a7870a8cff251433f4929928619fa306c92f0c19249e494860c924b24ac30648d1924a1832467c92d0c1921a6493860c880b2344202483f919e101207dc86901f5001e41f8006906f20dc00348419082001a77bc80f0d5a45ea77ac1c724193bce36b849e9dc706dc8c94edd80ae46fa769c69d224105263fe81489d8f09ac8574e8180d241ea723c06920e921f60e3887c820f072c08347ab8ffe1eaa0efc1c703bd07860e381e083cf071c0f3471790021c5a40ec7fd1039206e3fe881a90331ff440c41f3839207ca0fcc1c903f107c60e481f090431ff44104e15886e40026f6c6db23d92176033885c951b018c8e548f78ca240aa3e9c05100ae3832168c5190925035e20c8413075d01c65468ee301ae015c76382d100e2016c47b87d300a238540478c7d801631ee17880e691ef2a3477180d700ae23dc76347d3951a3b8c06b80571d8e01c416881ad0fa63b4a63cc167002931de13c8092951b0b440388a7d80b6133c2e984a092a3017413c82f104a901c64a882d100e20174740805511da3b8a4a8c2d100e2017406b88ed8dbe1c1e26784a280e33a04763870700e1228e147808e860318342028301125920ee2dd84a08e0f014c16880d7099e468a038ce811d8e3b4c038805301ae0b441ab91fa8b2b017c1cfc6d709450d5e26785d122c1035e16880711dc60e7c06b84ad1dba45d477b87eb0fca481476940d786ae3b4c03880d7031e0e7c90f8ef90fca) (ReplayFast.packedGroup 6 0x383c0478f030596450c06580c71c3304bc22186531fd137ae050802d00b237ac12d808f1c1e3c0c16591430196031c09784430a363fa2707c05904c2383a6f5c0a100b2380c7ea86bb005a1384048895f01263ca414782851bd63d5c7818e191efe14648af911709220054167812a9c33016470884ad1f3e06bc0da84a11d6e39cc2dd914e9c2300ac34b86eb1292414483f8481044213d4153915e9c1f3bc47944deb9bd63f743b18e058cf215da701c2f901cd37ae6378de789c23eda637c05918dd31ce36088c512ee02840498c7318de454a639c9470a66133c7cf4c6f8ed23f545f5c2f9223925de2a784791bfe243e29488e989fe2792462c031005e00b47818e731bfe3b7c18e88f10ed221147ea8fdd1d8e0be47ab828f23191c4601584830446162c47445ad8952130c2638f7f1f6e1da48a945a58d82099c11e434190a6214483f875f0446088411e823f085a0d0414c8455107e14be462838e8a5314a4309852e8a771d7c2998edd002639f2299c6cb00ae1d7c8dd823c86cb0c0c802431da2fe3b7a0cac5ad0b49057e078819502bd0bf62c5833d0285014636e9094800f01c40038051063a44e4709853b04f22fac5f484e51c2e14cc70781a91c3a1f9470d8e1f06ca0bf470c4533863a001c03891391c26386427285331c2d14ee003831d2272384c27281b91c2e383c2998e1900e10b1e16387110a75234e1978372911b1b7412a42a385461a323e9c107002911ce343874086cb0d9423983f88e2b1c5429dc0a305490c76003805100ba01c42678279201e4082180c4f711a1021e36686a50ee61bf2028c0511c1a021c00384a900e2139426784db1c2e45347098e110fa60c0418e8aa300b614ec70248778ca646e229dcec51c1e386429d8e031dc6386c3f28e1d10ee387a29dc191131a1b9c89189a0863b379c76f84ff11ce23ac3af890f1c3214cc707831d0aca19ac70f84750f0220ca18ec6e7047e387c1bf831c8a671fa43f5888d1c390c060d781b50372381470191bd1c1d014600384e500a1076633585f680a301c429c805081f313f485a405180a2021c00380710602076402788d3099e3b946378c731cfe07ac299853b204203e46f5802d154600444bb8e451d8a3b444ab8eeb0fca3bb443b8eee9d8b09940cc898c92ef39fc0c880f1131625dc0f88ed11dde11948c640f983d6013c07c48d380a2001c038804f099e06d40dc8ee51cfe39148d38ed101e225da028c087000e01c402d81af154614e402881d9899e3b12028c30108f206bc02d84cf1dca37ac8a6809d004a01448788ee701de09940ec81891da200bc1d2895722490c0626788d285131df486840f9813a3b7c02888e711d603e407b886710c6037414482e105be074c0ea8300a31b11d43c0832280a3013c028516188ea0c92774c64710313b9e02781e901b606140c380ef06fe3b6e42088a104810e5e1cb81889c93014c38d4aa3805a023a4a0c6d7094d021e149808691a7136c76d4087800e01c40438e170a72133c7724087851e001c0388941010e001c03888d3099e4632469c28f09b6234c267916091a71b04026825b09521c6c3af89470a72133c76d91530fd21da477687eb11a63ba2043c28f000e01c40438e171283383c2678e130fd2387470c87eb111b0a0470d4087800e01c44a0888d051e021c8308aa292830a3c0038087011a12a4038913923923924038918d00e245348b0804f04b601c48ea818906fe08fc3af91cb128e14e476d91530fd21dac77687eb1dde3b9c4a08eeaa3ab013c12d807101fa472c11f808106fe01c429c87dd1dd9472e44e875f20a2251c29c8edb1c8a1a548a980290fd21dac2418eed0fd63bbc773858b23b63baa8e4c4db000d46fe322852488ff13d423f518d8a723b12878c09d009e453429c8edb004a43c28b0c5391da144e62678006a1e33b7c473875f106e08fc0778e7d86fe0622028c09d004a39f2003c007012e09e40284edf804a43c2469ceeb05031e843cd40518502234c02880071dbe025a891c7811c3d3b7e702828f1c1e06644cc4a258b621252140c007012e055402888d300e20a3c5124051800e01c40288edf1c1a01747f2918d227200cc14080949dbf001c04b88d300a238140388edf21f246348d58e031c261b2c12d82951c1e126c8a74edfa272385c891916122ea38743f28e1a80a3001c0288edf0502025a76fc05100ba3f9400380711dbe00cc13c809480a3001c028809694cf00cc354849280a30a4c0288a66a36b186c33d4a67800e025a028c15500e2299c1478050a29b1b043658ee494cf3b142588ec880a301c40aa914d11a601440038385229a01440cc81eb132a46d44c54a1b8d9e1c0212cc1eb14cd001e0dc82591c1e05544698a1b000e00b48df91931c2e1fa470e86dd0fb21fac3d08e1aa37f381470680711c2606d470181b91c1e46f470b829323ae38628dec6cb00aa099438d87eb113a1d7c70d9051128e45d4708802922a6155485a425982aa286c003802d11a609640dc80712326289629c8e7f1da23b140f58385139a46d45124c7780ba31da12cc071036a06e412c853900e146e621e8fe884b339fc7728e451da2013407881eb12ee3b1402e8258a057117c0f84259939a096436c902aa36b118c0f851a78a7207ac73f51858662041a50dc071230a055450d519f8d9e)) (q (ReplayFast.packedGroup 6 0x3ca412f8f030d561b442668700939b019412d88431bb6099c79482f1072b1b7c12a42ef84b6210c6ed8d2f1a5614dc7db85491c760bbc7e2826704de09b47948f571e06018c178825104aa0e541cd8681046608c41b082bd08490bbe12d88431bb634bc6958a8d1e52097c1318f031eae1aac119823105920af41aa842505ea11b47fe40059faa210c6ed8d2f1a5643c4781826d04be09a47e28f291eae2a343698e3b000a0b3c762897c800b210c6ed90f11e06097c794826d1f8a2a3471d82691eae217475b801d04b63f54002819703d6425c17781f11086376c1368fc50d523dfc1348f5704be3ca412d898b138608644e383eb07c20c9482786f31f3e12bc4e640059086376c5468e3b008a217475b86d31faa065c0f5909705ba449412b837f000a214403c84a90e01425e5469123212d45fe7cf914d8a9238ea89cc843032e376a892cfd5151a448e71d8ec580d63b12878c25b1086376c8928f5721e23ca41339122a24b096c4218ddb04de448e7e282cb009943c612d8d2f1a560b5616a82cb0462450c340868306aa25f4837800f04a60a941cd842485ab0d8416a50c180ba025284aced11fb941a601483430445408602991fca00b1ad41194eed8d02128a775c16b020d01363558230800b01344339201000a0372773d0791f6d3b9634a8f7e85ab0b541164ee38a323eda768c6cd23290d6636986ab04ae0954119835904612a3e35b8232908b07ac4e7484390863ca47418fd5108a38ec5478ec58a923e7a73fc7950dfd135e01984d7012539f635b8230951f210c79486df00ba1c1a530ca61205e2a3a70ec2cb0461383e02d81ad011d379e6ff8e7303be4302639c7811fb926be23a8fdc9087211471d8843099e13844cccf9f0a723eda4a6c2231e0521d6018822c9087210c11b91a31eae21d404b81af18e521d68d18f571086211471d804f129a39cc12d8293050a3f1478186c11d8e223c3af871b047e3adc1e481af1331210e4228e3b009e253473984a91bce3edc8d18f5710863dfc01488751e061a8c12e83430446223c3af89af012e0a4c7e286c10e3612b411e8eb71f3e0b8c72386d71fa926be43a8f0310863dfc35184a923463d5c12e894d1ce600a41a18223111e48044228e3b009e06bc75b81eb070a057a43ac94d1ce6210c7bf80290952468c7ab88451c76013c01882850126458c02f8eb71f3e03c41c281eb095a057c7e288750d5620f4118809d059637fa421c4a91bce3edc8d18f57046e253473988431e06420c14286b70a32471c86d8dff1d6e0ecc77a838503a226ba421c94d1ce612a46f38fb723463d5c8ba8fd90066009c350825d1c3a3f1414986a910860b446ff4de78952379c7078fc51c2342bc7ee4e0f895212c425b8f9f1efe017c0199175012a3f640dc87eb1ead379e149828f1f8a3d5c25b8e1d1efd25364a68f9f00be133c90d494d836a00bc4a68f291bce486c04b91a300b6096c14982851eae0ecc75b8fc51e0624f434b889d20fe383c25884ad1f6e3dfc8d285b11fb212441a285190446008c6ff4e0f870a06645444de789c23edc42285391c7531be3cb8fdc9367017c90b4845908a096c02c8c6f1eae26cc0dc808e9367379c79489b3108a00c4781826109ca3f126f3cc6f1eae211412d805905e206e48344c6f908a096c02c8d2f1a5631bc78180311bce3f141328f2912a20bc43408251046208cc19782c9057a109423180e89bcf13944d94c6f84d609747e28a8d1e5126ce02c884504b6024c0188f03012e31bc7e28a8d1e5209744d94c6f84d626ce0dc8f56908b01646f3829304f20a3c7e28f291eae39f47088f7f1cfe211425b84ad1f6e3e7c90d8e7309423a042dd88c5a29e3ada422ce7f1c223dfc6f382851e060a4c7e28c6f1bfe008c34b8e7d051e3d5c13c8845118a26cc0178fb70ec6383a73fce111efe379c254808b108938466f3828f1eae0a4c70e8fc49bcf01646f38f7f0066136c0494de79bce005c018802f005a3c0c7398dff0d46210c25484cf09ca13847cf8fc51f6e1afc4624843812e468c0c781af1eae3adc1a181d101e2210c1114895a0ae22526f3c059012612a4422497780661374049484580b221147e2829309ca024a422c84518de37fc01281b5037206bc7398f571d6e03c44bb8f290766014c38d889d107a026c7088b3492ef31bc13c895f12ee379a73ec6b90d822544794484580b2023c048829304f23f147948c6f108a37fc0098e1180b213842678fb71f3e3b7c29988e6908b31bc6ff82851e06008c34b828f1eae38447db8edf11e2211476382231ce60cf41a28fd9036a39162d981449c2331bc6ff8279051e0a1478189b30ec6008c7ab805909c21a5c90d8e0f9ce63b1c44b9081090213d42bc8deb8cf23f724d9c0230d2e3ca43608f57063a454c7db8949128e414483f848109063b1c11082230b1639cc058833d005e26cc0098145011a069c639ceb707662cd24d9c02f00b214cc7cf84cb0122005409189b298df37ac7db8c6f1c1e31cc13c828f050a3ca478186c11c8a3dfc25b8e109c8b3d5c70ed1751c371fac7ec4c73805a01640498c7309b63dfa639ce1b1e06016401680930952383c6f58fb718de31cc7088f290d72254270dc059005a024c2548e0f1bd63edc05082cb019608c4340848912a23dfc6398f289c1f0284016805904b6) (q (ReplayFast.packedGroup 6 0x1a5400288431bb6228444b906920ba3d5c1538475064a0c848eac27705ba45362d28f288a373f5428d914c8a8b09dc19242d5859e3f146978d2b059609c411882d50d6a386c7ab451b9086376c8ef8fb723da3f544218ddb00960b3c7e286bb23e6151429f849d23be3edc05680051a5234b428d8e73033a01f4429905120fe47547bf8519222e446c153844720ba3fa4781864f0d6e125a28dcfd5059e3f1435d88431bb6012c8f9849d0b76151429f91df1f6e02b40028d291a5a146c2d991fb1efe4754478885b00fa063c6f585f6a3f7134c8d251d58d2a47528fac2f11e51146e7ea88431bb6012c1678fc50d7647cc2a2853f093a477c1678fc51fb21a4c7db80ad1a5234b428d894920a247547bf851909a620d62d890a48a370b3c7e28fd90d263f5435d80050dd61d8c3f58fdd1eae460433c84750aea20d428d8820a3e7477c7db88431bb6012c00288fb10b601ec4218ddb23db007400f8f031efe47a635b84d323ad477e29b8fd4a3b70a0c8928f5689ab1aa426a91d6a3b300f48d251d780720b428eac483090218dc2bd8507120624928e4d1bb1efd45fe14586ab1c230d9c119490f868a3842462c8431bb601ec03b819b03423adc73991d323563e7c2578f7e859f00147ea88431bb60e6c1678dff0032243c143829104f63c0c7ab8f290d8a45fc25488c51c760b8c11e88a122ca01dc2a4819b1f3e3adc63dc06920ed231625488431bb647247cf80651df631ec2dd8fb709723dfc8d591d3118a39ca8e4c4a91086376c00c839b095e3dfc35491ab1ce60d0c0d0807710a6214483f875f044608f481086a105ba3adc7ec80610b5e35ec24a517f921e09ec79488431bb60b3c6ff8019073645fc7db87952391473e3518480a3933f5436280051086376c03d88510ebe08f43a88a5c98f71b4463d517f9faa243c13d8f29050e3c0c4218ddb059e37fc00c8005239243c429b917e9c231a84111490f921e38428e5c34315b5243e4878f032396472625488431bb60b3c6ff8019073600147ea807b10a641448dd91c91efd46ee351918e921f3f5442e890f0da23e7c29b91bb1f6d243e355890f1f6e1e5437f890f23973edc42e84c91f3e46ee7ea86c30f2a210c6ed82cf1bfe00641cd800500f621442a4875f1c762a3479489eb0ea208f2487d1bb1efe0b3c6ff80050a9e243a8ddc85d0d5600147ea91bb237a3edc4f191c9898a14dc7cf51bd8f2a135437f51bb90ba00147ea86d11f3e14dc7db84d513c546c63ca87028e2f13bc38b51a78da21bfa8cac32f076145fe7cf8e3b0da20df21cdc8431bb601240228f29151a38ea167c2cf0736425a44ac895023d0e6e1488f57224a3f5413d8f290d8a210c6ed8049050e3c0c1488f57000a0e6c11e902105ba0b8c75b917f1c750e6e4218ddb003a46c2167c0051faa210c6ed8fb7059e0a1c148827b1e063d5c794801d0d8a0e6c25484b909663dfc7cf80390d5246ac24a91d31ce6162c75b81a101e20d0c810811f20ae227a1cdcfd5059e09ec79486c51086376c02482871e0600741488f57000a43c471d839b224a01f4428875f20423adc8bfc06122394236846821ea24b210c0d18dda8737210c6ed82dd034625d2167cfb7059e0e6c7948a8d1c763f542a48f9f099a3842773c6a912fb1364380439b9faa0e6c29e8e3a87373f5436280051eae210c6ed81a312fa12cc1cd8f9e92fb02844218ddb00923d5c13f89e300fe3adc42880610a6613347cf42cf935e3f546978d2b224a0b3c7738f290da62a344be917e9dcf210c6ed885d224a0b2c781801d054e00147ea80490d8a01ec4218ddb00920074429885120fe1d7c10f823f067a3b9a892c3250f263f724bec06b12f9448e3548f7ea1e31b1402482e300f60e7687a823c800b3f541ce8004a1371e54192439d873a3f14004825b239e3e7c84b85371f6d425e3ca8ec49dcf0dfc1f84ec589be1c0a63dc4c906f927364218ddb0326474c75b439d802e002400588431bb6099c1368f291e0600fc01d8f7f1ce60e747cf854918f638ea1cec6951086376c25d826d1e0609bc7ab82671e52096c6978d2b139a488c36f8e3b1d6e25f4022819305920d8403c822f10a61ad482882efa44e3f62002c25b1faa210c6ed8d2f1a5600146ff82ef073a3c0c7628fc504ce09bc25a8f291eae425c7cf4ec584b6217625488431bb61c0c1cd87951f3e12cc7db439d9086376c254826d04be3f1479486d306b23e7c03590768737210c6ed872921363dfc25c8fb686b3210c6ed84b3095e3edc7bf879522890bbe4218ddb05de0e6c7e283591e06097c1348f291eae21740cb8eb686b3096c4218ddb1a5e34ac35582330462110473f8eb706b23ca41318f57057a0e721acc06706b10e7673f8eb7031e34bc6958355084a11b41ce83f69cff210c6ed819b03263d5c1b38e728737210c6ed825b1a5e34ac133826f04da3ca47ab8f03073601ac031917e87373b9c4be8681046608c41aa82bd20de10941cd825085df210c6ed801904b634bc69582ef1f3e3b1471d804500f2214c4308e7f1f8a099c137826d1e523d5c781909780d61b7c4be8ee785920d841164e7f9086376c04e8e7f1e06097c794806b0a7a3b9a73fc6d11086376c00c825b0d5608c415380b709ea3ff47bf84ff1f6e132473f4ffd898a124a762c8431bb6096c4e68fc5151a) (ReplayFast.packedGroup 6 0x143be88510ebe214c28d8f291086376c9068f0304be1b341dc801b1c7601146948d2d241e3e7c3658539047a3edc16e80d90eb620f434180f1237a0d043518f7ea41f1334381520d800a1aac1458288a41300ec8bf47118d461c42902c6691fe9480e35590d0a3ff10943d2c7a5067547f637d84c50a723e7a8fdc2ef20d23c0a8fac6790ae90bbe34786b70d6a0bbc7bf51d580761ad41b88232a2e300e42484a25898628928a6c6b7007e125a891c7791fb9441e2e984a6a1ef1afc25a801d213f1a5c2a24fd5a1ee00126f5c8431bb612a425791230dfd204600f807c8a370014639800505e6146a2d6c5b30f92204431584c1216204042c4451b8eba0012167d165129600144218ddb096a1afc375876302c31d6c2d980eb8d161a0c3e5400581d60b3c7e28fd5000a146c2d68f030d2e1aec0b086eb0ed23edc3b18deb22e103ae8a68eb702c2427c79480671086376c022804b1c763e7c17880ea82c3453475b851b02c237fc7ea82cf1f8a1aec00288431bb6252c8b2917d1c7601848ea88431bb600140b08dff0a36441a84fc8431bb63f5400280490a3605846ff82cf1f8a16b4781869700321aec37587631fba45c4429885120fe1d7c82e8223054e427a8f9c01900f545f600c804500f516b64218ddb02c237fc00c851b23e6214c82882cf1f8a45f47bf8695090213d47ea85ad0ed23edc7ee86790ec615d28becfd5059e3f142d687691f6e3f7433c914d1d6e34bc69586b7007e134c84184950a2a14242d785cb1fb21fac2fd81b11ead16b68f991651296146c7ea82cf1f8a1aec00291530dd645f47bf868f0d263edc01f8fd90a6e16bc7cf85ad092947ce8a68eb70a3605846ff8fd5059e3f1435d80051086376c8b8804323ab01240258f291f3e47547db8769063a3dfc2e984c31fc9475636f8e46a2e3146c4218ddb02c237fc00c800500f5453628d88431bb605846ff8019000a011c8b8914d1e06210c6ed80470a3605846ff8fd5059e3f1435d800510a64594828894b23aa3edc29b88951dbe3e7c34786931efe3f6401f85ad233147b601f91d785060da411951d5a2ca252c8a68f0322fa1d8c6f5517d8a363f541678fc50d76001437591530d1e1a4c7bf8fd909a645662d78ee5807e12526f5c85320a237ac1678fc50aee45642698ee4a2b3146c4218ddb02c237fc00c917ca29b210c6ed80470a3605846ff80191faa0b3c7e286bb000a1a5c44a8fb7229a1bac3b18fdd22b2214c828867922fb15d42bb84f509a612047bf5159800a146c4218ddb02c237fc023801922e1453602391078032439e4a58ef1a2ca01ea44ac0190d761da42a2c69900f5146e1678fc5112a3adc28d8f030d2e151228dc8431bb6225475b804702c237fc25482cf1f8a12f47db84b51f3e12ec7bf8019000a34bc69586b7210600fc2848515092a13042d88e73032601dc25088510ebe146a44ac2cf1f8a210c6ed84bd1f6e12d47408f9e8a8b05846ff88431bb6006400280470a8a16a60cb80768a8b210c6ed82cf1f8a12ec7bf84b51f3e12f47db84a902c237fc00c80051a5e34ac429885120fe1d7c111851b0a8a16a4260850909461a0434391068b5314542d4848f214a1acc739834b1fb1146e1678fc51faa210c6ed806b00ca146a2a2c8431bb60b3c7e284b522fa3e7a28dcf2922b238ea260c5cd0b9218aa0b0c2cf1f8a00144218ddb02c212a425e84b509763edc7cf8f7f00721464260908309221a3c34086b31e06162c2d88e471fb200747398eb70696064c07882d5912a088a0b0c8431bb605840228e3b00923ca40218ef082c30b541678fc502c23c0c34b90e70a363e7c7ea86bb000a210c6ed807d10a621448b2905120fe1d7c4a5905d04461bac15387630ed23edc7ee909f1e5215147ab8343121e39cc7ec803523f616b433c8f7f0af213d4240454588ea151284fcfd5059e3f1435d80051086376c2d2823f05ba0efc19084751ead0b561678fc502c23c0c34b90e71faa1aec00288431bb6063c84f82d510a621448b2907f0ebe252c82e82230dd60a9c19e876307a23f747ab8475064247541fc509f8a363e7c4218ddb008e012475b8f290ba6427a16ad0e7000a210c03d8dda82c3439c00288431bb6058471d804500f6058416a8e3a82c3475c739803721ce146c7cf82cf1f8a00144218ddb0142019400a80ef222607a48f691f300fa21443af9201229a16ec0bc81611d6d47ce4218ddb008e012475b8f2902f2417a8f6c843033a376a8ebc51b1f3e475c8c08e3aa29b01944218ddb01ce129c16e86df2299460601b80650142005407f8d2f1a56444c0738465230247c28ebc8431bb60114873800500f60b564218ddb008a00dc1678fc51faa21443af82d51e52456617185a4a1cf146c7cf88431bb6007c7bf801d1e061adc2608fb700020b3c7e28fd50a7a38ec050806501ce0b7487389470ebe16948fa50e79086376c00d8e73003e3dfc00e8f030a363e7c35b84c11f6e3f5429e8e3b0142019484480ff01ce444c23282cf1f8a1da400b86bb000a34bc69586eb0d263f642db83710f9208d422482c30849130626091d68a37210c6ed804b1faa0b3c7e286bb000a34a4696851b002e00e401b80351efe3c0c739869521ce1bac4a5916522b2477e0c9807ca1cf00144218ddb0096477c8b290e6a3bf0b3c7e28fdd0ec6))))) (q (q (q (ReplayFast.packedGroup 6 0x1140798f7f003e01ec428875f10a64144059851b1e52050c3e6858b1d6e2514241421f800a210c6ed80f31efe12ec7e286cd095e3e7c25484b91f6e127c2dd91d31d6e1dec28d8f291c76011410f88512402065c0f58165070a3d5c1a4c2911d89087e0798f7f1086376c2578f9f09763f148e98eb7003e38ec02285a881e702cc28d8f291086376c71d80451a5234b401e80f31bfe04348d585b11f8a087c781801d068201ec25484bd1dc642921a0c697003a1b04022885310a241fc3af905d0446169411f8329085a0b7c17088cd114a0ada10fc0b3007a16c40798dff1c761adc8a68a250a322662086c0b30a363ca44218ddb04be098c1338f031eae45fc7e240f381e63f14059803d021a46947ec86930a363ca436088431bb6099c71d809d0032011400285b1092a124434086830d6e13d4781821f10a6227403d823d097a0b747db87830eb5087e4218ddb0032218483f80b5121e088c0e78f57067a06dc0a1410d9c76134c261899881e746ac05940d9806e08c2059ce731086376c06c8f570342146c7948263003638ec02280b301e6087c7db807710a62144828875f069208f416e81d7063e0e2c7e2829706823dfc76f810d1bfd0e2e4218ddb003601140d0807703ae214c83f80050d9a0a1c781834304461a3c35191fd1efd0d2671d88431bb6011428d8f291ce6006c06c8f5704c6068403b80d51d6e1b2c3608f9f23a63f1206ac85124021d7c429838501e208ec06a815e8683210c6ed8e730036146c79480d91eae098c71d80450342087c7db807710a641fc76385391e063e7c35b803f0fd63f642d784c30929087e7398c6f01e6210c6ed80d91eae068428d8f2904c6006c71d804500ee214c828821f1e060d047bf800506923f1414392028693210c6ed801b09761a542408fdd09ea47d21a0c6b7007e08c41438fc50fd63f642699198843f214c83f88431bb6006c00283431d8e088c7e286a30d9a45147bf410d90a641fc82888431bb6006c086868f0d5647ec25d8fc4821b00dc42980051a5e34ac11a823108720c3414387151f8a04347ee846f0849043683f90511086376c00d84bb0d2a47ec24182350b320d747ec40f3816639cc4218ddb01b23d5c0d0851b1e52098c00d8e3b008a0a9c21d831300ee214c83f821f1e060b2c6f340b39ce6210c6ed80d91eae068428d8f2904c6006c71d804501e619f40598fb700ee214c428907f0ebe08f416e81d706420a9c086821f1e05075e6398004821b210c6ed8e730036146c79480d91eae098c71d8045034201dc4298861054e0b2c6ff809d016e13d427f8f7f210614e42618f9e816703cc33e8e731086376c06c8f570342146c7948263003638ec0228c6f03ae01f44ba885310a20b74430907f0ebe0c8c190823f054e087c78182cb044a37fc04e80b3107a04341e18a14843f0d0c10f41d79ce631bc079868f1086376c06c8f570a363ca4131801b1c76001425481d71f8a1b341a486ff10a62144143907f0ebe3c0c1a0834305ba42320ebc4a90d1e1a5434b86931efe3c0c8ac8fd881e739cc4218ddb01b23d5c0d0851b1e52098c00d8e3b008a01dc28d8f2907163f1436080f31f6e39cc63788431bb603647ab8263003638ec02280050e9a34a4696885310a24594430907f0ebe252c76385a50e3608fc78182dd05be0b8475b838106420a9c1658dff013a02cc0eb840512ba1e7c7cf84b50eda1baa3cfc0050dae391a1c5c0f31f6e39cc63788431bb603647ab851b1e52098c00d8e3b0692214c428907f0ebe03d416e83408693210c6ed804511890d0628d8f291086376c1318e3b008a08f411d86cb070a3e7c75b84c918f503ce73988431bb603647ab81a10a363ca4131801b1c760114002807722ca252c07987630efa3f1436084bd0dd503ce0798fc51086376c739801b0a363ca406c8f5704c638ec02281a100ee21443af885320fe03d416e823d04760e1475b86cb23a63e7a07ac32306420a1c15382211e0503ce4218ddb1ce6006c28d8f2901b23d5c1318e3b008a068403b88510ebe214c83f86c11d8e169411f8f0305ba0c8c19083bf0786089450a40d99ce60d047e2851b1e521b044218ddb04ce0ee400d8e3b008a00143a68d2d139a01ec429885120a2421483f875f2402169411f82df05c20dfc06c8f9f22ba3edc07980f103260e2c07a8f7f09860d2434786970d263c0c8f68fd886930ee47ee847506921e7c19e834b07e20a0c781479f9086376c00d8223023e3c0c2c5870b8d6e3b921a4c8431bb6006c6948d2d1fb21fbc35985af12d21254466803f1e060d2411140f58d2a120c24085990b1e13dc3f789690e161e7c41c40f39c760d047e288431bb6006c022851b1e52099c4e6807b10a21d7c2d283b90d8208fc17080d91f3e001436b8eb700d2441a06cc01b008a01ec42890c910a612742a380d9107a03c407a80f3071e483646385c2a2bb00144218ddb0dae131c723849f1d6e16ec078819322b927364218ddb0036011400284a9097a12d47db8f9f0dae391c24f8eb70b7603c40c9807710a248048ae485d896612bc7db8f7f06b31dec8a243419086376c42e89cd1f3e146c794920d1e06097c00286cd003638ec022829106b20d0403d485d8a363ca44218ddb241a3c0c12f801b1c760114907807d05222172907c291068146f63bd8fb68683) (ReplayFast.packedGroup 6 0xe7a067c005019e210c6ed8005016603d4794804901e6096410f829b1ce600ec8ea83671fb208cc34986b71efe007c03e885320a2120c0db87b714d50a6e10f8259000a02cc07a8f290d96210c6ed804901e6006c03e885310a245943af894b047a0b7414d83691fb21a4c202429b9086376c00d905105de05940598d7b0465087e12c8005016603d479486cb02ca210c6ed804901e634bc6958f57043e0a6c739801b00fa25d4429885105ba4144842875f21920bbc76e849d06fe16ec3f58fd908de1a547bf803f046608c419e835d06de0b0c009836503de0632161c8431bb6006c0598d2f1a5603b484481ef01de109408c82c303a237fa237c0f3000a02cc07a8f290d963d5c4218ddb04b2012414d8e73003601f48b2894b12ea0b74202c6eb0ec61d721b2c00b014e421c119429ba3aa386a12cc8431bb609640d18f5684b3210c6ed825906ce06747394259831e26bc1fc41659086376c05980611d6e065c059806100ca3e7c4218ddb02ca3f1425a821f000a03d479486cb1d6e012407982591f6e0d941b38e73003601f4428875f047a03c476e84551086376c25a80f300920d9c739801b00fa14d4429908506d23f6419e811f0b220a6a1b2c2591086376c05980651f3e05947e284b50012001407a8f29009203cc119868f0d6e1ad47bf84e71fb2007c56d807d10a61edc8b5429b9086376c25a86cb009203cc05980d3000a1d346948d2d067a0d9c1b48e731fb2006c03e885310a2421441e875f023e08f42cb829b0a620b9c45c860c84b3210c6ed80b300ca3e7c0b28fc5096a001407a8f290d96018475b804901e6034c3a68d291a5a153c12c88a11dba01fc4298851219212742df85bd02ae0d947bf84d313c50d968288049003e1a5441e8483090213b431b854d05fb2124492425981e6210c6ed916500fa007c00c8f7f23d237fa10fc005016603d479486cb1d6e210c6ed804904fe3d5a0b2c6ab000a043689190d081e702cc00288431bb6096c07a8f2904be03cc78140f580c60d92079c25b000a210c6ed8267019f3f1435582888167210c6ed851b1e5202cc067825f021a00ec78140cf8166033c0db80cf043e210c6ed8e3b008a03cc7bf801f00f621443af851b1e5203d411f837f02ca3f1434a8259135e0fca12cc0cf043e210c6ed8e3b008a03cc7bf801f00f6214c83f80b3067a0d9c4a641658a363ca44218ddb1c76011410f80f31efe007c03d88510ebe03d411f837f019e214c83f80b324120a4478183f50d460cf411140f5819e087c4218ddb1c7601140798f7f003e01ec429907f0166146c794867d0d823f149048f0304460cf407a829107e903d64218ddb01e63dfc00f821f1c76011403d80cf0a363ca43608fc50d7221443af800506fe08ec16e877d05223f5437e40cf843e210c6ed8e3b008a03cc7bf801f00f621443af885320fe146c7948005019e05941bf823f047619f436080f482cb10140b2825905fa3fd417e80b301fa087c4218ddb1c7601140798f7f003e01ec428875f0a363ca40028669031201a47cf86cb0a7208f47db82dd2139096605981ab02c903d616e8fc50efa03d20b2cf57043e210c6ed8e3b008a03cc7bf801f00f62144900875f0a363ca475b893d070a09fc38d8f9f0d723f140b28f570a363ca475b83851086376c0cd84051c7607c412c44059eae210c6ed851b1e5211bc0d185a9080a3adc1c28994880b16a42378e3b000a0bf423287111f3e14e4202471188de16a405980fd00d2174c0c445a99086376c10f8e3b008a03cc7bf801f00f621443af851b1e5200141bf8461047e1b047e2877d0eb911be7ab821f1086376c71d804501e63dfc00f807b10a248043af851b1e5211bc75b893d070a09fc38d8f9f0d723f140b2c18f03d6059426685bb093d11be0d580b287171a2c3e540cf9eae087c4218ddb1c7601140798f7f003e01ec42a888b016611a40d1838b08b6117c06781cf041e07ac75b81ab05f910167db8fdd0efe1d7217ec0b301fa087c4218ddb1c7601140798f7f003e01ec42890c90a363ca40c1818700d216ec7cf86cb0939033e4218ddb08d2087c71d804501e63dfc00f807b10ae232c42990510166146c79482fd019e3f6434f848303563adc3db8404819f11a4059846f019e3c0c01d86b523aa0c4c11a40cf843e210c6ed8e3b008a03cc7bf801f00f6214c2d480b305fa068c42a888b20fe0884067820f03d606ac75b40cf854e11bc4218ddb01e63dfc00f821f1c76011403d885320a216a424084f5016616cc38880b1028e033c6ff446f8b52087c4218ddb1c7601140798f7f003e01ec429907f01660cf423747119086376c0798f7f003e087c71d804500f6214c828848120fe02cc01d80351e0637fc05882208717210c6ed8f57034611a410f8e3b008a03cc7bf801f00f62154445838b05fa26340e7820f061a036c4c8438b816606ac1c545a981e63dfc05986a30d2a3c0c7e2828723a911be11183711e050e2e7ab851b1e5238ec75b83b303e20e140f589c885fb087c4218ddb1c7601140798f7f003e01ec429907f20a202cc1c5803b1e061a8c24182fd04450e2e10f88431bb638ec02280f31efe007c03d88571196214c83f90510166146c794838b067a101475b80fd215a1c442c58f0309060dc434f8fd8880b066c1c283da8717087c4218ddb1c76)) (q (ReplayFast.packedGroup 6 0x94a459c6491fd1229681185be9117160c083487f90fe246242ec8e312e51be641186f890af198c06d81ec90870d4445f897f10111f3637387708f3f411432a82d320a51c6e3db87ee8e2b04247f4471189d6153209bc13706ed0b9e34282e68df31cdc82946999306245c33745bf8c7223922dec36b0f9116b65db819718b116a6836854c8b47199c7ff45978db6127a2c8d0b10f9514d634386fa8a6325ec472451b8c721ecc40444ed8f663852264c13d1fd111be2d1862a880b19248dc439b822e076a1c1c84712fd0dbe46b898286cb25fc42387f486bb13cc315433f96be1ba45844303807a4392173c68b0e810ab62d987c8855300ec116429b8d5608ba12cc6492091084e32481e4841f116c1f2847683df07bc107805700aa359a107c1ef1b0e014c6b541ef808e01240258e8883af1aac018823082c3134487c40cf8d52084a059c6a70d523df2002c0050166033c0b082ad04b23e7c0eb86cb04f63ca20ebc1d71d6e03ce00280b3055a09647cf8161019e03cc5468291041e3ca47ab88510ebe24f20ebc1d706060b9c00280b3055a09647cf81ef02c2033c07980d30e9a34a46968061041e214c428907f0ebe0884111842d151a0a445f58f291eae37fc76e823d067e0aa41c1829a841f0d741738161019e0a441078f5683af075c156800502c21b3434786fa86bb001405982ad04b23e7c0b086cd108621746ed43039e06001415681610d564252177c0611fed0ab60b084d905590b9e0b080cf1086376c00e82871e050b0e365823c855b058406786f90dee12a400286cd01e602cc4218ddb1efe007c17c8291050e3d5c78186a30eb61a2c107885320a241fc241890f0446162c8bc8fd8841f07bc07988431bb6449403e41ef8736058600288431bb6058402180470092012c75b8f291f3e1b64883416182c23c0c7e280b3000a210c6ed81ef1f3e1b5c03282592416083c739801b055a214c82882c31f6e2fac6ff8edf09863dfa161c0050166131c12c42ad819e03cc4218ddb00fa0b9c156420f85860584781803b016607bc7cf8065000a1b5c25382591f8a34bc695820f1eae1fac7ee8fd90986131c2e685e30d6a0dc483891f70b5a004c34584f3018a14a2167c0ff06750b0e0f78f9f000a02cc03286d704b217ac253420f82c2083c78141ef9086376c0f78017003e006c00c8f7f1ce637fc16181b702c23c0c35b82c30b620d9c062914c8587058478186b71f8a3d5c3f58fd906e20b2c11a40c5846a03140a141ef82c23c0c06781ef04e23ca20f7cfc51086376c25a81611e060b0c42881ef0ebe033c079893d055b0a0c7ab41ef9f8a1afc4218ddb096a058478182c310a2432424e85bb1d6e0b3c42a888b055a07bc7ab820f8506033a0f7c0f30ebe3ca476e837f016601847e281611e0600146978d2b0fd63f645f586b51bfe0bbc0c681e903de083c739803b06e208d415e82c923fd083e0e883c3041d0bbe059806101e6004c29942cf82c23c0c13880ce855b05841568f02858703cc4218ddb00fa0ab68ed80ce82c33f1407980b301a600143a688431bb634a4696801d02c23e7c02584b5055a018c794810d058601f2086c697003a214c428907f0ebe417411185a5085a0a6408642c38166018489c8eb6855b210c6ed8fc502c23e7c25a86bf009603cc05982c31bfe0b3c79482ad111e225c3af90c922ca3b7424e807f0b76063c0a8853b1d6d0b3e4218ddb01e612d406780b3000a1b6418182771eae48f44218ddb0d2e0074079885320fe088c4878ec7067a3f641678e72858702cc5f5800482c302cc00280650586001436b80b300ca482c4218ddb003a033c0798161112e459403f82e71eae09dc794804900f50b9e0598065000a1b5c25388431bb6066c2e98eb682c3001405982f91f8a1b5c032920b0d2e210c6ed801d019e03cc111833d055a3ca413b8f57121e0d0c7ec8e7303ae0582156cfc51086376c00e80f320ba0aa415686970446001405980d30e9a34a46968049021a059677888a0821b1b0402485a506ba08fa067c0f30166034c002874d1086376c6948d2d01ea3ca402480cf1e0600740b2810d00ca01ec429885120fe1d7c173911d1bfe0bbc7e286c10d2e41742d2823f04460ab4154835d8652115414d42ef800a02cc08682e700ca44746ff81651086376c07a8f29009203cc0678f03003a01ec429905104b2132426291c91f6d0b9e00282f901650b0e5f58dfe821b3e7c0868005016603d479486cb02ca210c6ed80cf1e06007402480f301a61d346948d2d00f6214c428907f0ebe08841118edd047a10b4194845505320a6e41f88b305cd04360678f030d2e3f14002868f0219059605980051086376c25482591f3e12d40b28fc484b301941cf4165800a1b344218ddb096646f46f540cf800a210c6ed8165019e12a41cf8f9f096a12cc7e28fb70d9a1aac10fc77b0dfd033e0b288431bb6001405980f51e52012407980cf1f3e1b5c1cf84a7043e39cc2668fc50986131c2e985eb1efe3edc75b801f04b2239c478875f10b6454438d807d06fe3d5c73f83f484b302cc76f91811bfd087e0b280cf1f3e001436b84a7073e087c7bf82591f8a3f743bc86ab0df909664218ddb0036001405980f51e52012407986c10d2a131c2e985eb0bce3edc75b819300fa29d434c421f82ca033c7cf80050986) (q (ReplayFast.packedGroup 6 0x20f208fc0b3175a0064024807b10a243243af8853210a414411b810d0116300c2a786290c2e02b429581cb081a07340e486c11dbe08fc66b90892106453403280610b1633ac629827f093a489c2d785f102b605440ab8c2f1a4a208453487b5023d04360598bad0032022c5be81bd19060a2468684bd04da1a5c2688ca300922254086807a89a3022c262cc0301db0bc407642899906131466b84d10d5202cc5d6854f0c52185c056852b0c3e106c31284a909660a2424990a119d6259400486d10d8e16bc86944d189b2290a262c0b3175a00640458c03097246ec4788a8d10b6328c024825f00f502ce04592371805022e2a786290c2e02b429581cb039a02740598bad098a328c29e85391a3e33ac36b805f0cfa128c66b84d1004a13fc6868edf11d6218c05b82a7002a071c018923f011519f602f89da898b02cc5d68e83098916de0e88c2e816713144338cc1016600640e581c7051219f412d827104f645f46418d0d10a61a5c828907f044646ec4878ec7067a335c6928c2f007a16dc0a34ffd8da601ac8e648678166131413b867d85e60e5411dc53919d502ce651823b0165131629e8d1e816714f468f828922fa43d40594289896612f425c8ceb1a1a335c079c77d216502ce04e8045194614f468f828918a600642a786290c2e02b42958415083645f4429885120a241fc06e853919d61b5c07991511a1a20f43be80f1098a30bc66083ad0166320c14380cf15ca13fc66b40b38a9e18a430b80ad0a5646ec4878cd7016600f47fe40f385ba00642a786290c2e02b4295837f070a0e3466080f3098a343476f8cd70cfa320c84f8763230d19f62619082898b1b5c3be8291019e1bf466b868f231d0a266518019008a0a24921917d10a62144828853919d613143af823f06fe219a262c67d0d821b246868d2b1bda13148c78cd6a48712cc25e8ceb23a63432433c1cb039214e467580690ba606321cec39d22f90a26651823b84b648f412f8c830d5614f40a9c2891a3d0376433875f047603740a98836a48317cc2f4849ea13f097c25e86c1213d48fe1308c82a47b328c1338d0ca4771a4413386ea81db07340e4806301d948d63c7878d0c2e187c33d8bcf838e072491a8bcea473274c0fd89b8a46f01648204cef8c8210dc4054bf799de2fda1cac06b0729237e45588de99df14f429c8cee9a6f14f469b4bfb990a09b46884bf78c52187c30b862517f6301c29b8bf6a46b48d44d38205137148d610581fd13a52f3e0e481c7179d465e0e581c7232d09fe6518c5319d6330468086cb096609fa90ed21d175148ce35286fe979f451451b4bcb97962f542568bcea447074461551e38e1a478a4edc1cb039a00cc00a408b811626a44f280b113b5487e0e581cd243e4224911522d8da61bf2541c1a106862a0a913c1cb038e00ec1b381b7027d48562699214a44b32d42578cb0a447006400f8bca8a6b1a9429a874484eb1b4c13a5221927e08f290fc01d00322f0a1cfc4a9095e0e7c67351998076466213ac2750df948765d084ad1739485e2698517242b16bc24750f7809643da909c04b093948461d187daa41f072c0e485d30309482e35784d30a2e124a901c1cb039a0052900c1cb082a106c0e48185031a06c41d751ff912201da8fec047032601da8fdc503097612021acc6cd06b147de1d09156a3eb31b42578c70a3c3011c0c991e0a3db17441d851db86d208ba8e4c64f01520284315840f03c946f6822803520e14696105820d131105f60bc817d002946661b890d08f8318c46b347bd8f7a1f04346518188c619a40bf81f4a2ff1a2434087caa2f3118c0b781f0a2d719a40b881f2a2bb19a40b881f4a2b3118c0bd81f087fb1acc8ec8495057703040f342b585760ff415a5145936207fc4e54dc39ed2370c2578f8aa273091c1d951258e1e13ca891c44b1039376e32a8ddaa0e319548385107825e0de287cc4291bd53b2e6bf8efd04ce3b2a868c6b50469421e32a9086a16304c477a4f5788863d5a49dc6310d3224ea84ac57b11a11c6e1e5871aa11b19248045087825e41c62258fe8a0db112c822851d02910ace3da84350e42201c4bf8981117e22ac15948bb918622ea778c6471de1417631988e4a06b117418f4ff7887e209c1074fdd887e414a7ecc43907d611da7eac06304a13f1614c87231f6f02c415b4f9f9bda3f941d74d2d9a5a25fa7bfc3cf05653df642687f486a710b410c83cf06a5207e3a6881e9eaf04bc0ef4f298d6208c2781c827103a414c1c5c6ad07161d12778c82720a53b9631e880a9dc725b470a4e7f815a39fa762c06704a122de358822e910f221c45b42e584720b9275bcde7206a076a744c5070c0e19ba159c2190566100e201834e9cff04240ef4e73887a11da71dc62f0cdd386e1178dff8d6a1ac44104deb85320ada6f3c7250c7a20326edc44b20a5361e31e893a9af7112c0f14d6789d6141a697c6650cf5213642689729a5b24542cf4d29849644aa639c91712e131be19483bf10851be622486f8961308941b94a758c3614aa4f1c8d1122a13de27b859a939b1abc24a48cf919e260a4d7d023101126661a888bd11b611aa48cc84d1231264612383ac929b18e43f783831011251638f846b2016202a492c6e70fe52316324887d1fd200d405d81230029210e21888428df3191c37c48b98db2) (ReplayFast.packedGroup 6 0x72c0e480f682a700840458d0109be34340578031175a012c01d8c2f002e12a40e4807b00f248f4137818f032633048fb8c52821b00840458d0109be343435f80af00622eb4025803b185e005c00484a90396072447388f12192216c90985bb00f203de0c78193030a314a057c08b1a02008405784df1a1902be0458d01004202bc06ec4e1175902be010808b1a0202bc059c4c719d502be37180af04b648f41378cc1244e30bc0598d1f0a92131206ac6b523ad02ce0368cd7201e1b64179806704a6466c629837f000a03c40c99176815f1afc0368cd7003e1a5401084a916fa06f405780b322fa214c42891650a8e15042a490512192252c241848124261bac31b857b11a22564045876c81671afc601804b00da335c00f8021095202cc428807a8167012c0e4875f208203a403182dd047a328a057c0af17b101b60458d0109a600860458d0101aa00240598cd714860a2465180211806019402c806119d62eb462984b51a1a135435491ab233a2f6424a8c2f1a4a01b400c858b01e2064c641825f019f1a841a582d480430a246518a430166335c06a80430012022c680802118a6016c0348bad19d612d468684d50d5246ac8ce8bd9003201b40ab815280db46ac354840d08360a1c119815706ed00860598cd701aa00240458d0100da00845d6801d0032320c5ec86b705a1008606a806d0166335c004808b1a0204340678bd9010600841a4406d80da096c1448ca30166335c06a8043011634045be81bd081a071c30b81c9021a2f6404e81eb134e074c0e881d5185e476441089d709a2020c5d6839d10a6214441e80dd01ee0b8416f88d5130a202a268c08b1a0202cc66b810d17b2071c0e489a703a230bc06a8009232d0e760598cd701aa010c004807723fa063c1a4d197185d01b60368bad019f052c1448ca30166335c0458d01038e105420d81c9021a025c5ec81eb134e074461781b319820eb41c289c880db0a240a580d501a601bc03680b319ae022c6808349247a1b443ca80ce869307240f589c08513290c0598cd701aa01ac02e8ceb175a12d468686a90da609ec4be40b394860354004808b1a02105420d80b3175a12ec2578d0d19d61b4414480690f2a055c7fd8cc1075a34943f386fb1a561a1444c423b8d92261a059c47901aa022c68086290c2e016402e805f00b6300c67584ad1a1a08ec059852d0f2a15ca11dcc5303d6328c20a841b0392320c8a48cc1075a09741c282931561035620681c708360354686823b17b20d2466b9203148612ec5d6802f0062468c6178c8319820dcc0e8834313590d260e681cb002a08ec5ec81cd03964224641802301aa3434019803d175a30bc136834909ea4104601809d008a06740e88077016a218c42a4349807a30bc20f823b081a07340e5908905b6320c5ec81c708360d243598d2506f60d2c4d689f30162285a1a4c1cd03964224641803d185e08ec5ec808b1a0210340e3841b242a34941bd834b03a226b21a0c6b3242908ee06a8d0d011634040868cd7240600b45d6811f8976290a086c0390a32445206ac08b1a0241e406a8ceb175a043408f825b0116340406a8bad20f233ac02581c917b209ec65186cb2082300c11d9007073908ee0458d010f2a08ec5d6828b85261c0a11dc057011634040e581cd243e12bc66b91ab02ae4224354815282af1e541a441539906097c617840d083633041b981a100ee214c428907f0ebe243c0408d251a561e842d787ca823f022c84b8d00821b135466b80f3895e290a06ac6290c2e0a4c108879512ee14b42b9408b82a6300c11d811f01162f6401c80d500be480a06ac08b17b2047c01c8153180604346418b7d037a2eb400e80450516055c1448ca301aa01ec87883411a3e03cc68640d589a2330408f808b17b200e4145828919462eb40ab8153180601140868c83003a12f49218d0d18a61aa4512819b185e035403b44d185162eb408f84d1097a343436886a9052225f2268c11f01162f6401c828b0512328c5d6815702a6300c022810d190600745be81bd00f643c41a08d1f1a1a1b5c3be8291019d0a2e0a9823b18050a260e581cd00d6005208fc1531806047c11d4157821a0a24641411f8a9e185c314852519ae054c601810d1906022c5ec811f222a0a9c0168bad097201140ab828984be09b46518ffd1a19055e351802b21d208820a9c10d1906022c5ec854f0c52185c0e681c9023e0a9c0ab806502a6038c66b852505ba0be4178802b0d46445468f8ca3005a1b145d6825f0092488411041578392055c13fc2f901d1055e67585371a3d054e0458bd90072072c0e680650029047e31481c70c2e073406680c700721492086c08b17b202ce01b80af838e073416580c68117022c60180b3015e03b465140b3821a02cc5d6854f0c52185c056852b095212e48418cd6815f02cc5d68049046e04340458c03015e096c131923d19821aac08f806519d614dc0a9411f821a482461786ab01662eb400c81cb039a422466b84ff03a2067403c885320a2218491480b91a4a0a9c8ed40af821a02cc5d6808b1806153c3148617015a14ac0e581c7039a047c68680af21120a1c66b84ff153e005401d85b6815f0064024807b10a243243af8853046e18a430b80ad0a56071c0e4806500c233ac629827f0d963b7424e828b02b6055c5598a99015e)))) (q (q (ReplayFast.packedGroup 6 0x9845cc8b930d6201b4166922723b600dc004822f064a2e2c2dc8bb517060f741f581d10b32060c85d8a64821b03dc26f800717521e3c12d81c9021a018c0338b87171e07ac37389d4821b131c5d080e3201e2e1c2a48bb081ef03dc086828885a32e541308b928513290c12d8153000e0b42086c0f714861e3c03a810d241600fc16c410d94861ba4521825b02a61e3c20f841519a641ac64f825f18fe01b41668009063e0e7c820830481ef290c3c78007021a0a2416a807505b203dc912826d02ae339c2578cd285b3096c20686170836482c28b86af242a00f424787030af20dec33c85ef103a264c4d186e90f6a345216aca43021a001c5cc815705a31ba45d442898f1e001c12d86b100da0b3401f803b006e08bc1928289243a055c5cc4289838e01d4912815707d62f2c4c486e9244504363c7825b081a10541dc810d059a0c947028476837b09bc1318c9e821b1e3c003825b015e1c0c01040f7a3ea2e4a057c26b04de2e4a010cba904d231fa003c25b081a105420d81c9004203dc0de8007148602bc02e80dd23660dcc08686dd012e038c0d783b1157e1ba45ff81eb189d043612d8021015e01740038a4301ba3a0c4a88257021a1ba4126cd1117fe1524673410d80ba105420d82d481bb1e243699232815f001c0de825b01ee0084057810d01b9001e0de825b01ee008400380af09ca0372003c4cf037a096c07b800681c707340e482f101c5001e741805d09c203b412684e109ca179c003826b17fe33f429c8ce6849b072c0e68015005e02240e9819f17ee309a0dec02104b6093414481bd05a2290a0dec05d13b6105420d81bd209e0b5682f85d323d90b462678e83198a32d416a82f105a10b5602e8e83198a07340e480e305a315245f842898d4a1e2436984e50dfd093601081cd039209347f88bf084a7069c047424d8042096c07b80af197a324420f81cb038e10540e680d304a6016c12682d3178e0a241828cc505c626ac0e88015005e3072144c6a509ca253a126c789083e1054126831e84a7008462181eb083610541d680d30042096c07b80af197a324420f84150392272411c89c5049b021c18241bd997a32d42568cb082331ac416c823081bb31fc12e8c9e815f02bc135826518cd02be6348261192100860dc80208117147488a40218116096c0e581c901ee008461e805b030a060c1d08aa318ce2f0c05780dd18fe02cc038920f0b7618a430f86170c4a31d42588057238e400463640af8f1a3232010c08b04b607340e48253015e1e3c3c687770f1248d412683110512008407181191a6e06f2129c08b04b6016402e805f00b62f9c61f8c4904c2313c043854918a902be12d80f701160374126825305120e84168889b09c2046482080ae85a3022c12d80dd049a483c144c25b0c3e18946278261187e479c47685de84a7096c0e5861f0c4a07240c18c4f04c230fc8f3904f0bbd093612d81cb039206146278261187e3a0c62a905f1892093412882f104a509367418c55189209344a88252849b312462a81cd0392093407182538a922f9a07bc03100d9037627287028117096c06e808b0d161a0c129872d012e00bc018840d0c3e185c20d80f7227e11d486790fc84a70374016802f006200cc12d82528117037412d808b005a00bc018803304a7187c30b825305121e3c04b832508ea44fa144c629081a187c30b841b0a4e19ec3c684750e8e0fe4407837a84a703dc04b422b8f121a943a241538f121a948d340f7801200bc0e98191099e13846119041184e14e45f2408b81ba0024017803104b6187c30b809702a603dc23a8309227e09540e981911832139404540f7812e00b40178031006648d4314840d08362f3c82d80f683ab42f44c4415381ba00bc0ea923502a5075612d80970c2e187c23a913f03a6064461c41d38392071c88841538d02096c04b80dd005a00cc314832302a61d0482d8bce82a7037401780310296096c206861f082a185c20d83f907ee0dec3e1824d101e0edc89f87d70bed03de07b86ad21f903de206841b0e8243f43de83f881bb096c04788a301ba017c02e80f72292054c08c80af837a14e40578c96837b2ffc1308bec82a7187c31486170c4a01c463a853917d1046664d826119f904363c4870281ef096c03640dd84b602ce2708096815f339c1308c70811730ac1308c1680db0b347944021835a47dc70740178042022c68080dd015e33ac025806d19ae005c641802b004212a40458d0109be3434136807b002e320c010808b1a02137c686826d015e33ac35f806d19ae1a8c01584a9081a185c429916520a241fc4a584830902088c375858b09ea0cf43db87631a4a15d43e4867920a502be010808b098e340200bc0210116340405980af007630bc0188bad006e2f6400b806d19ae0084254808b1a022df40de840d0c2e012c26f8d0d0d2a1afc086922909061204692858b0c6e163c27d86b502a6214c42890852192484c32f85bb11a224cc07b81d301e2459c69587a10f961f1419e822b06d2414c08c8cc10cf202c4137866f044e2b520e9cb7d037a02bc01d8c2f00da335c010808b1a02137c6868695002e12a408684830b1e120431b803717b213ec0188bad0d7e054c42890c92426197c434891d0b7600240e581c918a6170c0c281b10fd2330207bc0af007630bc0188bad0012) (ReplayFast.packedGroup 6 0x3156017814082ff19a40bf81f898a71b6c3ed4c4f8faa15ec0ad85c298931b743ed406380c60ec2621cd851aee09ac6c54c3f86d641c261ec0a913b530e6024823e985f195482282d3104130ae0b98d28984f117c23b4c23882211da60ec00f04a1306630d80bb0155305e30a88ec982b12b46da4c0383ea01847fa4bff888204e405f81de97f7023c551802f03bd2fde88e81f097e300b40484bc7978e364212acccd1a3a09ac64740638dba018c12a4bed8d9e1f6a5f4c05922392f9e2c4862a86b70d6c2124be59e1e36441348ece97b3016c0c44bd5801a06225e7c317105526460bd899092cb193c4b24bcb801209425e3cd8304c237525e1c33101fa0dca5dac42b10112ec638c82b6844f089c1b94149829606ea090c735029104760d881f480070484001811c94eb183c53a4bad82da31e25d4c05901252e960b3888a974312d47a04b1981c22c624a6c7b312990aee09c82ba842f085c1b94b9d9eae2e667fa80a113b52e563e283769237246c3954b93825204e400a49778c9625da5c7c59922f52e2e228845315752e1e0be81f4970713c44ed4b7d8832102c1ba4b1981be005256ac1f5203e062255fc72116311326329844309921cb47f486ff0e962ace0948014854b13bc27882a495333fa453381e485470a8c212404d806e0132534c0372261299e01a80ca94cb07947f4803522352896199842493e71a1434087de93b707d47fa89c980c2039a4c3c039092d25f6009818892ef121c292435586aa10924b2c13d03cd163e327858e92b300dc70e492f88861322496c71f1dc924ae46b88ac91db110c7f440c5806a031246ac6c1247523160e391c8917318bc2cf431d896e0c723a5c00b0e950ff635983fc85ab1a8416a47c18aa61f023fdc01b23f90ace1e782b28f3f11243cf439784da43da0e1c103072d03ee0e180fa838b1fec495409f838a027a44dc02b239d037613d80dc8587015c16148958d6a476a433c0292451218621a8de68993193c26440518baa014242ac03d144920f602a91668faf117c81e47bd8856403239fd02321711cb60e3892e8dff0724496439d887a078a1afc35f073919f601f8e7c8c4b10fc778428d8caa448a0ebc28d03ad17ee26e8a668bc701ac7f245b7807e44d2201c45f22b90ac620182b08b4b07948de80ca8b1f3fa40f280a120c915e6121912a87fb123c32983fc8a8f111c46245418cce20a433d451d89d618dc30644fb82de118c1d644d18856146a262c5770a4d0e8639f8148873f4464685439380620a140364391872610041c8439d81fe1e921a4c05b01fa069c0c442e1901e0b7e33c882a85b307ec10189b885ab0d2c1114289867a1f2213ac59906962b72126c6af242d074e1418376837b0a44903418580561a8c11041838bbe19ec2fd41658d4641a208cc1191326044c4d64119822e04544c4410d82ca169207bc695090103b601b811881c711d441640af807e01b2045c007002d008604580210511022e5cc80af1751001e003825b0c52185c045810d01c61ac403682cd006e00fc29382d501ee03b40c140f781ee2ea45ca82651731060e04580e304b601b4004810d000e403c0c1824d037a061465c826f19f906f6662826f1a21061629e8bff04de2fc20c1c6b10f1209d2071c10d000e096c0718185173202bc0c18ba8830b096c003810d01c606140c18288830b096c003810d01c600840c1c6a50f1248b2071c0e317262e5412e8b98821b022c003825b0c52105430b841b0392060c08686a50f12481c38186fd010e136434486870da6061416985270e8206f490181d301d2018418483b707ee17cc41982de83a7096c20f8415060a0c8c23a82d9049906f620f840d082a185c0048041208247e4182881d08ea0c8a0c2c6a5010e1e2437e86d30e06136420f81c7082a07340e482d5063e431c18280c70012444a0c1c00704b618a40e5840d0c3e185c0e486b100da0b3401d803723b6002401f822f0a4e061433d881d0e8e48d41ee83eb030642ec0e941858f1a4582086c25b037a03b4086900f049a2fec0c2853d05c104360de806b021a2e945d08539170d04360c2810d0a720b86038826d19f90b7e5dd82d9991a097c65642d58f123fb411542d1807a465a126cba5170e14f45d841bd85b20b445d4418597fe09b45f4410d99ce09b463840f7837a0b52071c0e304d2098c63340e39922097c634408b8f1e001c12d840d039203dc26f84c7021a0b7c071800900c6019c045806d00420a240c2826d17d20b8461e82f3117246340cb81eb0646083c4c54185838e07245ff8c4f17aa065c0f5898b134e06dc91140e385be043407b84c709be096c071900f030a0b84136824c85c318a430f86170c4a31d45f4854919090a2665e826d18d100861378020830b134c3c781cb081a105420d81c90d6201b4166803b051208bc192837708ee3bdc33c85f10bc6074c0c28c1485bf043407b84d309be1e3c12d82d900da0b3401d832505be002414442df89be0b64358825b045e103420a841b06ee11dc16a8ef70cf2068c2f881d285b30b6464f825f18fd0b66133826d18cd0b5665e826719210a2616683250d6208bc0368037007618a40e5840d0c2e07248ed83dd07d611d40c1881d182a1d1c82d81d2821b03dc26984df0f1e001c12d81cb038e185c31281c917522e740868b9504ca)) (q (ReplayFast.packedGroup 6 0x489c6675235850a096c24e84a9245212d46289177229e48ce38585b1185948a6254828504b62eac5c884ad229e2e7c5c692278b621c2a912cce3095e2ef2911cbb919f212bc6705221972e32642578c949287324c6228cb71286332a5f6c7ff17d9487e2d987c4a42f485c665921d8fd634f290bc7e922f94856684920f8fd232ea903c7e9196547f635b8854a3f333343f48d44a3ef47dc25884b7199d47de67284ad19a147d635a87c4a3b71f6c65551d78fd233e28e7ccb700ae324a8e6c6d70ec1472634087d8a3771b543b051a790021ffc35b868ca34b1ad48cdc7e71a2d465e3f48d34a31f1fac654518d8fd6349a8c3c6bf0d8232628bec7e5199145de6748cd5095e2eaa8b3c6950d2633725dac43f176909f602e827d012509ce02e803104e6024a8b0c675098145468a88a5b0e4a291a8a8c7230e4229228a4c43d03bd45163c9882ca27f199c22f81f499d7007c34d84828ae30da4675447f8bea15c42c5847e97cb2f94131825d1b0539de1a183451ced44d649f893ca24701640485117859619f2026c2cb0099440e3659102a22b0d2c727511184ba3622586c503055e2c3287ec43d201543de520855d148d28fe84b82108ac7158c51f4cd38022334a87ac439211211da5c3c45f170d1cfe21387210e7d2ed6413881c826f0cbc1f0813689f325b45da43ff8f6618f43fc857b0cb238ec4998935122625ec2cd8809100a0ffc27c88d0a1d3257449c50d78c6a26fa869c43f104a04824b8c3bb08d524864908970a19f1b4424f47178e5e1c5a696c73b0f7e2082627c5bf0f7234b2617c449185d1e2e3308c4e85c31e2c170474b838e1d2a45dc457117505a61f38168974b10f46134587824e2e9216ac02705a90ce619c85869f3f00740384f038c8e3c0a29dc0610a750ac621682b09eff10b47bf4ef980ae3be260bc0691f3d0d560e38367182e0d52863c37523b20dca85ec43510113b560928ed4a173028c21250b38b5e0dda84fc0672251425e0078009018d261e36f868c8a4314844c350898822101c1ba50858202050283cc65510412596221896485b319ac16c4b9397263fa2642cc8522353b562c28ed4a0d33f544469194948b18c43178a44a0bf420c24790a50d660de2820c655208a02842d24aa98d4e1aac1ba490b8d521252470c90b11c1262e31a86310c5e2aa216cc2d9131608244d342d985b207fc4c44f0993b23bae10189a497cf263410189c0866728943e24331866210741998be69dab0cc477545ab8c6618c4524446f8b5611ba764c6af091d261e35789869d871044203837a9afb140c58a4a3b946a1ecc51d4d7980be00c40494c43939e02c44d3436180622ea21aac36106a929b653683c314dd26c64d88d7d1af209841368c429afb26c41378265188535e66bc82671d8526c64d88d7d04ba09a46214d7d9e12097c6cc49b19daa3b241318d7c932f46944d88209132d40e625290358d121622811d145041608144d34c6d8d121a043e249cb8c6618c43178b6087a70f4c101820d13950f4e4c58205132d0f061e983c113bd1e861bb87a1172b31b45ca4d1f8792288a4bec00f12f922ee330815b03d90d4645d83508117185c68f808a849705cc12583b2a03f450c15481dea01b1ad43e3500b8c9e0792803c0bf025a077a802c02d222d31fe0058c7e835b06b40fa5001801600240724ef18062023a1cdc42f07353b9683881231dca45e21cdc63b073515e6329812d1de105a60b485789ffb10ac1dd85bf1fdb402c8664b878cd22e1a692cd2506753f9681a847689f713ec1789178900f1c844034f29884e0d4277bc7210f793bc606081e09dcb46f458c42218d42088273ec039223538766608bf09c1f1b6c86b4b838c362e0a5bac115203520fe14c842d107d201e3da880696cb138490d480d886220325b1c00b0026051258fd071237a051258ec45b07c611da55fcabf16ca2c7c3918b74957f2c7438f8abe963b2d8c58e43a188920e82702c5f10aed37be22484249aef192c2968d770a55379e35887409b171f543f74d85802600440734d77890e15da69bc3bd071d0d3e194834e8f57132c04845878b0e1eaa695c7b90c7204544214d298e321db2692d0390609347e38c8fdc9a23045c3db83508b071b44346417f88c605fa2bcc3350af116062c185810675018e8bc816f00c613ea174c6ab0465035e17480d6951f00fc5474d0d8d4e1f1a680c05901cd33f60068011011d33ae01b9004987f111461f847696e32d1c3ea8b7083a7074c1bd4bd599822f540654ce78d2e088a66bd11300ca01642734cd380120502662c03d06e53306007800901951f0e22287c3197b19344104cb9805a31da65ac4651969036622180d8996b2fec070805b03e1226e254889a81b304bc06c8f5699471b9c651851a99630c444154cad84ca3642651c7b306c92d8e3928b62993f0a8405e8dee85570aac40342b78e420ada64dc6ad0e85325e464897299230dcc6368230991b1ac43a1417b82f605dc00a4a258ffe2892642c035006e0de2641c6d904ad31fe00480e6987f30fc1464c798f5e20e215dc65308860aea638c7a10e0a1f12113c4430272089a559c92f0886071c3298e190e5a1d2c55988ec81b331b406c837298db0dcc35a837698d301a40c442b7886a0adc89d880c9323118c4c84c67886a146a152c2a50849) (q (ReplayFast.packedGroup 6 0x1ff43f487eb12ea1ad43e2900d0b160dc417b822514c212ec8f288e711e21d7c42d8b810baa1f743ec837f0d721b6c61c8c98970332ac61b8049152306844084a619002189c211861d0c2a33847078cce85ef1a543488ce319b21e3462c4225896a012c12d81ef03a601fc3f487eb12ea1ffc3fe900d06e2089419e86b50f8a162c5308c1b192a006c0d082f723c9298625a804b09321fa4371828504b62a44530879709ce290a530cc5914c12a4635f814b0fee47e46718c3b17024622530c25b0c4e103c30a87fd105620b433586790bc217b42f784691fd214940668a9106fe0f243ee8a61186e07445f04a919dba227c46581a307b525d63ff87fd1a7a35042ea879b0fb234cc36d8cf50a6e341c16fc79705bd08a63ff87fd0f89074e03f81d30d6e42748c741d3a06608a48d386b700fe1ffc3fe90d10daa489c8d386b904b6103c20e914f03a616dc18a82cd059630d48b48975031e14dc5484975896a012c03e897522ca252c3f5875111aa349a8b4c01900362f0261ac7eb1a652a4625a87eb1a0e30d469384d303421d94548514f8b621c2c269914f0fd6341a8a7c7eb21cf14dc69950d180fe1fa490e86b7213b1ffc3fe9226a0671adc03f87ff0ffa489c14287eb176d08a635b828500fe200431384230c3a18541148ba31c1e32363f48bb8845308a46468ced18b21e3467d4c8d845201fc35b88010c4e108c30e86151c1e250c62c878d23f1250e3f48004845307bc3d0825b00fe08a48d386b903de326402487e919f2250c4a3875f22d1250e46a84a90fd61c2c2d78cf48453469c3b18c59045233b43b28cf10daa475a114d1a70d6e200431384230c3a185470786d70fd234d43b2800480ff07bc1148cb300fe32dc3d0c0690ba6130c250453b8ffa1f9466485af18d901fe03f8287197d01fe1148cb3234e1ae41428b9b192601240f7825b096a1e8403f8cbb0a76251c4a5875f22ca08f429c82dd17e6018488e91f3179114ee46a8cc318b21e34666407f896a20043fe807f11aa330c166878f191901fe25a8049128e252c3af90c922ca08f424e82dd0b764274663854917e614ec0c7807e8f431d8c62c8cc30ed6333465d85458ffa0b7a114cc93050a2e6c0f7825b045232dc36584af050e32fc2a28cc70a922fcc8198061095e1b2c024894712961d7c864853322ca3b7424e801310220dfc2dd818f0311151634a8285173612bc365801f0092096c2a287fd0ec63164661876b199a32ec33c8831061a1d72114c8010ffe08a465f86ab0b0508a664981ef050a2e6c3d08ccb0d92096c25d82290dae331c4a19033a2a61d8c3b28c591985250e25d801f0092439a114c8010ffe1a3411490d08f431ffc2ee86938db61f620f7c28504b61ffc20b841d075a0a1c0f78b9b192632fc62286c11286332c8b78693196640cc3d08c53196d40ce3ff91530ec63164819914f19851e863608049128e252c3af90c922ca3b7424e815110211a4e1428b9b050e32fc8b786c10092096c40086270846187430a86b71c1e32dc349894712961d7c86491651dba12740a8807e8d27469c36a8cc70c3a1854400862708461adc7078cb7007e0a145cd8287197e45bc12d87ff0ffa1a4c66487a1044a4032349c6c10d2614dc3758cbb0eca482c66147a18b6e103c3fe841d233216bc3d0516f897612d46598cb70db6469a4a1c28503de2e6c6498049188a0a1c65f825b081e10748b788a122ca250c8be84a9097612d46598cb723fa16dc859870aa2fb1f946649199183e006c8ef50d18ffe1ff43f2900d1991250e14381ef197e324c12d8c4522de2274828828517360c5416682cb19862f248688cb3128612a438585af22f9250e3488c93188a45bc3af89470f9e1b044a186eb23b6453e3b28cc6a1a3006434891fa9077140c24041ef850e0a1412d81ef230e48846508c5100921b24885819b114245949148cd5003e01f42549177097233fc91a833d1076488c868919a9077002401d8c2d1076453a91ad10b113e232c1c387fd07b611a468e8797105948a614387ff0ffa1adc3f38d17244f16bc3e25223850e3284024825b05962f5c00c8076a4431fa40f74c5990021ff462c51db900244128c3c287050a1fa45d5517390021ff43b18765175e31661668c8c83df0a1c20e8417075a0a1412d87ff03de31646298bb898b31ffc62c8c531955316602488990db6346c62e8e49033622848b2881119c201fc254870b0b5e4872408c4bb1021226640087ff0d1a1ad462c8899243931663ff88991a3507be143841d082e0eb4142825b0ffe31648d381ef244648848bb87e3230e16ec8b991b7896a12ec6675173850a48a45d141ef83de1ffc8b987db177145ce8ed9173236d476e3ff87db18b945ce1c2819b22e624f47248ce8a2e71ffc44f88a1229645948b9807d0b76007c3f18ce0a36f1ffc8ed4c59850a07bc143841d082e0eb412d86b918b232845cb8c41193232ac25a922710a243248db5227833612d403f4c59850a0a1c12d8c590daa346c5dc8c5d19f212d4724819b1142459403f4c59850a07bc143841d082e0eb43709227070a2e4462887dd189612d434086b90ffe1ff42dd849d11ea41443f58c590f8a16bc2c58c470d2a4792913c6b9050e0a1412d823f113e22848a5916511f21f742dd923519d2312c5d1914f033630948b984a90976) (ReplayFast.packedGroup 6 0xe4c03f86270c2a25d4026852c826f1ff409b439380fe189c30a852701da149209bc791105502e603f86270c2a02e433e85270f0e14b205cc6270c2a1ce43ca852a800704dc0af8095095201fc8bb8bab19d219f454790830e1612cc153833d09ea162c67f91e90b622f5c616916903a2067405c800320ae219209bc15f012a12a403f840f076e2a3c38583930bfa12d42d785e519ea04dc3ee85328bfb0edc20785af0bca2edc09b87dd0fca2ee21c9c09502be0edc254908305be0e4c2fe8679177917f625a867919f50ede8db8ba3095a2e7a1c9c09502be0b7c2548393076e0c5c2bb43b7812a057c16f807f0c4e187420b86150cfa0edc4ba852d14d23fd416c9239133d0ede03f84a9081e18547f4901f027a17f21c9c07f081e187420b861505d23fa47f581e50e5a02f480f8129002a300c1e9899f146e08044e942e9932e267c51b820713710b7e8708ba7096a33920afc095095201fc0188ae902be0ba416f8ce9012e017402d8c4b1452326216fc07f02be2a3c01882e904661ac4116841715d2016430e805b03f201743138615059614b416f84ad1a1e30046288bd70a06211216fc4a9082e107466a8c95188e468c1db8cb282bf2ba402c80950952057c1c98c5905be1aac4a78d3509562ff42a48d049a6b2fd42a48cda98b32e4484142dfa3ee0b7a1c9c15f012a0e4c35586b723ee33a21c9c0950726057c01884a900fe189c30a8231059614ac84191f719d242bc67d415f895201fc04b809502be34d462c8ce89a6b2ba402d80951896017464c807f1453105c20e83b7037232da1dbc3b904ca0e141d689de82bf2ba420b805b00ba01fc20e815f095a28a41dc83ad1dda34d4207841d076e311a776c40f083a32541dbc1b5076d34d61c2826515d528a6207841d037206d465983b7a2ea0dda0afcae900b2016c02e8043012a12a403f8c591802328462883b705ba057c8d18cbe82bf1b2c1c28241113e452c0f5815f036a30b21dbcc511942105c30e8801083a188c69a87830eb20c8c36a83eb076e346c2ef8cbf0b820e1c5144d35980215246894c59895201fc8d84ae9806212a403f80928a7733a416fccd5095633fa04ac4a900fe02546bc8ae8812b025461a84a90a76335484182df172301fc3138615015e445c29542df8a7630d43fe82df1a3914ee04a84bd0ffa173c8d38b910fd21f9429d81ef1a0e0b7c6a04b918c3a1854400862708461adc70787fd1a120b7c6a245cf8ffe2c8c2e78ce096471fa43f28cb303de3372395c7090eca1caa574c095173e1adc30e86151002189c2118e0f177230d45d584a90e1616bc3f28bb6812b2c8c25d8095130e12a425b8c59172e1ffc400868d0dae2ecc30e86150c4e108c7078bb9174e01fc20b841d1d022e441db838d22e61ba457487971779316603f8d78812b2c8c25b84bb095201fc35a8c59174e341c018805f012a06e4655c7eb1975316635a86b10d021a541be8eed008601a4035805f17222e5c5d78bb717121b046298bb30e120b8c33f8c3991962ee233fc79d071a19fc437c86f04812c8e03f8c3516462eac2548d78986b1aac0e24b23897212a403f8cff186a232c68d8e8118a230e48278ca1071a314c5918065094211e403f84210c4e105c30a8c8d18b215cc2bb852d0bd200dc165913106aa0fd2646c7971a39314e40086d70f061d5a591cc011942108420b8d13060a0b8c5914c399196105c20e906b076d30d62548e8117c332fc03f8417083a31445c98ca1075a098c1c28aea9727413c8f685e2971f1dfc67d4b81808e066c4084b7b997e32cc6648c1f0ed62e3a59fc01f01f1261e40087ff130d2a2e2d890b280ff09c403f4a898ffe46b203fc28300fd249e0f78ca911961f9465548cb8ffe173a3bbc7ff18a51a4e25688668bbb07bc5db45cf8db617443ec45838d2a12ec8f2457f8fca001229fc4bb19a114ce3f28cf88a3b1f9469a43db900247320f7c7ff0ffa07ba1b8c061211508963ff87fd19f21f9467a81ef86d2403204dc77718b101fe143809b00fe07bc40087ff044a0dc434686b51a2e0f6c2ee87d887b71f9c68d4371850e026c11291a7194201fc142825b19d245dc1c08d1b234a0dc21c0c7ff0fb21f6c2dd837f07010896112809b050e3284024807f03de096c35c868106e21b6c36a85d50fba0dfc11f88a122ca0f6c5eb8019050a096c03d8077095245dc0d0923287b7344c6748037059608d41ed854918010f6e1658037081e185403080a1172644c21b8c09b050e3284112807f04b6105c20e83af1a360e1c885889f11960dc418c8d1d0f2e446467f87ff0ffa1f9c68b87c50bde17b42d7851d097233521b8c25b0ffe1ff43f38d1d1a2e20b4806837108d20cf461681a107b5147659f8a8907862a2a1c0d1212205089604d8285050e2eaa0e9c5d50fb1071640087ff0b05026e03f81ef050a074c1128b9701362e7a07dc0370596446a04dc28501362e8c2e98c8d0ffe1a4a04dc6c1050a096c25687e91772026c8a987eb22e62edc2ea82811765026e34a84ad00ae1fa45dc86c116f6052c3fb8949128e252c828875f219208f411f849d05ba0dfc1c085bb0cbe173c5d985490a7e1d4c5c4881700c24474299857f170a026c01288410906120431b851d124e03ec43381c492eb1e3c62c42f781fa06ac0c4422583a601fc0f7825b0ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc3fe8aef0bda1a3468586ed10550e7e03f80b923aa0004683815f0726000c23f8d03073e2f4c43281b503150e7e2818aef0bda0e7c68587eb08ea32ea0c5c2cb0315057e03f80b923aa00041c9849900061ff40af8d070fee247c5e987b109ce23e23d8c07f23aa341c3fe899f0f62340a4cfc6ab128f20043fe81a10e81247e03f800101da219468148fb8ffa23e6578886f8f662bca432c00107261264001807f0ffa256416586ab09ce2bcc577872515a51fde0af80b9007600041c9807f0fee2f4c165883b845a062c09780cc8fef057c0008393017211fc681807f23aa341c3fe87b18a061e1e57d87b315ed1e0e012883a88ff01fc8ea8d0710021ff435887410f2232ec0d087eb19fd06863c28d0a82bf02e40af84fd09fe11fc0d046938d5601fc4ac8bda88ff00ec1b8c07f0d56256403f806d17b5068627f84fd00fe47540d082e100fe47540768cc3231a343a170cbc917be1fac5eb41a180fe4754000849900061ff43c883670d62349c6468c4b09cd057e03f800107262bf205cc001185202e41c9807f15f902e603f84fd09fe30c40768bc080371b3c1c040018036000405c82410fd6333202ac003148501460018c46803721940af8d1b19aa000405c80030ffe105c20e801b0d021ac43ec87db1a1e16ec2ea8c51075a01446238baa80a30144689878314d1014600f80550d3e000c3618709093a23d447c905109061ec4494401b90ca057c68d80b919aa000440087ff003623ec65f800300fe328402887871755014602b801f04c60e0436a8d130a9230040288851213101463af90c9127a3b748818c5106fe16ec0d58370803732fc66a87ad00fe20043ff840f0c2a107431183770b7230b411983470b3200c456e868d17561b741318ca0800302e4432815f000601fc3ff84170ffa10740008cd5197e345c68d86b523aa30b43e280290b16006c687869b0906239c8648051034232841319103175616ec51441a18d6a1ffc40088fa80a300040af8d170ffa1ad4432801b1a1e01fc8ea8cd50c4e103c30a895917ae14b40f3850315f62a7c3f683831c29006e1708d1c8003000434a869122ce33641708ce2800302e443280030fee21bc4a48947129641448649165000233245bf8cdd0d26006c6238bb680371afc00f91e51702484c240857b0cbe13ac31b891e8003432405c800300fe475402880011966308457a84e1173e012c00d80b3834201f2000c07f23aa1ad435f80030ffe1ff43e2858b0906160c0008029093a2e342dd84e108fe17bc059486f8d7e02e4001807f0ffe1ff443786b523aa014437587630a8a1f142c58ce3199a30ec014848311e2216c4cf8c471779267e0258a9080a301fc8ea86b50d7e02e443280030ffe1ff44cf8ccb1966307c01487c50b16120c47390c915d201445448c450b76015424e4ae98d7e1264001807f082e10748e78c93093a099c2dd8b9b14531f7451483ac933f000c1378265133e311c5cb499f8d6a20043ff8ae9177223ee36e868c90df000c66488fb0d2709bc1328bb715d232a205cc86502be000c03f81ef0172345c69e86bf22ce21146548693128e21bc47dc6eb0ec615146a0486f84ce267c5db4693908a32a402b86bf0ebe432424e85bb0fba0dfc76e8267176e13848d140b990ca02e46a282418f2e151205cc1ef02be000c05c8693048221bc616424199aa1a7c4228ca100ae1b2c30a87fd0c4604242cc88670b72239c3af90c91c22440c36a85bb1a261f741bf82410ea631e45b74693908a1a4c3cb8cae90df1e5c69a48458ffe1b7490846938ec61e5c11b81ef22ce1afc001807f0c2a188c69a85b9108a440c2dd87dd06fe3bb476e826710de23ec34990511292265c27081b90bf123ee4cf8b9e90df267c5c640b983de057c00188010ffe185431185451a6a16e467e86bf201a1f643ed85bb0baa0dfc1d18c1b00ae02e4881875911f60b744374c1b992a306c620886700aa3a12806c5450dba32bc36a86dd03de000c0af85451a6a185431185b919fa02e41bf87dd0b76211488140b983de151477680b8908b211447a4eed908a227205cc05703de459c35f85450006090477680b91292211682888449ddb1d4469c40b9932e138405c8d3899fb335461688670b32239c3af90c91c221ae436e86d51942344c02b91030b7633f43ee4e118ffe1f643ed85bb0746440c6504d3582be000c03f87ff0f220d9c0db82a90d1e1a0435883f50fb20e8c2dd80b31a6a33545d58d0f1942007c88188f520a20b2c240850317ad34d65de8caf04ce0e024cbc9970dd533f61bf82410ea22db2646caf315e21ee456d4c4b80620d9c0d989b999fa0512432c86502be32344dc4c4789c2290a432c9b902be1e5c4324b5f96463352574c4e104e526e62a289b894d320048844a29806213848b149b982be219468e499f89c206e404b4997977a253e1338cae90cb1f3c2fe81ef23f121166a08ce30d2630ea3c8c03b1c211e1e27081b5012d17f668e87e51a81057e26f815e8a4f098c885415f8f2a149c2b940b98ea22d7a04ac82b1779000e254815f000602e484180950bfa04dc91245fd8bfa12cc2578cd08bfb2e9c2558b9e812b057c25480b9210602540018ba3199e12e46728533826e33ea05cc003095201fc299867d0e060b2c05c45338a4e000a09bc679026d087e366821e8a4f) (ReplayFast.packedGroup 6 0x25d41208d30810f132c6bc407996462982036c00119ca30d467f804d0002339461a8cff1002189c211861d0c2a1ad470781ef2429013668387e511963422000c07f00020e4c03c80b9013601345e98037046203ec5fe85491a0a40dc3c08d0a809b00041c9806d010e01e40268cff0132341c05c809b1a061afc001807f04fe0aa41b38caa84ff1a543c190810a06341c30a87fd0c4630a42dc8599162e2d8438e87af1251026e1538087000201e40268cff0d2a000c681809b1a0a1c243b282cb17a6140c0d6c91b0f05026e03c800101360b2c5e9409b80f2000468182a7010e013467f869500da000c40080250a061e0c475822910c632741338265174e32ec04d827f17f9026634a800300fe200435a80b912b2340c5e985030f0623ac4a981ad054e1cac6828229193a099c1328098835b1ad403f8231112a00c465d826f174d02665d3809919750136000807907261aac4a386ab00f2021c000800300fe20043ff8d03035a341436187090d1a1b3c3698d09193a0b840268bd285c31a6c3c188e7219220e43e89102835b01e400081ad0ef2342a0d6c801221901e64008079035a1b343be8756835b021c0d684fd09fe00041c980b917b603ec29c8c04835b01e417081ad22020bce29c8c00835b0b8403c800107261264001807f10021ffc20787fd083a0bcc5ac84e7006206b417c809b00b21d6404786810be206d45ca8232835b000424c800305c20e4c1798b5909ce00c403c807f0ffa1d7481b8959046214e41848bbf105a06b2179c07905c229a40008393034201b43fe876b194a34c413280e319850b8603c878105c201e40368001072620041148d1d0a720bcc07d8bc504ce09945c2809b17910bce03f8421082e2fbc5df826505962fcc8a1835501990b863b180790f0234740d6c80100f208a404385391dbe239c82890c9129206b2114c2f30db21d820d6c0030ffe32bc88185bb035a1e6c8fc41ad810e1a5435f80031826026c4cb41a9872602e203cc001072614dc03c80b91a4101e603c85370002021c1c9800309fa06a40d687931a7106b624c84e716b906a603c85370c4e187430a8623035a06a429c8c068353344c018806d00fe105c04d81a900b2331c3408ef104ca08c41198ca7061606bc83441ad80fe20043ff86ab0a72302c34686ed06c101e629b8001010e01b41c981ad1a261aac0d08d2109fa1a6c001807f12b22f74012878311d623c4431885b04522ecc02580790a72302c5468ca704c6331c904819d186508a603f86ab12b22f74313861d0c2a188c0eb82a70452301c13fc09d016d08a603f84e506c106b6043853700020e4c0d08d2109fa1dac52341a980da026c4a88cc704ca329a0c5c2cb031608b480480cc834320043fe8de681670c5c417408780023344059808719aa1aac0afc8010ffe03d6366868c817320043fe86b1059a1d2204dc0310372228a043c00119a201b403f861d082e14dc29c8cdb17ea03d464a826504ce32cc5cf8031114606b413f406d810e01fc0368bcd01da336404d8c21007600041c982cb10762192036c0870172335403f809b184200ec0008cd1072601b466c85010ed62be46718781016502e604380010d5602e204dc001010e33441c988010ffa026c66c86b10e8202cc3ba8ce28137000c03f8af5010e026c66a86bf00060004668849909ce057c34086b5034233840d48381192906a666e8cd5021206a43f58b7a8343021c04d8b5e82bf026c0438cd502be2c8c670415f810e000466888010ffe1a3436a80b28173334440087ff0d1a1b34059c53719b5026e03f8001010e1aac668839315fa14044ac8bcc810f00041c9807f010e0e7c04d86ab010e1a6c05c802900020e4c001807f02be08a42c5848303de239c4788cbb2192216c0598ba7006213948b18a1b189a20f468440b3809602ca0afc10910021ffc30a87fd0c4616e468388fb0b321e1c580871f0d1a1bb457f409b810e02e4014810900020e4c001807f0c2a1ff4311809b0d6a16e40af86bf0342341c2cc8b0115ee1c7c8bd41a181f2410c1b8415f99fe345c27e859915ed026e0438001072601fc04d839f19fd026e04d808700020e4c03f815f09fa1dac57c415f810e00041c9807f12b22f4c2818afc8137021c34d80b90052000400187ff0ffa1d8c0af86bf0dd645ec4a4858b0b32414407c809a82bf1d8c043869b017200a400083930932000c03f8cff1a3a13f4577848109ce23ac018895304620a9c8f587811a25021e05c80010726000c40087ff0ffa021c68186b10e821d8c0d08cff0d7e45ec2c5859901371f146834087817200041c9800300fe057c170809b010e11fc2cc8af10f621a4c68747b180fe20043ff87fd01da1ac45eb868d0dda1d02043c07f09fe2bdc2cc8d2721ce021c68b409b80020e4c0af82e1017201fc35f87b109fe0c7457b87690b3234cc04d8d268f6302e40af82e100fe11fc2cc89e685c31ffc3fe91f482bf00041c9800300fe2bf457a85ed0aa62c1a05cc001072601fc0af88e902be01fc05c800107260e7c17043718d7e1dac8a942e180fe0b843c883670d620aa41658bda85c301fc8ea847f06e21ec407682e08f63330c3f58d0e88ff01fc69380ed17bd0dc601d837100fe0e7e27e8afc82bf01fc0af80010726000c1cf8cff0d56267c681847f0a0625645e9447f9002)) (q (ReplayFast.packedGroup 6 0x481207ac7fd10590356232915c8173183c7f440b78d8a4082059c93f121d02be25d8c14813711940fa40998b32121204ac4e32361023e34086870e8901fe023807e810f09dc8f3407f803a066c134807c80db10d4390863310150156356880f225d000e3238bb48003000c00084d300a9000e03f8001222e000c547867d0ffa31645c8914d0be217b4036882b1a15000e03f8001010e000c04780af19d9023e2a7800109863162043c0030002469c03f80af010e023c29b8d20811f330c36686d51286343a043c003000201fc057854f18b2469c01f80d51a4e136468785371a421b542bf40518a7214dc60540038002153c5c8914d18b217b4000854f0006316404387fd09b60252001c54f0002469c03f87fd0006136402886d9010e445c5c8914d0bda20ac04c808f129e347204cc76b1a39023e57c850117c5021e00080030a9e021c2f68b912299021e000854f17220004001807f0cfa2a3c8a685f1222e01b64b2831705d1014600080030986136438c854f00fe19f43fe8b91229a17b402880b30f3101463fe882b1a7214dc67d40038a9e3164000c07f00a2000461a8003072a1b7c03589870d6a403c17884a70ba2026c0368d330a7a3032036c06d0a7a1472036c7e5181d000e0438001186a01b40288003011e3354650801f0d3613f4024848111ce23c442d807b04c632fc0f78d17016e344c04d86c5013102de40087ff0dae1a3481b87811a39026e600853d1a25026666a869b0132344c38488390f3a232c68d409985f20f6a047c08f0b9e0002047c051010e1dac000806d00062cfc828894911aa023c13789271925023e001806d010e01443b58b3f20a2252446a84fd0a9e0e4c03f8af922a61aec6578781194d021e0008c3500da0144001807f10021ffc043809919b2343c00f84ff17b600dc0478d210dae1a3435a8d27013632941338049059608b403d885320a2219c3f58c3106ce330a04dc0990002023c690807f00d6403a047c099000230d4687808f194a261c35a8d2700d61b7c25385d10afd023e04c8051010e336427f8bdb000230d4687806d003e153c1c9800304ce43c407d8c04810f000461a80510a9e0e4c04380510a9e0e4c03f8afd000201b4028854f072609bc05c8cc303de026a000c0510a9e0e4c000808f017233b2047c001199e023c674869500a2153c036806f09ce0e4c001807f10021ff427e8b3f16b62bbc473826f04ce32dc64c81ef045233d467887090d7631e2047c06d0002333c00f805100061aac0478ced0d3613f424088eb12a602dc15380f502be33c207ac76723d502de0008ccf00a2023c67684fd00da007c001869b0902239c3af86ab00fe20043ff829b0d1a1b3c369822519f2326467a852706d232da047c001186a01442a7839303421e1467d406d80da000461a8ba303ae0a9c66786ab00a2153c1c9800300fe200405c895919da2f4434d84fd0f0623ac4a9808f0ec61d9c13f408f90021ffc8f580f519e101b6028800100fe20040368ccf174633a434a8031013233b427e876b03162f440128edf11d6254c43180f9011e08cc1168681054e02dc8f5809d19e22fe417c876081f3000404c8ced0062016407c8bf8811f1ffc20787fd083a023c04981b90be206d45ca418b806201442a7839300fe18540c540f980a2000466784fd00fe009476f809d11d6218c05b853d054e33c411890370f0233ea07bc53d17f10266028854f035101b6028854f072601b404c80b9175d021e05c8d0e80db000c043806c8133000c043c4cf148501b603688010ffe2eac5d986d70d1a1ad403ccbb70fca30e2036c05100fe1c243b3806d17562e7c34886bb09fa01e45c2831d1dbe239c47589530e4e14f45c48087172e0bc41ca408784ca20e45cd87af0bb901e6028854f072603ec29e8b8880db01b4043803100fe08c4165800100f200c403f8231054e1a4402f805109fa1cac4aa90811dbe03e40148bc1099e46ca043c03100a21d9c384800300fe335434d84fd00da08c44ac82a7035a2f5a036c05f0d021c1a028c00100da014404c80f719d2021c5d540f780fe1aac61a8ba309c6087c1708cf0813301440368001013203dc67442258d721b343678cf119f21c243ce883881ef0004299409980a201b461a80f7044a32fc1318099194108960368c3500a23474071c7fd0f2e038a07bc06d000601fc11240998dbe131c7238be080a301b400080f700a2333c66d91db0efe338a028c0f700da0264028425380b6094a028c80100a2021c5d986d70eae1dfc5de4051800201445d1409981ee01b404c800119e22e3c2a28cfa813303dc0368099000601fc1aa81ef18a634cc1b887630a8a34e21b8c7fd06e2329c13388d512924144263886f19d50dc682783a30a390d5607b806d18a6131c371800300fe105c20e8cc704de0d547238b93075a315c571838911310d5636d9196844b131c57a40f780da03dc263805481ef0d5404c87650d2200040018ccf174603dc1b890511292235464c884504490dc6001807f0f062f441658571228633d41b38867184903de00f86bb0eca1a440018cb704de454c4a4894b20a245943c180f717a213d407d8bf9008a068c40843558002021c27082e180621d34001807f0842105c1398ba919322fe418282e31409021e03f808684ff4434678409b9a4e1f9446580048133) (q (ReplayFast.packedGroup 6 0x323c01387ff0ffa088c16a833d225a3502049c0931485060600d81b92342006a049cce30036024c68e84bb23462ef2049cce30036024c5de84b902a7055c68540938da2338c00d8001191e103c30a841d0c46017c14a91b322b630ec1bd8d410b7209d203fd1dd177901ae8358cae8037006c666806b17da35143f381eb1a8101ae66680010ffe103c3fe841d1a3a1fac8fc8d410fb631c434081528037060400d8cfb0bc601ac68e85d123f101ae0c0801b19f61b7c0358417083a1b1c80a83b08037060440087ff00363474369868d04f60e0200dcccd0002323c00d8bbd04d2007425a8697046e319403f885320fe024c111423783020eac8fc418186fe33340008c8f00362ef4134801d082e107465783af075a37b467d8edd113a41fc4878d410126175411191910d2e3472035cccd0002323c00d8bbd04d2007420b841d046e0dfc124806b195e0eb40c0806919f63b7444e907f121e35048c8809319ce3472035c237199a0004647801b177a09a440087ff048e01ac1278cfb0d1a0e0468e84b515e90e066668001191e006c5de8269081e107435386a915523504912834515b5092620b841d075e019c1d84237999a0004647801b177a09a440087ff0c3a188c11b806b00ce33ec63283811a8a177c1c485c115ce2d0c1249225096a1a343548d1c87031ffc6244237846e35141c0877719f50e0611b8d45195e33340008c8f00362ef413488010d960e0445082c320420b74632806118260b8c8dd8d38870332bc36582371a8a33340008c8f00362ef4134801d0ffe42041c08d41121e223c3af82c32042319403085d518261f8c17186d51a710e063fe8c71233a2fb42c58ce30b06347211bccaf008633340008c8f00362ef4134801d1002020444e907f121e35041c0806100d2304c67d82370a9214e43838d391a160a5c3bd910c870333340008c8f00362ef4134801d195e010c04088a122ca319412ac19b00ed08de8ce922483a71ffc20b841d075e0eb436781d283d700043ff840f0ffa107435383b71a19079e56b83c315b1054e89785b306e5024e0008c8f0ffa0cf41a283431a820ab461d401b8036024c1498d1d03ce32bc0a98ccd0002323c20b841d243630ec763888f0ebe392463281af202600340198ce3095a33ec1ab85d3075e062200dc093052634740f38caf0036054c6668001191e103c20e80110012020c02f805b19f63194256893d19c622748ce907f06ea3b1c61d80dd8b620512049c1e7195e006c666861d082e1074049805900b6304c63283ad03f20e140f58ab08127006c6668001191e103c30a841d0422037404941e7803633340008c8f081e185420e8cb904f231dc06ecbe3005e30ec1b981e70686074454e401b803633340008c8f0842189c2078615083a096c0d9825504ba30ec1b98caf068632e402e80dd17c6135c69882db0a5a2c346714153803633340008c8f02a6096c12a825d195e32e402e80dd09ae1b0a0a9cccd0002323c207841d02a632bc13c8c77005e30ec1b991ca82a7006c0a98d1d052646c20d3c02f00b6069c04841538002323c66687ff081e1ff420e815318760dcc763888f0ebe39243f58c651a8247e42ea91c9225d054e11b8ccd082e1074017901318ca0eb459a401b8002054c00d82551a3a47e468588010ffe0e046578cb91d061b743468be30d6a34e435786bb0ed20c74671438186ae33ec29b8d390daa0e0200dc153199a000464782930a7a32bc12e8caf199a149467d870700363512383c417083a1f3c1d790c48a7b32e406e86b48a4b333420b841d23a60d5c63283b11a8a0e2457141539a1633340008c8f0c4e105c30a841d0a7a32bc12e870705261c9c67184ab19f6474c1ab815318ca0ec46a28d310a4a0e2427e8ae48e4f342c29e8707052633340008c8f195e09743548ccd0002323c2078417083a46ac8ba91c714360dcc73b8c65076235141c48ad68e0f34742588cfb06ae47e229ecd0b082e107474182790a7a347425884b719f6338c8e38b928a7b34e46858a8d0a7a304a0d9c001191e06cc666825504d209745de8caf005e464a0d9c25b0002323c40087ff03662ef4136825f1a3a32bc369868d0d5246c436ccce31a161b5e25c8a42836706cc04b46c399c634c40008c8f0842189c207861517c60b6c29682af1af91ad66988d0b0002323c2108627081e18542958be305b614041578b148d6310dc0588eb68d3710642058372856b086415a46939b2a36642588d968bbb177453783cb14d517761e883d715b1173e00691548b4b04bc5844571922a24022b1c6150c3a19ea2a2c11d184d14c622d85308a670f74848453187ba465228ecbc704be09b4793450383861092271c3eb220d12663198354890b1a640364483896212f46d2447f8a922ff2211c6390af6045462743db88c607d21dbd21f06e50e8e1d183b71fa61f9c7a943b78fca1fac7ad43a39eb23f8c3f48fd0873f0edc8bb4393885624b21b8d0f70ac2158a1b4c4b51b4d0d56337853112690ba639a8dda85c30f7423b427f8f2a15da119c63b04631edc80d41218caa112c6ed81210e6e1692114c5551acd089641287371fb9087e3ea8f0c83df112c0f341a9887206a20ebc42b135d06b621888a483530cbc1ee837683430cbc1ee845b0759062e2a9893a82bf0dec0db837481f724d433740f988be) (ReplayFast.packedGroup 6 0x7be32a81ee85bf103c7f442d785ae0b7c72e84b91cad0b7e25784b31cb10b5e6ac8d570956356a16ac3291a6d0b162aa87108513155c2ad8a4084fb45444fc89fd0e3e27fa13cc55b134103260078009019109de22f8667180644fc3eb81c90ffa10fc312882708ee46a4281427582b60efc3ea84572005095628286090b39093e232903c849311940c042418b7e413471d41eb89ee23420cdc43d0c92084c0cd8fe883a73fd4601858e83672f640069012833744fc09b87d68307199c37f41818cce40f417781f482a70b1416b842481131b3c3d4868c808b01140d18076810b02240428014826f028401a82ee81ef3fd420381e481eb191c333844b1fd2084c8de903d03ea0284177407980ca1282035c70f221d01760238254809b128c34384f28037006c026806b00ba290c1208079226601e420b841d075a1ddc07a80f7026e342425b8ce0826f04dc25b920e826f03dc90340f580f2105c20e83ad0eee485a055c9cd0a56124203cc41d05be1b8c0d991750066105c80983ad242e1ffc3ed87dd01561a0403c90db0bca025a055c7db0fba1a042f090da80f31ff441583192231017652180ab00360134035906b00ba090416f405d882e107402e8279214e01e2055c01b00d641ac37184210c4e107431182f1048204dc02e8279197246cc52180ab01ea06ca09bc2df148503d68e380330fa5038e2bd80938c72313a03ec033092101e644683b104a101ae00d806b0f260a2c035801b009a01e45cd90af03d609ec5db81d317da1f9c5dc407980d6006c3c9804d10021ff4857825b04f604dc07a81d303d620ac1898bed00f201f46648ca91a7a349c1c38a2d145e1c844fa407d83d601f4000841d081e0dd43fe809319960d140d189930bde43aa049c01d0fce324c65d823b188a474c77c8cb680fb00046358c890fce322a03cc6a50f0a1d0a035c0011902013465f801b082e10740358bab04d201e414b8ca100fa054c0498d1b075e0e1c57540938ffe105c20e8ded0db60eb43ed407d809a32fc00d806b00f200046408bab04d20a5c57a407994862eac03c815300fa335425c824119fd01f64c38cbf18a2066c02380011902007413486b31a2e47fc487407980f2174c2f14079800232045d5801d197e09a43fe8ce90096054c03c818f00fa214c828907f121e345c0718cd50d46024c8f240e380021ffc20787fd083a476435983730f8d01e60a98bab01c601e20a9c2410301038e000840f083a054c07191d906ea037601e80dc81c700046408cbf081e10741b980e282a700046408cbf081e2f0c07e80e3950630b203cc39f148501ae026806b00f2038c0008c81197e328412e90c3001a00bc0198c2d19aa0594447875f02a62f642ea8d1b0102015c53e8ce882a732fc0008c811942097420b841d06fe0ebc76e8ded19d101e603580011902013465f840f082e10746288079067a0dd41b991d9005e33540a986a300560eb4650825d00a6088c447875f010224f468d877719d101e603580011902013465f8079068a0d0c68b8c2d005e024401780111c89054e13c90c080f301ac026807901c709e404b407998a232fc20b841d075a32841c2819914fd01ae0d7804d00360904521806b19aa00cc6288cff0002320465f840f083a06d48ba8373185a345c013834300f233a4179800119022ea44af825b194244d4487407998a232fc20b841d06ae346c1d88389165d01ae6288001190232fc2078417083a11e40d98357036a346c1d88373185a0e241a18a1280a3146488d404d8036038c521806b00a20004207841d009a320467f8ca1234606045d588cb0972097c00e8d1b19aa08ec07b8c511a2e06c42e9922f185a0dec0ce834b132501368d1804d01ee01e425e84b7173d01e629f8ba6809b0b7c03c84bd009903de3ff87fd0d66489a028c01b00a21e04534405180a21d8c0a9801a80a301ac835805119fe344c29b8ce880a301ac835827703060004028807119ca341457a826d174e092423f405180d641ac13b818300a203dc0008537190e0e5c5d940f78002189c30e86150c462e8c63a826d15e90146124805101ee33c2124c05d18fa257a0c1c18320d606ce8fb853a830741ac0c0803304f9060616f8cff175612cc674415388ea03d2049c2230b160a22035c01b052242ba00dc06b0126347400d8181177a055c36c406b82a6096c0498d1d00d6006c0008c8f0c3a185431186a914363b9c3698caf04be2ef48e381b902ae060a0a9c01b0126347414880931a3a006c0358cfb0366054c354861d0c46286c6a2824918ca177c2e08b0482a7338c25581528493471c5de84b302a508de36787d883672bd40498d1d0522006a049c09303022ef2049c06b19f601fe25a8a4280d70004647807f01263474130806a812701fc0d98c3b04b60004647840f0c2a107431186d122b635041bd834b1dce338c2dc8599167101fe40087ff012601fc68e86d10d521a3203fc093119635143718a4300fe342c25e8bbd22ea17f203fc0930002323c34b807f187608dc4498953119635146298d39049e14641248be2849f1b8c1a085fc84930004647869709ea145c69882af0e5501fe0008c8f0d2e024c313861510aa16c435790a51a6213d403f8be30a560abc769889312a61cac6298d3880ff024c2d890a510aa1a0452185191a1612f403f42378002)))) (q (q (ReplayFast.packedGroup 6 0xb6e4ea82031341034603580d11e1105d64cd8203139d03460ef8feb0cd60e744788a4501a2402409783eb1daa3d5c308860f017600542f58175148606ec041805f0bbe1f3c18b82cb0ade0dc427180710f5a196c3378937108e1fbc3f686e504d627aa068ca1103be0e7452881df11e20b6c8388123208a02ec00a8043015a0424112806b13b219747f5839d148a16ec5258a2107e21edc49a89131172182c06843f19496108452e42db83be0e74528806b13b219747f582db05cf154c52542db94be090451042cf879e1b9c1b2429f8cb6154c71d40d18cba070406d855309d638ec4998935120e234447f854d0a9615f406887550ea611f423d881711ea12720efc06b147a04fe10289d880d70724334918112ca111c7f5806b08ca0a747fa81f501be21140be80bf17fe077c393803b0c2a0b6c212830b05ce0b3a035c96500d619a43e9845f03ea05e407c84030cd604fc14f83f0827f117c601844701ce2e64005813f22910a7e334845f03ea05e460181c917fe0a7c5cc9049229218548f743f1979e2e92035c06b077b28f41b0c20d13490bbe19483bb108505c61de82ee80d745742088965123645ac0b887f7088e460433485a500d60fc43e29087201204bc7ab86110176005403285df18e20b2c1bd406b8b4a4574208916b02e225942238361130e45ac8c085a51faa2594335915d089a05c43fb866900d620bc82282cb223a1e4c02c8385936227ba035cfeb148a01ac3e490eb1eb23afc79583851446284c3518a2e930f16941914361825e06ec1b985eb06c116964b2866b0fee3fac522915d089a10448c08669062a28c451e88330b4a0fb4510806b0b231a8c52f406b839219548228ddb051a01ac39e85908b4b261c22385a4930f1e7c3e490eb1eb20f0c1df8a1492cb25944baca3d12db082c4df49658806257e4df89558412269211bc337046d1a2e1af82cf0a921a143454951802200240a2494f805e26e24a5c823024125260d591ae928f1edc3fa40f588ca03d2420c0bf0029087610d821d10811e9e3d3903e822b1edc08a8f2892871d44162492d88ca0a74223891b01721ea458c8bad18323fd205cc167024602e2494c56b14e9249e2038b98923f1de42f9857290bf1ea430c812310bd246e2239006922344ec4b1490187de0c7a420c841125123ee329904b0af246e405e8123175a1ea247cc6e7079e1fd2164c26f19590af615e82c9084923c609680bf229123be04b89b091d31ffc84947878c921e1a2a2c54509292356223885291971b943f948a5a2e2429481748a38886214a16ac45505a9226658c8c9e8d8f10d43634895a0961cb409580bd02f61ea2446c32f09f513b63d9836509d91a8e3da86a280c70cbc031486f9faa0944033902a90cf1b9c1a983cf1ef921961e581ac90b714c484f84f890b3119412781f502ce2c62429c64904263fa401a873788c61cdc050903c908b41c409b9044844b19541124545801a162213bc66708be10fc413854504ed1506322856b0a8120f68388123208a46f43d480bd1759206e4138c3e889311241d0848f1d921acc40d483b8d66123a3edc92b1bd51f4622f86690fa203e20fcc66902fa07e2290d01d076d0ff622587db07fa14840f7481182ea4114405c0bd01820052403c6a70d4a15223fbc1e3080e45723f1c0a502f91f6e01e91d9139a1522290c5210a911f4e33480f908be411483887d1826e07d20c5c65b03151f1e7f68d868f8b16140bc8129230917362e685d303e91ec62ad866e8f5f23fc07d47a988ca2c640f8479ba0ca3bd20e9c43d08be074a1a4c17b0691167611c83908ae31ecc29545058a0a15c42ce47998ad619ea3c8c0391ff1124e24f84a10d0200242494787888e21f405d8fe9017e09223c1c7b921bd1dfe2478ec90d6620622f2c5e509211dee324844710fa04dc7f4459b9222166a3bcc6670c9219ea3bbc827087e117c89f84770362179c13b47758e3e33ba3b0c43921fd035e06b830487bf0cbc1ef8227132200523accf531baa098c79347578a12216484747498e5e1a323a1c3c307920efc54047378cce05ec0fa47358a2e3b22395c44b208104fe00a813f028a02ec8054727888e0792388c05323a11c1e477881c8dff086415846df8c66196c36ec55706a91b6e30c85b88db33b2c36c8f2104be373a36cc26d04c2363236ac7930f12376a365c4450f951b1e390855b0c663fca361cbe51e1e3b6412f8da28d77097479346b59ea63c3c1308ed88d6335241578ddc8a3b14745e38ecf04ce3c02351c3cb03ad1a46328882087530ea41d38424817302e40fa468b8d161d120d9c1af0365059613481648283259c0a046238d6e1e42306c6810925182631e84eb0c19179600484a08b2b18cc3da896d11c9163e1e887b506ca11fa2a4c44b20f114fe24984950a7b145428485a10c5514ee2d885208a670034004818882a700040a9452b8c7e1ac2119c1170465026601480988a4b1a4439540af896e02ba129c02f04a513e622d8532812b0a4c04a44f78ca234b2035c51300d5132e265859489af300c56a44c99c32132225ac43f1e0512be4be8bd48663106c198447f885a201a22bc7fd1bdd10862b08e3a876f0eec1948f2887630dac1f9439f8b120d721c4c5a121e50e1e1828320870306c41fb43438f1e0b6a179c6390f6613e2177c3291a55) (ReplayFast.packedGroup 6 0x294c1f589ef00c621bc51887dd043d17de51e85f7137d08e648b89051fde19ba10fc3c70472087a2fbc45f2012183c5ce447d92aa078c51e847d137e19ac49787d30bed11f651e847d134905d63a5817488fb21c423e8feb137d11f6438843908fa1d2c4df447d90e2294c3e389bf0ca646e40848a0114be11f4528843506d2437428d47c7925e26fa3a5c65323721f440f246278cb6155c33742a58c4e0a9235dc313140116ae0898a50853f0f0c14f43df8ea22de20f1c1e314210a7e3ea82f283c728840f18361210e25b2106c8711349078e228896d08860f7c1068e1903c6215c2d583b914be1aec0eb420d934608344978feb133a0a7c4cd43df87be3864804860f1ffe1f1c52f43df88d211444d18633041a24bc4ce87b3053e075c4cd83d5217e0f0c559874b132a00441ef49a3841a268a3e3ca0114621f1c5254857825e3d5c47680bf0176183c5d681f31a0206ea41fce19190a3d5a297c32908aa20fc297434f88b2215a155c329085a236c15588bd069d27f613a8c971b150aae3fc88d911b623344bd82aa8b6f450c2db491984ce3832137c26f1b023bfc1338ecc820f102408348c7801a00240c6426f84de09841368d8e84df3c8c12f8dd084cb231c48c826504de363248ccf2104c6373a463cf4d1b36099c78548b781fa43ea445c71911151066209841907ce0eb23c5c57b24561e2a445c7ad197921364268946824f0cd4093888a8dfb1bf40d181991ae11bf66ce81971d1d1b3e1ee832f15521bf491686cf09f1213e2198fc487f70fec42745b78b6e22dc296442f8466246421748bb81b61d44443c8bb110e44da444c429111107be22586551bfe07ba43fc8bd11b622e2398c7310f9503661f080d88b3b1f541e3815b0f16231c2ce442f885e34421cdc39b10fe08ca06cc32f01b127e644188ba8fb71f6c28349f587964332099c125026600524f1c655201235ec6ed838b05191d4e3eb87fd0622191c3a949cb8e8e3ae24dcc647104e19ea1b4c57b06d126be1ea846a9343244c11948df8cbe42521b7c36f100922266f588df1171182644486088817102c1508a988bbb17741e791408b2b1f542ca42b58e4201b489d82b4890b156c242487190e2292a4cfc97913c625fa4cbc7b916e90b560a882d4931f0f74469496587a2285249dc2a111ad21c6106887091e310a42138b0e90e328f44388a5d11e22804391861101f2259452986590c6219bc49a88ff1276297c4c7904490e323c450080f912ca294c32c887114be0b9c49d48f181f22594335899711e2288449785f691e3294c32c86310c2219bc49a897b14ba23941e88a5f11e222b24cbc0f912ca294c318822514be265c510892f14a20b9c1ff49978cb223944c1891705ce19ba483c7d515d523c649b9045015a211c49a88ff0dce1fd43d685490e321f02456c31313dd21c683880f90cd62094438828c8d3305443ea85c28cd346f488f9070841305440a78ac281f303e454a820d02ea03e45a6417581f22a5445680f9041205d44788a470fa619a4524861100da196c34c420981f208244da40f9934a3c2407c80d100d625948de8906932315d47dc498f815a1f024c3c243052d246e18689ee91af118487f48ad862203e21e6c5dd079a4502424c56112751d863da8c6e8d8f1d4436346c986ca2392162c7230ac20b144568dea81f3292c50883bd01f23c243e9891a858b18c448b88d71d1105fe83887fd087a071c22d86c90e862c7a07cc17f077a26941048203153603e40698aad0cb61d4416288491272154c32d86310cdd05fe50883bd12362094784845f0fa6460418b80cd063205fc4b2898f131226544c680b10ec1259610489be923701ac483ca5f03162802436c561141919a633487d303a6272a15bc299056d204652f8d8714011d8611c8df08cff26fc0588a00822b0f5c08a46098ff218221b6c02910d9014e029867e86b70db41ad416b82d62042364c45b0ec11a7e02c8aa281331a7c04c467f8d9219fa067c027019d13260e384c891eb11442298abc91e301ac4fc48b9885243323e3c3c308561f1a14fc4d1209a0a7a0f7c235007600dc0f748439422036c4ec417f9faa05fa35dc7b314a10b8622d82e082ff05fc60e86ba9083116c4744817868a44523d5c7e90fd63f023acc60f23151c1634287048d7705fc5e581f88d6b18d43178aaa84d309a46cb825f1e0d09a6134911084d71ad435d826504d63b3a164c7590592368c1338f0e84bb01c43d5826b04ba3c623d5cf4104c23c1a35dc6bb1e011d4e63f845f0cd207240fa8b870152172a239c68108e51d0e0e590728883110480b473d80664392393cfb30eca3ee208cc119136e26740888a188c23156c2a98a468b4b420c35489b08b0b154c524457d87ae347a2b7c4471fd115362b787430a9915be3a183d7079629fa2a6ca8707a22cb22a5cb4f16661ecc59844e387922b8219dc33b0d12095a210c4210e4d127651e8a5f09a2294223ec6330c5e293a164c2c90eb10da63d9859e86b700041ad435d9b8602bc1b48f5c82fb02ec05f817c8027004c2c2835c884302ec42043f18e7a1f2a0efc05f0f5505e6048901300b207ca068c66908ca3fd40fa8179163101ae03581ff137e034418481de80d701ac4ec43718ac218c43d9871f219625fc4c08983122a240c48b866f0c0e18142838e7f1171)) (q (ReplayFast.packedGroup 6 0x17c417f82fb00f21c0c37040fb806e0dfc0838975087e117c3fe8085039219ac0b380fb0f4a122c212818b05d63fd20c5c43f0be206c42bb8c27101e1d62083c5bb06fe1f7404280370cd6041c03182a112ea117c21f902b03e22e0c0c584f7226208d4177864b0be216c426242ef8cd617c42bb82891cd601c41a58fc08543041c031837f0b761f744ba845f087e13dc0c5823503e206ac33585f10aee0a240d88071102e3f020f8c37f0669062e325800b026a122c36d89da820f192c3358465020e07d40f8861901c2037c83185f10b72122c58c858708122074419830d175211d40dd410788ca1ff41bf81c902da059c4ba843f061a041c58c8bad0542109419d8d24820f119432581c9026a122c2dc86190b0247c47fa40fb88ca07240b38bad16321e941b640d588aa0ca432c83bf0faa14bc1c7860b241902160428a50817315e405c816711322eb205cc4650f5207d409180b90c32041a042c0d505de03ec0428a530cb2062c03183bd05ce0eda1dec08501f6294c83881090316018c1ddc6590c5e0b9c19bc3370cdd0b663e08a4a831715ec32c862f006e0b9c337893512260b640c583b78482297a0c5c037161e2cdc0c58b3c85b311940e487fd20e21954772844b02122a642cf82a10f5a109414685490f1a1a2a06ac0fb010a0edc529916b01aa4604395806305b2297a1dbc46901f618bc042865903b20b9c337893512f61274317865905ce19bc49a891320e2042411842d994223ff451840fb85b203ec177c403147903ee16c80850ca6294c32d857b0776018c07d8a5f077a28f207dc3bb00c641c4084862f147a434c1188a5d1226156c07d42d9810a194c31783b722ba03548c0840700c63fa40f28109015a0b6452f8a310f720bba16cca0114220b6451843b7810a18bc52983b700c60f4c0849071142211442c843d387a6114450843d3806e23c431783cb0462238423543b7810a294c2bc883d076e076452f81f914610ef68dc810901250eee47d8a3c876f3ffc0b7885e866f45b411842d98532109c1dd887f11720edc46d87ad114e2ec42a441e98f6e0b620ecc0371441051e1f282f1076502165288085131600dc33589bf12ea100c52986590af60cdc0318117012607648bc83e502de31fc6c2814703760fb42c281e883b325d42018a5300c6076432c855303d107660ec8a26866f26fc042898b12ea00dc1de833707a50ef6042898b12ea0c441de43379ffe0c443078611066d0fb621f85f5041e0234412831e866b1f5455340858d6a294404289bf006e0cd44ba83d38806294c2bd8a21022e024c52f4335a1a625d2042ca51010a25d42018a530cb21212042c9bf039200dc3fe865112ea117c21f83ed22f20f940b783370a9e0a243f0872f0e7646a42128335010a31fc18f81471249021619a828902de0f9421f830d01be0bc43e28e1b010a0ecc04489b0866f100c5298659006e19bc49a8939122625741e9843f02de0f948bc840314a60c3427d82f1066e0ecc3ec917f10421c641198a1d0f9a27721f6c9bf12ea0aec2018a530cb219bc49a8913077a0f4e1198062877b100c529830d07a50b661df8d8a83f30efc2ca41e98cde268449a41d986520efc2174037806e18d4317863103d207e40ec82d9125e267410189d085b300dc31a862f0c6207a40fc81d905b107e64388a63125e2a4a0ecc1e903b224bc4af41d983d200dc35a833d0f8607e40ec41e9806e18b480490d6806f0fb41de86292012183c19e81e900c6119408e874b0c52421c497833d03d2018c70c8f572012183c2328ff522360c3c01b915f07da3ffc335882f198220fc63682570d8627ba3f0c1f510ae21b2214c429135d1d2e1f6866b106618a48438e190e8e18442ba827d1f7118a61f68974890b280452e848514bd0fb631481e907da10e40ba892f03b118a64af83ed87d60cf40f4845f00c645741868a53111a0c441e9ca5d0cb228c44f782bb0faa1d2a0f4c1e913b1085e1f68e3a83d318a410b81e907a608145ab8b1303162d3210bc6290f8e07a4784866b0fc2284470c83eb087207fc10b8a4a8fc30fac21c830d062224447f246299dd6421c3e343eda1d21dc2152c6290549089e22183ed044e0004469422787da110c19781690fc230ac1138014924b02340dd4911996220ba099c32f185604cc3f0c1cd12750db67fa82a10fc1026604c905906d9241600e822290df1c7c114486d83e207d48988a7490af29d401c87588fa7019c12b47c58ab627aa15dc55b14b907e623287c505762c6464f81f88c1318241a747d198da470429842e188720b8215ecac900da2ada138c001057a09c4648421788b207044df8a01025e3d5c14c80ad14be20443fc84350e4a085a3e3c1ff137d1f0e775876f80c6276215cc299122201b210bc979130223344558327042e0ae2172c29905c90f4e1e98e1920451db64368a068e971b9c1e3866f18e61fca031ca1100c628822fbd11f12a22fda2e1cc7f224511f649f852686930d245f4902a85931b0c14d82c886ef0f1c49241e387d20dda031c47d03c619ac2fb8a3d08be10e420183eb1fb2294c0318319062620ac52e8a010cb218d42ad87510cde24cc49a89391212229c489895d109e1dbc3b68a4b0dca1c643488a430f861eb40468a51203615ec08481bb029605bc2e1821f8faa28c2031c45f0806) (q (ReplayFast.packedGroup 6 0x4ae8388109073a421c52881d91441034e0698a5f137e28f4412844b21a6083c10640d381f219642dd82d90c5e18c43368a5f21ae28f452e8a4b14a2411483891bd08960b1409580bd134a202c10189d9025e05ec8ac8a110eba0d2406987510dfa08e41f18961205227ba07cc9bf147a294c0a480f913b20b1477542d994be26fc51e82bb05b2288401b90870612048216cd071021246f4822844b14ba196433781d9127229444ae8d7b0256269408b8203017a202c4ec817b22b201640978a110eba1d4437e902907c627ba097c43d112900060e3812f07c2234c00088d68293100c0a442cf88be194c21e904b23721cb42fb42418cb20902162cfeb004d0ae63ea9019124207a2154c101028903e607c806b004d0a8601b899283f307e415089de8547296c0fc8a2c854341743da82ce8513070430442519c6a381c2e08e26847b450c15481e0844f1164443406d80da2ae210bc7d5168107c6215894482670f8409941eb88721b3a0e5c63906d10576213815c82eb04bc113416b88aa0b920a4c43d02e904d621389f4824f18e44cb4121867a1f0a08bc18f10e1041e28a87568027072c00940a38ffe1c1a044c4d30a7d009e09a81ff024e009c1ce89be80db086455a4027940229440b585eb024e028c0448a530cb200dc3e4806d0c5e009c0838a2101c6090408491b90ca6045c0e082a31495045e07181092372194c2df897f122a25e432c82410f7215ec31789cf0e4a0a840f5878d1a7d041e21e87c913ae287c8758235047a28bc12d8219079e0f9480f8ed6814702245298027006e0b6417780e3022e26fa036c12102d600dc09380a300da070432e85eb087a294c0a4810701c6090442481092372452432980ad05720ad43b6830d13c905263178a1d18ce0dc44bf8a17122a194c38a8368824305ac2f58037011243ac52d8a1f0f9201b432e8127014605ac5298235145e0f94090874704fa29247aa85611c76085c7da81d912661fa427081091212052480c412194a610f43298fe90212156c0ec41078c5e15ec0718241021207c417d406d824e028c3178027006e041c21a87b300da25fc4c08983117e22ac48b8121087a27541b887211efe273c4e0904b061a02b415c89c4824318bc0428ac0820f022401389d68147022401b802705b218bc17582ef0b7e260c48b80848113049c01b843f01122094869810703de411418c8311041e330412887fd038e41144128121014610fc1469071041e0d7c212831908da209436a826b13dd041e3e3816b01120a2409390d3004e269c621839b020d0a26013803705b1041e2f58a528113297401b812702d60bfc01389d9144207bc1808289208a41c409183ef011a10b40568a11058a292c40585eb14a6041c518845b048e05cc14b83b308320eb4403808910261c5a144c03705fe41c4084828914410c0601b812705fe2884186907102120a263db886713dd07663178659066d05ae5218027006e05ac18081d90cba155c1db423d863227b20ecc62f143e43ac85e8983122e189a0b5c12705fe009c01b9071208a042405681d902d60c648698a17047a27920b5c9d914420a2432e9071021218bc3378935126e244c423823d0462294c52e87b720e2042482280ad03b21b944a387ed07720efc3e78a4b20e2048c822880b02d627bc89c8a308603271c36f89d685ff009c3e389d885f721dc52342ef93ae07fc4de42eb93aa07fc4dd42d9938e07fc4d642bd96de08d45a542a38af607c20f5c7f90f6615ec69181ea83e3361c4bc87f9060207c214dc3cf04321b9c76b829b1e9d0a863db86310ff241744cf824084ab0c3c57683cf0dfd08f63db83cf0dd221341a942358f6e0efc4fe41f18f06361a0ecc6310aba11ec0c589350cde181c3028504831723fc489825482df14840aec44f12e1051e1f38986824f049c51e4135804e2762093c027027d01b601b806d10120af43dc8ac0820f07040ad80d4810b196c3d84027810a009c52984030fee25d2013c107004e021485880ad1af62804525881114be2604392890305b1041e04280271af602e42f880630cb2297c52186330db9009e013810705cd009e0838027010a26fc31a8975019a196401b8a2100aa0d5452f864d104a37e43c78fdc820f435c0428027006e25d486986591442297c1aa85570be2290a013c107004e02146bd827d073a19ac41887470c222642083c02721ae184432c8a4b14ba280402a84eb0e461ebc28340558cfe292a013c085004e0e7405c8320804f25d433580271ffe186c8bc89bf0c6a1964042803705762974242866f087e24e4107895d00aa31fc50891310ea234a46bb40559ffe18640b7812722f2192c3d48147026a122c08380550b71009e5188027010a17c431a8659051219bc49b884714ba076452180fb877e1f544654027804e03ea083c48b1c0a1d6207dc0fb03f22aba07dc0371359009e1bf8085039200dc33587fd020e25d422f843f004e2e0c08d880f1aee425c5fb816701f61e9485c8bac8237240423b40fb88be002c245818b13b5009e01b85bb06fe041c4ba843f154a07c422f80850f7e1eec3fe87dd0c96162c0e4818f0cd60b741868e1b01f640ac0fa80e101be186c8318235001a03bc0638d770e5e203c8558ec11e0a39e435c82f102ba009c08d8f2d10d61d7c11e8219154108d63d284250546) (ReplayFast.packedGroup 6 0x46c22983cb02561cfc500411b80d617bc04188030f9220b42a5803716aa192408b880316262d4439082b301c63f6c57681090e8e05a41f3902f1fd2202c2048c2a822f111c7f4810901c62d42041c06b0b46046c567811b022e01ac2d1812f15a241c482281ef0212020c55c8ab5021a2b2a097c03708c2168c32481c7088e0a747f58fe9060e042456583cb0f6e04844b588bd12263ca411883270c6e115c56341218f6e23e455a411b94ba045c1e5806b023640bc822882d0f922dbc3db81b71eb1046e08b812b00d6048408d8b6e8243045c09584530796109c3db846b11ba211c38d87f511f21f3c3718121105a1f2458583e7074504ae01b846100d619240e38447053a3fa40848a510f6e04ac1938457084a20b43e48d408257114c1e584270f6e266208bc1171af62d5a08bc11716ae4114090c06b023707bc1928083806e16ec0b483e70236202c0418c2b049608dc0a3411b806e05a422587fd08c219242dd81c708162a644f188e9014a162483a411780d6192401b8547088e3fa45ab85bb038e1184223829d11d230bc8bf87d9036e092a086c7b710cd0356218846b03ae180c155403780d6423401b8a20810b43740e5406d804e295a031c92f004e28dc5268027053e28aa01bc08500c600dc036806b0b4603e4084813101a9021601b806b00da021407c40fba35e07d42038a6481f31924333902f124e3fa206ac4310f6a05bc5a240d39fd60c8204fc82d0bde1f242a58fe280db284401b806b0c9201b452f844b20e201a437c8a65129101b6031806b00da297a031c03700d6066c51e4037813e00dc03188f50bde0f2c0d68a50813f009c4e98027006e018c5c580d3038210c43fc8a0b0f6a0f2c06d9067216227ec056829911721a8c3de88d911b6180438e88811162233445388bd013e0d3c89b832d06560ac40ac87550439034e0138b8b10ca2932031c06b147a10f40318829041e0e7401b85bb0fba0cf440187c9043e294407487b9108638f2049c02716e1021608480e280c728440318037010a1014084839d01c62942042c063006e10c451c8085146a419c85889f7015a0a64457847e810b18e451c864911ca038c4c08109115640bc7f480ad088e27dc14c896280c7009c01b87f900c62c9455d839d03821984594857b0b7e18e4071897911a204248dc865309d62c9a031c037004e1ed42188803146e29541ce8a4d0af616fc4bf89810126211c455810911f245248dc89e9015a194c1898abf1bd627ea01bca1114be01ac042803700d2208c37c8d7b208a41c46ed80ad02121c645258a0114a243e431b8062810b297c508803700d601b652e8d7b14a20f2c09a87b711ba211c3fa86e50be6290a034c82305d100de034806d14be412c32991b90246202c7f5843d21a600dc4138ff70236113450089d91422297445d8a30806f009c19e81ef073a10f42dd81c716d200dc1f28173063e020c1238419052e17d41d988410de21f62036cb57004e01a42258b5304263fac05e894b064101a6013865f01d228f421e839d00da01a45bb8ad116ce2dbc4218829038213ac31b857b1822083c43489f9169501a61ce80e90cbe2b445958b6716f22dbc421875d03820f7c034406d887a03a419e85bb208a41c48de8123010a209418c8225041e08b4660818d1086387c70580d302b601b2069cb1104322baa042c39d00d6209c31280030f3e0e2a035c02714b101a62bd863709d6250c60482fc80c722a448a8230806f009c5a382351599009e01b8361004e25b401b402780c600dc0138205125a2762031c08500d2018c01b802700d6294c10589bf20ce3fac52882e7048102160348063006e009c0358a530416297c4df907120ce3fac08483bb14a101a609f8037806e073c4af8069004e0c5c01380d5010a009c03483130876018c0358a5301a6200c335882b041e07e41514085810a00da069c03712aa00dc01380d301aa07fc3b740d5861201a2069c037004e01a418b8027062610ec52f8a5d13de0aec373802700d6294c32c86350cde24d449c89371226257442382330ee223e44458a50810b07fc4ec4069806e073c4ba403781a6257c069808500d228f418880d5022e3fac01b8a21022e412c0568feb061a280452e82b513dd035606a8feb006e2a1406a904b015a3fac1868a9714f60ad453c40d581aa0c2415040d581aa19ac2ba82790292294c21e830d196a11740e3833d08620904184901f00e2267432790fd03a6102c54c8a6519821874815842512fa070c1d38269060a29dc40f8a7081ab0c3416d8be7134a045c1018feb2096270c01b80ad056a271a034ca3d010a034c78489a5022e412c05e865323720484167906500d2117c5c1843d0e5a05241a480d501f2153c2ab8a4312ee121c3c484e681f302140698f090cb6126403140d5934a045c7f58a1114021b1c52e40d3937e034c51e8027062e009c7f5861081a7009c7f58a4b004e419c5288085004e01ac1ff8a5280d30194034902a810b021452f89bf147a089486980270419021607c865901a628c452f89bf147a297482290710576042409589a5022e05447f580bd006e2804510842d043e0ae41e88329025e294404290650bfe180c021869901aa24744918909117a21ec4648969069a06941c880fb06ee1fcc10d810c825f24cc49b88c3108e0b541bb891b1421))))) (q (q (q (ReplayFast.packedGroup 6 0x912177c63d10dd090e0c783cc809f013c121420d835608320ffc29303fd00de16e803685d7206c03542e98bb21e9a09ac6a902690b9e0e0878a85cb414c365881885bf26dc0fe8a3485b726fc0fe8a3c85b326942f790a0859f0b3c52e418b8c6e062a16bc3d712c90b560e4812c859f1d4450842c98dca290a162d17f09450ace2af8a42840b371c0ce8e6883d3290c1028efb05ad060e323806a82eb1abc86d41058936290a06fce55033a367a061c21f14a5020e04180938cce01aa041c1e90106144c29187390126290c232806b0be63fd40fa84d702ea04dc16f4083862207a4041806b0cce030c23281f5061605d2061c06b0cce07a40618a730106024c52181830992129c26784cd07e61a0418789590709030e0f4830f0126290c23280c3010601ac3338645207a17b489e87dd03ea037c58c869f026e041418580c6820b11940fa81050126290c2b481c909923fa43e4840f0672135c28f84ef015e1bb4379868c8107030c041806a818707a40498a430ad2119406080c30fc2027c29941e98126290c0d9c5e700d505d64be8533018d024e0ba809308ca17320bac30f062206cc1fb82150952025c0ba80e18ad601aa049c30f062206cc1fb82150fba03842b5879701250386188830f036612a404b82bd01c2128410a83f702eb07a43c98da302ea3d2a0d9c2bd05e20c3c18580e109521194035866722ba19142b584a103ea19ec08e81b30f2602bc33e838483d31a4c0f482b31e710af623282bba07a01aa10ac21507b20f541e38a86842b0854536407580ea290a057c4e7015e290a15cc47b14850ad62e386050b890ace25e84b31e750ac622f866718061f5c89f882906220b848e142ab904e41b44dc42a387b2328a150d06f20610a7e191878706490a6e24f86890d0e0a6a102c205053e396425e8e5a853f12ec25c8e64853712840078011073d09de2e08f8a84671c2c863417b87921ecc0bd87ee8337199c0e486470ffa44fc13b86250ea6209c33d82330a16066a11ac235137d0a5e2f0849084c3098476982af1126254c29242958ff213ac4678860851b10e44c742798c9240bc7f48bf100b207da123c247167509d618a80cc84d702a40ca4269852a1c0a12ac1971abd092e34291c8848f1ed43db8b6a848b13fc76f8e7b0261090e36286bc8483280c10389aa847306740cb8e40846f35940c88d74846b081c51e41d983b21c9c3b387691f8d08ce33a85ca84631f240a1811921d63952116c25b11dd089640e905301460fc210ec73b0e91086e0a183f91ca1086610c8d511c42097c70b4219843235341308d4a843309b448c4217899e055210ac3d709c508362d888b6841739446aa8e4d1ca6390c3b2839683d312cc5d040af83d20d740578482840b355c6ad84b71ab9080e4838b0483ff1394857412f825e420a0fcc70b198a074a0f7c6890a8907a61ae81e9097212ac6db41e99b5212cc7af41d99fae3f343b58fbe83af036c2d4834e83a727342488ff90d21072e30991b4836f0ea476241ad91be166a0cdc66713721ddc2b9409381263d6a03bc04b00ed0636089857082f725341fd896882eb12cc25c8f3f0e523cda0b9c665105219143cc416f859221d41354169883a1ff44008cc319360dd20aec30d1421056e312806a82b3066c035414986ca20120a3cdc7032e3aaa09fc7fb048a478209ac4dd21b1009e01382148263009c2b2412f8bda4532096ca3d025708044ec40c981920842091c667207a23140c0412187820f14511411b8c9223b208bc2910e05032e05280ca821b14648b840e381c62c043da8adc81c71ecc3db8ade81b3000406ac5e914a501b6000806994a6018e2f4806a800301a401b8001062211747ec9087211a20aa000c069211a03540368001006e018c0ba80d880030354034908d088600dc14e800100c601b206ad08700d102e60428c6680d301a4510409f8be601aa041c66710b101a6034839d006e01ac04f84050212066c04180b908621ed40718b4515960ca41df835104e902e615e8ad0813f1014091812d08ba209c00189571ce5020e2028109061a0e741888ff706120f943e480830f6a038c5b68b0305362c6a041cb7916162dbc0868b2080d301a40358a3d0106027c1e5821f05e617bc528409f80d600dc2f7809f1696046c5b7409f81ea04c2041ca3d00d2020c52f87b508a60f2c518812b20ce03545004083825e01a604f806b010617bc03585a313b201ac0348453079600dc230864914a2038c26882f3021226143e78fe911c610242238a01085227bc12183e7075d01a601b806b08c201a452f409f810601ac04f85ef0f6a10c401b8649022e2d4458980e30a3604244bf8981205e22fc45580ad04a9027e01b806b010611845ab80698c92071c2258d7b0df201a4411840b01460a343988dda810700dc0358135100620b405c809f010604fc3ea8121158502e605c891e82432d2422981211dee2d148338b10827f01ac2dd80830fba04d4401882d0f6a3f8c2f787c8826b027c041806b14be00dc07a8d7b025e04c6561811b159504be6bd812b946208d4528409f8106085c2dd87dd00d600dc04f80f5158a35ec5a0823516a104862298864823707a442e815c8107046c03585ef0106200c3e4882d0b460f2c3da8f5907ce04ac5678acb09a20e0c090412b94ba01ac2f780830f6a) (ReplayFast.packedGroup 6 0x11644e907f044622848b280451e8e3c1c7a28e231d1a1c241718053228e3d22022c3451b92011471940578d560e2c14886a90d4e1bdc12d8057113a41fc14980b280af0a441c586a90dee096c149808100ae0252040c39d1b11015e02b8db51f1e012429386c5047e062c810837f04fe3a7a02bc057127a3b74040837f031627cc2ea8d6d01e63a5a13fc5d513e508ee3f38f1e81a70a247b940b380e20c5c0bf890f012b3cc479c807781e6365a00ec09504f61bdc13f86790dea1a0414886f704fe15cc32286ab0d521a94353825b01660df41d3823b003a36cc6e08da31b063644015890f111e1d7c49e82c3075235d200ec0d31e6e3b847b3801d121e068c03b889681a70eb400f80f300923cfc777890f034647fa059c6f505221bdc35586a90d4e096c06980b304770e7c6f140b381660e6c79b8ee11c4a007411d439b803e03cc7158f3f1dde08ee4878891008902ce6d98dc11b46360c6a98d910056243c1cd80b281a71a9c37a868105221bdc13f86a9219e178463d84a30d4a3ba42b986ab04b60edc8a392412152034c8758de31f0e3afc7f1801f0475034e1bc8b7d211243d4669830501a50ede3548f131b221bdc63d82910d561a9c12d801f1e563c3c7678e8b121e224402e43ad9e2e03cc6c843a985ba27221d3c0a9014214b21cfcf8701e63e9a059cda31bbe378c6d98d83009e00ac059439b911e1d7c1cd4077a2ca01da1cac3951ed50e7678880f31e290dd61ba8f6c87370b0c16e9126872b3e340798dc487233aa40cb8dc4871f1ed4364438b8dea297437b832a870b1ed43f8438387060bec1808daa87073d8436b8db886ef0e0c1bb86d7064e36621c1cf311b2e047c7a043779b260bcc799437581e61b5c7c7437181e63a7a1b6c36d05f60c046d9436d9b821b5c7b3417f82fe3e446e480f31edd0da623085e3182e44aa1b2cfab0dae373a1b0c327023e37121afcddd1f4203cc7c04007800e080c68c431780e23e7c0158da682ff05fc7b183011b5d05fe36b817e823b199c057905f062e04720b9c17316e50d767a48da106023cf21aaccd305ed095612a819d032235ba12ac2551c7d0d4e261829709490cde1ee8439065e2aa401b870320760cb613d84f8862f04bc24788350d663b0a0d0c1a11bda13e2185c0f31b450b1e17387f4856b041415a42999e820a5679882fd1e710a266e680f31f29089e0828f8a843314242da41ed8ada01aa068c30b0f52034425740838142039c04180e480030004529418d9b620bec6df418b9ee23e4c0798dca82ff36f417d8dc882270d5c08941738faa2d22093c07b0bb60cda089c5e3076503b6004849481b70f6438182e700ea3662053cdd11f5e0c047cc40858226021201bc311014e00dc50840a7814e01ac188831913de297c312819b21a61e243c780e91086292c17383291c5900de053806b062e0c6401b8a0101b6292c076809701b2049a076c06b0622150442180e90c8a0c644f787890f2a029c41481730cf6294c867875914ea041435480391a9e125403a85ef134900de053806b10520c5c1888319140227bc06d8a4b0a8215ac0748843006e03b409380af0cfa05cc52981051a9e38a41368e12824f01ac2b5864510520c5c18c8097147e19ec0e589290bde230439990da81db01ac07680970bd20552076c39513de01ac10c81cb01d900de188806b0a82210c074856b063227bc0538829062e05cc01b81cb14a6025c4d280ed020a01d410c83951a9d036e14c843500d618f419484eb0e4a036c4df8259015a1f6a06dc7250c7a089c495832c814f01ac4148311063217cc05386570cca199c529817f21a6062c2f689ef13b2284452f89a51086294422c87f9029e07b42bd86391106036c4898a31024e0b84510418b862e28020bfc17f00d617cc4d280a70cca294c333831113b2053c2f6806b0cca294c5258a1114be0a24528417f80d617cc053866514a6199c18883190bda27644d28a1103f601ac31289ef14a226fc2ce825914620b1c0bf40a7831601ac41485ed0be615b418b8311063219ec2f3913d0c5a192452980a7141226ac5038a0f13e215ec0df865f0f660a52053ca5300d619ec32486170ac62694053818d029e07ec4de89b5136e0a262bd8288831b2b2c4eb89cf134e06344e140a780d6117c3eb913f13b6300c4398c7f215a029c4be82e121d604643e48d61034608c42388502831701ac414856d202103b633e91bf01da230206ac2e7031500de01b80d4819f3b047f18e791e0a03c40c880ce869f1d8c381832b020a0b247c5422788663eda042c0850a35070615982c90ee105ae18087290e023bbc369825f1e2d036e32f81c1069e036c1138883110a21a445a854302d50d463548ed0865b02c4392850683170ae4196818b11f90d362f080e286970b2452e41f18c7a07c216fc2df13a10d261a482e7135207f60fe89e086930b9c4e0433b867607f451d433b85be1ecc4de433985fe0bf47b7407b895201ea19bc4a90dd504c62548130866b12a4240432d897e290a039c07314850cae2ac8a42865315445214327896e290a180c4b314850bfe2588a4285fb12b452142fb8956290a179c4bd14850b9e3748a42847319841734237847208da0fcc44503f1075e33181d6824704ec091412184b60482144c66305110a7614e840a85b3136416c4245896e)) (q (ReplayFast.packedGroup 6 0x47c36b8fb0853b3de46d882f31ee10a2617f807f1b9507f63d0852883cb26a40fe89c081b303640f2801b00d619e42f984e10bda26940a18bbd033a30ea0f2c06b01b219e400d85f30bce13842f684df134a079417087dd0512030c5dc4289818606740cb8c3706aa31720f2c9a50c3a105c5de8169034606740fa8c03199a30ec17b836b0bfa0e946a240d980d60364497908d0c2a3fa40f289a500d619e420b87fd0036138426f8bbd032e068c6328ccd026e16f42fe903d208e351206cc06b01b217b400d40d980d6036430a81e51fd200d43fe8951223e2d943e489a521d616b213fc62b032a0aa213dc8b300d5094e74c8f790b823d7a127ce971d3e0bf4753416b82d6292a121c87d00d508fe2f6806a847b1784035423b89fa14046f9423985f635aa0edc1991e8902a605480a120b5075e28685ca82d70acc52e41658e06007481d40d386da034a058c9a5006e02c452e843714a2055e15188ac8163297452587751306212c21b863f140202c42d581da82770f441c7405d9b8217bc02e8f9505e60db47ce870b121600e46fa8eef05e63e74354811702761c0418a8a01055e1e247d0413b85e63e7435486ef02d627ba08bc32b14b901762f78dc100ba15ac08b81d71ecd045e0c7811f003e045c7ce8f3f0e06096c00e903b0df63ea43698f170092471208bc11f022e3e7202ec5ef02763e546e0805d1e7e075c7b3811f02ae3e7202ecdc100d617bc02e8e63027605947ca413b9b820bcc09d836c82cb01ac1dc81d71ece08e408f8f9d003a0a1c3ca827b1dde40ec78b816508fa3ea202ec3b91b8206ac41a8ea51ece0db411c811f003e3e5412d8f9d00ba00743ca885104f640ec3af8f170a4e3ea20eec1a3033e06640ee8dc0847301ac11c8f9d023e370404b85ef05ce08fa11ccf3f00d608e411f85ef217e00dc38142399e7e1c0c3ca80370f123e547d084fd07aa28ca0eece63034e3a920ebc1dd03ae3e720eec10d0e6a1c2c7778df51f420abc500887d03ba00cc01e8dc11cc609b40e889a905920c5452e41dd892215ac1a541d7821a1cd43858eef1bea3e841578a0106b21e547d18703036f0c1c16741ad949226f405889fe80ef016c03b41a18af606b20b4c12d134904ee8508f9c82433cfc1858f3681bf0c5405940d58be62692068c065015d030685b801d1da102de2f181a0810f01ac12c80ad080a04f45258a510c6e021c414882714ba297c177871f0f660dba043c06b211a26945258087080a04f4528863709d605644ec864905c228c40a680b71a5e153c2f381d70ae60c4450840b794a6061c3ee80c318b608e2043c087006e0b3a043c74d00d6101409e8649038e10e41868311053a1174512835b14a227bc1848a65060a292c035908d134a0f6452e8259015a101408480b700d60964324843915320294175827d19821d1c202813d0252179c2c480c107ba021c0618004818319240e3843908ee05a483a40bf840228f205bc2b3016d02f63d989d6816f01d406a40b380d601b40598feb02b2194c05b8fe90e5a084c05e8249063502de0598667080e07dc60180b701821cdc04180de816f02cc05b856b01bd02de22180b321da101c33381f501fa04847f58159017e1de2059c06d00d602dc2218213023604a40ac81391146037c06880b30635037e0ac829e81770e0c1ca40b7816601ac07d80b70c9226940ac81b7108a018453280bb03ba04ec11d83f9016601ac324823d02b217b418d87c904860bc406f89b101c508ee03580b302b2137c19287930ef104ee0db813b00d602cc0ac909b215e1de20dbc0b300d60564127831a827702cc03580fb016e19244d2815900c2299405d81dd1cfa06dc09d83f91b26067472541b7934a056412140fb8c92199c07d413b80d602dc23c813b02b20fe41bb413b80d602dc0ac867907f2368c08f8f52817701ac05b8649016608f43338159042640bc07b840701fa02ec0908123036e04ec18d832505e21e542b581ed1d02177411d851d047f279c15c89e484770fe46c98f2f00fe3cca0dbc213081e101c333864901ee40bc0e4818104d6259a091c67900d5048684785a7024502ee035902f01fa084c20384090cce192407b9045016e02cc0ac877901ba0ab405d8121228a02ba090c31b05e2428c1fc83ae817f14a43c68324817706242f085e70ba643ac0bf40b7816e016c1298aa3205d02de33391af03ea01642038bfa816701ac11f844710a627bc0ac8feb00da2694090887d017602fc3248fe90302105c209866701661e1c1fb82cb016e01d441a8da30f2e1e4c1bb40b790a605641fb823b024207240f685e7016e1de406181970f263a440db89b0847f05643c3832284771f7486a87050bce286c4d840b782b2179c1fb87dd01863682059c69f04a607ca040c53b015d01de04885e10a65015e3228398809f1c0c00e86fa808b3e0c7d180f31bbd007613d801c80570dd46e3401d8d560e2c00e807105221aa435286a70dea1bdc340825b008a3d0c7b58fb51e3600ac487888f0ebe015c8ee837d1c5e40dc02740578716007435280450d521bdc1498394808b1bd481b804480a73cc479c829300ed0116355838b003a01c414886a90d4e1bdc340868f04b6015c8ee837d18f60c5c0228053009e388c71880b71c0d014e7838f1d228e08ea027c04f1b8e3d1429391471f79) (q (ReplayFast.packedGroup 6 0xe34388889d113e41fc8a5822323c2058c19e8e6701de037217ac017051e081407685af1f6a0b568a3857e81db1284076849e852b018c1888383094203b634080ec851f269418880630bc9081615683450a12081406c85c90023128424f80112069086e1798f6b02463e020f4c1e91eea36ac03f8f6083d307a408f82fd1b71064674d81971b5501f626d807c8083017c0198040821b043417f83271cad043672f82fb1cb503f61fc85dd0436393c17f8e4c812303f404880cf03b60c9c17f8f64819f024407e81231f120bf47d44091851e03f48ba80911f4a468c3f58f3c81230a3c04880fd05fe033c8d18f48819f00cc0cc90131d59024614791750066063c1568123012e404c12d80cf031e00cc0488011021a259c62a8e7903223b02067c123068a162c2d8801b1a86033c35b8088851f03f41478289851236fc1798f92851f048c7d4812300fe379207ec18f1f360a3c6e980f306023de47d882ad032e06747598e71041a16c401e80fd021a259a147cf9b031e0a54759809703320a3c7a84295852a3ec417d8f790066404a14ac1231fa50136285804c831b3e247d480f31bc9062e0c5818d0dae0c047b2428b9f4a0a247e742439f3a0bcc6e0424186160a8c8b8422182460d7a102c30b068a168406c41e99f2e03cc6e741c38246023a0dbc6d1009d023e0478f9d1ece047c6e0408f811e0bf403f8db280bb041402e41538a9a048206cc62b0153103c06c408f9baa03cc7bd40539d3a0bec75740418c1a0d4a009c0132266010400990130f1a05ac8728123015e1a9481d804f0e06062c239880f02fe02bc14887e700a501063c680130246010417b874708e6013c80a816b011e02bc41a8ec9062211d44d282f5062602a2047c1af0626025a020c78d0026048c0208063062206bc764816b011e02bc352903b04d6062a047c3111d9206bc03191d31bda09ac14e4041851626943c68013024605ac0208303007600d40389133015e1a9481d80c10a6a013c381818b00560a9c12186b908e6096c407817f060e1a843ce82210482223c41c874f14b9010614589a500121e3400983550566048c00d81b7011e01040a980af06ee174c0cf81e882a7006c1598355134a0b540058ec90b420cea047d0710ade1d1a020c9a505aa00240968205011e010476486af0b4208f4315853303861c3c23187450e820b0422b408f8012003409780af202a174c634808f0386118c0a9420585a603320dbc78d0516269406085350e061e340b58123036e0812145c78d0516004c899802f0e7a26943c68123234605ac17a8295033e0ca217ace65033e3d02166c207137d004e3c6801284d70004061826986de0b6a12ec0c31f0a3f3c1938fc0812b0254128c251064e0bec7cc42519ec60bfc7bb4195865239920a3c2ff1d3103a61ad826b0f3502567d783391f21004e00983550566048c00d816b028e03a40ca86a5207614d4027870308e6203c128818b02fe1f9c148809484430c5c110807084a343941838c7e832b065405789a506223b22074c14702d6004c1aa81230e7a0a2c12887470e560bdc07482f503ea0b6a128c73d0026051c1458059243605ac1aa82b3024615bc07482f505e20b3418491a3060e07d412e81e481d303a42e1806306de030c3ee81db9f263ec417e8f70828f048c009816b028e26940318a5303b6089e1a5822683b7051c4d2806314a60d540f9816b0026048c352903b0a6a1c0c12883071085051e0b5812306c6030429a8703060e0b3c0a38eab04d2076a1b1c18f06aa07cc00982b30246006c0ca809706c60f04169824287830c4c09643638e8e387417b90450259065605788351d92439485d85a100160cea009c3550566006c0328013093e12843438473001e13cc17b881507820b6c0e381951fd1004e00d82b306aa019411e8063134a004c007805f224a13040e38cd32175004e03183550566006c251868708e6023c00982f7084204b2032c1c906da07d4032807908ca0d8c26043c185ee17e41dcc06d05b50ca672e82fd1cb107561948a4a825b04b40ea434980020b6a161c69d1da60abc44788930ebe254c161875123d50cfe31c880485c73c8471b82e31f85031e1a480370695029606380cd014a0ee20e6c2a3039a40b219dd1250c550b6e16d89d8817b0cec05e82de81530b2419f406b815201aa02ec05d00d5015e02b806a86a70d4c03540fb81f601aa1dfcee900d501de03b806a823b047403540d581aa01aa1a6c34d00d50ef646a806a85570aac03542d985b201aa158c2b100d50eee460806a877346fc0354297852e01aa13cc27900d5066e0cd806a825f04bc03543b7914601aa0e5c1cb00d5046e08d806a81f303e403543ad914a01aa1d4c9b900d50e9e3c3806a81eb03d403543a590a601aa1cfc77900d50e763bd806a849309240354181830201aa1cdc40500d50e5689f806a8007000c035438fa2c201aa1c5c7d700d50e0e920806a86fb3fdc0354213842601aa12cc25900d50dd625a806a86df168c035436da35e01aa1add02f00d507de0fb806a86b3199403543558ce601aa1a2c67100d50c462f7806a8617190c0354305904601aa17bc82700d50bae2b3806a859719ec03542b38cee01aa156c67500d50aa6324806a85471914035429f80d6191436691e31fce1d6a14ec29d053e372c1938dd2853f) (ReplayFast.packedGroup 6 0xea412c80fd041a0de2033c2b30042174c031801b034a471c03a91570392172c033811988ea0e02033c0b3007a0d6403380ab075200dc07ec7c921d60d2c05340ab823203f2033c1c9007a1c2c82f83790d3612342878441032a006410a80dd02da0c6c10582bd033a0bc4116898c8043057c0d291c700ea1c2c23c8067004213a4055919d23b20d6c2fc8295036204720cac3a908be10e4199416d8f020c9418f82f9071504763d68a53023a0a0464189b113ce26a44ef8105037e18ec3ea8cf7034104763ee821f05123f2c7d885371f3502ae03a85f900ce00840e5815f034a471c03a870b036206ac1bc80ab0922273424a81fd0d02071408e40ab80ea069438581ab03620de403380210396471c00488c701560a5408e89b11d8a059e17882bc823b04743ee8194823b000c47b8305064902ae0e5870b0bca123c34089f304ae26c4101819505120c140b58fb080cf06948e3807503060a8c2f28491091e20ec0048533118e1a1434081b1023a1f7c12b85a50329008600d815f034a01d403380210a6602aa033cff9118e0724049907c8043069400d81b1004206ac00091c700ea1c2c1bc806700061f7410181e50392024c0b681670c5640e41ae828903ce3f3c1a38e7080cf06c403a81a50e1606ac1bc801b0042471c033868113e640540ca4067803612540068009118e0724049862b05d240e40ca4021a38e01d438580211362019c12b86890d0243cc24a862b0126231a0afc1a5238e01d43858241007223cc8b887910a221254342868121e6405400d81c302be147c049835513e6061c1df81b103560de40ca81c58fa626c20cac0e304060a2a0afc075238e1c2c0e4841b038e1034901818703a6057c03381b11362038c0ca41c380ea1c2c03185cb0392106c0e3840d05a2480c0e9837b00ce0fd4116834d032b031c68a410d821a06520d2d0a7226602ba0c9c36f0405058e11c8d68829f433c2cb829c80eb0c4403a89a48297070c05740db8316048c0c6407582c60c4411f8097047a27bc03a82e7029e26fc10381fb147a27640cd8a5f0c82052c0c9811114420ac438180db0fba374a0c9c311047e025c11e8d5d233e358a0a5c395029627bc1ec823f00ea08f45298109034a21e448482b4829f27bc1ec823f05ce01d411e8a5302c602cc49789d9144208040a78a3d073604242d981a5000621ec52f89730709058e188823f047a058c52989ef134a064c059892f13b228841ec8201029e28f41cd81090b660694001887b14be25cc3da82c6832726fc1038a3d047a064411f83110336294c4f7821f012e297c320803701b70b9c06d83dd027628820c8c9bf03f627620b1c9a500ea27ba065c30b038e3bd42b7862b0072032a076c163048603b41808dd482c73ecc7ca807f1b9903b617f824281bb365c6ca82ff1b3102ee14c80bb05f60c9c79d40bb9e660bfc79740738c560cc4206837a803301cc00c8017017603b485082a3121600e453a82cb00d3005c0398019017603b44858039007a03740348793022d01a61ad8f8d1bee399c0e8819d1312041403440ed81da040611e80ef820a294a076c0dd00e6006400b80bb23560c44730819d1349037600c8017017601cc6dc8dc51bba0d4429b8dd680e7005c00c80731b72371417f8dce80e701cc17983011f2d01ce7d5807f1f19005e00c801700e603740f480ed020203bc4d2410181da03844d2806314a604141a58f96804702a41568345106a00f42d885190a12022406c868500460404031858881db0ab41a28017031e067407688350b621464284802301b104fe07080ef855a0d140318311091e1244342868300160034279858901b103b6736807f1cc1037600c82210d52005c1a282ad01ba063c031831105b20384284804f03de036206ec4d523560d6c091807301ba39d40e890ee81bb13540918e0080e7048c6ee4071855a0d14248848f00161a14341838909e60362011c03d0202259c84240198032008c03881231bba047c0918fc680e3008c00c836106c9008e36880230f26013a011c0230da21e540274023a19e08f41ac85bb18f641dc83586d100320b2c8a38383055200146698ddd0dae3c6c7548e67071a04fc12d825f0e021aac03840198322008c0b180dd20d603bc0c98f210092006412d80730db209943858623222e08f47368dfb093e48c403c8ef30b2e1ae47588e3705c600141c680f1013a3b6a00cd06b1e42005c14a9133228e3ac4002838d0e22227444f907f229603b42dd83590b9208f48f0851f0e1639b46fd8efd10aa006434786810446128c19e895081db451c002906b1e4244cc75887111142459407685b10ff639b20c9c04701df008c077419180460644077cf75219e31ec077419189260a5c00484a30d0208f424741639a1e336435481c481df018c0c889a481bb008c6d58dcf008f1aa48679077001208f424a4023808e36ac06e85d3004620d412a828e8047037411e870b1afe1a5c2e98d6f0ba200142e48359175e1b8c00b851f1a8e41ac0118d8d0db21c4444e907f04460cf43f28dd9233a0b1206ec0ed0b5e0b546ec404785e6086c02380dd0926005c10280ed0b62399c0c991331d51037602382f3002e174c06e82050721037641a8254808f0bcc00b828f040a0a5417a85bb047a17442e9870b000a3aa40388f9f20d6011c34b826d1e36)))) (q (q (ReplayFast.packedGroup 6 0xe0c1ca80c71d4e09dc7d840778612003404f857302d601543a380cd04fa37da038c409184501be1b787dc80a3116c1d78409041d00e619681ea80470aa40e38023007209ec2b781e100a207da00ac573001f03840f68015149601bc09180950f2a1e3c00c808f06820efc0388075062a003a038c12303da1e5404a801500de023c03e80930392038400685f9091e01c48c0870503ea01f4232836d18fe118c04a81ed001a03844d28093019e030c11e85df0922188403b4095855a02a403e809303da020e899806480ef00340f685f9055a02a403b801500de01f404981c9134a03642e584c106da31fc0cb819d210a06ac0d0407780ee01f40ac81ed001a269400a806f0246020c16b809502b20db415d913308c6026204ac07700fa05640f6800d01c2269400a82d70106048c054806f014a03ec8998094814b05641548093001a0e741de806501330fcc090407780fa0aa407081ed001a24bc08d81290272259c2fc8077014d005603e80150166026418780f88133026403e8015016602941878c7e814b0264006807d002a02a404981c901c20294053c0fb01be01f2052c2a900c204dc074896e813300340f6807d002a00bc0ac82a901260af41b680f7057603e42318035024601dc2fc813d07e615346d1407781520aa40e4817d03ad00be13c802f034e448c1b6401583da00343c780370f2e026404b91a1050a0c3c2e1807d012600344d281ed055a07cc15d81f7034e1044231905306e601dc00a40998f2e00dc03e878f001a03844d281ed01520ab404c91810afa368c1fb8283062a360c06686b1140102665258019001a17e403a830f062a03345008725013206b46a440998126072482983bf080e07dc61e846e812b1e54047408381c207b41d680a9068a20d42d080ca80fb00344d289d9006e02fa03cc5391c1101ce00689a4802b0b5c118401182fe242c053801100fe0bfc6e440119b7a0bcc7c8400f94021c9452f400d802a02ac00a809f0622018c03e80370106003c008870b0922123c41d90a500160034342868309e61624135824b00ce0d1415680a9027e01cc8758d3a8023027c0a5400f80c6000404f831122660e0c14a84a10b2e01e40088687001e0db413584f314960b7c0a782b9068a0ab466f80d88107018c04f831103060c143bf8083015e09ac0a74083860a027c18881830efe1ff40318001068a020c899859700ca0a6c1358a4b05be0ae466f4083860a027c18881830efe027c047407d806e018c135809f219e063c16c801503a6027c06d401580c6005410b831101c201f41a28123006e294c0d78001013e020c0fa8a4b05be0ae40828f668107018c0ee84070106005418882ad024606e40da81af013e025404c90530f2a104c2038037014a0d0c18a803104e62ea41d9836d08cd0296203841106360a141b987c9074502663c78014812b11940e1408380c600540708001013e09d4064401580c6085c04a8311006605d40e580bd06aa0acc01b81af07720dbc04d836d1b0a01640418399002902560e281cb017a025404c8063037200dc0d7809f014a1e14294802d23260ecc041836d0691020e02c8082814b294c13581128133027c01b806300020c441ab87dd04960dbc86d81d0812b072c0e281b9006e06d40318001013e0c4404c83570fba092c1b790db0129026605e81cb038a018c0dc8037062209ac7a4809922ea04d40f24099813e018c0dc803704d60c440008217035e3ab40da8e6b01e23d2427a818f1ee2076c04c87851f8214a4636915b062a00b405240bd8396071403181b9006e027c18880bd021a07541da816118da09ac7a481e58f563ec20eac31100fa018c04f826b03fe076a086c0bd062201f40e581c500c606e401b81b50002027c1ab87dd04960dbc04ad05503fe043405d809505be1fac2cc8f68817b0c4403e81cb038a00dc0318001013e02f41ab87dd04960dbc0e8d05503fe074205ec311013e018c0e5878d038a06e401b8a53035e000405e826b00fa07fc089c11305fe0bec12941139eca0c9c7cd40bd80fa0ed4089816118da097452580c3017a00141b690050475072e0e58037013e0ee404982cb054607520eec03703a7000413487dc83a302f412841cb813e018c5298217020a3e520e2c30503060b2c04981c380c600dc1a440ab80c602ac07081c3029f027c0318295029d070e03681c3006e0b6a0e1c063013e0384151809306de0b2c3ee879300cd06fe525855514b906ae0d580f300fe396a0d5cd5d05fa355a0d2c14312a202cc89441a19d4235ac08f8e94833f0b44011419583ba3cfa0bcceaf064e3ad20a3c09307b503f6127814701fa3a520b6c19f0219058e0198178807300e401e835a82bf057c74b83711ad9057e0b183010dae3a52029c0531d49051e19382fb1d41047628480d881fb051c12740e5859e3aea06ec0dd01ca3ce41798f3a81cb01fc1808f40815700dc1354021a26604745298021060a02aa02bc05720021242055c34f14b900860108119036201d40d291330156471c38589ef13620eac033826b006e0a3407e4057a002444c07289cd00ad04760d29133238e03b208cc0750bf102ae0d585f880cf0a247d88dd306023e6a010c1a5238e00842e980ed0042174c031835902be069403a870b0566019c7fc811912de08341bc80ab006e06948e380750e16) (q (ReplayFast.packedGroup 6 0x19475a86950a9e05e423c84f5026224348288335005239042a7802d00cf382c29c84cf1d4900b601680590142335c12480e680cb153c0bc8eb51aea012400f84f5216a39ec09840499aea007c36b84790a9e292c27e8eb9036606fc3b180651d6a02bc34a8a731d161b041338049024d019626687731d4a14dc75e4041800e153c03280411d3a460c0bc40658a9e3a9402982ff0bf63ad201ec00709b6269426c8eb509863a942698eaf047e001c6ba8237034600f474980650546122429c82cb1c16024c033808121c60502033ceaf14ea3ae43b583971d0e0d9c0624065825e125c74386af072e1dac75c40519aea3184263811f1d3a01441028237051d014600384c7033e047c74e402b8bae4182011c0070056008c4d2402b82b2006c1ac82a9008a001c017823d024620b41fe80f5015e0304032815f134a0b3c0cb802b00a236ea032d045237a0aa40e387e30b9501162e980648047006c8c0818f005e0d64154839f00460114041808e808b0e7c2b98159031e00bc05981b72152011416784c90522054a031c1c70a32084c1ad84430432041a02ecef5038e147c065405b80b6048c529808f2346001c09189a5020a065202dc0af00ba016c07e806300ad017600380af24322694057816d00b9018e0cc805da34602ea02bc0071349014617d8dac807304ac4d2402785d6025a010c06b1fe10066003811880131a5c48240078032001c04f806300020024013812304d600e41b787dd2266019a004c009068a014404f800d009e1a240c18703003a0c4403782e5003243cc36990a90002006c2b983a1039a00840e48415083e40941c3400980de027c006804f0da605948548051030600640d8831100c6000402e82cb0892242c04983210012231c02b846101ad01be000806304d6027c006812300c605940db8a5314ba0cac0828f9280bb003404f81b702ca0004031800704d6062a028c001001a20b4013c00d00de027c2b9809f00a201bc003802680a301bc000806300a20064003809f06220034381804f02ca007434486d300ba09ac0c6405d868a0ab4485805d00124802037c00100de0a8c1658093077101be0288007013e0c4403790a101a501be0288007013e03b2028c019013e44ca00cc00100da00640e482da80330004031826b013e003400c804f0d1206dc381801d02ca001c1888051055a048c1a28573031a01762a2811c80a30004031826b013e003400c81b70e060594003818b23560a440dd40198032001c04f80268033018c028800100c6027c003826b003101460378038800f06bc00340278246018c529805d000200341a5859704d63f4a003c09f00c60554003812314a607fc0134007800e00e4049809a807300041dc4027801a045c1134007800200341918063042e018c0468a53020a0004006834b04d63ea40b28f9c8003029404c8027000e000404f8311001a01dc02790a900721b4c63690eb00a2048c04a82cf1f7501de03b8123014d01de0528077000e000400680950eba0b3c7d687e91e89029e04c8311004e0b8487587c9000200343ae82cf1fbd029604c8027000e000404f831100c6003440981650496415404a82cf014a048c17090eb1fbd02967d68f450fd63eea04cc0630186018c3ee80778002003404a80718eba01c2002c74704fa0012038c2cf1f7a048c7f040278002027c031800d06fa030c038802700ed01c617b8007087e11dc20a837d00c61f74038815b0006060c04f8311001a013c38186890d0e1b448bf8313050e0a4c11581f906e6062c0928589004101de17b8001001a1d741678fcc804f0bdc01387dd0eba0b3c7f04027859205ca003c001013e0c44031800d07d60fbc1f2870308ea11b4238831f004e060c0ad82c1044a0d2c003402787d60c44006800107de027c3e487030eba0b3c1a590eb1f9100660a780668003018c00080a508ba0b7404f831100c6003400c818305ee0df4001815b087e0c247ec815d0fba45fc23b8375043a06e43d183830696001c01080c300cd00861a2850b01b1001e3ee80068033029422e82dd013e0c44031800d00ee13d4010812306123f643e4815d01320dbc1f2807106d230ac00c8211036a009a04cc2dd0042048c0ae831108ba3f643e4830900ee13d4052809f01320e5405381b5147e009e81390eb013e11a4006818f069637f473780271c71029e18887c9013e018c00680190706451c5398681045e43ac1a5826f04063f3a00cc7c9054602a431085b7014e146439a801921d60d2c77f8dfd055e2802053c7c921d6029a054c34502461f2487580a90546029c284862b1776345403f8cf2814f0d2c7cc8f7701e6374204cc02102460c3404f9133035e0c4422e8fd90f92018c052800d0fba026405380c3018e43ac7e740a783620c340d7845d1fb20c24052806302ce029c0b78192814f0c443e480a71ea23f3c7928dd304c6038a053c09f059102663ee87c902e6091c7e78de100fe3e92010c021012b003404f811680430b740ae8095014a027c1888063004202643e887c8813302541b7809f003602941888099087204cc0d44099818e43ac7d740958622018c04a809921d61f740618fc0814b0b7404f800d02ba1c0a04cc09500c6027c00683eb061a1c0c01083950fba031c7d78fb10fce3d0204ac0630fba294c04f8311001a31b41868ffb0042) (ReplayFast.packedGroup 6 0x222450840098016003400c84690546007c00780111fd6005c00482eb059600544164017801a005a008c0070041003e00c8057040e26fc00c8469047e006c02b823d003e001c4978011001e00bc1eb87dd01860fcc6d08f5b1e6a048c36b8f48803f276400c80070402269200cc01f147a003400c9181036600044d2845b14ba08f4528802905c210e419783dd05ee00b4091823314be0f643d9863913de0c34189815d054a280415b80ad077500a60058a510002269451083d100610066005802914be0bdc21f83a9163a0bac00c402994a600044d2802b14a200a44df839b1fd6042405c8a008057003452e8001134a08fc164802b137e190409d8a21016e10e419783dd066e2a2c02d402b801a297411f82c91fd624bc500858f1441007e51e8001146226941e4803307160e540cd845f02b2018452f89bf0056294c061853312fa06240148ee30302040c52887ad0f6a08fc510801f003100ae019819b14be00044d28a31079206cc11e802b14a100ce0058001134a28c41e48005036608f452880318056297c15581908057003452e82c9005500b600682f714be06cc52e82c9047a2944015c7b30c7213b40a489bf0e423fac500400581860012014c4370109009e0c180a2804b01b4334401d85ee022a009c9d908a628f2008c00b038e118c6018147057605dc40580e8801f002c2d085b100b900360088a31001a007418c81690016007418c8025001e00340e484632302300c0fa82bb14a605dc4d28a3d00520b2c01383bd076e0e945008a21081e108c528823f01d200bc4058a4b0e4a004a013c00d134a007418c8234804b009452f4011806e00344d28a3d07860dfc006801114a605443ea8207137e00ac01385f880571f74006823f125e03bc1f98f3d24623a42014c2a9059900460128a5f147a0b3411e8a510016003c15481b3003608f451e83c306fe00343d9817109a20804510897f13b2046c4238045005e04e43fa80110dc60ec406e402781aa0544012844f14a205ec52f40258016003c0c183050595008e1f183130e8e3d52005c0230016024c0c8802d06b2008c018839b04b200d421e802908b6009c52e80250002024c30f861d0c36183c1aa8e7305c20d1403a81a5129e05144a890e301fe0afc18f82a1049606f4015808103b100c6011843d005a00a41aa8b1c804b008c00580930322008c1cd8259006a10f43ae845d005a00041ac861d20f600a4186802505da1d0c03a8144805b0d64529402980460d64049821f0009009e01b8022804b008c22d800106b2024c30f853110b60cbc21c83dd09f2173c13888d28047024c1ac8349004602fc4d2402381262762010c2cd1349007e21c81e28013001c2fc4005800a002c1048a52800b00040c387dd006e008400f8309000a0bdc004401f803e0022010c75d01c9007e00584751d22068c0918d731d5a07fc10b8ea30122136c01080788027004c034401d806e01f403980b30469005e0d98022802b03d4190400b80022692004c0251d5e003c00482eb00163ad400a81b71d4900560058eb5004a3abc00482eb09ea003c6308c65002a35d401680f304b6007474e834509aa24c428b90a9011237a436980171d7a00fc74582c31d0d0056003800b1d6a0094757800905d6460a005c0251d5e00241758c6118ca001c1a2800b1d4a0bf403f8e9d1aea45d4019851700c6022429e8163004e3afc1df812d0d6e43ac1f490f48017001c0128eaf00120bac27a8c6118ca0144265805f20d6077c0aa8ebd17e23a2c0058031071e37a4743804d04c23ae2004c0251d5e00540148eb5001e31846328007047e0d1415684e1134a35d411b81a31d260024743836700762d8c13f84f3224a1c4c0758eb9077e3af475f8765048d00260218007134a0094757801509c208dc6ba803d1d3a08fc0148eb5001e09b40048b63003e06141538a671bd2411476989ca803f0094757801509c235d40148eb504da131c752804b007a3a7400f8040801300540128eaf09c235d40148eb504da06cc5298007134a068c7498237007a3a746318c5f067a0dac0048ebf112e1f948408583113613ac32f858d2032164c9154043800e26940128eaf002a13846ba81a31d26131c752804b007a3a7400f8237047e00a475a8143067a0d9c743826d00120106448807a802b009400a8eae805b00948d88eae80530094757800f09be15ca012c0251d3a00a401686a900823a941808d750202436a020c02d005200940238e9c805b00a40128e9d1d6a0bcc17f8d751d4a45d41ab8ebf0fca3b02014c025007a3a72012c029004a11e42a786d700a626cc6ba4029804a133475285371d7a00a423c854f0a72382c3be82f9053d00a6024802509ca01040244025804a01242a78179099e00940248eb51d4a001c35f81bf0ec600a429b85391bd23af4705831d04b60be44394025804a00b401440258a9e05e40d984f51d6a11e46f483bb004a3b7c12284f111ce23ac3b488631d7a001c11f806500860164705809d016a20dc03381cf19a63902033c10b021e267202cc05901a101964a08ea50a72380c705402d9d6a1da475e876b1d72153c0bc82d3036600b484b894117d63a9429c8e0a805b153c0bc84790a9e0e7c75a876b1d721d8c3b48ebd0e1a335c7058539220a3a92014c54f02f211e4032802900ce40141cf8cd68053))) (q (ReplayFast.packedGroup 4 0xbdc52f80010012001404380b1137d0016006800700060bdc52f80091496297438f8a510f660cfc4bf88470002269451087c907a205c447c8a31004627ba001c00d000e00240078a5f02b6000c21f86ad000a116c1708b1d13de01d400e83750f960b04013400580160034003800f14be066c4ec800900022694518814d000a2974001815b14960ea411e824d0366294416482b9002245fc0fd804f137e009474c40118012001c00089a5010e0642007c00d14ba0024525800f146200444df877512fe211c0038001016226941e4823f047a0b2406187f280230024525863d000e0e6c04381090ec22882007c00d0012292c52e871f001e29443d9833f1302240c0038001134a0bbc0568259137e015421b8156801f003452e8009000e292c00789bf0eea26044ae823f001a29740048a4b0e3e0702007c43d163a01d2003ca3d001a11a40048a4b14ba001c4d28011002e003c1c9801512fe100400988bf14a228c41038115137e0edc5104017802e297c006823f14ba0024525871f0726256c0e040179006003a00ac00d0012001c4d283d714ba07c45254011801a002400389a5089e0f5c52e8a4b03e2003e00380390042003c50083a7077a005c06187dd001a00240df8070801f008452f800d0012292c52e8723134a0f5c82280f5015a) (q (ReplayFast.packedGroup 2 0xbdc52f863d14ba1c7c0028a210f6a20344c08903000226fc12c80ad04510006006800700060bdc52f800514421ed40048a4b0c7a297438f880d12fe211c00089a5022214ac500831311f227ba002c00500ea003452e800700060bdc52f80091496021c4df8775130222ac1868a11109e1aea002c0070006) (ReplayFast.packedGroup 0 0x1a002452580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36959 : (runProg 6 (evenMask 217) (s36959,get4 s36959 0) p36959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h63 h64 h72 h80 h88 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s36959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3151 93) 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1473 29),Z6148,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R Z7030 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3460,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1025,Z4980,Z1025,Z1025⟩,⟨(R Z1735 u33 33),Z6380,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2506 113),Z7312,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3674,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1192,Z5401,Z1192,Z1192⟩,⟨Z1940,Z6610,Z1940,Z1940⟩,⟨(R Z2678 u124 124),(R Z7556 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z558,Z3877,Z558,Z558⟩,⟨Z1362,(R Z5950 u64 64),Z1362,Z1362⟩,⟨(R u109 Z2115 109),Z6803,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2875 88),(R Z7762 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3209,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z906 u17 17),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1497 93),Z6196,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z7101,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6428,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),Z7364,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z485,Z3722,Z485,Z485⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5508 u63 63) u127 127),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1969,Z6676,Z1969,Z1969⟩,⟨Z2749,Z7618,Z2749,Z2749⟩⟩,⟨⟨Z579,(R (R Z4747 u8 8) u72 72),Z579,Z579⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R u108 Z2164 108),Z6837,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2921 113),(R Z7790 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z87,Z3325,Z87,Z87⟩,⟨(R Z962 u17 17),(R (R Z4864 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1531 93),Z6244,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),(R Z7187 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z291,Z3570,Z291,Z291⟩,⟨(R u88 Z1125 88),Z5243,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1845,Z6514,Z1845,Z1845⟩,⟨(R u49 Z2579 49),(R Z7397 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z507,Z3767,Z507,Z507⟩,⟨Z1315,(R (R Z5662 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u39 Z1990 39),(R Z6708 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2781,Z7706,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4768 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1419,Z6036,Z1419,Z1419⟩,⟨Z2209,(R Z6855 u64 64),Z2209,Z2209⟩,⟨Z2990,Z7815,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,Z4911,Z993,Z993⟩,⟨(R u93 Z1590 93),(R Z6290 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),Z7260,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z343,Z3618,Z343,Z343⟩,⟨Z1165,Z5352,Z1165,Z1165⟩,⟨(R u108 Z1862 108),Z6564,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2626,(R Z7530 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z534,Z3831,Z534,Z534⟩,⟨Z1344,Z5800,Z1344,Z1344⟩,⟨Z2044,Z6761,Z2044,Z2044⟩,⟨(R (R Z2839 u103 103) u127 127),Z7736,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4788 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1442,Z6096,Z1442,Z1442⟩,⟨(R u108 Z2269 108),Z6881,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7851 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3181 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z790 16),(R (R Z4819 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1485 93),Z6155,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z7066,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z182,Z3467,Z182,Z182⟩,⟨Z1029,Z4992,Z1029,Z1029⟩,⟨Z1750,Z6392,Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z7323,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3684,Z459,Z459⟩,⟨(R u88 Z1229 88),(R (R Z5414 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1951,Z6624,Z1951,Z1951⟩,⟨(R u49 Z2682 49),Z7582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z562,(R (R Z4733 u8 8) u72 72),Z562,Z562⟩,⟨Z1370,Z5960,Z1370,Z1370⟩,⟨(R Z2133 u97 97),Z6810,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u88 Z2879 88),(R Z7768 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3310,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R (R Z4843 u8 8) u72 72),Z924,Z924⟩,⟨(R u29 Z1502 29),Z6204,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z7139,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3530,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z5158,Z1101,Z1101⟩,⟨Z1818,Z6440,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z7372,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z491,Z3737,Z491,Z491⟩,⟨(R u29 Z1255 29),Z5567,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6681,Z1973,Z1973⟩,⟨Z2756,Z7625,Z2756,Z2756⟩⟩,⟨⟨Z594,(R (R Z4752 u8 8) u72 72),Z594,Z594⟩,⟨Z1403,Z6006,Z1403,Z1403⟩,⟨(R u108 Z2173 108),Z6842,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2934 113),(R Z7796 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z972,(R (R Z4874 u8 8) u72 72),Z972,Z972⟩,⟨(R u93 Z1535 93),Z6258,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z7209,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3579,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1132 88),Z5294,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1850,Z6524,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z7495,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z511,Z3794,Z511,Z511⟩,⟨Z1324,(R (R Z5704 u63 63) u127 127),Z1324,Z1324⟩,⟨(R u39 Z1996 39),(R Z6730 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2785,Z7710,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4772 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1423 60),Z6060,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2217 108),Z6860,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2995 u124 124),Z7837,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,Z4935,Z1003,Z1003⟩,⟨Z1606,Z6358,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z7268,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3633,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u88 Z1175 88),Z5359,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R u60 Z2648 60),Z7535,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z541,Z3858,Z541,Z541⟩,⟨Z1348,(R (R Z5846 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2068,Z6769,Z2068,Z2068⟩,⟨Z2846,Z7742,Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z4794 u8 8) u72 72),Z724,Z724⟩,⟨Z1450,Z6114,Z1450,Z1450⟩,⟨(R u108 Z2275 108),(R Z6931 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1489 93),(R Z6167 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z7085,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3489,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1033 88),Z5017,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1760 u97 97),Z6406,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2523 49),Z7351,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3707,Z471,Z471⟩,⟨(R u88 Z1236 88),(R (R Z5453 u63 63) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1957,Z6658,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z7589,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4737 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1384,Z5968,Z1384,Z1384⟩,⟨Z2146,(R Z6817 u64 64),Z2146,Z2146⟩,⟨Z2883,Z7773,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3314 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u81 81),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1507 29),Z6216,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z7148,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z267,Z3536,Z267,Z267⟩,⟨(R Z1116 u24 24),Z5196,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1824,Z6494,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z7383,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨(R u93 Z1286 93),Z5601,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1978 39),(R Z6688 u64 64),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2771,Z7689,Z2771,Z2771⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4757 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1409,Z6014,Z1409,Z1409⟩,⟨(R u108 Z2177 108),Z6846,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z2949 60),Z7806,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u81 81),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1555 29),Z6272,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z7242,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3594,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1136 88),(R (R Z5312 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7513,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z522,Z3811,Z522,Z522⟩,⟨Z1330,(R (R Z5737 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u39 Z2031 39),Z6742,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2797 39),Z7721,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4777 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u60 Z1429 60),Z6068,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2223 108),Z6871,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u60 Z3002 60),(R Z7841 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨Z155,Z3418,Z155,Z155⟩,⟨(R u88 Z1016 88),Z4943,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1643 88),Z6366,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2466 108),Z7281,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1180 88),Z5375,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2664,Z7540,Z2664,Z2664⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨Z1353,(R (R Z5856 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),Z6775,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7746,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4799 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1461 u124 124),Z6126,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u108 Z2283 108),(R Z6970 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R u60 (R Z3076 u44 44) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3205,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,(R (R Z4831 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1493 93),Z6182,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z7091,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3496,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1044 29),Z5057,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z7356,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z480,Z3715,Z480,Z480⟩,⟨(R u88 Z1245 88),Z5476,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1963,Z6666,Z1963,Z1963⟩,⟨Z2734,Z7606,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4741 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1390,Z5986,Z1390,Z1390⟩,⟨Z2156,Z6833,Z2156,Z2156⟩,⟨Z2887,Z7784,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,(R (R Z4855 u8 8) u72 72),Z941,Z941⟩,⟨(R u93 Z1527 93),(R Z6230 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z7160,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3543,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1120,(R (R Z5221 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,⟨Z2575,(R Z7391 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z502,Z3761,Z502,Z502⟩,⟨(R u93 Z1299 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1984 39),(R Z6700 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2776,Z7697,Z2776,Z2776⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4763 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1413,Z6024,Z1413,Z1413⟩,⟨Z2187,Z6851,Z2187,Z2187⟩,⟨Z2965,(R Z7811 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1567 29),Z6284,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z7249,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3614,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1140,Z5341,Z1140,Z1140⟩,⟨(R u108 Z1858 108),Z6552,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),(R Z7521 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z530,Z3826,Z530,Z530⟩,⟨Z1337,Z5757,Z1337,Z1337⟩,⟨(R u39 Z2036 39),Z6755,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2835 u127 127),(R Z7731 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z689,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127),Z689,Z689⟩,⟨(R u60 Z1433 60),Z6082,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,Z6875,Z2231,Z2231⟩,⟨(R (R Z3046 u124 124) u127 127),Z7846,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3432,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1021 88),(R (R Z4951 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u108 Z2478 108),(R Z7292 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u1 Z421 1),Z3649,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 Z1184 88),Z5386,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1930,Z6596,Z1930,Z1930⟩,⟨Z2673,Z7544,Z2673,Z2673⟩⟩,⟨⟨Z551,Z3873,Z551,Z551⟩,⟨Z1357,(R (R Z5871 u63 63) u127 127),Z1357,Z1357⟩,⟨(R Z2082 u72 72),Z6795,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2871,Z7757,Z2871,Z2871⟩⟩,⟨⟨Z776,(R (R Z4804 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1465 u124 124),Z6136,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z7015 u64 64),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z784 16),(R (R Z4815 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1477 29),Z6150,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z7039,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3462,Z175,Z175⟩,⟨(R u88 Z1026 88),Z4981,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1736 u33 33),Z6382,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2507 113),Z7314,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1193,(R (R Z5402 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1943,Z6612,Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z7559,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1365,Z5954,Z1365,Z1365⟩,⟨(R u109 Z2116 109),(R Z6805 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2876 88),(R Z7765 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3304,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z907 u17 17),(R (R Z4838 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1498 93),Z6198,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z7120,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3506,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5117,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6430,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2532 49),Z7368,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z486,Z3724,Z486,Z486⟩,⟨(R u88 (R Z1252 u72 72) 88),(R (R Z5531 u63 63) u127 127),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1970,Z6677,Z1970,Z1970⟩,⟨Z2750,Z7620,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4749 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1395,Z5996,Z1395,Z1395⟩,⟨(R u108 Z2165 108),(R Z6838 u64 64),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2927 113),(R Z7793 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z88,Z88⟩,⟨Z967,(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127),Z967,Z967⟩,⟨(R u93 Z1532 93),Z6250,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z7204,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1127,(R (R Z5257 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u108 Z1846 108),Z6516,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z7490,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z508,Z3773,Z508,Z508⟩,⟨Z1321,Z5666,Z1321,Z1321⟩,⟨(R u39 Z1993 39),(R Z6710 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2782,Z7707,Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4769 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1420 60),Z6046,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2212 u44 44),Z6857,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z7833,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,Z4912,Z997,Z997⟩,⟨(R u93 Z1591 93),(R Z6291 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7264 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3619,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1167,Z5353,Z1167,Z1167⟩,⟨Z1863,(R Z6568 u64 64),Z1863,Z1863⟩,⟨Z2628,Z7531,Z2628,Z2628⟩⟩,⟨⟨Z536,Z3833,Z536,Z536⟩,⟨Z1345,Z5807,Z1345,Z1345⟩,⟨Z2047,Z6762,Z2047,Z2047⟩,⟨Z2840,Z7738,Z2840,Z2840⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4789 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1444,(R Z6100 u64 64),Z1444,Z1444⟩,⟨(R u108 Z2270 108),(R Z6882 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3051 u127 127),(R Z7852 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z793 16),(R (R Z4821 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1486 93),Z6156,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2307 45),(R Z7067 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z183,Z3471,Z183,Z183⟩,⟨Z1030,Z5002,Z1030,Z1030⟩,⟨Z1756,Z6396,Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7331 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z460,Z3686,Z460,Z460⟩,⟨(R u88 Z1231 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1953,(R Z6628 u64 64),Z1953,Z1953⟩,⟨Z2705,Z7583,Z2705,Z2705⟩⟩,⟨⟨Z563,(R (R Z4734 u8 8) u72 72),Z563,Z563⟩,⟨Z1374,Z5962,Z1374,Z1374⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,⟨Z2880,Z7770,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3311 u124 124) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R Z4844 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1504 29),Z6210,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R Z7144 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z244,Z3531,Z244,Z244⟩,⟨Z1102,(R (R Z5177 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1819,Z6444,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z7373,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z492,Z3738,Z492,Z492⟩,⟨(R u29 Z1260 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,Z6682,Z1974,Z1974⟩,⟨Z2757,(R Z7631 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4754 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1406,Z6008,Z1406,Z1406⟩,⟨(R u108 Z2174 108),Z6843,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2942,Z7803,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127),Z979,Z979⟩,⟨(R u93 Z1536 93),Z6260,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),Z7238,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3585,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z5297 u63 63) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1851,Z6528,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z7496,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨Z1327,(R (R Z5707 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u39 Z1999 39),Z6734,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2786,(R Z7711 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4773 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1426 60),Z6062,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2219 108),Z6861,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2996 u124 124),Z7838,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z4939,Z1004,Z1004⟩,⟨(R (R Z1628 u24 24) u64 64),Z6360,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,Z7270,Z2435,Z2435⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3635,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u88 Z1177 88),(R (R Z5362 u63 63) u127 127),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6582,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2651,Z7536,Z2651,Z2651⟩⟩,⟨⟨Z542,Z3859,Z542,Z542⟩,⟨Z1349,Z5848,Z1349,Z1349⟩,⟨Z2070,Z6770,Z2070,Z2070⟩,⟨Z2852,Z7743,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4795 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1451,Z6116,Z1451,Z1451⟩,⟨(R u108 Z2277 108),Z6950,(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3197,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z4826 u8 8) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1490 93),(R Z6168 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z7086,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3491,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1034 88),Z5022,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1761 u97 97),Z6408,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7352 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u88 Z1238 88),(R (R Z5463 u63 63) u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1960,Z6660,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R Z7596 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z567,(R (R Z4738 u8 8) u72 72),Z567,Z567⟩,⟨Z1385,Z5974,Z1385,Z1385⟩,⟨Z2153,Z6829,Z2153,Z2153⟩,⟨(R u88 Z2884 88),Z7774,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3315 u124 124) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u81 81),(R (R Z4850 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1508 29),Z6220,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),Z7149,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3538,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1117 u24 24),Z5199,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1825,Z6496,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z7386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,⟨(R u93 Z1287 93),Z5606,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1981 39),Z6692,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2772,Z7691,Z2772,Z2772⟩⟩,⟨⟨Z605,(R (R Z4758 u8 8) u72 72),Z605,Z605⟩,⟨Z1410,Z6016,Z1410,Z1410⟩,⟨(R u108 Z2178 108),(R Z6847 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2958 60),(R Z7807 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u81 81),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1556 29),Z6274,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),Z7244,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z300,Z3595,Z300,Z300⟩,⟨(R u88 Z1137 88),Z5317,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1855 108),Z6546,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z7514,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z524,Z3813,Z524,Z524⟩,⟨Z1333,(R (R Z5746 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u39 Z2032 39),(R Z6747 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2803 39),(R Z7722 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4779 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1430,Z6072,Z1430,Z1430⟩,⟨(R u108 Z2224 108),Z6872,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u60 Z3003 60),(R Z7842 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨Z157,Z3422,Z157,Z157⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1645,Z6367,Z1645,Z1645⟩,⟨(R u108 Z2467 108),Z7285,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u1 Z414 1),Z3642,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1181 88),Z5380,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6590,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2666,Z7541,Z2666,Z2666⟩⟩,⟨⟨Z546,Z3864,Z546,Z546⟩,⟨Z1354,(R (R Z5859 u63 63) u127 127),Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),Z6777,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2867,(R Z7747 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4800 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1462 u124 124),Z6128,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2286 108),Z6999,(R u108 Z2286 108),(R u108 Z2286 108)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3206,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z900,(R (R Z4833 u8 8) u72 72),Z900,Z900⟩,⟨(R u93 Z1494 93),Z6184,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z7092,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z194,Z3498,Z194,Z194⟩,⟨(R u29 Z1056 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z1770 39),Z6418,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),Z7357,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5493 u63 63) u127 127),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1965,Z6668,Z1965,Z1965⟩,⟨Z2737,Z7607,Z2737,Z2737⟩⟩,⟨⟨Z573,(R (R Z4742 u8 8) u72 72),Z573,Z573⟩,⟨Z1391,Z5988,Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z6834,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2893,Z7785,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z957 u17 17),(R (R Z4857 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1528 93),(R Z6232 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z7165,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z281,Z3563,Z281,Z281⟩,⟨(R Z1121 u24 24),Z5230,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z6504,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z7393,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,⟨(R Z1304 u81 81),(R (R Z5649 u63 63) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1986 39),Z6702,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2777,Z7699,Z2777,Z2777⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4764 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1414,(R Z6026 u64 64),Z1414,Z1414⟩,⟨Z2189,Z6852,Z2189,Z2189⟩,⟨Z2978,Z7812,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z4899 u8 8) u72 72),Z989,Z989⟩,⟨(R u93 Z1580 93),Z6287,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7251,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3615,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1146,Z5342,Z1146,Z1146⟩,⟨(R u108 Z1859 108),Z6556,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),Z7522,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z531,Z3827,Z531,Z531⟩,⟨Z1341,Z5759,Z1341,Z1341⟩,⟨(R u39 Z2038 39),Z6756,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R Z2836 u103 103),(R Z7732 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z696,(R (R Z4784 u8 8) u72 72),Z696,Z696⟩,⟨Z1434,Z6084,Z1434,Z1434⟩,⟨Z2232,Z6876,Z2232,Z2232⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7847 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3439,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1022 88),(R (R Z4965 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1723,Z6371,Z1723,Z1723⟩,⟨(R Z2485 u80 80),Z7309,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z429,Z3651,Z429,Z429⟩,⟨Z1186,Z5388,Z1186,Z1186⟩,⟨Z1931,(R Z6600 u64 64),Z1931,Z1931⟩,⟨(R Z2675 u124 124),(R Z7545 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z555,Z3874,Z555,Z555⟩,⟨Z1358,Z5874,Z1358,Z1358⟩,⟨(R u45 Z2084 45),Z6798,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,(R Z7758 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4808 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1469 29),Z6138,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2293 108) u124 124),Z7022,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3179 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z787 16),(R (R Z4816 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1483 29),Z6152,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),Z7054,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z176,Z3464,Z176,Z176⟩,⟨(R u88 Z1027 88),(R (R Z4990 u63 63) u127 127),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1737 u33 33),Z6386,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2508 113),Z7318,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3677,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R (R Z5407 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1946,Z6616,Z1946,Z1946⟩,⟨(R Z2680 u124 124),(R Z7566 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,⟨Z1368,Z5956,Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6807,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,Z7766,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3305,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z920,(R (R Z4839 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1499 93),Z6200,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z7136 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u81 81),(R (R Z5126 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1815 u97 97),Z6432,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2549 113),(R Z7369 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z488,Z3733,Z488,Z488⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5537,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨Z1971,Z6678,Z1971,Z1971⟩,⟨Z2754,Z7621,Z2754,Z2754⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1396,Z5998,Z1396,Z1396⟩,⟨(R u108 Z2166 108),Z6839,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2928 113),Z7794,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,(R (R Z4869 u8 8) u72 72),Z968,Z968⟩,⟨(R u93 Z1533 93),Z6252,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z7206,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z1128,(R (R Z5267 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1847,Z6518,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z7492,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,Z3774,Z509,Z509⟩,⟨Z1322,(R (R Z5692 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u39 Z1994 39),(R Z6712 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2783,Z7708,Z2783,Z2783⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4770 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1421,Z6052,Z1421,Z1421⟩,⟨(R Z2213 u44 44),Z6858,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2993 u124 124),Z7835,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z4914,Z998,Z998⟩,⟨(R u93 Z1593 93),(R Z6292 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z7266,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3620,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1169 u24 24),Z5354,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1864 108),Z6572,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u60 Z2645 60),Z7533,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z537,Z3837,Z537,Z537⟩,⟨Z1346,Z5809,Z1346,Z1346⟩,⟨(R Z2056 u8 8),(R Z6763 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,Z7739,Z2841,Z2841⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4790 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1445,Z6102,Z1445,Z1445⟩,⟨(R u108 Z2272 108),(R Z6883 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3183,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z796 16),(R (R Z4822 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1487 93),Z6160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z7082,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z187,Z3472,Z187,Z187⟩,⟨Z1031,Z5015,Z1031,Z1031⟩,⟨Z1757,(R Z6398 u64 64),Z1757,Z1757⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7345,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z465,Z3690,Z465,Z465⟩,⟨(R u88 Z1232 88),Z5434,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1954,Z6654,Z1954,Z1954⟩,⟨(R u113 Z2708 113),Z7586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,(R (R Z4735 u8 8) u72 72),Z564,Z564⟩,⟨Z1380,Z5964,Z1380,Z1380⟩,⟨Z2144,Z6813,Z2144,Z2144⟩,⟨(R u88 Z2881 88),Z7771,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3312 u124 124) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),(R (R Z4845 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1505 29),Z6212,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z7146,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3533,Z247,Z247⟩,⟨Z1112,(R (R Z5189 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1821,(R Z6446 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z7375,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z3739,Z496,Z496⟩,⟨(R u29 Z1261 29),Z5587,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z6683,Z1975,Z1975⟩,⟨Z2764,(R Z7632 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z599,(R (R Z4755 u8 8) u72 72),Z599,Z599⟩,⟨Z1407,Z6010,Z1407,Z1407⟩,⟨(R u108 Z2175 108),Z6844,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2946,Z7804,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z4884 u8 8) u72 72),Z980,Z980⟩,⟨Z1553,Z6264,Z1553,Z1553⟩,⟨(R u109 Z2361 109),Z7239,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3589,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 Z1134 88),(R (R Z5306 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u108 Z1852 108),(R Z6532 u64 64),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),Z7498,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z518,Z3800,Z518,Z518⟩,⟨Z1328,(R (R Z5724 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u39 Z2001 39),Z6735,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2787,Z7718,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4774 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1427,Z6064,Z1427,Z1427⟩,⟨(R u108 Z2220 108),(R Z6862 u64 64),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2998 u124 124),(R Z7839 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3413,Z139,Z139⟩,⟨Z1005,Z4940,Z1005,Z1005⟩,⟨(R u88 Z1637 88),Z6362,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u16 Z2450 16),Z7278,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R Z352 u103 103),Z3637,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1178 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6584,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2660,Z7537,Z2660,Z2660⟩⟩,⟨⟨Z543,Z3860,Z543,Z543⟩,⟨Z1350,(R (R Z5849 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2073,Z6771,Z2073,Z2073⟩,⟨(R (R Z2864 u24 24) u64 64),Z7744,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z750,(R (R Z4797 u8 8) u72 72),Z750,Z750⟩,⟨Z1453,Z6118,Z1453,Z1453⟩,⟨(R u108 Z2279 108),Z6951,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3199,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4827 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1491 93),Z6170,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z7087,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z191,Z3493,Z191,Z191⟩,⟨Z1035,(R (R Z5028 u63 63) u127 127),Z1035,Z1035⟩,⟨(R Z1762 u97 97),Z6412,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2525 49),Z7353,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z475,Z3710,Z475,Z475⟩,⟨(R u88 Z1240 88),Z5464,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1961,Z6662,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z7597,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z568,(R (R Z4739 u8 8) u72 72),Z568,Z568⟩,⟨Z1388,Z5978,Z1388,Z1388⟩,⟨Z2154,Z6830,Z2154,Z2154⟩,⟨(R u88 Z2885 88),(R Z7775 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3316 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u81 81),(R (R Z4852 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1509 29),Z6224,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z7150,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3540,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1118 u24 24),(R (R Z5207 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1828,Z6498,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z7387 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨(R u93 Z1292 93),Z5608,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1982 39),Z6696,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2774,Z7695,Z2774,Z2774⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4759 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1411,Z6018,Z1411,Z1411⟩,⟨Z2180,Z6848,Z2180,Z2180⟩,⟨(R u60 Z2959 60),Z7809,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u81 81),(R (R Z4894 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1564 29),Z6278,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z7245,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z314,Z3596,Z314,Z314⟩,⟨Z1138,Z5322,Z1138,Z1138⟩,⟨Z1856,Z6548,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7516,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z525,Z3816,Z525,Z525⟩,⟨Z1335,(R (R Z5749 u63 63) u127 127),Z1335,Z1335⟩,⟨(R u39 Z2033 39),Z6753,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2806 39),Z7724,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z4780 u8 8) u72 72),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u60 Z1431 60),Z6078,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u108 Z2225 108),(R Z6873 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3009 60),Z7844,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z161,Z3424,Z161,Z161⟩,⟨Z1019,Z4947,Z1019,Z1019⟩,⟨(R u88 Z1650 88),Z6368,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2472 108),(R Z7286 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u1 Z415 1),Z3644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 Z1182 88),(R (R Z5381 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1924,Z6592,Z1924,Z1924⟩,⟨Z2667,Z7542,Z2667,Z2667⟩⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,⟨Z1355,Z5864,Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6778 u64 64),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2868,Z7754,Z2868,Z2868⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4801 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1463 u124 124),Z6132,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z7008 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3207,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,(R (R Z4834 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1495 93),Z6190,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z7093,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5075,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u33 33),Z6420,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7361 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z482,Z3718,Z482,Z482⟩,⟨(R u88 Z1249 88),Z5499,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1966,(R Z6672 u64 64),Z1966,Z1966⟩,⟨Z2743,Z7609,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4744 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1392,Z5990,Z1392,Z1392⟩,⟨(R Z2158 u44 44),Z6835,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2895 49),(R Z7786 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u17 17),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1529 93),Z6238,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z7170,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z282,Z3564,Z282,Z282⟩,⟨(R u88 Z1122 88),(R (R Z5234 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1837,Z6510,Z1837,Z1837⟩,⟨(R u49 Z2577 49),(R Z7394 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨Z1307,(R (R Z5652 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u39 Z1987 39),Z6704,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2778,Z7703,Z2778,Z2778⟩⟩,⟨⟨Z618,(R (R Z4766 u8 8) u72 72),Z618,Z618⟩,⟨Z1416,(R Z6028 u64 64),Z1416,Z1416⟩,⟨Z2204,Z6853,Z2204,Z2204⟩,⟨Z2979,Z7813,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3363,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127),Z991,Z991⟩,⟨(R u93 Z1581 93),Z6288,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z7257,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3616,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1148,Z5345,Z1148,Z1148⟩,⟨Z1860,Z6560,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z7523,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z532,Z3829,Z532,Z532⟩,⟨Z1342,(R (R Z5760 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2041,Z6758,Z2041,Z2041⟩,⟨(R (R Z2837 u103 103) u127 127),Z7733,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z714,(R (R Z4786 u8 8) u72 72),Z714,Z714⟩,⟨Z1440,Z6088,Z1440,Z1440⟩,⟨Z2235,(R Z6877 u64 64),Z2235,Z2235⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7848 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z165,Z3456,Z165,Z165⟩,⟨Z1023,Z4969,Z1023,Z1023⟩,⟨Z1729,Z6372,Z1729,Z1729⟩,⟨(R u49 Z2490 49),Z7310,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3653,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1187,(R (R Z5389 u63 63) u127 127),Z1187,Z1187⟩,⟨Z1936,Z6606,Z1936,Z1936⟩,⟨(R Z2676 u124 124),Z7552,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z556,Z3875,Z556,Z556⟩,⟨Z1359,Z5935,Z1359,Z1359⟩,⟨(R u45 Z2089 45),Z6800,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2873 88),Z7760,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4809 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1470 29),Z6140,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 Z2294 108) u124 124),Z7024,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3180 u64 64),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z789 16),(R (R Z4817 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1484 93),Z6154,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z7060,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z177,Z3465,Z177,Z177⟩,⟨(R u88 Z1028 88),Z4991,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1749,Z6388,Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R Z7319 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3680,Z455,Z455⟩,⟨(R u88 Z1228 88),(R (R Z5411 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1948,Z6620,Z1948,Z1948⟩,⟨Z2681,Z7580,Z2681,Z2681⟩⟩,⟨⟨Z561,Z3881,Z561,Z561⟩,⟨Z1369,Z5958,Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6809,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2878,(R Z7767 u64 64),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R (R Z4840 u8 8) u72 72),Z923,Z923⟩,⟨(R u29 Z1501 29),Z6202,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z7137,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3528,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5137 u63 63) u127 127),Z1095,Z1095⟩,⟨(R (R Z1817 u97 97) u103 103),Z6436,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z7371,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z489,Z3735,Z489,Z489⟩,⟨Z1254,Z5554,Z1254,Z1254⟩,⟨Z1972,Z6680,Z1972,Z1972⟩,⟨Z2755,(R Z7622 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z593,(R (R Z4751 u8 8) u72 72),Z593,Z593⟩,⟨Z1400,Z6000,Z1400,Z1400⟩,⟨Z2171,Z6840,Z2171,Z2171⟩,⟨(R u113 Z2933 113),(R Z7795 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z970,(R (R Z4872 u8 8) u72 72),Z970,Z970⟩,⟨(R u93 Z1534 93),Z6256,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z7207,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3578,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1131,Z5283,Z1131,Z1131⟩,⟨(R u108 Z1849 108),Z6520,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),Z7493,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3793,Z510,Z510⟩,⟨Z1323,(R (R Z5701 u63 63) u127 127),Z1323,Z1323⟩,⟨(R u39 Z1995 39),Z6726,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2784,Z7709,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4771 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1422 60),Z6058,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2214 u44 44),Z6859,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2994 u124 124),(R Z7836 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨(R Z1604 u127 127),Z6350,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2412 109),Z7267,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3632,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1172 u24 24),Z5357,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,Z6578,Z1867,Z1867⟩,⟨(R u60 Z2646 60),Z7534,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z539,Z3854,Z539,Z539⟩,⟨Z1347,(R (R Z5816 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2067,Z6766,Z2067,Z2067⟩,⟨Z2843,(R Z7740 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z722,(R (R Z4792 u8 8) u72 72),Z722,Z722⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u108 Z2273 108),Z6887,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3195,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4824 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1488 93),Z6164,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z7084,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3488,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1032 88),Z5016,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1759 u97 97),(R Z6400 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2522,Z7349,Z2522,Z2522⟩⟩,⟨⟨Z466,Z3691,Z466,Z466⟩,⟨(R u88 Z1234 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1956,Z6656,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z7587 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,(R (R Z4736 u8 8) u72 72),Z565,Z565⟩,⟨Z1383,Z5966,Z1383,Z1383⟩,⟨Z2145,Z6815,Z2145,Z2145⟩,⟨(R u88 Z2882 88),Z7772,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3313 u124 124) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u81 81),(R (R Z4847 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1506 29),Z6214,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),Z7147,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z256,Z3534,Z256,Z256⟩,⟨Z1114,(R (R Z5192 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1822,(R Z6448 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z7376 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z3741,Z497,Z497⟩,⟨(R u93 Z1281 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6684,Z1976,Z1976⟩,⟨Z2768,Z7688,Z2768,Z2768⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4756 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1408,Z6012,Z1408,Z1408⟩,⟨(R u108 Z2176 108),Z6845,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2947 60),Z7805,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3341,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z982,(R (R Z4887 u8 8) u72 72),Z982,Z982⟩,⟨(R u29 Z1554 29),Z6270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),Z7240,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z298,Z3591,Z298,Z298⟩,⟨(R u88 Z1135 88),(R (R Z5309 u63 63) u127 127),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1853 108),Z6536,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2603 113),(R Z7500 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z519,Z3801,Z519,Z519⟩,⟨Z1329,Z5736,Z1329,Z1329⟩,⟨Z2030,Z6739,Z2030,Z2030⟩,⟨Z2791,Z7720,Z2791,Z2791⟩⟩,⟨⟨Z671,(R (R Z4775 u8 8) u72 72),Z671,Z671⟩,⟨(R u60 Z1428 60),Z6066,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2222 108),Z6869,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2999,Z7840,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z1009,Z4941,Z1009,Z1009⟩,⟨(R u88 Z1641 88),Z6365,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7280,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨(R u88 Z1179 88),Z5373,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1905 109),Z6586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2661,(R Z7538 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z544,Z3861,Z544,Z544⟩,⟨Z1351,(R (R Z5852 u63 63) u127 127),Z1351,Z1351⟩,⟨(R Z2077 u103 103),Z6774,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7745,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z767,(R (R (R (R Z4798 u8 8) u63 63) u72 72) u127 127),Z767,Z767⟩,⟨Z1456,Z6120,Z1456,Z1456⟩,⟨(R u108 Z2281 108),Z6953,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3202,Z35,Z35⟩,⟨Z883,(R (R Z4829 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1492 93),Z6178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z7089,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3495,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1039,(R (R Z5053 u63 63) u127 127),Z1039,Z1039⟩,⟨(R Z1763 u97 97),Z6414,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2526 49),Z7354,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3713,Z478,Z478⟩,⟨(R u88 Z1242 88),Z5474,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1962,Z6664,Z1962,Z1962⟩,⟨Z2731,(R Z7604 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4740 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1389,Z5980,Z1389,Z1389⟩,⟨Z2155,Z6831,Z2155,Z2155⟩,⟨(R u88 Z2886 88),Z7782,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4854 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1510 29),Z6228,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z7158,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3542,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1119 u24 24),Z5215,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1830,Z6500,Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z7390,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,⟨(R u93 Z1293 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),(R Z6698 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2775,(R Z7696 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4761 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1412,Z6020,Z1412,Z1412⟩,⟨Z2182,Z6850,Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z7810,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u81 81),(R (R Z4896 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1565 29),Z6280,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z7248,Z2382,Z2382⟩⟩,⟨⟨(R u39 Z315 39),Z3613,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1139,Z5340,Z1139,Z1139⟩,⟨Z1857,Z6550,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z7519,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,⟨Z1336,(R (R Z5752 u63 63) u127 127),Z1336,Z1336⟩,⟨(R u39 Z2035 39),Z6754,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7725,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z688,(R (R Z4782 u8 8) u72 72),Z688,Z688⟩,⟨(R u60 Z1432 60),Z6080,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2229,Z6874,Z2229,Z2229⟩,⟨Z3045,(R Z7845 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3427,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1020 88),Z4948,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1655 u80 80),Z6369,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2473 108),(R Z7291 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z420 1),Z3647,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1183 88),Z5383,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1925,Z6595,Z1925,Z1925⟩,⟨Z2670,Z7543,Z2670,Z2670⟩⟩,⟨⟨Z550,Z3868,Z550,Z550⟩,⟨Z1356,(R (R Z5868 u63 63) u127 127),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),Z6793,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2870 88),Z7756,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4802 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1464 u124 124),Z6134,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u108 Z2291 108) u124 124),Z7011,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3208,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u17 17),(R (R Z4836 u8 8) u72 72),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1496 93),Z6192,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z7094 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z218,Z3503,Z218,Z218⟩,⟨(R u93 Z1076 93),Z5079,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6426,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2530 49),Z7362,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3719,Z483,Z483⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5501,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z1968,Z6674,Z1968,Z1968⟩,⟨Z2748,Z7610,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4746 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1393,Z5992,Z1393,Z1393⟩,⟨(R Z2159 u44 44),Z6836,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2916,Z7789,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u17 17),(R (R Z4859 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1530 93),Z6242,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z7183,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z290,Z3566,Z290,Z290⟩,⟨(R u88 Z1124 88),Z5235,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1844 u44 44),Z6512,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2578 49),(R Z7396 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z506,Z3765,Z506,Z506⟩,⟨Z1309,Z5653,Z1309,Z1309⟩,⟨(R u39 Z1989 39),(R Z6705 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,(R Z7704 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1417 60),Z6032,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2207,Z6854,Z2207,Z2207⟩,⟨Z2989,(R Z7814 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127),Z992,Z992⟩,⟨(R u93 Z1582 93),(R Z6289 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7259,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z340,Z3617,Z340,Z340⟩,⟨Z1160,Z5350,Z1160,Z1160⟩,⟨(R u108 Z1861 108),Z6562,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2617 113),Z7525,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z3830,Z533,Z533⟩,⟨Z1343,(R (R Z5785 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2042,Z6759,Z2042,Z2042⟩,⟨(R (R Z2838 u103 103) u127 127),Z7735,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4787 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1441,Z6092,Z1441,Z1441⟩,⟨Z2241,(R Z6880 u64 64),Z2241,Z2241⟩,⟨(R Z3049 u124 124),(R Z7850 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3458,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1024,Z4979,Z1024,Z1024⟩,⟨(R Z1733 u33 33),Z6378,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7311,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1190,Z5399,Z1190,Z1190⟩,⟨Z1937,Z6608,Z1937,Z1937⟩,⟨Z2677,Z7554,Z2677,Z2677⟩⟩,⟨⟨Z557,Z3876,Z557,Z557⟩,⟨Z1360,Z5942,Z1360,Z1360⟩,⟨(R u45 Z2095 45),Z6801,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2874,Z7761,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4811 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1471 29),Z6146,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),Z7029,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36959 ok36959)
