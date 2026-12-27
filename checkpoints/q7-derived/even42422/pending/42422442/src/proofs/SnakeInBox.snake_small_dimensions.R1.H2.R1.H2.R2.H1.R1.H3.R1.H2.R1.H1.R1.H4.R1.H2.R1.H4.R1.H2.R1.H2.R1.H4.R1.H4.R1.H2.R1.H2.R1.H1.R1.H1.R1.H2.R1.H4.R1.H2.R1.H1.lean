import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s35100 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1044953871208480856) (lf 57349)) (node (lf 125905692598437) (lf 900815593925050414) (lf 7969741127546529169444) (lf 125905692598437)) (node (lf 141300197728441) (lf 7084360459103108497438) (lf 141300197728441) (lf 141300197728441)) (node (lf 17114587295) (lf 1135023662652096590) (lf 17114587295) (lf 17114587295))) (node (node (lf 79791760605869319544422404) (lf 3490127) (lf 972852292208476168) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 116553870327875) (lf 1098979471933243440) (lf 1044928033423917192)) (node (lf 14564270277) (lf 7896107275837910876200) (lf 14564270277) (lf 14564270277)) (node (lf 6912794663) (lf 738675560435449868) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3473789) (lf 7231763265011608305676) (lf 14161191059)) (node (lf 16308920467) (lf 7895963151853741735960) (lf 8707908146763358076998) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 7379517380278345973806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105583) (lf 1130531059751780372) (lf 2105583) (lf 2105583))) (node (node (lf 118757524668552) (lf 1134992876326379548) (lf 1107963581577740302) (lf 118757524668552)) (node (lf 106115288703129) (lf 6420241642551826022428) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 112162400469046) (lf 123709622493337) (lf 123709622493337)) (node (lf 114852675792889672658419772) (lf 1071947981182058534) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1130538761970434152) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 963869282075697204) (lf 8560118002699601379364) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 109961766567966) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 139652339056726) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3391835) (lf 7969741112153366380552) (lf 13624254603)) (node (lf 59926672416781) (lf 1008923977362178134) (lf 1044953867785797680) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 138549740404776) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 1062934733606715404) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 738667307924226060) (lf 99516071190661)) (node (lf 134702322573461) (lf 9297942723055982067736) (lf 9445840970003470270552) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 109962840309806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 107762541953046) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 900806791725080606) (lf 9002902898769591320590) (lf 121506572181645)) (node (lf 1007659) (lf 7084369465202851627036) (lf 1007659) (lf 1007659)) (node (lf 1810587) (lf 7896107289032050409536) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 138004547862576) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1153055655428358260) (lf 4630814725)) (node (lf 26940786663461) (lf 918839882200670272) (lf 9076861023945032040484) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 6420241649148895789096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 698139315229851656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918820095354028164) (lf 3260777) (lf 7969822176946659196936) (lf 918820095354028164)) (node (lf 1433647) (lf 17046683715) (lf 7969885253729721565240) (lf 1433647)) (node (lf 14832738445) (lf 7896026213243641315372) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 137998239137806) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 1008913529116033048) (lf 1071933684510490636) (lf 47832447049751)) (node (lf 65424767508503) (lf 105563317338136) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 139649654702126) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260759) (lf 140754333728790) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253977) (lf 1144021518340046878) (lf 882786895388868628) (lf 253977)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 9298113881832055013440) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002305) (lf 1130537659237564472) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 6124958618387998687240) (lf 2617368583)) (node (lf 31339370061833) (lf 1144021520621748288) (lf 8560181054193896308774) (lf 31339370061833)) (node (lf 57729259986953) (lf 7822230227550390878248) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1130522262853320712) (lf 15906676933) (lf 15906676933))) (node (node (lf 95668115988614) (lf 3277173) (lf 8560262102494514708488) (lf 95668115988614)) (node (lf 3288719405) (lf 6198817661073102192664) (lf 8560262135479863541828) (lf 3288719405)) (node (lf 1843405) (lf 112161729380396) (lf 1843405) (lf 1843405)) (node (lf 69826438291535) (lf 1153059502846640142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48929945346057) (lf 878297595318222876) (lf 8560181039900245147660) (lf 48929945346057)) (node (lf 35737953558569) (lf 139648178307096) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106505241) (lf 116560312827956) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 1130537657895387172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 303139) (lf 864785690951942188) (lf 107756703318038) (lf 303139)) (node (lf 4362592311) (lf 7895963155152276619294) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 123158724870216) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1153029267149291588) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3522847) (lf 1130534362850115672) (lf 548871)) (node (lf 125906229502117) (lf 954858784151855150) (lf 9445480653445977653284) (lf 125906229502117)) (node (lf 17181450428) (lf 7084369466302363254814) (lf 17181450428) (lf 17181450428)) (node (lf 12987084341976450695256) (lf 1135030259721961550) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 110511187370117) (lf 3424597) (lf 738665108900970504) (lf 110511187370117)) (node (lf 3154485291) (lf 639043) (lf 1044942872669356080) (lf 3154485291)) (node (lf 119310502109321) (lf 7822338313941447966760) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 137998104920076) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3383707) (lf 8707502790911056789516) (lf 46731190542357)) (node (lf 31339638464533) (lf 6420241640352802766872) (lf 9076897071433748742214) (lf 31339638464533)) (node (lf 119311307530437) (lf 7896026214343152943150) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105577) (lf 1130537656821645332) (lf 2105577) (lf 2105577))) (node (node (lf 972878684850651272) (lf 878294296917508126) (lf 8560036925811680657422) (lf 972878684850651272)) (node (lf 864792845495992488) (lf 7527046286976412385308) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905638552) (lf 12214452278) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445872513900345131228) (lf 1130538757541249062) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3506477) (lf 1099008061853302892) (lf 1597587)) (node (lf 100616656707719) (lf 13087703092) (lf 7969885242734605287460) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 10603839518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 139654889193596) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3375457) (lf 828737101985349640) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1144031961552699459) (lf 1108004263508508720) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 6715398563727063498796) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257833) (lf 1098955282677194764) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 819744752580083736) (lf 8560027917512914272268) (lf 117108525670533)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 9076897093423981297774) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 963865983540903982) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 118757658394646) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873420) (lf 954849988058832926) (lf 8707836058382994440206) (lf 990895282651873420)) (node (lf 1548443) (lf 7527136358968959959068) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 8265060184905422045248) (lf 1826971) (lf 1826971)) (node (lf 1153061709118619886) (lf 138005219033136) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 630578716099051528) (lf 13221568645)) (node (lf 31339370061863) (lf 954868679756505152) (lf 882796790993518630) (lf 31339370061863)) (node (lf 127008023044231) (lf 7527046293573482151976) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 738675560167014408) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 3195245) (lf 7305793433487435923464) (lf 918828892453707908)) (node (lf 61026049777679) (lf 5829873772398985314328) (lf 8560262128882793775160) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 864785691690139692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 1130511268139532302) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84023517546404981246148614) (lf 1134990677303123992) (lf 7231952416195958210572) (lf 84023517546404981246148614)) (node (lf 135802102669491) (lf 109961363914776) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 100067638165556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 137999715532836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 794655) (lf 878297596123529256) (lf 8707754996888236507156) (lf 794655)) (node (lf 8389107757) (lf 8265096193911231774748) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9371909865326282195008) (lf 6241755165) (lf 6241755165)) (node (lf 17249050849) (lf 1130512371275055172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 7969633025762309292040) (lf 4765048839)) (node (lf 101716168335525) (lf 963880284506996808) (lf 9076770953051996094502) (lf 101716168335525)) (node (lf 57730333745161) (lf 7379517376979811090472) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130533257969762312) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288457229) (lf 3211639) (lf 9076770936559321677832) (lf 3288457229)) (node (lf 4362477613) (lf 7526983234382605828120) (lf 9076770969544670511172) (lf 4362477613)) (node (lf 14430150867) (lf 1135001672419491884) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 1130493676355878932) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 31337759285257) (lf 900805692213452828) (lf 9445624755439914237964) (lf 31337759285257)) (node (lf 35737953542169) (lf 6641539521041959993372) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 9371954894725486215220) (lf 53332287234073) (lf 53332287234073)) (node (lf 1024123) (lf 137999849750566) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 918841537910636588) (lf 891813885987192854) (lf 1351843)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 954875276826361932) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 1044943975603830854) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1153040262265569368) (lf 1138821)) (node (lf 8412526037914533249156) (lf 11678277678) (lf 972867685371478052) (lf 8412526037914533249156)) (node (lf 581699) (lf 9297978755151535980574) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 117661971955796) (lf 15101305049) (lf 15101305049))) (node (node (lf 900812293645844612) (lf 3408215) (lf 8560027915313891016712) (lf 900812293645844612)) (node (lf 11745452171) (lf 1008922871206674499) (lf 1107993268392067120) (lf 11745452171)) (node (lf 15638012041) (lf 116559507521576) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 1130511268005314572) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 3506559) (lf 8707529812508821061644) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 7527046284777389129752) (lf 9076843038133824847960) (lf 93089501971846011145191444)) (node (lf 121510599237781) (lf 864786791201767470) (lf 121510599237781) (lf 121510599237781)) (node (lf 111830139851395719213236274) (lf 90170355646486) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286299) (lf 783715955963707422) (lf 1044913185855242254) (lf 1286299)) (node (lf 864792845361676440) (lf 95667980976156) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 117659958689846) (lf 761931) (lf 761931)) (node (lf 9335178535360133824700) (lf 138001863180336) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1108015258960576620) (lf 1409359877)) (node (lf 127005338427527) (lf 900827140072210486) (lf 9445624768634053771300) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 117658348077086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 16844546070) (lf 1990887) (lf 1990887))) (node (node (lf 5167751181) (lf 3514795) (lf 1044909887320358920) (lf 5167751181)) (node (lf 103915460010125) (lf 15033983072) (lf 1108015258624950320) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 8264925065921484406828) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449976939) (lf 1153059502712422412) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 900827138058944536) (lf 7305658327697637818380) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 9371756720948718764056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 1144009971320078382) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 129752774836246) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 1008895937332641822) (lf 9003056021156922195982) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 105563585773596) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 954868679756595264) (lf 2056395) (lf 2056395)) (node (lf 2105473) (lf 1130511270958104632) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 7231754255613330292744) (lf 11074183301)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 1098969576328527910) (lf 57728185999399)) (node (lf 8486466154191170060422) (lf 7379481348182792060968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 85221278351368) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301985295) (lf 3211631) (lf 9002893888271801679880) (lf 5301985295)) (node (lf 131403384971407) (lf 7379400274593406222360) (lf 9076861034940148318264) (lf 131403384971407)) (node (lf 52232104501263) (lf 9298023798844391161900) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 1044920335231418382) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 734173611149213724) (lf 9076626823570268815372) (lf 1677910037)) (node (lf 1107986675685277862) (lf 10201186328) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568621101254) (lf 9371810779537410097204) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 135805995245751) (lf 1130512369127571492) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6509797401) (lf 11275624488) (lf 9076861015148939018260) (lf 6509797401)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 138551351017536) (lf 16980386013) (lf 16980386013)) (node (lf 1157564759124213952) (lf 1130531062973005892) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 666607513118081032) (lf 11208351879)) (node (lf 128105521160359) (lf 1144024264971190339) (lf 9076861025044543668262) (lf 128105521160359)) (node (lf 128106595147973) (lf 100066832859176) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 1130537656016338952) (lf 7986815079) (lf 7986815079))) (node (node (lf 106505) (lf 3342711) (lf 8781713103371979554824) (lf 106505)) (node (lf 3691421747) (lf 86871619387416) (lf 9076861041537218084932) (lf 3691421747)) (node (lf 16309182611) (lf 123156845821996) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 137998641790996) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893705) (lf 954848888547205148) (lf 9076770938758344933388) (lf 5972893705)) (node (lf 11511056563710617518104) (lf 7822131141761518780444) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12691792317210304249880) (lf 7379562420672666271798) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072827) (lf 891803996086911014) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 963864884029186092) (lf 972886377069330454) (lf 1351717)) (node (lf 8523341871) (lf 8264916051025648255006) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 9371900864724097204300) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 1071965573368102982) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1071984265065775208) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 918833285130903604) (lf 1098968476816900132) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 8265006123018195828766) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 139652204838996) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1138699) (lf 3211609) (lf 747672308155727880) (lf 1138699)) (node (lf 1417261) (lf 14228676692) (lf 1062958370958917680) (lf 1417261)) (node (lf 5167996939) (lf 117659019165736) (lf 5167996939) (lf 5167996939)) (node (lf 57731139051561) (lf 1130522263121756172) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108525670547) (lf 878287699444989976) (lf 882782497342144524) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 7084333434206809341976) (lf 9445795934007196483672) (lf 93091568025198314593222676)) (node (lf 134705007206597) (lf 9298023799943902789678) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 10402267158) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 878301993499017246) (lf 7969876223440722624526) (lf 1286173)) (node (lf 516139) (lf 810733700068573212) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 9371954895824997842998) (lf 1827037) (lf 1827037)) (node (lf 69826975227967) (lf 138003205521456) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 1108016360619688046) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 13087719478) (lf 9076770951952484466724) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9371954882630858309662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 698134917183275016) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3342691) (lf 1107960283043069960) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 16912769148) (lf 7305793459875714990136) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 7527082324569524437036) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 738675560569667598) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830433718291) (lf 954846689523949592) (lf 891789696731316236) (lf 47830433718291)) (node (lf 9002857885867424645268) (lf 7379562404179991855128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 117659421818926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 134150821412886) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080612377) (lf 10603749406) (lf 1062930883167830036) (lf 2080612377)) (node (lf 1126003272882405530) (lf 918820091125661724) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 1144019866924728384) (lf 6510321749) (lf 6510321749)) (node (lf 70926889394241) (lf 1130531062167699512) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 8707493781512778776584) (lf 1006706695)) (node (lf 57727649128485) (lf 12885450816) (lf 8560118003799113007142) (lf 57727649128485)) (node (lf 57729259987013) (lf 9371729708147047514152) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3482023) (lf 8707754990291166740488) (lf 783713206178758790)) (node (lf 130853629149326) (lf 8264843990133075312664) (lf 8707755023276515573828) (lf 130853629149326)) (node (lf 12322920480632667160590) (lf 109962706092076) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906480301) (lf 1130534357884059662) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910025) (lf 878294296783290396) (lf 8707745985290935238668) (lf 1677910025)) (node (lf 1515577) (lf 117657945423896) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1008905279020580916) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805189939383) (lf 1130531060825522212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 532505) (lf 783720904101576748) (lf 972867685371379734) (lf 532505)) (node (lf 16980091061) (lf 6346436652957855711262) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 13422411848) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3490125) (lf 747672307484508168) (lf 1122313)) (node (lf 128104447385737) (lf 1008918473160097859) (lf 891813885987192880) (lf 128104447385737)) (node (lf 13490512009) (lf 105564391079976) (lf 13490512009) (lf 13490512009)) (node (lf 7449927751) (lf 698136016963354636) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225005487863463944) (lf 3375485) (lf 9076897037348888281096) (lf 1225005487863463944)) (node (lf 12148170899) (lf 6641584554839210524696) (lf 8781623065464292442182) (lf 12148170899)) (node (lf 48933972254741) (lf 9372080991117006307372) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248936173) (lf 1130511268542185492) (lf 17248936173) (lf 17248936173))) (node (node (lf 119307280490633) (lf 1008913529384468508) (lf 9076861010750892507148) (lf 119307280490633)) (node (lf 106115288719529) (lf 6420223628153316507676) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 7896107283534492270646) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 1044926383417786406) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 13087637548) (lf 1108015258624950294) (lf 88255274378863047984037892)) (node (lf 70922862534705) (lf 7379481342685233922078) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114603743) (lf 139651667968076) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 1107994370387132486) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 1130531064315183192) (lf 155653)) (node (lf 99517145063557) (lf 900827139535339566) (lf 8560036937906308562980) (lf 99517145063557)) (node (lf 12953551032) (lf 7896017198347805163550) (lf 12953551032) (lf 12953551032)) (node (lf 1843297) (lf 14362001486) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3539279) (lf 1062924286098063368) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 117653516173379) (lf 1153022668266995760) (lf 8560118005452542083208)) (node (lf 15638012101) (lf 109962437656616) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463))) (node (node (lf 945853788618653843) (lf 3506557) (lf 7305550241306580729868) (lf 945853788618653843)) (node (lf 8929043885775664726162) (lf 8264898033328603856920) (lf 9445777909713082318918) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 7527091332868290822190) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248919785) (lf 1062934734143586324) (lf 17248919785) (lf 17248919785))) (node (node (lf 118759605084308) (lf 1135014318951071772) (lf 738668407435853838) (lf 118759605084308)) (node (lf 101716973658265) (lf 6641602571436743295004) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311307448473) (lf 9298077847537477845046) (lf 119311307448473) (lf 119311307448473)) (node (lf 114852675792889672658288700) (lf 1130534359494672422) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1153059508886437992) (lf 1335435)) (node (lf 100617059377319) (lf 1008905279020490804) (lf 8707691955289546227748) (lf 100617059377319)) (node (lf 97926681115943860034904130) (lf 7896125284738862252062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 138553498501216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3440987) (lf 8560036922513145774088) (lf 11476787339)) (node (lf 59926403915789) (lf 14362001475) (lf 1062968266563715120) (lf 59926403915789)) (node (lf 1679437) (lf 139649252048936) (lf 1679437) (lf 1679437)) (node (lf 1621353597059530792) (lf 1130533258238197772) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 6789140486433576091660) (lf 117108257235077)) (node (lf 103916265447589) (lf 9371729699350954491928) (lf 9076861061328427384936) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 7822338317239982850094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 138001863180310) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 846763051944411276) (lf 918821190502998046) (lf 9076689875064563744782) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 7896026204447548293148) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 109964048269376) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 130852286480432) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 1153059509691744372) (lf 9463472261)) (node (lf 31338833174565) (lf 918841539252813888) (lf 9076897052742051069988) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 6641602578033813061672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1130484879457419272) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3309929) (lf 8560117987306438590472) (lf 918828891447050372)) (node (lf 26941189316623) (lf 17047249022) (lf 8560181064089500958776) (lf 26941189316623)) (node (lf 15906480269) (lf 8264961094718503436332) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478797) (lf 1130504671069667342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84022336846697872777953286) (lf 10939990040) (lf 1098955282677366796) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 9298023787849274884120) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 9372080992216517935150) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260727) (lf 747687708499165220) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 4362330137) (lf 774711505823563816) (lf 891794094777827348) (lf 4362330137)) (node (lf 4094074925) (lf 1008892084881047580) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9371900858127027437632) (lf 8389369941) (lf 8389369941)) (node (lf 17249067233) (lf 1130538758749208632) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 639585917098639368) (lf 4764852231)) (node (lf 57728186064937) (lf 918844280247222339) (lf 8560262118987189125158) (lf 57728186064937)) (node (lf 57730333745221) (lf 8264952085320225423400) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3309941) (lf 8707836055084459556872) (lf 783713206178758790)) (node (lf 3288719401) (lf 6346391613663047041048) (lf 8707836088069808390212) (lf 3288719401)) (node (lf 1843401) (lf 9371864818334892130348) (lf 1843401) (lf 1843401)) (node (lf 69826438291503) (lf 85222083444756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846103) (lf 864780749122306076) (lf 8707754992490189996044) (lf 48932092846103)) (node (lf 35737953558553) (lf 9372080980121890029592) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 117659824472116) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 1130538757407031332) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 319523) (lf 878307491996762156) (lf 134148203610134) (lf 319523)) (node (lf 4362592303) (lf 8264898036627138740254) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 138551887888456) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1153059506470518852) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 1098997064119549979) (lf 286739)) (node (lf 6641602578041397330052) (lf 954870335063883822) (lf 828752495148138532) (lf 6641602578041397330052)) (node (lf 17181450424) (lf 7896026205547059920926) (lf 17181450424) (lf 17181450424)) (node (lf 15101321433) (lf 16912449614) (lf 15101321433) (lf 15101321433))) (node (node (lf 110512261243017) (lf 3473749) (lf 6789140484234552836104) (lf 110512261243017)) (node (lf 11745468587) (lf 138546787237955) (lf 1062957271447273520) (lf 11745468587)) (node (lf 128106595131529) (lf 8265060171711282511912) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3408255) (lf 9002650696090946486284) (lf 46732801155093)) (node (lf 64325255864357) (lf 6641602569237720039448) (lf 9445840960107865620550) (lf 64325255864357)) (node (lf 119311307530389) (lf 8264961095818015064110) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753462198504) (lf 1130538756333289492) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1269787) (lf 774708756708950046) (lf 882783596853985294) (lf 1269787)) (node (lf 864792845495992472) (lf 7895981168451274506268) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 1135007169977630774) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345131196) (lf 1153059504457252902) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1130537662727225452) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 1135006070465912884) (lf 8560181053094384680996) (lf 127004935774343)) (node (lf 117111747322053) (lf 1134993975838097438) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 137997836312584) (lf 1876163) (lf 1876163))) (node (node (lf 3020005387) (lf 3408225) (lf 882780298319101960) (lf 3020005387)) (node (lf 90673421238059478307602444) (lf 15033172003) (lf 1153040260453302320) (lf 90673421238059478307602444)) (node (lf 12249052438445024641036) (lf 7084333445201925619756) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638241449) (lf 1130537656284774412) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136348821) (lf 819738699561877528) (lf 9002749775282748817420) (lf 117110136348821)) (node (lf 134702591025301) (lf 810731501045317656) (lf 9445840985396633059444) (lf 134702591025301)) (node (lf 1761367) (lf 1008901980485697582) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 138003205521430) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 954870333990141982) (lf 8781623034677966864398) (lf 8117414155484147122316)) (node (lf 2056381) (lf 864776895597117468) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 112163071557696) (lf 1728715) (lf 1728715)) (node (lf 1153061709118619870) (lf 140746078683163) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 6051162634893771505672) (lf 10000375941)) (node (lf 26940786663433) (lf 954870336271843392) (lf 891803990382477350) (lf 26940786663433)) (node (lf 1035945575462789314) (lf 8264916056523206393896) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 1130493675550572552) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3244397) (lf 7969876220142187741192) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 6346382606463792283672) (lf 8707836081472738623544) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 7822284272944942678060) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429720636300764741676) (lf 891797947900542990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517546408279848181766) (lf 1135014318682636312) (lf 7305739392490930634764) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 7822338305145354944536) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176198) (lf 7527136372163099492404) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13798700558169410289718) (lf 1130504672546062372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6510092319) (lf 900812295390167080) (lf 8707836061681529323540) (lf 6510092319)) (node (lf 8389107741) (lf 116558702215196) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 123158187999296) (lf 8389369885) (lf 8389369885)) (node (lf 17249050817) (lf 972885282054144068) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 8559928836122088685576) (lf 9597689991)) (node (lf 92919941079177) (lf 13423108168) (lf 9445705834526858215462) (lf 92919941079177)) (node (lf 12101460469257547055112) (lf 819747496393097256) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9003074085041038983332) (lf 1071941932593037320) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 122889) (lf 3252619) (lf 9445705818034183798792) (lf 122889)) (node (lf 4362477609) (lf 711652309242986520) (lf 9445705851019532632132) (lf 4362477609)) (node (lf 14295916691) (lf 8265096202707324796972) (lf 14295916691) (lf 14295916691)) (node (lf 17114718443) (lf 747682760227078164) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945329673) (lf 918820090991370268) (lf 8560262104693537964044) (lf 48929945329673)) (node (lf 31339638497305) (lf 7084261378811794538524) (lf 31339638497305) (lf 31339638497305)) (node (lf 12691792317210438565912) (lf 138550545711156) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1040507) (lf 1130504672680280102) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 94568939372588) (lf 972878680487821334) (lf 1368227)) (node (lf 4228309023) (lf 6715389548831227346974) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 7896161338824648720460) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 1130531063107223622) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1153059507812696152) (lf 1204357)) (node (lf 8412526040113556504708) (lf 13087653934) (lf 1044925280483147812) (lf 8412526040113556504708)) (node (lf 614467) (lf 7527136360068471586846) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 9371909876321398472788) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 8707601867903835865096) (lf 7379454317793297612932)) (node (lf 15772016811) (lf 1008922877850550356) (lf 1153029265336860720) (lf 15772016811)) (node (lf 128107668906121) (lf 9298113868637915480104) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 891797947766325260) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 3539327) (lf 9002677717688710758412) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 8264916047727113371672) (lf 9445777919608686968920) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 7822284274044454305838) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 91269867290646) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 878297595452440606) (lf 1062927584633159694) (lf 1302683)) (node (lf 499755) (lf 9297942725255005323292) (lf 499755) (lf 499755)) (node (lf 761883) (lf 9298122883533751631926) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 108862053597232) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1130538762238869612) (lf 2483101701)) (node (lf 127005875298439) (lf 918834384642531382) (lf 8560262117887677497380) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 9371909846634584522782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 10402881584) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3162467) (lf 1062924286098276360) (lf 42334217805837)) (node (lf 130303739076749) (lf 1135030259721961539) (lf 1108019656671526960) (lf 130303739076749)) (node (lf 13758980293) (lf 95669054717996) (lf 13758980293) (lf 13758980293)) (node (lf 16040960235) (lf 698139315632504846) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 918817891968114712) (lf 8560036924712169029644) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 7084369463003828371480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 8265096203806836424750) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980628) (lf 138004547862550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671571086) (lf 1008893184392585246) (lf 9076861011850404134926) (lf 10671571086)) (node (lf 1400987) (lf 9298023790048298139676) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1008911876090347584) (lf 1663131) (lf 1663131)) (node (lf 70927023841377) (lf 1130512370469748792) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 7305541231908302716936) (lf 13221666949)) (node (lf 57727112241161) (lf 1008911876090257472) (lf 1107976775717486630) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 783718699374067752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 137997836484616) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863667727) (lf 3244399) (lf 9445615746041636225032) (lf 43433863667727)) (node (lf 131403384938639) (lf 7526974227183351070744) (lf 9445840952411284226104) (lf 131403384938639)) (node (lf 61028197523471) (lf 9371810775139363586092) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 1130531059349127182) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 711654507528044572) (lf 7305793435686459179020) (lf 13745439023113)) (node (lf 135252279746738) (lf 7896161310237346398232) (lf 135252279746738) (lf 135252279746738)) (node (lf 1108007568553951430) (lf 109963242962996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323415) (lf 972867689868099620) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 532509) (lf 13087604776) (lf 9445795896623801139220) (lf 532509)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 139650862661696) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 1062957274601717828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 7969660047360073564168) (lf 13355835527)) (node (lf 128104447402121) (lf 1144024269602144328) (lf 9076897053841562697766) (lf 128104447402121)) (node (lf 110514274869385) (lf 7379562412976084877352) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1130538755527983112) (lf 7047274567) (lf 7047274567))) (node (node (lf 3288440841) (lf 3449251) (lf 9003074032256896827400) (lf 3288440841)) (node (lf 7717953587) (lf 9297870665461944008728) (lf 9076897070334237114436) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 9371954890327439704108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 1130504671472320532) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 954870333855924252) (lf 9445705820233207054348) (lf 5973155865)) (node (lf 11511056563710483300376) (lf 8264852999531353325596) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622509781) (lf 7527136373262611120182) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089211) (lf 1130512369261789222) (lf 2089211) (lf 2089211))) (node (node (lf 29140078370853) (lf 1008900880973979692) (lf 1062968266563715094) (lf 29140078370853)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 117661435084876) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 1130534361642156102) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1130534363923857512) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 98961281540148) (lf 1107975676205858852) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 105563719991326) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 9372081013107238862932) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3277145) (lf 6789149491433807593480) (lf 1006739467)) (node (lf 59926403964965) (lf 1135023662652096579) (lf 1098987168514752560) (lf 59926403964965)) (node (lf 7181295691) (lf 123156577386536) (lf 7181295691) (lf 7181295691)) (node (lf 1621353597059760200) (lf 1044920335097200652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657349) (lf 711652308504789016) (lf 891789696731103244) (lf 86321931657349)) (node (lf 101716973740197) (lf 783709903281045528) (lf 9076870059731589120088) (lf 101716973740197)) (node (lf 121510330671253) (lf 9371810776238875213870) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 8254783510) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329101) (lf 864780749256523806) (lf 8707745986390446866446) (lf 1946329101)) (node (lf 516123) (lf 8264952078723155656732) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 138550679928886) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634747998) (lf 127553751547952) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 1130538762373087342) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 1144014369366499382) (lf 9445705833427346587684) (lf 8486322021408760414342)) (node (lf 1630279) (lf 138549069316126) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1130480481410842632) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3178857) (lf 1152996279987863560) (lf 112710479093893)) (node (lf 1062952877763674252) (lf 16912449603) (lf 7969876246530466807864) (lf 1062952877763674252)) (node (lf 14832738501) (lf 8264952087519248678956) (lf 14832738501) (lf 14832738501)) (node (lf 16040943787) (lf 747682759824424974) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830836387863) (lf 954870333587488792) (lf 972854491231944716) (lf 47830836387863)) (node (lf 1499191) (lf 7527136356769936703512) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 123156980039726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298262528114529304756) (lf 138005084798998) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253981) (lf 13087522846) (lf 738671705970737172) (lf 253981)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 7896161332227578953792) (lf 6510321741) (lf 6510321741)) (node (lf 1729453183866765376) (lf 1062950677531951160) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 9002641686692668473352) (lf 1543577607)) (node (lf 31338833158153) (lf 13087801408) (lf 7305793449980110340134) (lf 31338833158153)) (node (lf 40136939708425) (lf 6715425583125804515368) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 891797947497889800) (lf 15638241477) (lf 15638241477))) (node (node (lf 86871016292486) (lf 3473779) (lf 9002902895471056437256) (lf 86871016292486)) (node (lf 130853629116558) (lf 85772107743256) (lf 8781541999571487998020) (lf 130853629116558)) (node (lf 12322920488879339945998) (lf 918828887218683948) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 1107970730014720014) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410071) (lf 774708756574732316) (lf 9076680866765797359628) (lf 3825410071)) (node (lf 35737953558581) (lf 123155503644696) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 12080234548) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050111280365782) (lf 1062939682415673380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 794649) (lf 878297596391964716) (lf 1107975676205760534) (lf 794649)) (node (lf 12684992669) (lf 6420223629252828135454) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 7896161336625625464904) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1098986069003108379) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3359055) (lf 74770012094472) (lf 2751668233)) (node (lf 128105521160329) (lf 1008918479804039244) (lf 972878680487821360) (lf 128105521160329)) (node (lf 128107668906183) (lf 9298023796645367906344) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 698139315498287116) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3391869) (lf 9445840926023005159432) (lf 1204243)) (node (lf 16308936883) (lf 6715371531134182948888) (lf 9002983994349209714758) (lf 16308936883)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958125) (lf 1130512368053829652) (lf 1958125) (lf 1958125))) (node (node (lf 119309428007061) (lf 10940022812) (lf 9445795892225754628108) (lf 119309428007061)) (node (lf 106115288719513) (lf 7084306414808068325404) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 109963377180726) (lf 123709622509721) (lf 123709622509721)) (node (lf 70926889558125) (lf 1130531060959739942) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274414891845003001860) (lf 1135001672419401772) (lf 1153056753127964694) (lf 88255274414891845003001860)) (node (lf 8657575993) (lf 783713201815928862) (lf 8657575993) (lf 8657575993)) (node (lf 15101321375) (lf 9372081008709192351820) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 1130538759688732742) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 1062968269717995608) (lf 286725)) (node (lf 125905424130181) (lf 918841538044854318) (lf 8707610890496253411364) (lf 125905424130181)) (node (lf 140750441906360) (lf 8264952079822667284510) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338137) (lf 1144031961552699470) (lf 6510338137) (lf 6510338137))) (node (node (lf 110511187370119) (lf 3375445) (lf 1107960283042856968) (lf 110511187370119)) (node (lf 1044936279962468488) (lf 123151745400899) (lf 891820483057057840) (lf 1044936279962468488)) (node (lf 13490495625) (lf 9298059825442386935848) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 747682759690207244) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3539325) (lf 7969633027961332547596) (lf 1220629)) (node (lf 1482805) (lf 92369177608216) (lf 9076861042636729712710) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 819750794927980590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1941737) (lf 1130533258775068692) (lf 1941737) (lf 1941737))) (node (node (lf 972878684850651272) (lf 1144000075715338268) (lf 747675606690611214) (lf 972878684850651272)) (node (lf 106115288604825) (lf 7084324429206577840156) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622395033) (lf 963870381587415094) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852675792889672121417788) (lf 1130537658029604902) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597579) (lf 3440941) (lf 1071986464089030764) (lf 1597579)) (node (lf 96218610196615) (lf 12080930868) (lf 7305793448880598712356) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 112160789856286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 139653010145376) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3473755) (lf 8707610875103090622472) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 14362894422) (lf 1071975465952673840) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 9372080988917983051816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353596925313064) (lf 1071941932861472780) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 117110136316053) (lf 783709902542848024) (lf 7305649320498383061004) (lf 117110136316053)) (node (lf 103916265447573) (lf 6715425574329711493144) (lf 9076870070726705397868) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 112161863598126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 108862053597206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990878240020267148) (lf 86866653634590) (lf 9445624756539425865742) (lf 990878240020267148)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 918839882334961728) (lf 1827019) (lf 1827019)) (node (lf 140204310388959) (lf 138004682096688) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 1153059509825962102) (lf 10000343173)) (node (lf 22542605918217) (lf 105558351306816) (lf 9445831934216913190948) (lf 22542605918217)) (node (lf 127008023060679) (lf 7084324435803647606824) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 85221278138376) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707914) (lf 3342697) (lf 8707691939896383438856) (lf 918828892453707914)) (node (lf 61026184060967) (lf 1144052852273938499) (lf 9076689898154307928120) (lf 61026184060967)) (node (lf 121509793800333) (lf 100067101294636) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792233005) (lf 882790748645785614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517438318590189256710) (lf 10201096216) (lf 1107962482066325516) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 9371810764144247308312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 7084369478396991160372) (lf 135804116164807) (lf 135804116164807)) (node (lf 65428660084791) (lf 1130494776941264932) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6509813785) (lf 878296496611885096) (lf 1098959680723877908) (lf 6509813785)) (node (lf 4094074909) (lf 10469621788) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 117660629778496) (lf 6241820701) (lf 6241820701)) (node (lf 17249067201) (lf 1153059505665212472) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 7231763262812585050120) (lf 2617434119)) (node (lf 57727649128457) (lf 963880282359513160) (lf 8707836071577133973542) (lf 57727649128457)) (node (lf 48933166948361) (lf 98967321215016) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739465) (lf 3342709) (lf 8781623031379431981064) (lf 1006739465)) (node (lf 4362477615) (lf 6641539518842936737816) (lf 8781623064364780814404) (lf 4362477615)) (node (lf 15034056904) (lf 1008900880974069804) (lf 15034056904) (lf 15034056904)) (node (lf 69826438094895) (lf 137998641578004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1677893641) (lf 864776894858919964) (lf 9002902897670079692812) (lf 1677893641)) (node (lf 31339772715033) (lf 6198817663272125448220) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287332377) (lf 9371909858729212428340) (lf 53332287332377) (lf 53332287332377)) (node (lf 9372058511608756486326) (lf 1153059504323035172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 352291) (lf 918828892922937388) (lf 135247849455638) (lf 352291)) (node (lf 4362592287) (lf 92369580261406) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 139651399532616) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 972886381565771846) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1130537661385048152) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 963865983540813870) (lf 882795691481890852) (lf 8412526040113757855906)) (node (lf 1597507) (lf 8264961087021922041886) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 17046683726) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 756688309476966532) (lf 3539285) (lf 7305649318299359805448) (lf 756688309476966532)) (node (lf 11611234443) (lf 139646433083459) (lf 1071964470836232240) (lf 11611234443)) (node (lf 15638143177) (lf 7896161319033439420456) (lf 15638143177) (lf 15638143177)) (node (lf 16040911047) (lf 1130504670935449612) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3441023) (lf 9445372553860781031436) (lf 46732801187861)) (node (lf 64325255864341) (lf 7084324427007554584600) (lf 8707908156658962727000) (lf 64325255864341)) (node (lf 134704470319301) (lf 100067235512366) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 1153006726691160084) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 774706001822973982) (lf 891790796242944014) (lf 237595)) (node (lf 833265998702641304) (lf 8264916049926136627228) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905540248) (lf 116560447045686) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345000124) (lf 138001057775664) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3457327) (lf 1108015258624950299) (lf 1089541)) (node (lf 100617059360903) (lf 1144013269854871604) (lf 8707755005684329529380) (lf 100617059360903)) (node (lf 117111478853765) (lf 1144001175227056158) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 85221681618958) (lf 1876131) (lf 1876131))) (node (node (lf 3020136461) (lf 3473761) (lf 891787497708060680) (lf 3020136461)) (node (lf 95119232770189) (lf 15033720928) (lf 1099005860212703280) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 7527055302971760164908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638012073) (lf 1107970729880502284) (lf 15638012073) (lf 15638012073))) (node (node (lf 6641530511650192507012) (lf 864774695835664408) (lf 747674507178983436) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 8264952076524132401176) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 11677581358) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 127553751547926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 963857187447791646) (lf 9002983963562884136974) (lf 1302559)) (node (lf 1466539) (lf 7822284264148849655836) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 9298077853035035983936) (lf 2056403) (lf 2056403)) (node (lf 1153061709118554334) (lf 140747891277872) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 6124949611188743929864) (lf 11074117765)) (node (lf 57727649128487) (lf 963875879145463872) (lf 972868784883105830) (lf 57727649128487)) (node (lf 963880284776317062) (lf 6715398561528040243240) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 747682759421771784) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154370575) (lf 3309933) (lf 8560172030501967134728) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 6715317487938654404632) (lf 8781623057767711047736) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 8265006130714777223212) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484331) (lf 1130512367651176462) (lf 16980484331) (lf 16980484331))) (node (node (lf 84023517546408279781031942) (lf 1143997876692082712) (lf 8560117989505461846028) (lf 84023517546408279781031942)) (node (lf 135801968418983) (lf 112160387203096) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568621101266) (lf 864790089736650804) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310421719) (lf 882795697320525860) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 237593) (lf 900827139132686376) (lf 9002983966861419020308) (lf 237593)) (node (lf 12953559221) (lf 8265105201110486532124) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 9298167925027583557696) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 1130522266879852612) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 8707502788712033533960) (lf 11208302727)) (node (lf 128104447402149) (lf 13422362691) (lf 8707908129171172032550) (lf 128104447402149)) (node (lf 13490512069) (lf 7896026211044618059816) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455))) (node (node (lf 3288457225) (lf 3277175) (lf 8707908112678497615880) (lf 3288457225)) (node (lf 11215908654132681343016) (lf 7822131139562495524888) (lf 8707908145663846449220) (lf 11215908654132681343016)) (node (lf 16309215443) (lf 116559775957036) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 1130494775867523092) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 8707836057283482812428) (lf 48932092846101)) (node (lf 35737953443865) (lf 7526983236581629083676) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691760790363645214744) (lf 139650057355316) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007731) (lf 882796796832153638) (lf 1007731) (lf 1007731))) (node (node (lf 1400995) (lf 107213927071788) (lf 1107986671322202134) (lf 1400995)) (node (lf 8523341879) (lf 7084324430306089467934) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 116561923440716) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 1062958374113345606) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1062977065811017832) (lf 1335429)) (node (lf 1368103) (lf 1135014320159031342) (lf 1062939679261065252) (lf 1368103)) (node (lf 680003) (lf 864777995108745246) (lf 680003) (lf 680003)) (node (lf 17248821469) (lf 123159530176596) (lf 17248821469) (lf 17248821469))) (node (node (lf 900812294652502150) (lf 3473751) (lf 9002749773083725561864) (lf 900812294652502150)) (node (lf 15771984011) (lf 14228414548) (lf 972886377069330480) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 9371900844932887904296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1130512367516958732) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 3277185) (lf 9445399575458545303564) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 94568200896536) (lf 8781713147352444665944) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8265006131814288850990) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 137999849668630) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 810734798842003486) (lf 1098956382188994574) (lf 1269907)) (node (lf 499739) (lf 6715425576528734748700) (lf 499739) (lf 499739)) (node (lf 680011) (lf 9371909859828724056118) (lf 680011) (lf 680011)) (node (lf 70927023792239) (lf 138001997414448) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 1153059509154873452) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 963870386754863158) (lf 8707836070477622345764) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 123155906297886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 129752774959212) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3195235) (lf 1071931485487235080) (lf 95118293049483)) (node (lf 846771849111306380) (lf 1135030264486920288) (lf 1153055653616320560) (lf 846771849111306380)) (node (lf 13758980237) (lf 7084360466799689891884) (lf 13758980237) (lf 13758980237)) (node (lf 15906726091) (lf 85221680791566) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 918841536568459288) (lf 828739301008605196) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 7896026202248525037592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 116559910174766) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 130852286480406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14899470490) (lf 1008913529518686238) (lf 9076897040647423164430) (lf 14899470490)) (node (lf 2056363) (lf 9371810766343270563868) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 12885540928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023841345) (lf 1130522266074546232) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 7969624018563054534664) (lf 13221798021)) (node (lf 31339370061861) (lf 1008913531800387648) (lf 1153012772662280230) (lf 31339370061861)) (node (lf 1646665) (lf 8264925063722461151272) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130504670667014152) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 3285391) (lf 7969885227341442498568) (lf 96217938911371)) (node (lf 96218677297294) (lf 702645109988229144) (lf 7969885260326791331908) (lf 96218677297294)) (node (lf 12322920488879339946054) (lf 7527172396562072010796) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980484301) (lf 1062934733740933134) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759301653) (lf 878288799225069596) (lf 7969876222341210996748) (lf 31337759301653)) (node (lf 135252279746726) (lf 8265096191712208519192) (lf 135252279746726) (lf 135252279746726)) (node (lf 1777753) (lf 112162266251316) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 1130522264732368932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 794653) (lf 1134999473395925027) (lf 90163174998038) (lf 794653)) (node (lf 12685058221) (lf 139648446742556) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9372081002112122585152) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1130533261996294212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 8707529810309797806088) (lf 13356032135)) (node (lf 101716168319113) (lf 954875276826345539) (lf 9445831935316424818726) (lf 101716168319113)) (node (lf 14564270279) (lf 7822284270745919422504) (lf 14564270279) (lf 14564270279)) (node (lf 7047274535) (lf 1153006725885853704) (lf 7047274535) (lf 7047274535))) (node (node (lf 401421) (lf 3187075) (lf 9076861008551869251592) (lf 401421)) (node (lf 7717969971) (lf 9371657641756916432920) (lf 8560262136579375169606) (lf 7717969971)) (node (lf 1744981) (lf 138550008840236) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 882786895388696596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48932092846089) (lf 963856087936163868) (lf 8707908114877520871436) (lf 48932092846089)) (node (lf 106115288719541) (lf 86871887822876) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 7822284278442500816950) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056435) (lf 972868789379727398) (lf 2056435) (lf 2056435))) (node (node (lf 88253503491431971867082756) (lf 1008913530458210348) (lf 1108004263508508694) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 6715398556030482104350) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 123158993305676) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 1098987168514752539) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1099005862830047336) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 954862087988478004) (lf 1153011673150652452) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9298023791147809767454) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 123159664394326) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3293529) (lf 7231871349203642138632) (lf 9597722763)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 1107994367903711280) (lf 26941055082509)) (node (lf 15772262603) (lf 9298167911833444024360) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760168) (lf 1130531059214909452) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 99516339658901) (lf 878288798956634136) (lf 1044912086343401484) (lf 99516339658901)) (node (lf 101716973740181) (lf 8264925054926368129048) (lf 9445804941206451241048) (lf 101716973740181)) (node (lf 134704470204565) (lf 900815588220796974) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 16844718102) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 864777994370547742) (lf 9002893891570336563214) (lf 85837127663780156267462668)) (node (lf 417819) (lf 98966515908636) (lf 417819) (lf 417819)) (node (lf 1810635) (lf 139650191573046) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 138004279394352) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 1153059509289091182) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 900825483422752832) (lf 8707908128071660404772) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 139648580960286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 698136016694919176) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 3211625) (lf 7231952413996934955016) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 16913031292) (lf 8560172056890246201400) (lf 8707709974640019669132)) (node (lf 15906480325) (lf 98967589650476) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 1130494775464869902) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 963853888912908312) (lf 1044912086343614476) (lf 47832447000599)) (node (lf 31339772698647) (lf 864774696573861912) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 9371954891426951331886) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041811574325428) (lf 135250333057046) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4362330141) (lf 1134993975838007326) (lf 9445471637450629873684) (lf 4362330141)) (node (lf 4362575925) (lf 7896125283639350624284) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 8265096213702441074752) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 1130533261190987832) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 9076428662987640897544) (lf 2617319431)) (node (lf 57728185999397) (lf 1135012667535679552) (lf 7969876236634862157862) (lf 57728185999397)) (node (lf 57730333745223) (lf 7084360464600666636328) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667109314694) (lf 3178869) (lf 9076689871766028861448) (lf 95667109314694)) (node (lf 1071952929991475342) (lf 9297861658262689251352) (lf 9002902928456405270596) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 7896125292435443646508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 1130538755930636302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972893719) (lf 774704902311346204) (lf 9445615748240659480588) (lf 5972893719)) (node (lf 31339772813353) (lf 9371954879332323426328) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1144013269854961716) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365750) (lf 1130533259848810532) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6510092313) (lf 810742501865848876) (lf 891803990382395414) (lf 6510092313)) (node (lf 16980091053) (lf 6715371534432717832222) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 116561655005256) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1130537660042870852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899151881) (lf 3408207) (lf 828737101985136648) (lf 4899151881)) (node (lf 828755251310133384) (lf 13690830915) (lf 1044936275599491120) (lf 828755251310133384)) (node (lf 119310502125705) (lf 9371810772940340330536) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 76967626063884) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3416479) (lf 639588114377064460) (lf 1543675923)) (node (lf 12282388627) (lf 7084306412609045069848) (lf 9076770970644182138950) (lf 12282388627)) (node (lf 64327135043605) (lf 98967723868206) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936169) (lf 1130522263658627092) (lf 17248936169) (lf 17248936169))) (node (node (lf 119309428007049) (lf 10469531676) (lf 9076897039547911536652) (lf 119309428007049)) (node (lf 101717107875993) (lf 8264898035527627112476) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441666201) (lf 7822338321638029361206) (lf 119311441666201) (lf 119311441666201)) (node (lf 68727329366109) (lf 1062940781927301158) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517413531813) (lf 1144008871808360492) (lf 747687701318516772) (lf 99517413531813)) (node (lf 8657575985) (lf 95668115193886) (lf 8657575985) (lf 8657575985)) (node (lf 17114587351) (lf 1008922871206674510) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 1153030366660919366) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 1130533263338471512) (lf 155655)) (node (lf 99517413499013) (lf 107214061289518) (lf 9002758795676143108132) (lf 99517413499013)) (node (lf 140750441906360) (lf 98966650126366) (lf 140750441906360) (lf 140750441906360)) (node (lf 8657838169) (lf 15033172046) (lf 8657838169) (lf 8657838169))) (node (node (lf 92919001325701) (lf 3391829) (lf 6125057697579801018376) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 123158389325902) (lf 972885277557686320) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 9371846801737359360040) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 85221546786828) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3359103) (lf 8559928838321111941132) (lf 29139004497941)) (node (lf 29140480991253) (lf 9371702677753190219800) (lf 9445795924111591833670) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 7822239238048180518958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105581) (lf 1071941933398343700) (lf 2105581) (lf 2105581))) (node (node (lf 118759605084296) (lf 756694358199435294) (lf 7969741115451901263886) (lf 118759605084296)) (node (lf 7084382990303170461848) (lf 7379472334386467536924) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1008925627905638600) (lf 1008906378532208694) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 114852565098911132447113276) (lf 1107976778201088038) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1130534364192292972) (lf 1335443)) (node (lf 127005338443943) (lf 12080144436) (lf 7969876235535350530084) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 963857187447881758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 9372081019704308629600) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 9002758780282980319240) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 1135024762163740739) (lf 1098997064119550000) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 1130534357749841932) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 810731500307120152) (lf 7969732107153134878732) (lf 99516339626117)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 9076897092324469669996) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 954858784151945262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798484) (lf 138001997414422) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 990895282651873428) (lf 107212987547678) (lf 8560262105793049591822) (lf 990895282651873428)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 7822338327135587500096) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 138005084799024) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 5239505895649074839560) (lf 11074084997)) (node (lf 57727112241189) (lf 107215269249088) (lf 828753594659766310) (lf 57727112241189)) (node (lf 118210990497927) (lf 7379472340983537303592) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 137997836271624) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 9002839845076273135624) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 1144052856904466556) (lf 9445624779629170049080) (lf 61026184060943)) (node (lf 130305886822541) (lf 7379562415175108132908) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 882783600545136654) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 84023517546408279848181778) (lf 13087473688) (lf 1152998479011119116) (lf 84023517546408279848181778)) (node (lf 93696104730989123407855638) (lf 7822320290746845429784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 7896026217641687826484) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162423) (lf 90170355744804) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 532511) (lf 783718705078321192) (lf 1153002877057630228) (lf 532511)) (node (lf 8389107765) (lf 1134992876326469660) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9298122889031309770816) (lf 8389369933) (lf 8389369933)) (node (lf 141304358772929) (lf 891820488761327684) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 7305550239107557474312) (lf 4764917767)) (node (lf 57728185999369) (lf 963880277192015939) (lf 8781623047872106397734) (lf 57728185999369)) (node (lf 57729259970569) (lf 7084369471799921393704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1062934733338279944) (lf 16443547813) (lf 16443547813))) (node (node (lf 122893) (lf 3162487) (lf 9002983960264349253640) (lf 122893)) (node (lf 3288703017) (lf 7084261376612771282968) (lf 9002983993249698086980) (lf 3288703017)) (node (lf 5839167571) (lf 11543363628) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182190) (lf 738675560972320788) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5972893717) (lf 878307490923020316) (lf 9076689873965052117004) (lf 5972893717)) (node (lf 35737953542185) (lf 6346391615862070296604) (lf 35737953542185) (lf 35737953542185)) (node (lf 48933972287513) (lf 123157382692916) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056315) (lf 91269867372582) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 918828887084392492) (lf 140746078683158) (lf 417827)) (node (lf 8523358271) (lf 9297915704756752678942) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 9372081006510169096264) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1130522267014070342) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1130538760896692312) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1008901984982138926) (lf 891802890870849572) (lf 8412490009117514285188)) (node (lf 565315) (lf 100066161770526) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 1144052852273938510) (lf 17248821471) (lf 17248821471))) (node (node (lf 900803497552822404) (lf 3359063) (lf 7969732104954111623176) (lf 900803497552822404)) (node (lf 15772000427) (lf 963886874261880867) (lf 1098986069003108400) (lf 15772000427)) (node (lf 14564270217) (lf 8265096200508301541416) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 882790748511567884) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 8559955859918876213260) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7379472332187444281368) (lf 8781695132953935151192) (lf 64324987297813)) (node (lf 117112149942421) (lf 7527136368864564609070) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 1153059503249293332) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 878296495940796446) (lf 972855590743572494) (lf 253979)) (node (lf 864792845495894168) (lf 94568469331996) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627771322520) (lf 9298113876334496874550) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513899808129212) (lf 107762541953072) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3522863) (lf 1108015261108060268) (lf 872488965)) (node (lf 127005875364007) (lf 900819991971561526) (lf 9076689887159191650340) (lf 127005875364007)) (node (lf 125908377247941) (lf 116558836432926) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 137998641618964) (lf 1925351) (lf 1925351))) (node (node (lf 5167620109) (lf 3490145) (lf 972852292208689160) (lf 5167620109)) (node (lf 130303739125901) (lf 15033172035) (lf 1153049056546455600) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 783720898397323308) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1049465172316979368) (lf 1130538755796418572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7822122132367603810436) (lf 878307490654584856) (lf 7231871351402665394188) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1135002771931119662) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 138004279394326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563215) (lf 963877533244899358) (lf 8707908115977032499214) (lf 2080563215)) (node (lf 1466523) (lf 8265006121918684200988) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 9371864829330008408128) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 140754333728816) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 630578717843881992) (lf 13221601413)) (node (lf 31338833174537) (lf 963877535526600768) (lf 1044926379994775590) (lf 31338833174537)) (node (lf 1035937878814244998) (lf 7084333443002902364200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 1130494775062216712) (lf 7315693605) (lf 7315693605))) (node (node (lf 5301854223) (lf 3162479) (lf 8707745983091911983112) (lf 5301854223)) (node (lf 96218744414351) (lf 7084252369413516525592) (lf 9076770962947600744504) (lf 96218744414351)) (node (lf 61029271330887) (lf 105564659515436) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726061) (lf 972862741193359374) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 1144021517937393688) (lf 8707691942095406694412) (lf 1253401)) (node (lf 101167352135846) (lf 1008889885857792024) (lf 101167352135846) (lf 101167352135846)) (node (lf 1108004270019068102) (lf 105565196386356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204310421687) (lf 891802896575283236) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 4362313753) (lf 1008898681950502947) (lf 8707908119275567382548) (lf 4362313753)) (node (lf 12953559213) (lf 117658213859356) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 9371954901322555981888) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 1044942876092203076) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 9002650693891923230728) (lf 13355786375)) (node (lf 101716168335497) (lf 13423370312) (lf 9445777892120896274470) (lf 101716168335497)) (node (lf 119310502125765) (lf 8264961092519480180776) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1098953083653939208) (lf 7449944167) (lf 7449944167))) (node (node (lf 401423) (lf 3309943) (lf 9445777875628221857800) (lf 401423)) (node (lf 1466419) (lf 7895918115857467949080) (lf 9445777908613570691140) (lf 1466419)) (node (lf 14430134419) (lf 117659287601196) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 85222083657748) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410057) (lf 107212853329948) (lf 9002983962463372509196) (lf 3825410057)) (node (lf 11511025036863824265240) (lf 711654508266242076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 9372080995515052818484) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007723) (lf 1130511269750145062) (lf 1007723) (lf 1007723))) (node (node (lf 1466531) (lf 954857684640227372) (lf 1062957271447273494) (lf 1466531)) (node (lf 4228243487) (lf 774706002561171486) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 9298113888429124780108) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1130533262130511942) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1130533264412213352) (lf 1597573)) (node (lf 30239724216359) (lf 864790088998453300) (lf 1071946878650023972) (lf 30239724216359)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 138552693194836) (lf 17248821465) (lf 17248821465))) (node (node (lf 900812294652502148) (lf 3178841) (lf 9445471630853560107016) (lf 900812294652502148)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 1044943972181000240) (lf 8633859947400709554314)) (node (lf 5302231115) (lf 8265105207707556298792) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 972862741059141644) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 702645109250031640) (lf 76969035350028) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 9371720692151699734552) (lf 9076861052532334362712) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 105564793733166) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 3221446678) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 819741998096760862) (lf 1152999578522746894) (lf 1269899)) (node (lf 1007677) (lf 7084360458003596869660) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 123157516910646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975227999) (lf 118757658394672) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1130537662861443182) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 963877534855512118) (lf 8781623046772594769956) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 9298167906335885885470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 138005084799003) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3309923) (lf 1098953083654111240) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 1144037459110920259) (lf 1153056753127964720) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 7379508371979579588652) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 137998238924814) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230220957885309060) (lf 83568118751256) (lf 882782497342357516) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 100065759117336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9298113871936450363438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 138004682096662) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 122056462254222) (lf 10940039198) (lf 972858889278242836) (lf 122056462254222)) (node (lf 2056347) (lf 109961632350236) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1135012667535769664) (lf 1810525) (lf 1810525)) (node (lf 70927023611969) (lf 1044936279022436408) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3178821) (lf 8559919828922833928200) (lf 1105927)) (node (lf 26940786647049) (lf 12886237248) (lf 7969822193439333613606) (lf 26940786647049)) (node (lf 48933166964805) (lf 9297942731852075089960) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 882790748243132424) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3342703) (lf 8560181037701221892104) (lf 96217938911367)) (node (lf 130853629149350) (lf 7822122132363240767512) (lf 8560181070686570725444) (lf 130853629149350)) (node (lf 12322848423038629232654) (lf 900814488709169196) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980484269) (lf 1071941932995690510) (lf 16980484269) (lf 16980484269))) (node (node (lf 48929945346069) (lf 756694358065217564) (lf 8560172032700990390284) (lf 48929945346069)) (node (lf 135252212596902) (lf 116558433779736) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287348821) (lf 9371864822732938641460) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 1044925283906158628) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6510092317) (lf 1144006672784883747) (lf 891802890870751254) (lf 6510092317)) (node (lf 12685058205) (lf 9372080982320913285148) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 112163608428616) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 1071964473856475204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 891803995215036551) (lf 3457357) (lf 9002677715489687502856) (lf 891803995215036551)) (node (lf 128105521160357) (lf 963882476215304259) (lf 882806686598234160) (lf 128105521160357)) (node (lf 15638012103) (lf 8265006128515753967656) (lf 15638012103) (lf 15638012103)) (node (lf 7986864231) (lf 1153059502443986952) (lf 7986864231) (lf 7986864231))) (node (node (lf 401417) (lf 3219847) (lf 9445795890026731372552) (lf 401417)) (node (lf 12282405043) (lf 6420223625954293252120) (lf 8707836089169320017990) (lf 12282405043)) (node (lf 64327403610181) (lf 139649520484396) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040960233) (lf 882790749048438804) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715094446217) (lf 1008895937198424092) (lf 9445777877827245113356) (lf 101715094446217)) (node (lf 101717107974297) (lf 6346436651858344083484) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764505) (lf 105565330604086) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056427) (lf 1130522264866586662) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044227608610) (lf 11544059948) (lf 1099005860212703254) (lf 88255274414894044227608610)) (node (lf 4362543153) (lf 7084333437505344225310) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 138552156323916) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 1130537660177088582) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1130537662458789992) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 954870335466537012) (lf 7969822192339821985828) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 138552827412566) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3359067) (lf 7305658325498614562824) (lf 11476770955)) (node (lf 59926672416805) (lf 1144030862041055299) (lf 1153030364848504880) (lf 59926672416805)) (node (lf 15772246155) (lf 9371954888128416448552) (lf 15772246155) (lf 15772246155)) (node (lf 13282128667113555558440) (lf 1062926485121359884) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525703317) (lf 878294296514854936) (lf 1107962482066112524) (lf 117108525703317)) (node (lf 99517816152213) (lf 95667712540696) (lf 9076897081329353392216) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 7822320302841473335342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 138001057775638) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103914386137229) (lf 878307491057238046) (lf 7969885230639977381902) (lf 103914386137229)) (node (lf 352283) (lf 9371756723147742019612) (lf 352283) (lf 352283)) (node (lf 2056413) (lf 9372080996614564446262) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186097745982) (lf 129752774836272) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1130538762775740532) (lf 4630683653)) (node (lf 1384489) (lf 900827140743299136) (lf 9445777891021384646692) (lf 1384489)) (node (lf 43435608825863) (lf 9372080983420424912926) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990819) (lf 1130481580922486792) (lf 1990819) (lf 1990819))) (node (node (lf 774704907278172292) (lf 3228009) (lf 7305739390291907379208) (lf 774704907278172292)) (node (lf 1062952877763625100) (lf 17046986878) (lf 9445615772429915291704) (lf 1062952877763625100)) (node (lf 13758931085) (lf 9371756731943835041836) (lf 13758931085) (lf 13758931085)) (node (lf 9224444023324234301610) (lf 85221681004558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832446984211) (lf 963877532842246168) (lf 1062926485121531916) (lf 47832446984211)) (node (lf 65424767508519) (lf 8265006119719660945432) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 138550143057966) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 138005219033110) (lf 2023543) (lf 2023543))) (node (node (lf 6509813789) (lf 1144001175226966046) (lf 828743699055116308) (lf 6509813789)) (node (lf 4362575917) (lf 8265060165114212745244) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 116561118134336) (lf 6510321693) (lf 6510321693)) (node (lf 141304359002337) (lf 1130534360702631992) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 9445363544462503018504) (lf 4764803079)) (node (lf 57727112224777) (lf 1144019866924638272) (lf 7969885243834116915238) (lf 57727112224777)) (node (lf 48933166964745) (lf 7379508369780556333096) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 972862740790706184) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988618) (lf 3195253) (lf 9445624753240890982408) (lf 95668115988618)) (node (lf 35737416622125) (lf 9371648634557661675544) (lf 9445624786226239815748) (lf 35737416622125)) (node (lf 1679561) (lf 8265060173910305767468) (lf 1679561) (lf 1679561)) (node (lf 1957999) (lf 1152999578523361294) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 878296495806578716) (lf 7969885229540465754124) (lf 31337759301641)) (node (lf 31339772813337) (lf 138548666662936) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 8265096207105371308084) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280234678) (lf 1071946881670430756) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 794689) (lf 810742495423397932) (lf 101158828245014) (lf 794689)) (node (lf 16980091037) (lf 7084306415907579953182) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 117661166649416) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 1130538759554515012) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 3457359) (lf 891787497707847688) (lf 4899282953)) (node (lf 1044936279962468516) (lf 1135019264605519939) (lf 1062950674377408560) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 7822320299542938452008) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 85221546573836) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3441021) (lf 6051171644292049518604) (lf 12013707411)) (node (lf 16308953267) (lf 7822176175558769311768) (lf 9445705852119044259910) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958121) (lf 1044920335634071572) (lf 1958121) (lf 1958121))) (node (node (lf 101165338624136) (lf 13087506460) (lf 9445840928222028414988) (lf 101165338624136)) (node (lf 106115288703145) (lf 92369446043676) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622493385) (lf 8265060179407863906358) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329366077) (lf 1130533259983028262) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 95119098552453) (lf 864786796906020910) (lf 6789149506826970382372) (lf 95119098552453)) (node (lf 96718788228421268288241712) (lf 9371729702649489375262) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 14967038111) (lf 14227767374) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 1153059506604736582) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p35100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231642688c50d3905162088443028a1fdc432547d8cfa14d4221547ba8ae017ca3cc8c301021fae45387eaa8ef1a440378450a8eb010ca1a54738cb21aba9f4c1e127d151c60f1946f8cea019410f444b8832112aa36c1e301fa055419e821f28d70524a34c81b0fef23543fb546784f6124c04a433980e6113a19ac339074a0cd29c9c075272551962ff854ca8c7047c2ec8522a8c3150c225545fa8be1ee43db8ca4a8bf32743da8c9e966707a4026820a86d70dac1ae836716651cf63928bca8e6f1cf43148736a8bb008405b9352a8b7123c30c54598ed2171c058878f0d8a0aa4480882791b2209aa2bc6730d41515633482128a1f143c2da5453813a02faa28c7130e69513e389944d8cca1cd21a4c3490771512e43988fd10f94d36165876b26994f3e9e78372a893213446241f983c200e415181f8a88f027406e5445813a0362a1ac09d01851d8e3b987710fa11d7e3af86310ec550ce08c9432847b07ac349823c95cf50d40ed8ae6a887510c56d81bb15e1510e0e081cd16e951060ef81db168150f6a1e943f83b607646e5543d9682077c5ad543b868e210648688f3108150e60ed943783aa2b6aa1acae7038230d2a19c5d9265d50c62a5875aa85f2b9ca16c1c12857076460d4ae795e207245ad4acf839a07645d841a9832206a2564cacf03b2071c0e98ac8959f50ac56781bb15cd50ae0e081cd16d52cfe59f942983be509e0ea8bb0a84b4f7c5e881cd16b5508e04e80c0a843065c0c880c0a83f218c46fc8f711bd507604e80daa83707b4146802aa8334cfc1c2812ca82f0cfc10f5415803a1902a09c681088310442205411882201a422148e190222354470540f85ee0ee2a06c1eb0d1e1902a05c8f70fcd20d64758834a8131a7ca03c21d280b038445d483191ea20c2a01c86111ea1f92a00c01b0042036a9ffcfc106123c229fec4ff27f723fc444c8f311114fe620b848927ef012421b53f58c821dd438c85b4a7e70f8c1ff53f187821e02212c40f08494fbe47a8860a7db0cfc63453eb83c207e23c0c7690f0139169f58e4502a239029f5c16502b23b8a38ac7750e2a16d29f4c3090c9600f40fd53e78c92118c35053e586de205447a8842a7c71cc43c640c98c021eb2062c0c5002203229f0c7730bfa1d5c3d5478f87921b143c245918ee617e43e387ab0d160f4c2e8878f0d6604da258c5f927c112b6256859109614f863b987c70f59200e3ef8802a7bf076c0ea81c915912cfe9ef8ad903a62cfa9efc1cd03b22eba9eec5db0f1d04de3b8878d0f1e1c4c32f8640826304c40098136812f07a40238667065209d41084095812e003c04a47d980a610ca3ebc00d0fb21f5a9edc6b909414f6605084b501854e1e48388a8801300240009386a7af196c21853d58cde1a8a583c64b03f12bde57b86e5160d14662a184508a1b143428c85b4a7a70bfc1dc4845901a21129e8c3d907ba084a999d333178202c45c747af8ee61eba9e7c8c1108f235442353cd882e07a402a802aa79713a42da53c988e24eea9e3c28b05691fc600380010fe1238e45d88cf91ea233a3eec7dd11c53b5e76c8ed70b694f1640688bca78719a402a8434a783229c42f47f1821e1fc42b6480d91ee20329dfc7130ec12be61ad8af8a77b11dc9ddc687276d2d1e27c8b46a77303fc1dc40a7832e029a9c3c56d270e109a44dc8d51135113620c844ca76f106422753b58d1a4ece34a82d6a76310649d8534b874e0b62402c4d70fc2201243fd34b10fd4ec634a844ea75f07ac11e53358ba64cd29d6c3db034d4eae094811900554ea608a812300554e9e14582d8834f17640d353a58baa1482229c41908a54e8e1c29372a743106434a8452a71f06449c7539f83d61a5411e539d87a210229cdc7bd0f8a37329ccc3d308114e362ec811f0a514e160c8938c90f7242443d47f391aa1fca465c8eb119520f638987328fe34e143f847e38fc620f29cbc7710f1d4e5647b8858a7271a5411d488f9212223a41bc837111d1f863f0887e904723f4411539191f622aa3efc7df11254df60c8937ca71f17749c6c3d103514e2e42f88a710254e261e79368a70f21649c2c8f711314cde2ee9336a6fb177c9be47a98ee61ea29c1c6a12703216447b88bca6ff064c0cb80daa6fb0f7c0d4537b907623cc47f4837921220da9bcc28b05ad4dde312875ca6eb1a2c3ae5373879e100a9b8c38508054dbe1c0933ca6db02ec0d4536b83da07bc1dc536985160aea9b3c3a705ad4d463b49350a6cb01ac048801101b54d5e9ab83fea6c707f41ea82b4a6c3214441cc8fd10714d7e20d841d0b694d76273853aa6b70bdc9acc28b07aa0ee29abc8fb10a14d561eb811d265d2b460ec81d315a14d4e0d481a507ae04ca9a8c5cb0f0506260928188a69f199421b49139016038647a881481bf037c00c80e09167244c1ff88538fc6214a417c7e3105d1f563ea88b30c454d369a3879ea697236448753498106061a9a3c90f105b2364416482b921220aa0dbc193036d4d16274852291f723f447d53439222201e4588806920f242448353418b22136a99fc37f267b0f34201533b87aa0ada99cc623117623d44595337832202f499ac3db03514cce05680af19c14cc631b862707be177c99781a70f22047439c41a78322047c0d341b5832606d2997c191034d4cb635f83b30b69) (ReplayFast.packedGroup 6 0x6449a953318cea5022996c6452a1d2c1e33a9406922b19e4a4f48eb80ba23aa484c06928d523f61e4945891eb1ddc99648f38eee4cc2476c41728dd236e22e950291b301a4a6248d5882251f245cc06929d522de0f08b068f1f1da43c748b18ee24f8a2c8c591096122be3e1939a914f17749b647878ed21e1a0fbc1e103ed07d60f081f483f707840fd419d831a0672211c40f084510a620784288363063c0d8422183c6088210cc1e30431110e2088442843b078c10e421b83c6086a3d0c76b0f411e763b5879c8f371dac3cd47838ed21e0a3c2c7690f091e7e3b5879e90ab118ca95480990aa2022440c8b1115d21e64588880909b22c443c47ed909a1fb23edc8a70fb52276453889c90cf229c433487791b221da437c8d910dd1fbe46c87ee907723cc41d47d391fa1f4a1d1c8fd074521ce47e88729097242442548a591aa2452451c8d511d9003647a800c8e23236c38846239172188a450c8b70c45165e4518596913f22942cb484b913e165a3e9c8a10b2d0e8e42583a2801b1f4c00647db8fb60032a70c19129c154be346844aa9db018ca76546782fa519aa52c0692949530e22f94c28673106419c545583d251520fcc64f03f1504e0349412a7b7106c9ed53dd8ee24f729f4c25d27d11f6620b87d8a7a307a49e853d7882e4f5a99ac1912669040e0ca81028e3f1dd438f429783da0a5a3d3c7730f4d1eae3b987aa8f5b1dcc3d6423983d608e211bc1eb046d128620d84a0834706440d141a5832206920d5c1910355084e0f48212842307a4108420d83d20832107c1e9041d08d60f582348867105c2194439882e10e235fc7770d7d1e363b8878c8f171dc43c547898ee21e22228c41908a10c0e0f7830289e71074279420b83d2082a0d9c19303651e463b88790a6a30f2c9a84435882e10d2218c417086103263b980c8a73f01d49cf53c3882e4f0aa37c4bf08694f3e1d68350857f118c9e7421f8cea078ca02821e85730ae41d382bea8d301940f194f728d251baa40c463290154b634893b6aa5700fca405529804202faa04c24d2811549e03795258d1a4edaa91c06f276151de23e84190a8651da262c66109895486036826f2969207e426881eaa1f098c34f54d984a25362a5fc59b0a91501e12681e327aa0b14a0341498e1e14d41a18148a92f1a2ca87540983c60b14a0453cf807e4f9c9c094808ff30944a4b414982921d2ca5f87f891274f3c34e453b8b2e224c29d5405a80a1a82a8fc01101b954763eb8862aa37088ca23551983d60d2c3498236a8bb1774a2e54b583d652d2a30c69128c1545e455888791fa221aa40c40f0c925202a8ac52d1bbd542e208950aa77f1a4c1a593bea74301d49d0451b820216d2287c51b0a1d109e2078426aa27191c350551183c6087aa6cc1e30cea5362a4fc1e329da0b24a4f550f8f461d6aa86c03102d60202a85c52f0885521e0f19486aa1314540bd858aa72707ac1a593929127224c47988a2aa0f1924a82c66f0d3d540e3239456a96b1a4ca5a5501a702515aa24d4490fd953de07e8157029151b60bb94f68a8b151c2a248f7903e188c42688b88a17142c2da48f180ca51b2474c687089f1064037844e916b158c5ab400b8cee1ac43a588e911e223dc42688b50ff2188c0058148919323dc46454ff8ca213f439448eb849e0cfc9f2941691a723ac46954fd8542193425394d0a9f7017c0a980fd28d70d0c29a946b294953e60bc94f7808a024a46bc6e9103e213446b54a38cb6528a472c81f0e5221344724815902a23d442194af82b652baa51c515294521264848849074553d63e28408a9e705ac27d856ca9e30f5419b54ef8e261d6aa76c67909a61102a75c33d294953a60bc8045011d218643088f5112e15b2a65d4cb0285539e20c868708fe113aa72c1eb2725538e3a594bf103d14a6022808c8a4b14942cd8528a9ab01a4a6a4437882e10daa70c5d90349537e1d682d4906320c440a54dd869e0e9420154b9891652e2a6dc8570feb23d43fa54d9867a087a262c417009e1312a5dc86729761d2aa6bc32b0a2e1ce218ec325063a0ee2a6ad49d2926505e0f19416a9a70b1462c485990b213e447b88990ae1534635886caa99f14ac3af54cd81fa0522a65c1ad2839532631986350055531e16080dca98b10441a1947d294a524ea498866898b131c21a44b7898a12dc2da45458a8a16d228cc4190d0a11ec28c54c380be5272a60c717077152fe42688f0a97b23dc45a8622a977229c477423b83d608ea42fc03509ee4fdc39387dd8fba217a473c8f511cd52e632d86aea96f1dec71454178cfe505aa5ac34b047552ce2078035084d52c63ca8ca2a95f0fdc1b854a3882e528aa05d40b10b152b60cf8134a95700d49fb54a983c619fc1a1821ea94f196439c54a380a6528aa52c1e30d02087aa51c487086d528616080e2a93f219ca49821ca93b104433e852d0885526e0be8094a93318040da48c5918a207aa4bc33d061a4f94a385495801e007c3328513086d524e453881ca917219ca45869aa9231914350548f8d161d9431b86f4a91b5224350548b914e230aa44d3ef1175521e162821ca7ef103c32884f7084d154620c847327ed153e2a785a30aa1521603a93b0a90713a42a6548189f2109a9fcc6650a264fe29a7c417269d000e02d814900060202a3fc34328e1)) (q (ReplayFast.packedGroup 6 0x19d49588249028a01a410f92f127f24c9c32388c52b45087e1b9927100d24ac4124864908b2087c19e91f886e7051424792b120664c8c1319569028a155481690312b1a09ac92081e10c960dcc1858309264e47449fc804502f2145c9788133008203ec8fc883f081e19cc22c806728ae557c45e88bb272a1f5c9f78425084e126422185c109ce17ac28193b19112165a1b9d0332646563413592410c960dccad891d086e756341359241256240cc9918263276201b49f48811108e0dcc047558da56240cc99182632ad201b40a294f923a231941868309264e4904023951b8cce08429d8c049008e4bc49d89240a06755a40368145256240cc817849304e6546c34494f9248251cc8e88255264e0c3c6325569828a5634ab49323092609cc3449472aad30514ac693f925e20c1403683592562098c32493b12482011c1359569260a1164a2b88c1108e0dccacd809286e74ac40a783f706e54ec6324806d299656cc9d8558d860a0d64993958d24820cd432995b0a7634ec498255b180da051492092b104aa56c413993232b6653a2a65c04108b2532c0fd55b3828a115423e8489260a4bc4a2b80412b3f567c45e55b1828a53e4acdc48f02895636135804700da05142478090aad309aca72955b85ee0d4aaa3c5990a99548e31293b6aa3709e4023806d2b5d536640688bd0d3d532e40688bd28ad4c96461861aa62f211c1b94da180d21a04a43484389f2109a41fd523260905160a295b123650516ada9179008647e498b92b100d620fc048808d08aa053c421927100ca11e4982852f0d02110c431886910ce4e5440f88c32ae64b440bb91d101fa05140d6944505820874120956924824c8c04b848b264e551c978484380d656d48bc8043107e0244ad9806b107e516499295b522f2010c0488455013a47e498b9033205e019c29786790886218c43393951186210c991848b2b5e1a249789241047219540208425059e128c061942307b60ada421c06b2ad253acad492f0907f56d48bc91f9262e08fca659241107e1154421927104e64c8c3258479260a019c29786732ab6110a421c4552b66019411f809d00d614bc340844310d2207cac6483fa62e47e4ada91792996490403580432562023c0a7883f25a209bc13d838502ee49c499191d100ca19d432580fd10864c142a7845d0a5e36840e381449087210c99895a09087566c97888ed0c4a0ce241fc06b0086023c8fc94cb248208fc04e883f1086211c07088c12b6e5364991827324e20194a638218a9b30d64920823f00d61a5c325827f2a365514a6c9324ab6f01ac19d833d24e254f4aa29323264a192ca6cc66f0d3920fe11f94d9067620fc19e932304e649c241fc359029e490411f806b00864ac434b864b04fe5514992866f0d3a22f440693e923a20fdc1b9830b264e4d3c978959b107d5366ac592b0a99708fc04e806b04ea09ac13c92d124e24c8c0b180650cea536419e881b01c21fdc45d93e725e24f3407d94caab170fdcac5538b8caa4fac9c58426ab37118c22b959b264555a6958826304b24b4492080972ad24c9aadac0f5256156ce23c9304ab6303bc95855af8d121974ad6c23b047208449ad820eab5719a410855a98092121404855a78cd2083aa8ed50b0a5e218201bc0fd013600dc208951d2a155696023820a82870cf40a155a3a9b247e2ad0d525264923a64749304ab3f20340fd559d80de11fc04854e780de539aacdd3bd26091fce3f98810ab3301242458090ab2f0d641aa833d18d9565608e83d72b271774997483f8082192c34f88bd272a203421293eb09460a64a3a43478cea094c10e413f907e0d1a04cc05d04a65432006c68100d2078c20880e127de5644a528443013204fc00655918d0201a4ac7c0e12b1b531c10e554585a61a3c9d7545985a651628ecd1d90a5e5512ac5c16306e11446278871b0205142e288850a828703f40aa8142aa17019ca8555898e1e4fdc3a588a310b91ade1bd8402855f0abc35b91d6ab0f0bdc19755858e96228c460429385261902ac1d3810c355606081802aaaff14c43a5557d917a1a6aabdc1af0a6a309aabcc51d087155de35d91d7813e0a5a352c6a523ad55d69c0869aaae7092445c557189ea1622ab7c5dd2a9155b627c81570ad955ae44d8864aa8752742969542aad3191c34d556780ca5362ab2c32b0a3d216642c8854aac71a3422955618b9a148259ac163068214c459a555f8ce61104324948caabb128c211555ba7de22eca2b55598ca2109aaabc515086d555690885312435554e3249330aaa30b0c10e554f8092553632d8434aa971a14357554987a24cbaaa3c03f27ed551629a9238a3b3476429691daaa87219444d856eaa83149c2c3553f9a520504682553d84e601b4048553b8d0a53baa35d46b244247fc126920aa45f17740d246a58a5e14c491746a3886a10cc33285228c371a9430d86a2aa7322ec34d534f8a3a4d3aa9bc06f089954d60379406aa6718040db5531a9d6192401f88bd272a109aa95c6730881543e03082c30cea0872a75c6490d3d5316a4994a4a93f191c352547d8f9e102aa3dc5fb036d51be2e981a4a8d751ac9098249240551ae128826323f951663478238a863173429354098d2a1142a03c68708a14f8e3499430a73701ac9db414580ce051242fc46510bd4db6230947aa6a7) (ReplayFast.packedGroup 6 0x1cdc95a5675823e14829e7c223279e0b5ab39c5d326a959c608e966f87be4cbab0bc3df26fa130c9ee56098dca0b2ab03cc212c2e3084b0483d12c0d59b61c0947cacd71f1cb2c564f8ba2593ab04cc212c121f3c20442378d2608dab34c0a9034523f614482e111f9599e3e795e4accb1c9418a566387a21adab30c0450121597e1e987cd23b959761e99396acb70f4c3e68408904b17d41f98749104958862e983d1265e1f1c2fc9621080d59661e696578702101a11ac071046958d6b1a88feacab17e430c5653823a068ab28c663041d20be165882f09b5593e3e69396ac9b1c64279564b8e3657029a1c3cd081120960a087a1268606c2188c3c305e20d740f98311104a0aaab24c663041957862e695e0ac8f04140d1564584460b5ab21c7cb0815590636285c70f0d58fe1ef9396ac7b171c3c747158da24f6438a563b87be069a412c83b104958e639295f4ac6f125c25756359112140ab19c22d069d1b3e36986cf0c8158c61f3879cac5f0f1c3928782ac5b0de4201561387ba584ab15c1fd065d58a63308436a6af4d5c3c15627abba12a2b11c5d32c4558962fc87bf0c31588e99a932f009602d4088802aac4305ec30c561f85e257d61e395f50f05584e2e89612ac3b199421a561b8ba64cbab0cc6f305ae01c416c5617838e368a275c4eb02055856122924eac271f24afd5611856a583e3318210ac1b0e149a447c18f821022b05c4e90a950d1610b8344ac1307246f0560783762edab02c5f70af61862b01c12506655806038802aabff1f3cafec3cf081157ee36b93969207240c4408608921f39c40ac8f3a910717ec0da48098d22112a299c0d30be61dac37284db10fa220c3f087d31012243c0d885330f4157e62f8849710fd1c5638a8738abef1b943cf48058be6050421e8805036157d69bd831490ff1e7c43f84daabe70cdc1d682b6abe304ac99755ef911213faaf6c5f1087a1d242ac84e70a6d57ae2e99548abd31d243ce55e18bee5782af3c3c30b8202cc086819cabcb0e1420555e38f8e4e723ffc7ff033957862b98618905f20bc44147ff90ee1ffaaefc691089d57764268902abb7199c10655d9894216d2aebc90110ee12baaeac3752679574e28b8736aba3014410555cf84460b52ae6c5d32709572e2e981a8a3bb0dec203507fa3ba41fc034806720f141fe8ee909f00ca41fa8eec05b00ba017c8ee540380ba117c34080812806110aae4c65d2b8f011c107553588fe54d21b7d24106160dbaae2c04b026a06440d085b4ab871a0410e55c181fe0c0aaa2c0712a8956fe02580c2ab7b1fac4619456aa1b01cca92540b80625434a059480aab313f4aac545980e25162addc7eb118619d435055b98cea4f9aadbc3d1080556d625f87d8ab67013410741398cd204e2982c051260956c62ff81b6ab5f1c5c18154ad809652b2ad1c0510cce0cb410855a1912214daaabc04f086511be2379556ab3712fc24093c2a64f192c993558f8cd2015421c532588ea4eda35dc7eb26490a5e35d82968faf00d4040413980aa10da055c41103c2016c01788bd1176230c40693ef0fd622dc2218081027202ac3eb45418a8214fc2da410f821e07eaab4c46d11d94ac63249568a1eb14543ec4145828a43d407b92b0ab1b196c24188eca69f014c9a748ed809e23b2ab4c427084a547e2e084e7293712bca43c877113d4f2613695ae907f196c41f538b8a56114a991c67b290d4c1613b865d25e30c9c10852d180ea4f22920c30b248149c632a8424a05b1a1c81652418ca607ea422c17101011fce24e86be86df21141b7410f8fe6043a8fcc4f92715474604095910fc946ce32d84870d5d31a619e8c68a0671974357502d88ee0ce223dc68708f61aba41fc4710869087e34a8238828b0514247821f047e20fc0a2421fa066010c0a2821f25a205f4816930500de11f4047502da066010c0a2821f25a205f481686730d024c8c938849304f645e60368092a05b051410f92d1205a519c991502da066010c0a2821f25a205f49589179003201b403592712366543c40b880d091e025413a9241205a116497884bf0866030c28a829923a200f445b502da56240b48bc806d24e201ac8d994052a1d45e68198043028a087c968817d2b36023a819c21f25a20514958917923f240cc11f827504f609bc920932324e20a7401c867500ca22dc40580e12aa246cc035949b08aa11f40069304a93740cc11f821f25a209bc93892b123f2019413d93230cea09d4920917900720a7445b880b01c255448d9806b043a0b040a2817d2707547c0475033828a087c968817d11d3123c04a483f843e526c9684373a706109210fc14506e649c410f9323092620fc34088e8907f20fc819532780720a749f5483f828a4c9c92086530caa20fa993c21f26464ac41b9927104920d6413c91f906aa0cf46385033843e4c8c958837324e209241ac91f906aa0cf424c8817101a40cc920827918e140ce10f932325620dcc9388249028a55a497893f929464c9c8e8830d206555a61b99271067a4ac412481452ad247440bc815b166d55a601f830903f540ce01e81faa063563c405449980ca0cf4a88421fa5620dcc9388249028a19d410f930500de11f4816869d1176038424c806523f140b60a286490c8e20fe97893f9264d126633a821d058a568210fc37324e2))) (q (q (ReplayFast.packedGroup 6 0x39ac02280871e0e0424588498b894a0ea41d982bb0b6606540c885a1032e4f3402884c913163f5c7528f07094e0a840cd8b8893b73e0480c898f8d1208e24c5c5a10b66065c0ca93cd0992129402383a907660aec4c596a9032e064c150898f094e32b44ec80e313d5276665685a904721a4c3d78ce30dca336a4c5c051008e065c0ca93cd005a080cb54898b131f03cc72b498b85420644253864d29fa32b45c48cb9119a0b149e08425085204347758e4104da119c77f496181da39e2252c3a907660aec2d981950b42065c252898b03d207c49e684db13d200ac2648419131e258415096af1d4a3a3c7498e852d5a0b5c1628e9b04f21ab471c845b140525862d085b309920ecc0c88ea1204a5aec16b8f7d058a28140598960931f0ea41d982bb1316065c0ca81e9005618ac10984db0322064c4c796b712bd262e25283a907660aec0ca81971316276c50a89d905ae07ac4fc802a93b328540cb819313b227b481282c701b23b524f6c9d9032e064c0718195032e27ac0f5802b082e27b271ac2c701c639e250aca152d563a824edc98b094a0ea41d982bb0b6606542d081970992105c01581eb05ae27944f589d9142a276c7504a15853a0a847ad49eb93d60b1c1618f8093d716cc2d485a10b5e3aec1628ed693cb065c0c980e2931712941d483b3057616cc0ca85a1032e064c7cf8e871f463d1c4f282a30992105c01581eb05ae3d9c4ec82c901c63afa252c3a907660aec2d981950b42065c0c984a51f3e3a1c4f48f47054627942648417005607ac31a898b1ece285411f8e3503f23e4c405868100d2038410e82c101c627ac0698ebe942b07ac7b389c3048e1bfc7cd49e59e8e0a8c0ca819713ca129c7c78417005607ac3168f67086a12142418e51050209144e149e99d0e3e7c1d483b3057616cc0ca81910b42065c0f493cd005613247c784a713d202b44b649db9d0a39e474082c3053e276226dc195032e276a252c4a507520ecc15d96b1032a065c26d829f05423a040f4802b0542065c0ca829f1d024f342d085b309923a141d9937f05aa39e450a82c30d8a281250ace8507660ea42d082d51cf20b0c38093971429276e10781e90c5600aa26dc3a907660aecb5884a509b616842d984c926fe276ab5bd33f037a278ab5ac6ff050127960ca819713ca27a401549db876606540cb819305aa27644f6802b13d6262c4ed89e493db064c4f689e9131e276e0698ec5094e39e226dc3a907660aecb588195032e105c9e6802b13b6136aa50d4a10482095c72654a19e86092c72449db8906121414089c30c3b187412c824d1e8518767ab82411ef1136e1d483b30576065c0ca841700561294b5889db2942136c742937f2d3a187473c54a184b2090437f8f7893b7065c0ca93cd1e864dfc0cb8195082e00ac9e6969d1d72187616189d889b7065c0ca8417005618b421a84a30326262c4f5864f03f2203c40688cb117a1bfc9bf969d13b2034c3658ed10c3a1a72252c3a907660aecb588195032e3a847be84a5005607a431a8f5b053a09044e189db1fa638d47f684db102e203499396b69c6b4edc23984710501276e1d483b3057607a47ad8ea1053a06444ad85b30b42107c26480af13c9136e0cb81930d0201a426d44a587520ecc15d96b11efa3a8436f81970326105c20c8fd31fda00ec3408069094a3d6c14e865504824fac4ed880a894b18ac10784a5202a09e4b5c49db81c2136eaa894a0894b08fc7be84191fda01a434084171fa600ec71a83b30316064422c86492d6a4f044338427084a110422185c1094a139c2f587d310fa136c06582c305aa258405989daad6b01a4340819703262074a8794a1843a528476a56b18b6606542d0819703d600ac20b862b09925ad475096b11eb6083cb5dc26b2d7303cc73356b183220a74b5856b78dfe4052b5ac5a10b66105c26484192d5e0a7c32789e92d6a3a3c74980410dfe3a6c339845904b25366a6c88b6ad6b105c01c84a72d6a1bfc7e756b5853e106420b8fc70c9e19cc12c88b72d67203445e869cad5f18ac20c841703225abc15096b193d202bc4af56af832a06447478e931d021934107823f04d209ac1368e8b1c723a6c01a846700be19cc34f88bd11864e543f58427010213d40a78169025e39eab56cea51d4219141d483b305763a1c0ca81971d0a0b5c16289d9053e3a040f493cd00563a3c20c8e9300d2116499849d9832a065c4ed89d900555aae14f8e80ad53011c71c96a7832e064c07680db1cf122c62eb83d911612186296886129392dae0ef8b6a841b0ca410656a584460df414256a3883a10642a556a18cc2197c28f569f8d7216d2b4ec1ed03d60b52b4dc5d9014a02742da83ab03515a669be804b2cdd5a5e27485750a415a562dd96368e5f1b4436686408e571cac3978640a69b0a24068934cad2718c43128738ad23135cb47c7e111295a362ff81b4a69b0b841f886e526995a2e36a84c8872719949a78437055702ec0d542a785560e4c15356758aee59d25b5c1d503922daab44c22906a95a1e1ef878cabaf171caeb9640ac7f177cb1f566f8bbe59ba91ec3bf05be5a0a902d093247a094c90256858cce084ab38c5df2ce1538608f94e0aca70f5cb29478f8b76240c3c7568385120aa2b40c4e7109559fe1118354acfb1f0cb3dc6f30f5959e627b8ddcacef) (ReplayFast.packedGroup 6 0x1cc76a80ed1f3d3a6e624806b1daa03bc7cf4c49989212924ecc66513b131267db9015032653347e98c490086399c233960698933edc80a95651fda5494812866f083253347e98649032a06440cb8c49017e3de4015833905323df40f48ed51eb601841648041048e3a6ab4ec91327d555967db901503265594b0354cd809e5332ab2c46108b2399c7e98043299b12fca10540387660ea40c881970182031402682b6a03b116c2204fb79f6e399c9de8fed03262564ac68fd308b6581a7dbcfb7094a406602180909f6f0ecc1d48191032e09e44ac82b7008602fa7bcc195032e07ac03a802a9d3753349f54e93801e1292747c3270a453a162c2857b08953a0662493b6942b28541518f469cff1914129869e9cf7270c037809502fa271210fc075043d39e673c8f6704ca3de273cc24b04a63e6a656c4a7195938e61a78249067a3132694c4bd0575338e42488a89713134c6944b7782c214bca014a0b86fe02524e4c95913923a1c07880e71ca201ac75f49c981ee03d40778e3900d639e24acc98f139212944e18959011606440c98ac9094a0ea44f2c7070811272673f89c913ca03d480e49c98326581c25283b3131e1bec4e189591cfe0b6416b80e304e603d47478e9b08b23a4a4e3c4632c0d27164e389c508b2118c7f249c79f8e3f3c22e8fca938b282c7f449c38cc201242428ce292b32e2473f83b3075225640f481eb056a18744e189c5053a4dfc0f58e852d3a39e416189c6938b06444ab81e9015a3a024acc98f1cfe256402389c501ea3a024e2c98f12b20ea41d98047056a27245bb80451cfe271414e8e7a938b27241d483b3131e256402382b5008a271473f819103263edc74790190112581c22c8e932a4a038c80ec0ef1cf1406674785a10b5e025424785211d2e059c27c8afe96ef06440c98bd903762dda7dbc29d2ac927264c78959008e271473f82591d0203d473f49599712263c73f81950322065c0c9802b0c56256404682eb1392259c0dd899e96f313dc54c49c998920ea49b786b7042208ec30e4959832626240c881bb12b127164c789c52d5227224e2cb891d3639fc1d983a903d200540f582b51eae187414e89c49393129437d89c89417115c80049c997123a6c4c78e7f094a27249bf8b89203239fc1d982d91da20b1c5c490191d36263c73f83b30752279410f82391da23fa462484d3008e0ad47ab829d195d272680c8fcf076606542d085af032e3de416b82c5139218741248663008e08447db802b012e0c9c80e85271dfe13f450549c9832a06440cb8b79139200ac022819b1dfd136e02384daad5706fc52a56a9832a065c20b804900555a9e4a08979037226d24e2c195032e270c4e2802aaacb066c5bb49d989022762a66c91304395326a64845f08b63f2aa64cfc708ca3f929e6c4552a4a4ecc234846708c24f329d9ce5b08b2395a071c3b3032e064c07193b30671520602c805b1d694f367e589ed1f8d27662898430931f276473f898f1c714c9e03493309faf096499349d993b239fa7afc05f08853d0e19681349e0f1acca064ead848e3d1a752c195032216842d7812f2aca04b273fce8726fe39fa745c6710d4139fe0738ebe9c6b19842408ce3897a10d265cc05f04b605d40404ca7936206f45284c49832a065ca64485f8ca2217a5c4c70509492e066b58b118f6a35b233bc52d2805129625286771d0e2c447c7804917012c4633b8e871f3e129458882a31e8e011c5c0c0f11ca12c462d085b3083e132433b8e871f3e129c1d483b30576338233bc6771d4203a45014a058326581a501d37f1da927b623a952493d74dfc759498fa6fe03a471e4677894a19dc4ec80f5005a38e40248047008a3a3c50a8e811cf6263c3268259116e204c40693c1117a520474b848f2a4a3a4c4efc45928ad276e22a861a93b303ccb53498f8dfe3a6a4c5d37f1da125860cb819305a6038a466c8cd27821092419c80d106519de1d9867726fe0b6247ac1531e2119de33b898f032e064c07488f501c638f247ac0f30cef263c1d483b3057612944c589db142a16842d485b30b5e23d40168e811c72193c12b93eb101603844ec86771d0a1b8e02e93228cef1ac4740864f005a095c9f5880d117a202c3fa81e1002a005c4f58e9b0d1209c49d786771d1e103c37187d50e1a1aac32046e38cf23a4c81689608cef3a2c74081e1002a005c1d483af00a6196c73d832f0c820c2438689df194e1f5433b86e31d5a1d3c65f49eb8cde1a7c22a846708c23a3c749805328124e7c73d8e7f0a560cec4f4c05b02a653324ecc3a907660aec0cb81931c6a31024c7c3a907660aec252898b13b628544c781910326279473c82c7170206ec5f4498f8b4216cc252804909920ea41d982bb1316276c50a81970326263c4ec81f9101e232ca7e80e901b23b124ecc049032e064c7a684a7195a0b1c06c8eb8931f012411f898f1e9a129c65682c513b23d0a4c7c23f0092096412089e9094e3f3c4c78f6c93d30b8c65649db942a16cc2d08ea51ebe27a44f58e6b009213247eb84a71892096412089da93d727a475285b30322168412b8b7713d63c1c02984c91fae129c62449eb83363a924f4c64f1d4a08fc0fc8813278227a40248e6b0b6616a42d085af032e064c07680e31dad27a6752802d0b6606442d084c91fae129c5c4842901e6)) (q (ReplayFast.packedGroup 6 0x16602c84191ef2013403a8649006e03b42d485b30cde22f44619531101a1fac47a808126fe520202cc4191ef20134025807512c238b401b802f0322130c4f680c5053238cc02c80ed28163e5a719ceb923f23b3a716ceef01da3aca2d9d5070b5316cc2d485a10b5e4dfc76b48f591ea042c0fd44cf9e9a3bdc33181570566084c193828483172e244e4802f1c5a3e4c7d1805f015600b43398e33015200dc017818b0322013c0268f8f1e8e130c0628299116e202c40993ef2782110422184cf09964ac2716c02f0b6616a42d085af01da3a4c7168ed71cf339e40554e2d8ce600dc01781911c5a130ca1080c5005a013c02682991e9a192ca6c4e2d8ce6017c05480370316064c01a95070c9222f445d939527de109422084430946133c26594212562003ca0e8e2c9d2700dc01781911fe2130c05594cd018a00b40268fc705323d3ca8393c5116d39ee14c80c69cf3003c9bf4e67815600ba6cac4a31b0b19242124d279f36119c7c74c4985923afa605c46d17f712f49e14b898df600ba01bc02f047e1c1401b8bfb02ae256473c807117112fee5fd8f9b04be3d1a5fdc26504ae3d5a01bc705006e08fc4e48e511cc6055c12c8e4897131c145c4826501da3b425c4c705047e3e6c12f8f471392055e026815696a752847b38f47048a39423eec7dd29fd00de01b800f09b702ac4e441578cc60acc107403792b2010c11f84db032a065c01b802b03d6055c2489018806f00dc1d484030a39281650281bd039625e2502d6ab12cd14760c881930a3926d64ac804301551bde4cf895503ae26d228ec4a5133e074c4aa44a58376071c4b340ab8986508201bc0ab006e08fc28e80890322065c25289588a3b147404840ab806e05f411f8193010a01ac036806f015639ecb0340ab8b5216bc2a583b3075e064c32b86f72a960b741ab80ab140a3e1c75d8f711f02134cabd4a05940a3b2c7fc8ff11fca0b241a185311a1128162d487af0b6616842d78193140a40e476b83430a6a06bc6054a058326280c7678edb0a5e0d0c6848d850dca3652501c2c909a654fc5fd40ab8b520ecc16e85af0a963ca475a8f131e4a3cd479e852d05922e2201bc23f076616842d78037140601ac036806f05aa3c4c78c8eb51e4a093412082c31e5a3c4437b95c9260a025c79a80ab1dc63ce429384d31e4213f46934a03847e2564422c0430119136e15984da806f00dc30ec00f0a3b010c4ac44a5a8421b6405f41578c3a3e6c7568f668157122c36c954e806f270c11f85a90b4216bc04a808d08aa123c248847900ae01ac036854b1d4a14840ab84a50cc6083c15980371f9e3bfc7f480ab200100de0f18675049a3afc7438f971f2600dc77744a58b5e168429085a90a96129428e884501563d4c1239000908b3fa41238f4e8a3b3d341238fce894b3bfc1238ee682af16bc2d085210b52152c7ba8f711eda3bac055c52f09f2055c5a9402f940a02ac7ad84a51cce124480a802f04b23e7a017ca05094a399c23c8fed092240540178fd301563d6c32a84552a0228142528e6708f23fb42489015091e40140178fd301563d6c32a804108aa06540c88427108613d47818045026a0c14a6544a5894a3fb402f802f1fa602ac7ad8041140a115428e9005091a405412f88450102053c0c88193288521160558f5b140a1474802848d202a097c2528fed005e3f4c32a84552b7914762528fed00be00bc7e980ab1eb6010450284550b5216bc2aa8f310a96058428e808104ae3e7a28eca0500f212940178555092a3fb47e980ab1eb619540208455075216843f387e5272a4fbca5584272986542c81484f5205e19e432c87132a76409439987a3272d12960178fd301563d6c0208a0508aa11d423b9005202a097c25288450a3a3c0c0558f5b140a11dc80a825f005e3f4c32a804108aa0edc2d98195032216a42d787e7272a203421381fb09ea0c1409a95c51d25129628e8f030832015c02e8f7d1ef2012c252451d81563d6c5028477202a097c23a9005005e3f4c22a940b00ae016450140ab8156003c02684a4815728140c8819709be03044e4402f805e5334750402f940a12147338483202a00bc1328f9e805f28142428e67090240140558f0302d600bc2368fed00be120c80a867308aa02043f293ef2a163cc2055c0ab1eb6015450284851cce00bc2368fed00be12048028483202a11540ca81911d36312404087eb1186236c814851d1e8531263348055140a12147338483202a08fc1338c4904213a6e02a8a05090a399c2409005032a06440a78175025a31261938fba815728142428e67005e31247818053140a1214733802f0906405412f846d1fda19cc240900508aa3a6c81488db01563cc274dcc491e0628142428e670906405412f864b08da3fb40ca81910a3a04bc0a7936c989328142428e670906405412f864b08da3fb4240900502d64db2502cc49001e3a6c7e98a051f6e3df4b548ed500e601ac7f68e671e62118422f9015200a563432d94a3292a3a8421b8f0320525ab401784f501fa054c7ad8245021f194c187810ead5b528cac683b307525ab415d95a6ad5b0ecc1d483af04ee0aec1999454ad533a6c7e994cd01ce3a82ab2c1af17b53ede5028e9b1fa63124038807500da3b547f68e6708c24054ac680e51d413a6e0c996071d36399c22d8fed1892) (q (ReplayFast.packedGroup 6 0x6d2a87d44703650b361f882ccaa0353fc72a82631cc953fe7298f8d04ce3e72a6cc6a90c8153367c68f69049e394aa65c043011d3dd62ec8f74a9571a4c0388238a9431a143ae40d9802203629a3c06b288d0b3637285f1059a4d1c3d05493845e0b5aa40c06d0475518e89d90af01ca463aa30c4550d4108f6143827f00da08f27a7c6d31e9d51762e38df4a73f02e415a535d8ab64d72166c6e50599159e6f085671c291d1e3a187470faa54e211bc237273e153a166c0d1059951563c987d0a82b0f043c1540b8eae1ebaa04c4550d3550160928334a7bb1b041544137a6be04da9e6c20306694ece36a93dca6ff17c4afb5367888e153a9acc12505f213aa9a6c6f301914ac63bb828f077149c603580909ff302f47fc523d819654ca8fcc43d09ad46262bb84e928c541860ca82f926b1407606b901c855758f4aee8f80824f049c15550399c3a156c70a502f8e660cca814c117024e00aa7c3c6ad1f0d3e062e386c51f0140961d683a707660a4a80ec0d50055405617d871e8fbb1f7477f500589021322426c2f9005520a617082890792171c36280b11eda20a442696371b653fe62ee81aa9fe3045c0154fd385ae3f4c16c4feda65e56fc0d44293a6d60a4c1dc4c0d87ca0f846064fe9809a514a7f2c07129693f4e038823a9f7706a4997804b28693ede17d83b89f4718a431287609f3f232c4074f9b809e10e27cbc7190c813e4e21585830a490c6e18d83b89d73176475c4f878446022c1424f81816258da7b6c6c51ed93df61ed80bd05753de6413923c9ddf0f5c7774f7587aa04ac05e81aa9ee31bb43854f6d81620aa27b3c2a9095e3d6e42688289eaf04741eb81aa9ea70f5c9974f4f87aa08247a6c28b056d1bb637686f10c8120161f588049c9311647244b8988d22e227a1c4912a792456340891488f7119423d4e7f8cea39fa79ec1912d3532e622f8cb890b3118c42c4f3988b2557a79ac01128b90e4e33283929c7b01d471e49eb8cde27aa798c6471d1516a632985a89e5b017c80e4f2989d259d2792c5f126993c862ed968a90870944adc409988d202623b6c03f1085018603095508e231db438847f982aa1fe2756c3ed1d59281e0378a069e3301049384f1380d2570a106c66704193c462e1962e9e071194a554eff807e556277bc3c92c813bbe2ec95f09dd71744b12446f80a611ba773c24d2a1d3b8e20c946091ab019c46a4edb89a619e416386b10dd1229e0c888a69c9b0f440d34d278cc63932190c3211a4d27b633289ec9daf0154ad34ed587a6593a768c5df2d0d3b3e245954e9d9701d4a044ec580aa515275fc5fb0b02186275dc1a92d32030a75cd32f035202749d54eb587b2049439883329d67088c1a74ead8bda57a2752c5f90f550e4e21885dd07253a861ed96229d37089c37893789d331f143d64e979d323a5c2da4e93a6ce1012740c7cb273139e630087aa9cd706dcb034e6785ae0b6404e96008db71b6c9ee4e5b8de61ea2726c04d0566084a724c0350c924db4339864928ae00d445e88bb272a4fbc213855b1ebd390635886e69c7b1a54b4684528edf1db43b787d4872f0e5c1ca889e9c6717ac27396910a7138b6019864b26d9349e07f95ae868f01741a34b898c9255d4a554a0788f240624f6c0532af127ae322869a92c3010432a8426922b542ca4984988c3b187448a826504a6461248ad1910496462230ed06120c6093483544cfa30646141229062832f06540cb84ce8b67150c3af45a9861e07ea071c00f276d02ae27e830f18c10166a02821c806f187401783b3006e1bec16c4037805e1c1407181eb0b5201644b0861d1c7a02ac72f8e51139200dc0178e63171239ac163866f122a396c20c8f790b66012c72b82bf1c8124560ca8197087611742698a071a3a00ac027849481c701644b0861d1c7a02ac72f8037005e393403080e31cb627ac731845d122a1bec73540e39c9a272472885b30df6395c73580e30c92118c99845a98b52272230ec9c91cf200ba26dc38504f902ae05584db00de11f430e8e80936b023c048817d04fd02ae26d84750155038e3828e62815701644e4802f1ca2136c055800f13da038c0778e3c89b701640178193136a136c4b089c9098a4eccb0349618c3a258226dc9eb00b200bc731861d09b531260348914936b11544f58059005e26d424789c91ca2396c7318e4d00d2533437d8e572aa639aa4dac02f189201b44da4c4988aa27ac02c8037005e06444e48e5b1cc619cca6684c30156395c062804d29d60a6472488bd101a2d1e020865527d527ae382802e93171b640604059805e1c1402c48f5803e505223dc16b168d062e138847a80b301e401789c900b211542628d27031611842338fc71cce003c9e680e311e9062e02c89c9005e11542628d270156003c0c549619cce2722267c1e9009a00aa02cc05901ee3e6a0c5c0ed131501664e48079005e062c20c8059005a00d401980311ef216cc26740599392062c02c85a9005e16cc9bf8f8f11eb03b476245b38cc255a22d4c5a9005d01664e4802f00b216a600780aa80b300bc37d80590c92062c4e48079006e0ecc16b85a91ece3e8c02e8e6700960134777828128163e5c23a80e3189231422d4d37f01da3aec2d4805d266101660c58419139201d47bc804b0b6603b402c89ea8b6701d49bf80eb1d7d) (ReplayFast.packedGroup 6 0x15a445a526786624d3c19751aba49a461c8d582c5231d493693392a5249957ce6048ead183d25464a895f2aef7085c92957718d2a19026e3cdc10aae371aa31d4632ee241a407991049f37131c7cd4295852a1afa85ed0bd08b242fabbcd28908b64a5abbbd2bd08b64b0abb2d76321c3432cbb290e0aeeb42c4855845921595dce3128450aee303a40769054aedf0b84669576d820204babb3c1e92ecd5c9e0ef9726aed7177c3c8550184a63da2a7fd4ff2a0209841328fb8a05340a499757699f3e1b22bb1d76325c2116c97a576783da0adabb2c45921a95d8e230846725a95d862dd85b91b4d5d7e33186dcaebb1b0401b575b8bbe4df404e8ebaaeb3196432e8330aeaf196c21b57558e9237125ddc5bf0b7616e45dd5753985e155c618575183aa07245b2574f9c42155c70c574d867e31c2570c1db03922b8213ec1e904f918ee316863b0db9571e33195c6ae97075c5ba56eb83be07545d355f3933606fc4b149518396075c4a8427d83d609f21eac3d52be5488633084309f3719847cd474f8e9e5baa901c06f008e0242191c04724e10c6e191831aa1231dcca074ba183aa2e82843d0912442480c123825f210d4886848826704a2421a901d08b04a647fa848d0912406090c12d9086a407496412290c2a1234884901824f21215d263018b3eae8f5cbc5ac855716ad5d161d683a7066d5cceb998dc4ae8718c427957418aca15a46ee572dab1e0cda627c65d2a953116b968c44909b0f5c0c8936b109a0ee2622cc4f05c60b846224c4f99560b9c6275267858e0b0c93352a585924a92b9fc6310c4a1ccab9ecaf10aca30ba5efcbdf05ca0bac5ed4bdf97ee0b8c5ef573ba2760a8c908573983be07245ef5737849a3c4a1a2c3e906895cd62de85bb0b7237bab99c5571b7d5cc6301942eabef0ccc389902fabee40bab97c55f0aca3842b96c2e905ca0bac620572b8bc614daaebc6c50792575ab94c63d0c661d82b93c1db125d5c9600d800f02695c8e2f7814103615c8631e862b0e7130e61f383e518712fc65f881b916252f8e63b81c717c55c7e59995d1034504de0c885df026d5c7633387349e531764794571b8bb206a2b8cc3d1080d036603580d9011d5c5e333873aa73f07fc9cf57158bb21482359c1910ee60f7c9b586b2ae2702e408d81a2ab5f0044ad757118022003c06d570f8bfa1eb27cbd35f1f2e16d2b86c30b06124712b85c71b0605051e1f68749028e21041a257098bae4e5ab7ed66f02225bf40d9570797a206ec61a56ff838e30d25d7c5dd02365bfa5b9cbaf03a6071c5b94baf975e06ec60c48b391663ab2b82c37b08155c0e03581869ff30f6c7fc56ab86ce372a5e4c107179159262ff9482abb7576cb248b331d8a5744b555701803604ca18ac3bd06295bfe05d81a4adfb5a6480e48f783c623dc10d56fbadb61c4cb6356f9ad6e532a9fac69127e9590e1c29642adef20041d1c28907860e8a7bec6d91ef95bd624794e88db70f7436d56f384465bc61be834eaddf080415c56ed840209faa6cc6ab29b11c7638e84ef06055b866e596e11b2d5bae17f8350add30bc418955a784464de23d0c4f10e3d052eb46875e828f17b43d040078296001c0a34bc982162f22365d5a70d955b9e02180c0a87704f4a1d56e585fa0d4ab71c6752a215b861ad8d669e43105c20d96af1e415b7e24784e4adbb0e9cb5c568584fe5a1414256db8e261d72b6cc6870c8154a61d28352a95b012ca9494acadaf1c4cb49875c860f0c1c15256d3ada6573ab6ac2d706fa5b4e1d68eb285a30bf475940a385a2028ab68c37908155b3e16b83a708055a160239684a8770fb43a4943b1d595b363e2934cad970134b64c65d04215b1e3128734ab570154ad556c58cb21cd2b61c01300360232a8dc04d2a355b0620e84170a3d0a5e1ec8297080d5afe6cb8e250e923872b5ec6ad050d5aee1df82a8ad730b6416b807128395ade00c800f01855ac63af92d2ad5f009400b80bead5b0f6439885d70f215aae2ea84c90b56149aaa8d55101ae06cab43d687008e0cba2b3c56716b51e06738877b1cd10a6e14d8780ad53197c36e569b8c6e18bc3b053a588564e92b48c1ed03d60b5ab45d27f24160a8c89a5687865e57dc107567580d650723d0c7490f41593e27485750baa10ac28f4fb78eea3edab20c2d905aa1a3c11d53cb8baa4f2ab17c3cd29e956be00780dc852f56bc76840a381460a5ab12cad900f62df2b11d6b303f555eeb118e228d67177c0c8963f2af61acc06441278bba0f5c09356239c4a58563da8dca9fe31c4c9bb87329e6b3bbc1eb81910bba56544538f351fe23d4aad9d5f72b660cbab04cccd1b9e58067928db2abef0cbc3338332abe30fc406886e50be2125c41742a781621b141535193a3260a8c8c155e9808a04ba2edc5db0daa1e429e6c121279957261f880d12c11570e348875ca49f1a4c3ae50a384ba493a843d09b210e097485155bf8f8a101aadec5990a4156e62d6859f0a411806300935eab5f0cacb37555faabe484cb0a90b0aabf557c129825f23f921fe2f8887eab4f232c45f557b8ee239e406486010d1604daabcd0bb24aa091490e555fa112091c84c55598872563c02782b4840f0f54103939eaaa709fc381840a9317262c15a5551811a211402281a2aa9f23e44838eacaa7f091464d553d8b46))))) (q (q (q (ReplayFast.packedGroup 6 0x191c7ee40618d020904030814392262d1a031c3d32f05003627086ff018a018c89e800d01de441a006c6ff00c6138406284e3041a415ca939161227a1bec8ba870122ee01ac24d87112266455c326814322d6115c006829f22520c8c13a823f229a245488e400d88ae0314899806b227a0bd4894804104820f14405800d22390bd689e832304ea45341fc947d198d050e89980690d02138c270806b0e22455c89e917522ee0ff42669607035a050c66382f528fa09d4191414380d653a4887829f05ce0b84894821d064609d440d914d0fee050c88e44cda27a45dc1fe806b29d2443c8998681099a0a7c8948047064609d4047823f229a102c2c0911d11e210f46d884211b49133689e917707fa01aca74910f226601a434082f5064609d411f914d08164474478843d19910bd6899806b227a44a44da824100220b2e8188b4680c7083427080c50df61c0427182cb00c6417c82c82f501de411ca86905308b211748289055278618444ec904b20b61e2426642f589c620b2031c4e1018a083416586ff0df61c04271952700c60bd406284d110592e1e0da80de905b220cb0344d180d61c442688b87105a44c422c912e970f45a422c915c905b09343ff882d22a60ff45c38c472296559c88d4c4780d605f404a808f04ea004489280dd053e0b045a3883390660bb25c3c675049a2c3e32288c4905b19d4126864508b2231433a824d00d65cdc16080dd0022023c0be9119093245223ffc7ff08b211748aa47ffa2a6118c8af476f8b9a5e1a388d3c3009210d421995a90e22023c33285cd04fe05dcbc2852289a3458c22c845d22b21c448b642f589c6549c27080c5041a0b2c37d870105ea03bc8819109221a116422e9101220a4f0c4ec861121fe1e2488584cd853e2c3a17ac4e328f6581a031c4e32a4e1384062820d05961bec380849b0e8a20b4623806301de43fa031c673082203140f082590c961a7c45e88bb11824e5440693ef0ede226c1e2829f1d3e4424031952b0886133426882f50082109ca8f8f1885eb01b430182f522b245b40248433011e13d40a78570878b33545c38cd703ee4fac5a384970b920f1401e87ff0955311e3a2916922c6440c892829f04b2186c6238cd7117e0344137883522960fe4176482d8e8a20b422e846322d2458c8929153053e012421a84330cca17348b28789161f1dec67a482d8e8a20b422c82f522da45cc8aa8049086a10cc33285cd0f1245bc3bd8cf5105f0a7c893482d81de440a3a2c06d008e09ac04842f58e8a012417a474580da023c2c0843305eb03bc88042cb8dfe1bec27084e3209e44fc322952722720b2c896806d05ea116422e913722761c46024808f0b0210ca17ac4e32a4e44e427086ff0df644fc32282cb05ea44b224dc2d31106037a17ac673222e0bd430597af036a0b4c06f42cb842a0b2cbd99527227219d434d88bb27de5ed217ad13b2916542a165d52722723a1c744845908ba44dc89d93c30092182c30889b50866006428493db0b69083627080c50dfe1bec38084e3041a03dc89e912d227e0b2c230846708d244e489b913b0d1a54942258573001e10ca165ce871d121b7c3018e7f1182226c16591390d1a549422580190a564f6c88b97b7227605842b742cb84a619d402e8e7f11760384a8893ef117a191402c81e3228e1044a0992c72f6217ac1f488c90c8a03445878289059620bc4168595092e126c36394bd0ef60bd43a28710961f311c5c381d3039a331c1c28b0eaf6f18442a054598cca4d12106c4e1018a138ca42820d01ee44e2106c4e309c21bec37f80c5290a0834a2c867308c203dc89f86450d3e22ec9f797b52f675ecc89d57b5aa16445abd9c60b2f4d5ec68a38461226a102c1fd8da2a8b303dc89e420d847e5164106910701da44f2106c23f04be09941339135224244e410693c30ce611848a19137171244ecbd7c60b1cd5277e32489deaf5b0f440d153cd894613849e686c6af5713dc3288728af5314b433e874a863f0c7cae040598cea0162bd3c1b52c0d5ce601a864d084d2f8eb9c8be2af4b123c80c551b8652546abd1c03504ce19cca3c94eaaabb161c27284f52ab95e861218914af3b5474297861f0ada1ca446f8898af375e6cbce90de8a8f151c40453e5a7ca5292bcfd2ab253e115c949579da5be119497f579baf3643ac22d92eaaf37115c22f90d2906301a4162932310620bb2bccc24324a95e5e19d80e129495046035808ea58f1a04a0848cd894e00ec46694fca57f4b1c22b92be91c323840fd5795a182057483e50bfa5824ae423290bea13f01b41a7509da13e115c84e57938bee582abc8d7252cc15e3e2ea851eaf1b0f3c202578ba5ce4bac3bd92e2af13438c875877b21cd5e1e28f97858b461862bc1c7cd0f194e462e981aaa68b17342b99344a6a3172c304939126a150ee178943aac070bdc1bb9602af030f3c35b577f87a61f2c9d9577d86b60ffabbcc687089558d678887252c6906c61f981b0ae475de42338461250958561bd94dca79b1eccb0a4f8786fa3e1a716c25f1c5932e60198cb887d70facb9142d186fa0b429bfc383279913ae08a84eaa54b0fc49bf4ebf8b9a3afa2d4c03d0b511e8618087a087670ecc01b86c107520aea733d6911ccd14ce1f98532829301a40a44955a54a25540e8891ca54b06fc0e28918916b) (ReplayFast.packedGroup 6 0x402434689148faf119c3eb4ba3a0064e547814b0f8a861d92539c46108ce3f22534c6450d3915b680184611cc10a160a482850d5215b2472c33f11c928c67f1845b1ced23963b887731aee366c3da8d9c8adb07a41d8834f02920a1432e82190eee1dd448a8641050a239420c83b1069e12342b688f1146228de7398ffb08b63f7a518ca39067e0d0c78f48f19c9e3dcc22d8f6e91cb10641d8834f047e23c472a8f6b1e3e3ed47d988e51f6123c62d385ad0832154c4788f151ee63ddc7c4852d068228da478c419078a23c479f8f2b29aa3c9a478c33d1471239601a8b768adb169c2d684190aa60ec41a78773146229a453987491f863e2419e8f3e878b0f147308fe708b63f321e2c3c51cb2117c7e443c588ae119472e42198eea1dcca504149847e09ac13a821908aa0f140a495df0ada0ec41a785a70ee616b440ac54b0ebd1fe67da845d1f6515b622a94770ff2245409c93f90a2a15b47d98f731b263c9a2b6d4770ff214549fc856d0d161c441d8834f0ee61d7c2958577102a3da47c68ef111e23c7240ac711118a0eac1d8833311ca205478a8eed1f0a05541868b2e91cb3dac7df8cd72645205603488b91e3a4c8c79b47f987620d3c3fc84591e463dbc7d8833d1f223dbc1da87750ee64dd416b8c471fb11fe638887f88e47145c3994149878a086422a827504d608fc74f8711161e052439187f99f663dcc7938fc92ace1924462472388b220520a4c5a70b5a154c02383ab076219a409c843527f213d428a833304263fe40a48fc31f123cfc78587f9207d05261d583b106661c441a787231ed63c7c7d98ef31f820d0c29a80fd0292351c0838ba28e471c443918f151ee63bb47c283410a6a0c346a34723867e1c8c79d8ee51e4e191c186870f11ca5292391d5671036228c39185351b273fdc3fc8efa8e470cfc3b888f11b26351c3a587231e112c3e2d385ad0aa61c441d8834f166a2c3c7f38fb31ee63c9c7fd833d0a62364274fc21908aa169c2d68e9f1db31534a9b48159e463dbc7d88f912ace0cf440a4e9f80de086422a8275008e169c04781b500de0eac201859f08aa53a49978b731a3f15eca9b4cff838e331e0dd8bb096e72dac5b94c4989c21d8c3854c47858a3432587c45d1eee3ed480784cd00d22c3ca0b4b35966a116422e8fcc966b3f9c2318fc88adb1914323820d08e7270c81543c584f209ac7bd83c51fd609d47dc823f1e5e22e419e881b108e3e74a578fb8878b09e47ce826b1ef6086422a8275078a0b14161901b2a1a3b4a1e2cf7b1f723cbc19e83b1069e11541da84732a1a0b5c1e244739ef63ee4797833d07620d3c1da82d5078b3e747dc83ab08060fdc67f4219878a09e411f847301c209d47dc826b1ef63e7479787770ee6019424c833d264619b410c8cc720350f1623993ef01c209d4135823f0eee1dcc1d88c49069e0f1433a8ee7166a15b43ba85a70ee616b478f8eb700d6311c79f8d1f1e4e152c034876526461a2c79b4d1f8d2211e419c4c479e56169c2d6873f067e53542a6821b1e4e0b14ab18f36966b3b9c33a8b351e3e3adc6238f3f067e529410d8f27058a11f4a868f36988f1dcca3b8f2700d23c4c9639323058214aca478f36966b19d43bb87730adb019424c947f043a4c8c7df8fc30582311a1e2c26b076209d41a7847318924fbc1da87750b4e1dcc78a856d0e223dcc03388d508863e2429587650d160b5c1e28b871d7915b61358f1504ea3dac1d8834f047e11cc30d88c11136239c2d385ad0ada1a447c48d1f1eee15342988341166a022c6bc4d1f8b4e11f4bd3456d9a3e01bc20c87770eea07a448a86411ede199c7c2856d1f120d04387874b0a5614c4228847d1eed15b63ba87730eca51dc295856c9a3f1dd43b9866d0ce21d747c4456d9eee13dc0b1856c99af3ecc0348f6a99931a3437a4c4981c23da47c695671e3911ce1358279047e22ec2398f9d1ed219d435094910c923e844e18f9088e722ec42b826b04f208fc30d8f7b08e63fac62488d91e5d312613c826b047e22ec30d8f7b10ae11cc7f5868100d24084664821d103a219c963852b18921a2c66b4c499ef60ed416b901b18923b4c03580dd013a340607a8e9c99af1dd43b9875a99ab18943ad4cc984f240841358f7b0eee1dcc16082c52036311e34586f4922b1ddc3ba81e9082e19a4320447384f209ac7bd82750eee0ed42d883b70b4e167c2d681e9083211cc7e8891520424fd4a3b86430cce0804801851f203e13dc9fb84230076128c74e947508f20b5476982c31a3d245613c826b04ea11cc7e8840f08323dec7dc823f0eee1dd43b983b103d21cfc33f833f06a2245432086430cc6199c80b901f0e1e23dc80d8c47198f0b0437a4c479ef60cfc33f806f047e086c40d88a327161d2a47bc2c50d6223da48acf7b067e0ed434682d720360b14680844508fa342480185311e5d11ce20c8f7b1f721ddc1da85b10eea0edc2d3859f076207a4334847327ea190481083510d1a0cfc16b901b058a3402416c82d1ed63ec433a94ea905b10643bb877503d220b4320866d0d1a53ac9ea8fd89227409ca838fd4905b198c333882d0cea527c7c2482da65a544c81547118ce619d47b944d193863fba266c9c3200d126e1e28ecd1d7a4c9c76c43c5a7de03847738f8329da3dca17acfeb1fa2116c732420d8c92)) (q (ReplayFast.packedGroup 6 0x8147328455240509a60f4865d1e150816232845502920ed4801844520423cbc10294e51ef60d0c883901b1f3a0b5c125821b858a3132102c445076252141ab42038eea1dcc3488b0e8293086c1028455290a0814101821b04da052472e8feb08d2119c7f387e71f9108164ef8205043609a4136823f21fe03dc6234c4980b6057c3eb4c479f1a3c7402d815f0c3651243eb49df93be311c10249df840a080c10d81e90cd2236c07b8f9491b71ddc3ba84192ee10816101821b04d209b40a487770eea07a47328e5d08321a5403a89150c82190c3338201040a4c9411f8e551ce2186c4608847117a4e5472c80750d2a167c2d68e610a3e13dc9fb84230076128c71d89df11b639b24efce531caa0eac38084051cee0fe46df48db9ca608fc36f88db275e0cecac58e4691b70ed4a1a82d884070524101821b04da3994339823f13be398446d861b11764fbca858e4693bf236c10d826d0292080c7328673047e1f9c72c8649291a086c13681490406399446d867313be110c2958e4711aa16cc73940058d860014a5e49df80ce391a3f3c21b04d20eac1d884810fcd236e10d826d0292080c732826907560ec422a845908ba396473087e78272144c28a833320bd080e101821b04da43fa347c3ab098f185c2018762865b1ddc3b9868f0dea0b4c8874203847e118430d821b0406245434988bb27de03dc7d494c31f32566c897420388c219cc10d8269047e236c1968f8d1f623f04624820303fa53ac01a88bd272a361425180f301da3a34a1a8ec2865b236c230867300be08fc3b384c7006a39241968e370fce05a44ef47e788c2017cbd1432d80be08fc3ba87710cce31241968d210fae1f9c9ca873309ea3aba690ce49006a1184339805f0ece05a471789df93be3ce445e88bb272a4fbc7578d851ebe17042738503092e17ac9d84c498eea1dc4b8e44c7898e057c79144c791b63f747c884610ce6017c11f8c49098e3d7a624c86910ce1fb4461808101e24cb40188e911faa3be41968d26898f086c2308f230a561dd43b988d5098e3f7a46dc8db188f03dc7c848db847e086c134846100be540c46187eb0fae05bc07b8f8c8b671dd43b984c78d261d6a15fc467057e3ddc23a8284888b1dd43b988da857f106423387770b620edc2d3859f03d20afc7c493f50cce3e14ac18f02857f119c32480350eea1dc43388e8b057e22f47769395064e3abc9fb84f52e2e3e12142c5a72f4d086e10d8f69029203dc727421b847e05248808675098e0a147298c471176038410d833b27de22f488c8e710c8e16cc7308da11cba111422a84631cb22fec71a44459ce20cec8858e730e1e1064730939503c61ddc3ba859f0ee216b40f48445122a190472c851f0cc6103c27b8e69297a385c3618422888b0cec8858e731ca60ed434682d71cda312416284451a41442e3ba87732b8536863b9806908ba527496394cf1ce516ce8808149098e08fc7298c47117603842d98e7328fe391a664c4591dfd312672983b50ee60b5c73682c51a821d2469c421b8436529416082c51cba332473645b38b660ceca388e468b671dd43b985b326ea39746d08e6c988f131c0a48285220219d411f869d0c8e446473848db8d22150c3ad44c7850a44648808c4701c222ec6248461047e131c33a820d0d3d131e8808c4908c2311c07088bb050a08fc88c84c72a063e9a263c2852202311c07088bb1892118488c823f01e639fc88588db1d56131c693902aa2174404142823f28ae191c80684c720bd3abe3248467296538d633483b50756167c2d6813911da148c15d910a9893311c07088bb220219d4142823f22323124899869c98930a1488c8c4701c222ec8808675041a08fc34e4c4780ba44041428277047e3abc22a846908ce1184623914b04060dfc6248f911f924c8c8a44c49a78638d4acd914d1892441c0798e94a29b3e548838c48a297452c82f8f90a2974c8c82f8fc92293441c7ec505f9d8a015602a83b50756417a899c6450c8e40ac6058ff6988f3e649918c469d5f08fc8808eaf01ee44c2664c7770ee63322898c67500ba3e4432486a111861fac3eb81591e3944663ba877122313abe8808285047e1ddc2d88775076e169c2cf877103d2105c3348eaf225244cc9fa8fa91e6244c2899d1290eea1dc47ca9503226344647d35129917619d4894912f81e23a22894d3ef0cd2566cab48f991f2a542c78e511d8fca4fbca6792c6898f19a43bb8771065207f48158eab098e1b7288cc3292e393abe11f805d2646440448a8675223222ec079911b0d1a1a2c7578ffb28fe3c9a757c915047e440433a805d2646446445d80f322361a2c9f795110ee64b1c88e91290902566c75787491bc944a6807947f1e55447633a950b29863cfa88dd3ef0cd23a9cacd956920123fcca858f36a23308fc30d9100a21f03b4769510d9ef601747ce901b264620740798e9d10ce19ec334959b2ad2400c7f5950b1e5d442e1938ec4a20f1ddc1da87730d1a543416a86f4a2030a1413b81491cca43fe07b8f9ca0bf566c71a82baa06319a481895691d3940c61da83ab0152302c15d4ff982de020278cc7750ee61d6c3ae852b067653149634f0b8eee1dd420c96d89dcb1ddc2d883b70b4e167c7ef8fc908324fd274fc17502d23bf26c9c5130e65351e7b78f7318163dfa623cfe71f9a) (q (ReplayFast.packedGroup 6 0x31ac88c8f8491e33e2c1258fae91cb080c37f80f71f4923761628c5084071c1446e82031cd1237632e843b02921ddc1da87750756169c1d885ad008e1244b6486ff06460254048874505ba23d438486850aa60d5c69084051a8e3da47d48f8d11ca3eba3c0c4f70a5a3842289d5b90e65080e72c864d0cba04ac0a487770eea167c3b8877303d21bfc3848e531cda233471d96cb040639cc34286410a26568ca9d86af2d2e1cca289c7091cee1dc43c08abc840739dc72c859f0ee21dcc2d6879504064c1419485271c8639c43c084fd1c35080e73b8e5307561dcc72a840507f2374a095c14907560ec422a820311ba04ac32e89df2786552c51b8ac70dfe1c246058a310d1223c42898e6d0e0a39a46358e7122320d4472a840511c931ae3ca8c6a8a27237422a89df27862b1c09582030e1228c40a4865d0dfe552c51b845b1fb21e542898fdd0e0a31ac7ea451391ba11544ef93c3158e04ac10187091462052432e86ff2a9628dc1d59119080a144a635c7710ee652da605c45502562fee0a49032958f237422a89df2786080c09581490cba552c51b87770eea1dc43b981e90dfe1c247f98fff0f2a2fec344864128e61c145638ff70ef63fba5fdc8dd08aa277c9e182030256052432e954b146e397437f8ff30e123ffc3ca88f11fe60ed43b982d71f2a092ca694a738e123ffa4efc4e102561c241d584090292167c4ef8a73266e4d54b8f4a738b4e06d45b945138ee6116c7ec8f911f621e541fc826118f904ae09588dd04060bd47328feb08be15b4acd80f11d3904ae46e820308aa05241d585a70762280c76b95ab278604e425f8f7502560494539846108d23f9c2898581066606d41c08b7294e7049450183ab0ee6397471d8e4308ba398428985772c061d7c7398e470a6a066c5e7412b8292080c46e8a031dae11549e195ab02723dd425f8bfb0ee204ac5398e5d1c76117473085130a2a185c7218e7703361e045e94a738ee211842348fef1d2a3f9c28985150c2e3fdc77d8fff033605943bd8adc940729cc72e84591cb104ae0959337284a169c0da412b93be05242d885a70b3e3b5c0958a0309923fa40db942494070eac4f2412b91ba080c0a48ed7078a11541d5859f265e5c7c095858e93bf169c0da942e91bb080c22a8149008e23744ef96c92b56280c7f58b35012a01b47938f7300d63b342d383b102fa302c7d94a038292277cad580472d92237403585a7036e01b422a809518d63f445018f2298d70ed416a845908ae3e747698f7b20060b0c0be8b0e93bf11540a489df0129280e1da82d51ede3b247c882c3049a559202ac14900aa3b5a4efc8dd00d6169c0db806d003e080c3bb83b50eea0ec40f489df1d9a3dcc7938a031fd6197432082d51f2a1a1416183571ff60d0c68280cf17e9280e46e82031e4e01b47b9806b1d9a05242d383b118163ecc0be8a02981706dc1ac8251067a0d3c5ee80cf18d5277e46e814f060a01b44ef845d08b236841ac8e351c5e0eac1d88f2b18163c8a71ac3ab07623ddc7b78c0b82f2302a717c33d04a24f926d0c3ab0762280c0be81791f62302e9fc83329407080c22a859f0b5a2cd43fc8139012e3a3a4efc8dd00d6169c0db806d040605241da83b10b5a0b544ef8c0b0d0a1a0c1ab85531a42351c7d28ec11ed2280c78e4d4787620d5c2d381b71a8e3c5479b8f1f1d6e0b0c269824918a5351e6d08ebd1d86351c76e4da19b423dac7c48f830a6a0d041638d089b43280c7df903b1a8f092429a95969a43169c0db859f260a05f41c08f530e1218645b94c0b876a0b542d381b71da63e747bd8f2f05862c3c1c08bdf835e2f7a587cf2f1ef60ec471c8fb893bf0ed446e806b00da0b5400f81490eee1dd40f486410cba08247ce936f18892376023845502920242102c33d07ee319a101c4550406277c5874203840a09a41018fd104d205248188ed68d3305ac4754203840a115423486990406099412988dd290a3dba46ec1e90cd2236c7b44203883210ec0a487770b620edc2d3859f03d2080c76b86692b5624549e181390532236c9fa83050cda1a3425184f51a42302c804903b0a2640dc387872911ba0384693d47f1e6d302e48a866d0d3a4f0c25181491dae0a6445e88bb11920384a6885a7083207a42cf87770b620edc33493f518160514a3f8f329a43351c7c186cb8d621b2c534420382923f346908fdd04063dbca7280751d960ceca92852b0a863f647ef866f0d3a1c3cac242038cea017434e88bb01c2544419d82031e460d0c7ef4d21883210ec0a487770b620edc2d3859f076207a4333911911b64fd477283511f625d347b74699840a106421d845502921ddc2d883b70756169c2cf83b103d2190c34c864511b64fd46a38d21041a3b947ea91190e0e0d447d88fe3080a3e4419f83f918cd34860a483b12b5604e489983290a260d447da974d201d2c3e1028e5908aa052476b8669076a0eac60587e791da0aea102c20508ce07a43f388db08aa277c72787750eee1064320868d0b4e167c2d883b727ea39cc0a483b11c8e0d5c1a18e6d1c9e0ed416b8e53049a086a4efc14924051f9e102846308ce1154311c6670cc61894324840f0672548c02b807500de391c7278e611cd239c471f8675220e39b435882c90c461114739462383c61c3c1a18623103e0882102c14904d2) (ReplayFast.packedGroup 6 0x123c72c805f006205a40404931a7de03843bb87750ee6273464386410d261a2c7b78fd928261b9478948df8292568c333867302561dd43b8873309ea109c7578001007e110c721852b091e55742c088e88efb1e5c339838d02561df435081558292568c3338673071a079409587750ee205547e18fb11de600fc39984f5084e215c9f788df0b663c7c29580670885237e339843b02561dcc1d88cd7088614ac1a7875e82ab04ac2d3826704a205546388e4e82ab0524ad1866702561ddc3ba877103d231dc7398e430d261ccc2d98e470c8215d42bb815512611df60958fc10d421c9e1318fa6871b0794101812b22320e3480f903f0ce608346648f850e4e22ec34f824d1f4d1c9e6648f8500d219cc3ba877327de110c295875b0d1640dc9938fa6871b1df40f2838d1fbe31dc73980352232080c810820d1e7e056463b8e7326da09947d4438d8efa4464101812b029233241c68f7b0e4e3c044ef817b0c4a23a478c8c0b1cc91c9e7e88cc91ef601a4340859f0ee616b408284fd1dfe149c42b80e127de237c96394130d1614ac80d875f067608843728e18871b332488c812b0ce608341c68f6f19c61c9c7764ce3871a33240a4817b11d2393c07b8f6899931dd43b9869306961d721c6d119041a19cc0958773071a3684963852b0ebe0cec67194a5049a3bc47c895751991368610686732915338e106867302560384a9c48df8eea1dcc3ad875d0a560d2c9638f7a871b080c095814913be0c9c0bd86430c4a0e341a588e911be39947bd8f191817092c7ce48df8ce61dcc3ba875b0a5610ec83f948b08851df6101843b200619cc88c900d1f9a400c09588df1816338c77e877d1cc1351e9f18f768efb04ac0a4859f0ee216b4ad183270a3e40343be8d21990a31fc3928c5e99c73f3409581490b3e16b402380970a3e40346058efd28da0c9c0bb97009817192439348df9f9a400c324812b0292167c2d68495012e147c80681e70e4e3bf20f3c047064e05dcb61813283cb080c0f28c0b2005079656381e50cfa080c095848f03ce237c73286490d3622ec9f788d51c8d237e0f28ac703ce138c33e82030256052467189df0c86348446f88bb27de235407b8f1c9a4305244ef864302f61cfc21d812b0b4e16b42a98f2f11aa218c9ca95712965338e0f28ac703ce446427182030256338c80f8f011dfe215c9f788d51e5d338e02f91190cfa05241d5859f0c92237c45e88c3272a1fac67187d7029e076c0e6932f2c49338e095826519c63bfc7d34ce384ca3bc20f3d1190cfa080c0958fd1041a079c34d4c7d84a6320a46fc12b0d351c9eaba8efe800b1924387869b117a4e5446f8eaf084e108c39380051cd12b1e09582848efb09947cc41e58cfa080c095877d03ca400c3248ac693ab098c7cc4797a01a144e333851283cb080c0a481e50f2e2754271868f18f73e747dc83ab0ee21dcc811840507f2273e4e78c7c93ab080c0f287971f3a3ee40958149075627543809023080a275e1fc8c7293ab079410181490f2e406c3478f9d1f720eac3b99023080a0fe43ca8c7c83cb1df40f2879784061dfe63b94fe83cb19f409594eb11764fbc46a8f1f02921dcc651812b0cfa53ac45d93ef11aa192463b89d50f2a07943bf8e7683cb19f409594eb11764fbc46a89d50f2e1e5463b84110e0e185c4eb81e498ef04ac2d38c71891e5e9a0f2c12b29d622f432481490eea0eac3b387710ee60ec47158e691ca623340f28e3b1ce2013433395a30422390c81784f52a61275e33e94eb11764fbc45e939500be5e8c7af8eaf029e14acab849d593aa3d043808f3693ab04ac0a483ab0ee21ec44ea8c850f6a101c63949d58f6205241d587710ee6138ca2f8405139f31dc3d98c7a8efb080c095814907561dc47e88fb10efa3f8c3cc89cf080a3e441fc8c7318f6138c3d98c76939f3f447d8879902921dcc651479984c63e423bec2031fa219f409587071faa3e4499681e791764fbc46a8f2283cb1ac438794bd03ca079c4eb89cf13aa1e643be4c6b86a2093c9f64c0b9f9a192433e812b158f1a6c56388ba97f719247c849df80a24bc2478cfbd04ce39a2472c48f02f2024a3bfc267006a05bc9b6477d8efa1dfc67186088407239424682030cba10ec09581490eee1dd42d38773076216b40f489df0e7e15242898a3711e23f348068bfb1dfa4c147da8261194632644e987490c8231c4344835097f73bfc42b8ac7a7de235479548f191ca12344ef82030cba144c51b85a7087616b439f85490256052429694c310c621949ca889b158e23c478194f31f624c1477c48f18292080c4ef85a70876239424685ad0e7e152432e8513146e14b456394c310c64e540958fdd1f8223c498284f91e112b1e1308c9891e35ce438288f0946f16b42cf851f0b4e10ec39f85491f223e643c08fa693bf239424682030256277c21d87750b4e1dcc2d68f911fbe1a149f18a371edd277e472848d0cba1ddc3ba85a70ee607a44ef86850eb65a8c3204a3784963c624efc8e5091a16b42cf865d0a26147c0f4900f207e13dc35387770eea2a6432048f18b5a167c28f85a7087615248158fd5200e1e040a2451382921dd43b895a30a25239610188e5029204ac64187090e0a01e45fd86890d0a23c44ef8fa1299a3ea463591191f4d277e3428689049609847bf8f891ed6)))) (q (q (ReplayFast.packedGroup 6 0xb620c81490eee1dd42cf87710ee616b40f4802d0d1a190433186670e023f54815903508f611d423c84e3200e147c27b81e50a77324c64a87b3191d11eea429106805b07a4016847b11b6198ca42847903c911ee0a4820d1ed2094c1048e52841b052412682651c9e082623c9202805b14ec104820d1f4211ec9c0802c841b0524106902702ae571c75380f31cd9083609581492a0e22f446193950fd600b41068035007639a45038ea2841b00b40958149041a083c105866720563bfc9fb8f05200e0c9c23a8fbd0c463124799420d808e013473480f11d4500b609581492ca208340168d948a7704ac0a483b503d23f547ec8f910cc6236c7b782d7058a2c1c628805d08f23962104c41902561ddc2d883b70b4e167c0f4820908f6244ca83866311b64fd4416903b22323cc481b447b8c9204aca828fa4841310640a487770b620edc2d3859f0ee607a41048fa51f42198c9fa8fa90e0e52c47d742099176038420c87770b620edc2d3859f03d20824813866311b64fd47c18d272075082633788bd272a192420c812b02921ddc1da85b10eea0edc1d585a70b3e1dc40f4847b0d224fd4367866704120aec8158a071cd22e24a59900709ea11d4690447b917e20d445d80e1053205241da87710ee614ec16b847b1f120514162870718b2315c17687b5208914ee2d385ad0d2a01d4a42851388a611d42a6447b82920ed41d582d708f61c1c15d8f7f140e0b141a38e6888f704ac0a4877308f652c47c5447b8ee60b141a38c5918a21e5423c8e76841b1ddc3b8975e8407192477f87dd272a187cabe41e789fa2a62028c7770eea320c35389d30c8100fe01f85550a26079c3398051007e04ac10682030d4222ec9f7950b1e45080e0f38051007e19cc095820309ee4f9c79d88bb27de542a101c03f0aaa16b42cf851f00a2052464841e780a200fc2aa8203087605242d3859f0b5a3f440f3851f203e13dc2a58f2f0a5e32320f3c03f0aaa144a028c03f0aaa080c21d81490eea1dc4028849503ce3f44732853b0cce568cadc8f010e7611ec19481848a77080c0f38fd100a200fc2aa843b092a04ac2cf85ad0a3e59e480f41e780a2079c72c82651f21079e101803f0aaa01440a487750ee253fc0f386672b460ca4adc873a83cf00fc2aa85ad0b3e147c10180510876125409596791ce209947d341e59cd209947d04051807e1554289805082d305b429687f110c1014601f8555040604ac2cf85ad0a3e01447e8901f02d23cbc7dc84f70ca2155421d83ab0b4e16b429781630a965e741b384031b7505a6328812b02aa3c043b6885d11363cbc297956c80a300fc2aa85ad0b3e147c0958673041a01447ee81692a163cea0b4c12b10c64e543b68f0902aa1c9c7e041558292079a028c03f0aaa16b42cf851f0876169c0aa81690a5e152c0f2803f025619cc29d8f6b1ede13dc028416982aa05a22d9c53b1ed6098c7b4453b84a209347c6438d9e2a094478f41699e2a093478e4155807e19cc2aa85ad0b3e147c095814902aa05a4a85886511460e3427b84fb1fbe3be438797a906760d04a408fb10c4a277a1c6c52f0b4e10ec2aa85ad0a9238420b4c5a7087600fc2aa85ad0b3e147c0aa854902d23cfc29681e58ee2387c708872509ee13ec6b183271df105a601f85550b5a167c28f815503ca098c0b441e58b4e10ec2aa85ad0a923f0c3c08fb082d328dc7d44155807e5484339812b02d2079427b815483cb1e647d84169aa423c7c1318f1c82ab0574a8e405182c6547201fc12b03ca0e3401f805102aa3ed44ea8fb5201e19cc21d87750b4e1dcc2d69513117603846a395671e550556028803f071a079409581490ee21dcc563848f02aa14ec3be81690ece3f120b4c6470ce61dc43b995131946328445e88bb11864e549f785b302d23f8a3bec7710ee639dc3b3cca3194216ce3d984e3193514ee563848f071a080ca7f44cb8996212a196d45f139d05a63f58767189238c40b44155871a1a3a028c1e5040640848018fd1071a04ac3ba85a70ee60ec402886250eb61d742958f2f069e05546388e6482ab019c7dc812b006a057c7ce877f01021f949f784430cf20cb480d405183ca080c810838d1f72400c7e8803f025605243bb877503d20554028853b0d2616cc32088f51e5e2394732815f0efe27342be891e8a773ee4095814907623dec29d8e65091e3cbc1a7877f18d114ee0348035049e14ec3f28ff88a77038445c8f2e82ab3ee47e8872102921ddc3ba83ab0b3e0ec42d681e90666149c7808211061a13f400b804718c219047328693049e3dea01fc38d04060554801877f02aa080c1c69003203e1dc4333877503ca4084399853b202e5c740a495a31fa204ac7ce84f51e0200fc326842710b620d442b93ef07560ec43be90230c2e1d8c38083f520362334a768e9d1da656cc14c82ed05820b14a558f7a8efb3ee41d587b107f2101463d857f18e514ee7dc812b02920eac3838f9d0efe31ec81184050afe275a0aac38d02920eac0aa86490c8a2fec7d88fd504c61c1c2028fe3084b0fe463c4155871a079409587670b4e1df445e88bb11864e549f787eb0f2e05547e08e371fba1c9c0b48c711ce105a63398035296631247af8f2d084a139c2f584970b8214ea0aad3ef071a0794095814903d2199cad1815511be3f7c7d88ef91262) (ReplayFast.packedGroup 6 0x3a7c018826700be1aec04040518ee21dcc2158bb71bc237946f185e70f664d42004c149000256ac00183292b461dd41d58771076240ba001c14900023b5c01680090cd2277c2cf85ad0a46563c25f84bd0005002600081491dae0ed41d58009007f563c25f8d28801300b40008915029256ac182812b09ea2b1c242848308da00fc72a8fb91f6a3f047d9864700be00247e1868b0d263efc7b58b071f1900fe0008915007e1a4c3458ac70906121409594ff00a24434732405180022b1c242848329fe245401f86930d1611b40a495ab07560ec419981250256014430d88bb01c201547b98ff30dc63e5202ac3b505ae0004095805522523da202ac001122a19b409588bb27de017c22080e1005a052402a80f3223501563b993231eee05d457b40519cba394c7368e4f00d22c1a01fc001158e11b42418485029256ac1d583b10666049401685a70b5a1524a7f8b05193205bc7398e610a5a3972016c05500010026387949d283e1ca2002c7e52f2e4472001c3b507560aea000c03f000200140048feb00063992004c2691cba124437f80091fe50016000802d007e04ac3bb87750b3e1dc42d681e9000a3f247f5840f0c9a1974028930522323bec2938ff71dfe13f442b80590c822a743bd8a7280b319b434186850d123fcc7fd8f730d621c3c0f187d480a300fc7d9865d025605240f48051007e09847ca400b9f660ec434286891ff631ac7b9400584d20004005901b1fa200b43268419025605241da81e91f3a233474e804d000a016410f869529ca01d446d82d91cce114c19d93b70cce507407d852b08ea407c0d68f2f2006016c0a694db1e0501667ce901b076a3dec16b82c5161d0016000805904d23e74005901b1fa204ac0a483b52232001480f8f7b05ae0174162932318a2205c23a8ba280b309a47ce807929fe092c0028f7a801700041348fd1006a00b43268419025605243bb87750b3e1dc42d681e90d1a190423d8f9d0cce11d4380901f0a3e400c81184f70ef64fdc42f8c9310b6188417388cb0d910006016803f025605243bb83ab0ee21dcc322800100163f247ec80030d1a1c0472c847b0dea3e447f184e3058209941968059080a00147b7400b8002025c34b803f025605242cf85ad0016055472e8ff31f6631dc7f382030c3622f49ca88551df6568c7fb851f09ee079463f420384c63e520f2cfb307561dc43b9870109c63e547ff840504c60cb20aac1490eee1dd40f48419000639b4346864108f653fc333847509c61c040aa8e768017052488c800b000639b423d8e53000a138c380820d1cee11d40aace710b3e1dc43b985ad0a3e398427b853a801700b4322803f025639740059395117a1a6c33887112a423fea04bc001005a00fc0a480971fe6055488c8ff70ee21c047ca8fff04ca1dec6504155807e3ecc1338fb31fe605241d587011f2a10142128ffe812f000401686450256052404b911902aa40dc01a840f0c8a1dc43b981e51f06078c33a825300ba39fc5c488bd117640249ca80e108ea11146c29511190a321c81d86c30e8d0796a72833b069640ec338870f0d362e2445d900911ce11d43a5852b1d950166129805882ab1ddc3b9868d0dea0b04002815504ca54020aac12b057e016602e8058812f04ac07b869700f253fc6234001805a191434b812b0cde000404b81551f22394c7c694ff0d3e230c3f58c491e3905560aa80970256394c0028f6904a644c20aac03f1f29025e01f80031f29002602386df025605241da85a70e8a49c47b98ecd05ba0b2468e81b7019e2fe2001c149041100060a4800904120024337802d0c8a04ac0a480011cb2099434f88bb118603843fa87eb012e3dbc34a94e500ea001419d93b708a63ec423a852b1f9a05d40018f22812f0b141a340058292169c2d6869529ca01d41a58513276d0006004866f005a1914360812b0292233404b80f71c76546c7389575081e19bc09581491dfe390c4ef815509ee4fdc00280011ce64cc49c98e4e82ab398423a8622812f0794095869729fe541c45f88351176233c45e9395001219bc01686b10dbe19140a483b50b3e1dc43b985ad08465ce4a9881551c861ba4ad182031c82025c23a851e84071b046498c7f0d8a1c2c27182ed07ea1f420f2c12b0d2e53fca8388bb119e22f49ca80090cde00b43588149076a03dc0aa8e410dd2025c23a8e6110aa13dc72195a31ce1055616082c5043e393a04bc6df0dca521416b8c50801300b436f8645007e04ac7e488cd1d2a0024a8388bd11764e5404b80f71cb9025e01f8fc9005a191409581490016025cbd28fe702aa2154ad18efa82ab3f9c7d98fc90756167c2d68ff70a3e100c27b83f718e9025e035806d0935002e01f8fc9025605242cf85ad012e3fdc77f8efb02aa05dc474851e801300fc016812b0c8a3f244668e95081e1ac40a485a70b3e1dcc2d68263049a09947d98f731cba548404b806d2f4a3fec7fb8f270aa63f9c28f88450e1e14c427b814f1c2600245478747001500b601f812b029200b47e48fef0cc63e543828feb03ca39740238211060a187c1318fb3012e0c9c7fb82031df5187e0a481571d2a3e540f28e5d0cc6011c10883ab0ee21dcc0748ecd00d61c1c191808d1ffe138cb2b832c83cb05240ab8e9501e63e52016c14904d200b480b81571d3a3e7407982091cc9)) (q (ReplayFast.packedGroup 6 0x48a432a8041252a09bc960823f002e00941968fd7116e000c8af829907190cb600b8455003e03ec20c82bf047e050c92f826f25824a54135922904e64bd420b92d5011e053c32a8811101a211c45e83f70d3a0dc4337833b25f25514077919e8287106415f80fb08aa007c00b832d24520edc960808f08324a5420b92d5047e0e148f8806502864bfc1fe8a5a82871c0438392f902864bda1dbc419065a0afc94a8359083248a410a841725aa08fc13f83f70caa010437f870525f24bdc162829f1066000a1c6c0c309864bda196c2bf01f609e413a823f08aa007c00b808f029e106497a8675082e4b543249295258218ac00b83f7065a084c1828892865b106494a92f501de467c33a829908324b0494a83f7082e4b5497a8649003e009434e88bf106a531c17642dd879e53d215fc017003e03ec22a8090849f48cc14f930c841b0a748b640fb81f603dc1064143853e050c991420d841a03ec20c8417250e116c94a420d81f6119422f8417083209a422a86330c561c1437f92d9250a4b6c10690bf0d5e106420b823f04e209dc92d922500ba00cc327829f2d3a4c8a106c20d082e106407d82690e125e6c12784550c6618ac0ba86af065a2ac2106c0fb0832105c13487092f361c1412783c5041909a6bb1845f08d2119496b40fb81f61c2415f826881f7093c20b8419078a5e6c16e80fb057e1c14106c41b083a2ac42ae8563154a2a642eb93972cba0ea452d85b50f6e17f456140fb85ba1de420c8417078a1154319862b081a007c00b8025041a432c86a82690e0a1bfc357963f21c642bc872864d0d620e3486083b7211e4f249e890a1276603ec46394fd018241521dbc64d00820a7cbb48002871b1ac420b90cb0c9a106486a862b081a09c413b90a1211e03ec14f88c70d910afe20c8417057e0d2e22b845d21990b761278ab10832105cbcd84550c6618ac00f82dd0d5e09a42ae8aa513a62af43dc87b314b62b0c9f085fd047628e474c909d0de6085c5094347887a291a16ec419082e5e6c16e8569065b2af44a387b92bca296a16ec419082e5e6c315863d04d21c1416e8abd0f721ecc52d8ac306fe0ca61e695be85bb1cd4bc48abc84d3106420b90e084c710f4543426189fa0c3c50f424f882e093c130845f08ae10641e28e57040642ac2708417003e005c07780f520ca098c8284261849e105c20c826104d21c1415fd0c90577118c86b4261882e10641e2826104061f3c28e4261849e0984134c419082e119407b928484c3106420b824f08aa18cc31590c908c6435c13086ae84c7025ca1142618832105cbcd824f215a0ff452d841708324324315863d1daa102c1bf87350ede2de486d424f882e10641e2820d049e106413080f72529098620b8017004a116c13085cf0ba60304078915484c3106c20e85b50bf6116c00f8417004a036c0759198849f106420b83c5041a080c00f8017004a1384857805501ea415404b80c0841b106420b94c91cbd08262f2896e8407106c20e860f0c2a16d20f2c069058a235c99141e39f3e53420c4c6130c1a4d7a0b5c7fd111214020b4c7730bf24d7a0abc4172f162af20aac65300822384bd5414d80da51b2095c05b02550526325869e825700cc0af825b010103ee46780e10cf2078c03482c50faa4c8c11086e7047e1d0caa590e881e70c1439a409989d256f4b0540978ba65074031c5fb0c31015602a805981ee03bc8344055a31e03ac8574051ae465dd201fc7312c0500b626193008017281437b40098082109a002c5d100c5000e14f825527d500060008ac7000611b40024003807e002c34b805102920004ad5800306520eac3b8877302ae1c1ca7f8405065a39dc7d780f31d61001601f800b000a01440048149000256ac00183292b4600b448a812b0eea0eac3b883b1205e19b418287710ee613d402c8c9b194632843d980971d3e015204bce431cd239dc0b694910ec623041fa931680b3099c1288e431cba393c0b486931ce500fe0058149000256ac0018329005a04ac2d383b1090a0c8c3a292030272320cb05834f071a06dc6ef8d7b02823082005c149000219a476b83b50756002c24289c30fcd002e002800902920004ad580030652568c18289150cd2105c09587770b620edc2d3859f03d200fc005826911b64fd47808e651ef61a64810400b9cba3fac241800a807f05240008ed7076a0eac01f80050012052400095ab0006568c48a8305025613d456384831e0239940b490210d161a4c7bd824f221900160048149000256ac00183292b4624540958ef300b23954002816b1f7209a434286890906002c7e18cd7027213d443040598012052400095ab00060ca448a866d0256121404a92030272053c7d984f52a3a3c7a002c149000256ac00183290cd204ac0f48e55000a3ecc46d846d18fa3daa002c1490006568c00095ab06523bcc72a8031001205ac334841702561ddc3ba805f000a3f0ca61886110d2219c27a87ed1186563c04c8081097a3dac478940d13d63efa002c1490006568c00095ab06523bcc004891502561dcc002405180021384028405583122c12002c6931ed60264129800480130024270805480a3138c9e140098006052400095ab00121c8476b812b00aa3dd402840558292000cad1802d1dfa0004ad583291f6a04ac9e18485090611b473090031fce) (q (ReplayFast.packedGroup 6 0xace56187b5157909e60e9897e84d7070c4a340998ba21dc420d841d0131018e031960684c7007c00b942112b1092624b853282d305a407880f7227d05a685980f520b1039e07380eb20b1055e83680f1221103ee0c885d302d102660c98156812f000c2718a6e805b17dc2a54003802e115400f80fb011e092404b800304d651f2001c249082e10644e28003005a115c22e8fd1012e03ec22a801f002e02441c280988493000c131855d04922a92131c2491542098c0164249800609245588569128d092604b80032d1a2ac42b18a99137639340df897e84072ac40e489ba80c34a6490782a3227100b6016826b00c2296c384840a805b018452d802d002e115400f80fb011e02441c29373082e10649428017004a03d48a980bf03c70f449b840998406102a04bc06114b500b607d8455003e005c04784190006118c7f58417138a18cc315801f002e025c961802d047e4a5c12a8249245656b4930402d8832000c231802d2456000c231806101f611543158419002e026410981e313c609e4aca96af12ce02b48b0427993c6106400b80251486030c058916083c7005c00f8091079a4dc204cc4190006118c94b8017003e115407d8091274610640018463013203d48b0409980c2026405e8967094a07544cf888314a902660308017082e10740128a4301821084525811f2e2900b620c800308c63fac20b89c500c2005c012865500824a5c0f1809922c200b414c8b4710264f0413c8a43018210849d68a4a84f3128c05e84c1085212949af8563133e17ec52a402d8832005c012802d13c5078e20c800308c6025c00b9297082e271401281e304f20a64016c29f005a030a13cc0170082195420c84631fd600945a388132782102c101937313ea030c2b184a30851078e20c91610133106407a9296812f03ec22a801f002e0244030838514b50186001827908ba078c04c8419082e0afc4e28fd10406025c1598060857f1c2404c42b387ee4a2213cc41703c6106404c8fc71f92080c13c92b9012f03ec22a801f002e023c0bb809684f3105c0f1841907ee4a120f1c3f50a3a09e400b8455003e03ec047800308c6115c04c84190e1201847f581770406025e0f1809684f30264001845708c610641fb8709252d09ae07d827b057d026615f800301f6106404c827b04d609e422b846307fa4a5a13cc419082e09e422e83fd250909e61fe928884d7105c13c40998006106420b809904d60fdcbcf427984f2115c22e92ee84f3106420b92df08c64c0a135c419082e4afa127c5fb03cb174c30c41e3800615745584099800610641fd809907fa49e204cc41708ae0ff493b40978006106420b8ab1154a158c04c8a9880c3105c030845708ba4af2030c419082e4b0c23192b88007000c15f823f01f6105c030809704f209cc13d824f03ca4aec92b92cb243e078c034880b01c24c8c37f92cc83cb093c0f282bf01f6025c13d827900c2000c11f8017082e009413580690d020acc91a9227247619341fc86ff246e0b1499186b11062205c40c82990542232446991271c82030cb57971927990ace001826b00d2093c0f282bf012e018411f841705664bac98c81e31016038499186ff26390ace12781e5057e03ec04b827b07f20acc14f8a5b2f1a27e2159c24f07f209ac0f282bf01f6025c13d827300c2296c37f8e93262a0b14509426b849e079407d82bf012e09cc13c8061047e007c20b802524ba4804932926b053e078c1fc880f106a0bb416086ff249a03748c3424f83ca0afc07d809704f649ec955840b07f6296a0f2c709012d078e14f8b46812f078c04b91a701de4a820f1c0970006105c22c9199082e03bc94341578bf616d204bc01708aa007c07d808f00c2000c15f823f082e009404b84a309c203740ab867308b24a1c971864503c61c2c97281e504d6489c14f86ca83cb4b9435886450ce60b0411f925d05ae01a410e83a7102e20649b888c911a61b1c373877928a9078e33982c1047e0b4c92e8069118a08720abc025003e037400181570cf21a0498782d324c5055e030930d057e009400f80fb012e0374950841725c20b0400b8455011e000c11f81570e020b4c989926300d2087440b8819101a20d40f19233049e2d1a0f1c23f0c56005c13a92c907f20bb414c82a1042645acaca96ae82af105c970930d0c9a4a8416084a3002e115400f80fb011e000c15f823f0c564c3c0ab843f03c61d149319379043a084c40b95951192514ca7e916a83c74c343269233049e078c5a34157a61a1ac411f81570dd2498c468826b1192093ca68409788aa0dc420b8419138a025c10184e482af19e40f2409780c20dc404b801708aa007c07d808f082e10644e280030c5618f401284e501b617ec75f935f0ba20edc22c873302ad018600b8025071a130c38280c30df61c1c14c82b3012e0182163c599265d025e07d80252dce115400f809709c9018600182bf047e03ec20b80610ce611648cc9287244e4b9497582c70c961a7445d88bf01c220d477382ed24ba0fe413792ba80c308fc97092a1261e4c4c91991a7168e0b1c030880f24c620d413782ed07f24b221c6c38d0e0a0ede8b580f525410e360018419082e11643ff80f5250d0dc620c8417166a400a196c93f149e070c4d7414392aa5a9a001c419082e4b5407d82bf0286497c13992f504d6) (ReplayFast.packedGroup 6 0x11040019721012e053c20c817d0b0e41fc22a802504133a0419640258832007c20b802521f24bcc984924324e600d412291d080070e0404b862b0c7a000c0bd858309ca3a0413c400389ea106400f8417004a000c91c926925fa4ba4104865502ee00248748857048a5642220c3812d1a025c558862b0c7a155421f81b50b325b047408734841318ac31e8417041110fe54c8557154910ae1bd8354883b18cc00f823b05670dec1594203812e080a206c09704722ac21dbc385012e2ac4adb84c286e305f42a7432d957a28a43928a988653025c28e8ab0856754a435b426b892e03ee1f886e501a221fa04bc0970c2e03ea0f3c3b50a2503ee04b861101f6079c04b826382fa51f20f3c097273a009400b84e10182182c00f8329131e4d7a07dc0970c164e744bf80fb03260eda0c4c37b28f903ee0e681bb123900a651c8ac30e922a92005c0291562098c00580998f9e4e72005c00b00522ac413185d3032209ac9af818909c6079c51f400b80522ac413185d304d602643bc80fb0f6a1c0421f800a81f7098c0148ab101f606240ec894e84d700a4558860b012d079e20c801f002e105c37f808f05e9026655e818900522ac413185d301f6025c319862b0c7a02640f383df0f9217dc997878d0eb6535c28b97212ab6296c319863d0eb60cb413589c1123a10344cc418980522ac413180970b0259ccb90841d03123b4455e80291562025c2c082632ce65c8420e81891da203ec1598370883b00a455880970b0a29ba1b8c0291562025c2c082632ce65c842e981890c16002e00583708313098c0148ab10ba6064404b8419082e1bf40c483ab05ea05e4997426380522ac42708262856710741598a60883b1ed452d42798e6a1072131c27900522ac43e780970c22182c13183b7a6be0ca61d5840884f309e452d42eda3fe482c125908a837b491c123927c82871c8c1974029885600a41e6814280530ca4b938329076e1c04176802882871c0420440298c0600a400b8e8108120f440968143037a5a342204329876e1bfc3808633003e10ac205837b070a08ecafe80170c5608444e983290aeb487491f824d241110ae0ef8a5a876f08e41db8a5b0f6e2b0a1dbce810ba90d1e17381f322410bb611c82ed0f621bec2ba963f076d0bb626182ed0e02137c37d939d085618ac20c801703be5c9c4f195952d1a084c1a3929f260e0a7c918453ba1a614ec86f43738c92010412c83728bab08e42bacac30f662af229dc45921dd14ce84389d28a3b076c4a3451380020ada17aca0305e9133e00083b507560ada215c4cf0855130e0ea897e885707244cf4347949e0d1c51f42398856133c11c442b89860644264842a899f072c4dd44c98b3206d2261c23903ae25fa212c3dd084a1b5cb849720876f1b6c790432993a628a40f989f8847318cc315801f002e0094261949901b6296c0e489a713120edc11c899305c603448c2821713320ca41089183099e091c048849123210ede3e286f31cb60edc16d94b5074e56fa261ca5b0f8a5b443e295e5003e130c379802501ba53d41e8953327bd130e3e28e990f5217f4b9444a5a48a4ad41209274883b105c20e85d50a4d126e1ba840686530dd41944441928e157c552443f8c5618f439a8eef0e6510ae3b986008837177c1ef963f2766106a212c3dd0dae1e2a211c3dd2bf5106e36b8eba871b0e34bbb90c285db106c20b86d905d910361b18749027a47b2202c62b0c7a1cd439c85d707f31f2c36b965c876f1bcc16c43af87be06aa0eec3cd03b90e3685e846108ce4ae2199d219240e092c84a426187824d5a104c5250e6a105c20e85d70a41079e3b881910bbe4d7a0eec2f706ea0cca0dec6390c56005c012838d037a07740cd8261018e1b748bd81e703a2248c362894a83cf2ad436289f483bb25e44c181dd12be08243c741bd871a18e431581bd1306077436e895f0d8a474a0dec38d002e009413081e7018e07440de9114871b29ec4b681d11269077613095fd123207744bc426184c225040e795fd14a909860eb81d12bfa24ba0f3c9f5002e009453d80c7016644520eec1dd12cd06f60598922801709849af81bd0016105c7f084191ffa06440c9801f002e050c0f3857f2c0e116c0478e7483cf105c7f08191032600a400b812f1e1a13f44d58973037224ea0dec4171fc206440c9841d012e147c80884f7135625cc0df8a928017105c130935f1fc210647fe83a90322064c0f381bd02f205ec73a840708b6002c2c29606837b105c7f083a903220ebc0c9841d06663c34293838109fa25cc52581bd1355079e130935f082e3f8420e838d1e1a149c0f3438d882e3f8420c8ffd032200a400b8179026a39d42c1845b2f4d09861d883ab00020e341db83c507f200047b284171fc61074787852704c10fe60008f6502f63f141858a28878b0cdc0bd8330876f0edc3b9863d0c661d6c82284191ffe2a9429a8f40876f0eac00083b1078a13d40148017082e3f8c27e8f0f02660cc41c68419083a0edc2bc8ab1128e154c3b986330c7a1d741ba81dd14b50f161c68a9900023d9420b8fe30ca210647ff87730c6618f41db84550aea00243ad8857208a4fbc46a8f40876f29bc20c8fff082e007c00b808f14610e3620b8fe3083a147c5bc901286e3106c20e9041208616d2176c5dd017a132215fd3870c11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a4182944d208502ae1428fe302aa404c09580ab2046119c73b806f02fa532c75880f51f5d02ae0558e77205a0f2a055c6871fc60554809812b00023d941d5859f076216b4037827b29f251cc78783372086149c0554155810241142d383b10b5a15540aa8fe31e8215342988ecb1f160d5c1a18d7908c6119481195351ced055604081550d2a41147c585550b4e0ec42d68f410a9a0d5c29883431b2105562aa8081208a00047b285a70b5a0554811864b02be3a2c45d80e11e821534a3f8ecb1f15057e0408155204615542d385ad08d239dc037854d08a105563bb87750cb623d49db40818b4e5e9c0409023088a404c348952d0eee1dd403788f51cee196c2328fe281031a44040844f1ced02067a0812b088a404c0008f650066097c02d816108d202043f280e11992442c7c5833b2dc5050ea428f8a82573f1411e8e770256050c8118155081a00041148f6482ab41140a19023025608f473b8fc500023d940aa8fff02be0a1ca72415f9f8a00047b28e7704b63e2c141974c82ab192c12d803308c238b4a2b8d7b06be567a0a1cfc500023d9411e8e7704b60eac1d88143202605d40af90450432410c198830b0e1e354c51288eb02aa117c7c58fe31ffe196c46d42198006057c822823d1cee3f140a1901302ea00047b2825b00661ddc3ba86590432190478586891ffe19dc7c5421982be411411e8e771f8a050c8098175025600047b281eb1f160cfc4758a2f06121194787934f1fc5057e0958218828704ac0a182192089050e7e28419025600041d583b102860cc46a483411e8104ae11e8e770256408c20e81eb04563ffc46d80011eca3f14019825b0676057c1b790430cca3f8c233828482bf08f473b8fc502be3d02095c41d03d608ac7ff88db02563f140008f65047a39dc12d80330762196432d90431fc6490440993c11e06404c28c83528457000c20e81eb047a3f140008f650eee0ed43ba83ab076208ac81186890c82196432d86572eb2410c51890351f5e0adc185829f196d08ae0008f65047a39dc7e2822982de38b2095c3b102560d3c095823d1cee1ddc3ba85a700e208a403a82331ffe23d4115902308c239aa115cfc500023d9411e8e7704b60eac1d886590cb65d648218a310616317a095cfc500023d9411e8e7704b61ddc3ba85a70b5a04ac03a8fff1e820b0c8228553068214d46368d79045628c423088f50cb6408a161c7750ee6493a095c12b208a0b0c206d10b1ffd0b0e7c58fc500023d9411e8e7704b61a04161881d08190b0e7c58681025641147e280011eca08f473b825b00661fac9e08cb920260b0c821924110160384206c4991e810b0e3b887731fe2525410c84f51fc63abc811412b9f8a00047b2823d1cee096c0198f8b00ae505c40b880d2482410c40e88670fd63d0409582c31ffe01cc1e5cee101da3eba161ce77298628c4a4a9012847b3f140008f65076a169c1d885ad1f5e09541e5806b00da01bc77082d51f163ffc7a0834f05860cf411e90450aa614d468443cb9f8a0f2c2068419082e00047b28faf04aa0eac1d88143066210741398c64883b0ec41a7414380021dd41d587710762050a20cc0011eca1dd43b8830506165b148214417881a0f2c0008f651f8a3ebc12a83ab0eea1dc41d88417028719640a196c4882f08648228fc500020eac1d8833118ca09cc7c5833f1a91103681183cb082e51dc7ff86730819105e81190450ce20f2c206cfaf1f8a00047b2864b04aa5acc0008f6527d253a478743cb87963e2ca4290131ffe0a14202c00303d61ddc3ba845d08ae408c7f186890cb619021e5d01300023d947e28faf04aa3d042028fff2ae65e8440b880d079510161d88215069e442c7a08215202600047b28fc51f5e09542d385ad208a1534298940704fe565a1e5c0011eca117422b90231fc656344e18eb103f240d211ec0010eea1dcc62694a104790ede37f902287371a2c78c414d80023d940a68fc504aa3eba0a6cfaf047e00047b28257048239dc0a68f8a865b13a42b9851e86531e943ad427984f20ca4647855f19190ca62b2855b192d09e657f8b030aae2c020cbc003032e256211cc23916ce07445714239837e0714565420f823a58aa101c3772ab5000e10188830006071c4dd42039562077c001419d911221d204bc5ed0ed6139c2dc86091152241c447879d0f3614dc1cd84ca80533d0400fc5352089005e2fc87a68007000c52d400b87960672001c003079e025c55886330c56007c00b863d04720ca4107800b076e1d749d782032d1a4dc49b78029080a084413c832d275a130a1dbc3292f02000a005c32900060f3c0058633003e4de41db86b704750ede00193a3065109e6001829907ea002c20c9309265249cc92192b3048220c2107c32900061f2cb2c842484131eccb1e41bd86ea556a001c00306510096a35802504aa09641209258804b06f412190a280070edc319863d081a080cb4680030eb61072001c2032d1a1034319863d00061d6c2154003881a080cb4680170c560edc10780971562000c0128e4d0985009655880250b0e123c2468532804b10fc01486330c7a1d94967923924d2090c4e94003881a080cb4680290c6618f43b280170c560edc1078381036611040019721004a082498f40258702005c31583b7041e1034319863d04065a343b280290366) (ReplayFast.packedGroup 6 0x96c3258721049908f600f81e702fa08f20f3c3ab0e0e079a119c5a70b5a0a7c1198265899a2cd212dc5b10b4e167c2d68b35201a199447680f51d2d08f639f85a70b5a08f42a48cef087a339a126c77319ee1174208873f0b4e16b42a4900d166a33bc38784cd0e9223dc3809008847b007c2d385ad0467185c115c5530b19087600083ab07623d147b9845d08b23ddc7b7861702fa163c07989c303ea14547bf83371f0a3bb414f830f197905360008259049a3d120a4c143003e33240a4814d290a0874739828503c3397420886710002392c32581e11406117473081f50e021c1c7388e6d1cd21c3c53486b12671087607b8142829b000412c82651c95050e014801f02863da40a68e5302930864137809502fa0524142421984de01b4ad4414d850a1184a428f948287000410a814d050208a40a68e53048e050c7cc84691905050e114814d1ca6091c1d585a70b3e185c3b181431f2a11147d4821902f606d435b8f1d265e0d0cba88c6e84333ea410a85a707623c740da835706862b84637414d8452169c10c814d2f4d086611482470cea08640be87010e0e1a747d28fa1117a22ec40680e103f23a24a65805700d608741648ec0829b091c33a8f9908ba118c7ca8f9100de01244e18fa114d222f440681f91d1212fca658177029905260a48b34845300047a442198002192c7a441f58eea1dc43328d92831709641208f7a82bf32bc0678be8829b167c2d686a28293169c2d695210a9a3b2a095c0011c960a7c7344093800204ac0498f5c82570a7c14e8ea281e700041da83ab056a13140f340ab876a543416b86952735024e1508e8280830104ac4408180023da47a482451ca500a6384801f80023d940408fff0126408c014814d1e1e02ac7f1865501e6404c22b876d10ae4fbc00f8f8b00d24b1ca4e852b02aa411200fc12b01023ffc01480f32026053478780011eca02ac7f1865508ae1db442b93ef029239dc27c85ad0b3e14840af95211e82007c6ed414980023d9412294c31f16332482240f3805200047b280f31cee095c7d740f38126408c09580ab0052053411f808100023d942cf85ad02fa3ebc1208f8b0d12057ca3985270b1502ae014823f0126408c0008f6501e646cc34480aa81e7000c0408fff0126408c014823f0cb6552c822867d029a3c3c3bb87750b4e16b480985490a5a03cc10c8a6510ca19043fb86891f1601a47a0834329ed03ce809802901023ffc0008f65080a02ae7c582411f5d00a60a48093204602047ff812b0b4e16b40148685199205547c5854b015646cc07940298102169c2d68553005103cea338a30815702047ff80690292024c811812b00023d9413d8e7714623ebc019865b294623b47878eb1053a03cc40580e1015503ce0008f650eea1dc42d481f501e6410a014d04500520524049902301023ffc0958f410316404c114827104f63e2c73b8a3129f654247874229805232620c5cf41208a0ec422f84051cee3e2c1ab827b068631b2014c093204602047ff852b005205563ba87730d0a1d6a0a4c093204604ac0a48f8b04e2320a0a4c0030126408c3bb8775031640f434181490d5629ac32041498006024c811818b207a1a0c0a4852b01023ffc0008f650eee1dd43b887731396321464394730c82410c321865b1fc6055440b94a506761d243b290448317062c36f8215076a3ebc16b88dc8317000c36f82150126408c3bb83b50eea3ebc16b82c5140253620a4c0811ffe04ac0a4818b207a19e410c8869103e057c7c5806926463eba0afc5a70b5a057a10cc44300ce3d020c5c093076d057e664855282ab01049ca880d00121c940fd41498126408c0408fff025632041388f8b1f5e01a49638869103e02ae99186ff2079024e0408fff0b4e16b4049901308ba05240958cc91f1602047ff80ab207a024c809845d00023d943258154815702047ff809320261dd42d387730b5a02ac7c593e301023ffc049901308ba169c2d68149a08a1524a8a40ab88ba00047b2864b048e01a405590451d165224a4e40ab80023d94123845d0735024e0408fff0ce600047b2864b0d2e04ac3ba87730156024c6648f8b029239dc0af84591fc6270c385937506762314a52415f8256024c6648f8b015600047b2864b01023ffc78c868b207a05569938fae829302047ff81438b4e1184bd34093815602047ff867300023d9482280931cee11847a088d510ce230c0a44093815604ac0be904501023ffc0008f65076a0eac2d383b10b5a3d042a9853501263e2c1ab88d9068611647f189c31f5e0adc81a829f1981024e0408fff025609bc0368c81012611640248fe2815700047b282591f5d02060008f65010202ac8118247028502ae040814d1e1e08fc0008f650756167c1d885ad0d0e51cc8218337061e02ac7f1852709fa3582055c0031e1e00047b29043061e0ec41d583370eee1dd42cf85ad0cb646cc32090130a4613ec50e408180060204822812b0eee1dd41d88155202602ac0af90230d0e196ca5191b31e82062c47a86411e1e09ec7c58357280e005473b8343086e054c2bb892882bf02ac0008f650c960864787815f101a22f404090450ce200047b2864b0d3908660558155202611bc31282191d620ce477080e91f5d0866055815520261454ada41758cca236a0afc0011eca00f43ba877103f6)) (q (ReplayFast.packedGroup 6 0x27da220ca57087f1ee455c442b8d9a1eb42cc85a5272e0e9c35f44258ea60d4220ec6f30f5d106601b86c11429097616c825d05a9105e1a590c8881b0b64b48828484cb1be413244058032003c06043cb8ed2170c3e943b78cb220f2124c18f04910e6e3a9874d04090dbe2fc87c70f550d462fe87a684a7174cb2a408981120214015405d8c92017412995bb0fad002632a84f900110cfe039844c8617139c2f185388613235429a94ba85eb1d84848875a8597013c7cd84390cca1e42162c6b501421282001c00320510b0e001884c8527000cb7e428780063cd2142c00320390a0e001829284ef000c812427180063ae2132c0031ccd09760018f0684b7000c750425580061b3a126c0030dd908f60018f708473000c9d4423380061cba115c0030e55087600193aa8437000ca0d421980061642102c0030c8100ae001802a83ef09dc62741e7a76e18bc25040aba77a003c41f402995a22ce40e68ba6803f007c055868f0051078600180492b0105d6273812b8b8658d206cc049086500a614281e10052086400f80ab005207840f381750e42000432380d91eaa097409594851fce19ccb598fe70d2e15b40008f5503ee09347cc40d983ce05d439080010c8e11a422e94851ea2036472e825d13863fbc3808ff30cde29a445e880d03ee0a7c7ca41e7a90a1fe20bac1eb02ea3ed43fc8fc108c6236c3328fb082eb05d410281eb03ce1174231821d043608ac11988db09a22cd2119c6650cbe3f52115c4731fb90876231845d03d6087446d822b0cca11ec81b422b88f63f6210ec0030eee1dd459a8ff71fe61994a06421b83ce1174000866f290a2cd47fb8f51269e097477d8a69278a4fa20f3d00d03ce0866a428b3483cf000c0008f5504ba192c0f587770eea19949a786411dfa19b40f3417583d611a42308467201a3f9c0ba8fcc840b07ac7308e7108ba118c72e81751cb10786055802903c2007a0f3d6b327d107861d5840300021a5c13f85b30b4e0ec41a781b503c2079c1028f8c83cf079c102c001076a0eac380870705ae0adc62241e79ed20cf478e41e198ce071c5ee41498b4e1dcc2d6910b10290366095845d01b104ae7da830b201903667fb830b1f6500a601480d881e700040798f4b1ec20c3477440f3a7fe0c2c1878ef2812700040498f491d120a8c7d040d98156007c0a480d900020ec41d5832f1f3a3ee42d3859f08064cbc1fb8b97037606d460040d982920364000812b04fe3d647dc8f9d0756169c022840303c205e4bd3900301e60a7c383901681e73e741fb8205043203cc0f38fd08433167c65a80ef26aa514c76942059a023e720f0c04500da023a0a4c0011eb23ee406c812b04fe01b41848f0103c23f4414283ab080605240bc900303cf115ca428fea8293532c7ce83f700023d641da83ab1d3a0ad414e8b0d02b63cba095c12b1fa20524142412b80023d647dc8f9d04aa0eac1d881e124ce04aa0f0c0011eb20c2c184901f269e3c020a4c1491fd60eac22b84c7200505260008f591f723e7412a83ab07623cbca4284031ef60d3c10240d980023d647dc8f9d04aa0eac1d88e65050e00cc06c8331203e0c2c9208c5f101603840a4812b290a0bd2095cf9d00023d640798c43053e0a7409541499cca00047ac8fb904aa3dec02e93230e02406a06cc0d900023d641438fb91f3a09541d581e108060fdc63940d987620524a4280d906a1052600082871f72539406c8f7b20420cfc0a441e19cca3fac17a845f03ea400a0a4c001050e3d647dc8f9d04aa0ed410a870120360b5c10d40d98eea1dcc1d88691069e1d72055c02901b202ac7f590ff1cca00047ac85a70ee616b47ce814900d607840a7817d02ee06d4797854b20063c04b0380fd08ae3f4410c95a91ef6062c1be89090ebe40820f0c06b00023d6404a94cb011e08fc1378e9d002201247bd829d1fa21a0403482ca8157036401490ff1cca02ac0a4ced301de3e72055c5a70b5a0ce434895370a9a05f405581e68287017c22f954282573a74262901681b3050c07b80d9003e00a40a1814908f607841da82d7029a00041d58e4f050239b41628707056e04ac62041e1803e05240a185a70b5a577c0f0817d1db107861da847b05ae01bc1d585a70b3e532c0d481e7036e07843e78ac883c30ed41d58001056a0784383809283cf01bc9c141e184722fc45c640d9803e050c14281e70292053400083b503c208ac22e870105ae03647398f891ec6403c81d817d04660b1430b8cb103be20c206cc01f050a050c0a4814d03ce08ac38084590eea1dcc10e875d0ebe18941da82d70b4e16b40da854b0c2e1c1c3b183f5047a05f42c7826504b601a441893230126206447688d301b23f5476d8ec884b70eac2cf825b1edd09961d5859f1fb2096e28a932f2849087600f8285028605240a681e704561c0401483ab043a185c383876307ea1adc1bc8095047b393c736812b106108761da82d708ba05342b68f77049a4024162821d188108ae380823d1ee60ed412d421d8b4e0de41be81b519562c240e18be883c3007c0a1828503ce05240a683b503c20874115823d0e02096e16b8ff3058a32ca11ec0011ea20a7c3838fee84571cfc0a1801f0b4e16b422e823d049a185c0be822a849b00047aa829f04c908f622e801f0286052410e81e70e220534000823d1eaa) (q (ReplayFast.packedGroup 6 0x249ce85910011031e01383cf0e0a5d9a004c009008303741758a568013037411f81ed00120104063837f07220e3c9f084011f5a3ebc18e40418012037411f86350c5a07ac0f6801d0c7e07a422980c706fe0e441c7832b064a0cec1cc818b1f5a487492a85332af24a7c22291e705ea1a0435794b9256e115424992930a6a01049554399818e002406e823f06fe0e4419281eb03d20e6420084fd2af10e6606e823f03d600740f485f909f216845a9945b28d90dfe00480dd047e18d431681eb03d205dcabc837f2abd031e06e8399018d090e06e81eb03d2483c925824324f10e6606e81eb03d20e6401240098012037411f81eb03d211fcaaf818b0802152427e96732932131a2a4c0dd03d207acaaf8025047e0e440be888304a6131a23fc0090733037411f86350c5a0dfe2a4818a8013471c06e81eb03d255e42999255243a08fc31a862d0d5e52e422a849308fe4a4c955929f00121a0442b93ef2a16479a087c4fb007a043a06ec0dd03be0dfa06ec9d10c7a037452b437f86fe220c556437f93a218f406e85b3136d037606e83338f624e7206ec62d004e169431f864106fe1cd41bc838505320e6432892b512860ccc06e86428ca31f3c4a1864383b62ab2320c027079e5d9c0f581e92aa518f61d7859114ad18ee3848ebe89b70ba41cc4247a40a091c936824521d9091e12f8247214907be31a81eb0c7e07bcb4684da8a330d9c51244018802295a239c5bd12063c4221fc62d0c7e110408e8733087d11061eb811d08e6594a176c4e90ae615320c5c4410316294212bc1eb03d20bb412b8518840308047a6447188e24d3a163c2c703691226024848902fa45e231cc46d0671043e07e810e8c67003c22640a1814212d49ed462bacde092c28b8eea8c470f7cbb5462186f61d7a30fc05b02c251e4745461b994632843da8c788c271554291419f833e52b2185c55706150d2e22f834a8c1f0d7ca1d442b8f7a10aa20cc0a908310cb62e6832c807f0f6401f44b98cb251420d8c5f503610b1625c82c48c1b11e4a9341378ee204da001c3d7000518062f591f887930f247b6431b80020c6a13bc3b504ed17562fe839b0f5516c617f871e8aeb0a2c7be43998b6227dc1cc83cf07b615d21ccc5d5073228422eac5d513fe071c0ef89911106283a2eac1ed2ece07ac37d82d68b67071c52b45b18b6227da2d2c3dd0b4916c617285b114ad131e26383af133516c61e789e52ecd13e60f681ef0ee60ee21ccc4f9099e07ac9bc83990df24e72299c1eb0a6616c492a8247255d16c6120825924dd095e0f581e905da090412b909a89a313e4013447b88f613422d4c35b05e20c522d2c6d72ecd16461cc80268b1b13ccaec44d189a226dc0dd897a89a315d40c9877109a115d61d78a568adb15b44cd81df136115b60e481c714a102febb38703017d144e3d98eac89b71d6c1ab440188022afa21fc1ef03d253c2200c7b515710ebe0e9897a84fb17e4b3e40dd83d6495431a801d0c7e57843b091e7256e114c1a180dd253d092e3df8ed0831710fc556414d8bbe0eba06ec5351469031e0f581e9243a5e6494140938dca034c4124027804e0eac2048707004e27dc1d584090f62007c00a80230126137c06140bf83d607a405f8f9d1e92091c7b440bf83d607a40a6818b1eb1009e013847b002a008c00e81ed03de0f4c1dc89592efe031a013c62d0c7e0374125840113ee136c1e683d104fa1cd400a81e9004602fc0138015003a0ccc0478485091e149227ec015003a023213ec24b0802136c1e883cd004e27dc06e862d0c7e05f439a827d066613f4292427d8c5a18fc39a801503d2008c05fc0bf04f913f6200838504960074ad444db83da07bc27e83b8894b450c0cd91c4804f00540138177025911160f581e90949100620183d128fa111213ec27d05460a8490c427da2560a7c8a1424b81ba09f4200824b08151146896904f048a4482125c3d1079a1144125862d03d618fc0f4873502ce2742125c1eb03d227dc28989d12af20a7c84b824b241111463168015004e18fc0f484db28321cd422889f7128615b48de829f238d15b62b6829f02ca425a2b6c16521751146289856d08a207a42c685752129163614f90b70aeb05944a1456da38a03dc83b45138ef62ae2200c40904fb07b40f7827d077207a40f58b530322064c200898712ae06fc3e78aac880309f42018191002a009c26d94191c8a250a13ec40104fa27440f581e90e120092199cab90a2628920b3c33302ce494412290b68a93138c357453383d607a42ba451da44649fc14e914e8a3342a412292468a271c9454a44db83d607a426d40dd806e4dac1e880dd088b2ab40ea897a81bb005401180bf03d607b400e8513088a03d40779109001a0b5c06e451389c218ea222c015004602fc222913e89fb005400e8023032202fc4ac44f983da07bc1e797672eba0ee2268c3d326d513364a88ca712ed059e12b8241214d05760ae816702b205948db416782ba41cc0a8908082bb059c0b8815d20e105be0b7815923d50e661e7801503da07a4011898b2ecd055e4808905104e214cb5d839907fd039e07381568933063c2f98498899747643529228898f071c0dd8962898717041244499892e526a23dc1910ee20f7c9b54473802a008c05f9593018511464ee8921020e256a222c97b015a) (ReplayFast.packedGroup 6 0x11fc2e2818d0372165c442886b0332195c207841508221564235847b098e140403c81410e7e041408681bd02fe0e04513400592fa00142e7856d095a17b432e865708fe138c2078415110655240828063134215642e485011236194444540638cae00142e79549020a19742b684ad08fe138c2078415031e165c44280630a0100162b684ad0bda197423f84e3000a17d43348a6312d615642e988830b92268c22289328cd315b4256865708fe138c20784150cda063c3348875111219dc2e988832a92268408285590a0119de44189528cd3197432b840f082619a2336c56d095a197432b840f0826165c4388669895212ac36280a92b9a57f44ae45f58cae103c2098a7f1302573444180a9137a12ac0c7859710e10016256865d08fe138c2e8800500c715542ac8062800b195c00287211daa1b0423f840f082a104c27f88851116165c43b818f0952220c4d1456d88fe170432e865709c24e744b544ad8ed6197423f824b0ada25d425685f50b82170c53b9617154d17d61258657110626b40c795cd0152103c20a8413113e21dc25584e114ed15b63b5865d0cae11fc1258411082606342e2856d073221f454184d709aa032c36f86e5141a4d2c204456d849615b22e4c65708fe103c20a84112a920f4408291dd0a02221444785970a6e063c3a48996837b195c23f8917125604340de89268b671da439f84c68b2f1054209876b0bda212a23fc5b314b211fc54b8ac10f8e17342fc86190aaa092c551854986de1cfc25886df151213e620a8411082617ac26a968f0a6d131e20a84110b2d11fe32b847f11062a5c72689b90382251223fc47f12f912b612585ed0bea220c4d6447f91061e4c3b5847f09c2131c53e447b8ed617b427e419d8b8212ac0ce85008497138453e85490cae11ec2bd85730aaa103c20984f91272092c43688730b9225c4ae680a9095612b42e386c11daa2a6a2e4c40f082602bc2e484aa89f3195c23d857b0aaa103c20a85c10cda222c28081052bd625f427c86688cdb152432b847b0af61554207841310de21dc12584ab015202bcae689168cd3171432b847b0af6155420784150a0213fc0848721000a2522333c4e32c0d131e2e4840f082a104c0c680af098d187e234861e8cc70d0ca34447b8bee11ec2e986190cbb1f3c32b447f88fe26e2268c40f0826171cb13963c88f719742fb84e108f625f40c681bb0cc602bc3b5840f082a104c263968d09a1198eb4689a28cbb13842d9865d0cc625f425882dd001a02bc05689e68cc726140dd968d137d19764b281bb2d1a267223dc5b70c3216cc23d87cd12ca1724520447b88f626042e48a7e8caf16cc52c44fd882a104427e46558f7e585a176c5f705d9194e00f85b48ca321bc125464388961134312800f0869190621a832c8c7f1f0c129463d8fb2555c9c842c58f86112c40482c489a317d426846358a961a4419c45b3910616ca2d2c5d10b4918ce2198431001e548a316c40f082a3c4439293fc8bab156455145b3838e26e22d2c7c90c31168639f85368b2f0e64ad042c58dde005a125c40f082201f4235422b8f86174c0c885f90ee6092cb1f937d2d26197c36686fb058a08ac00b45918c4e12822b6c5f11505156e9d885008a93138c53645338c6610ca28cc2e527e513f61cc88910a7113e62e5840f082a1404084894489b7221c28044d18be22692266c883137d131ea4384aa888b17bc0c784150826156c1e58891088911fe2f985f5151911ee2e585c712d5070e2f781c3110e063c207841507321da454d8a5d0a0206e408295eb1301114eaf78596888b1054208813b0a7111063908004887f17fcb054401aaf610043dc87b71c511006abd8dd10f66374a1e4c28b074a0bf415b9369009a008a1d7c3af25de116c98143af88ce118496f439b8dae1ef4b1f4399882610543e9438f871e0d7c1b18d4e871f2cbc1ad8b4086ff359c70a87251c450c9625e922085870f7cbad429385120b84af8428785c20a247c08f5b07910a16298852d23d109c6011812d026602d4b8d425b87b606a212bc2f12c71095644e88ee849b47a48f6852d23d5090e021806b28460104a65423d8e1e55fa004c0090ba902260048088847300241cd41e180120782119c0091e15000e0048002845700247cb4137801204da10ec009052508660048286840b002414241ef801209c20f6c00904a907ae004824c83d3002411e40dd801208e2063c009046502fe004822a8103002410e40418012096a015c0090431009e004820480470024015401d80ca52a200ad4c10f190026011801d03da00540f580dd047e02fc0048027008202340408391058618f2020c027008100260f580dd03d200943848008817f031c26d81eb01ba07a405f8025047e005400e863f08f607bcb62832504ae482c92392812b3a56640488493048649dc22a927b0d0213dc4b0885727de542c8ef4325818e146406e40c794ae07ac06e81e9017e031c01240bf817e07be0f783af064a59c49d6843e864b11041d741ef804e295a05fc027008207ba013c00901ba009c1e780bf09a107be52b800901ba07ac0f481ef05eb1c24aaf41ef83de05dc1fa800905ea1f0ca4c856c85eb0fd400480dd047e00743e883af0ba60694271901883df05dc1fa800901ba08fcb3783890f921ef40f784cc8317066c89a400988f6)))) (q (q (ReplayFast.packedGroup 6 0x10fea709653087e0e74a7089ef05ba13f2229c5bd07321da42078415082623e4480884b10ee12ac05494e12ca6114c21fca9f145a10fc4fe4453aca653840c785bd08a611ac4c68995087f0f6cb23843e88d75a341e54453a9c21116a4c89a8887f103c20a87251e224fec282442587965a3421285e91371109652c968d152e16f43b4840f082a104c4dc8a7d031e1774aca884b2a92289c442842481f7018c06480fa87972a8c2ab8a9681f72a8c07d83cb0aae1ecc21f81df149229049d6839913c110fe7268a968797157c4a240fb9546155c2af81df039210fc07d899d0796393448d443fa71e48bc524811f125903ee551855f0aba155c0ef87b3082602ec21f8939125a0f44a19893701f611fc492443f8aaa2a5c726811f147a54f49d24425820a1c942824411881e105420984a910ee24041cb8784879726b42ab89a8873b3c4451341298bfe13a408c81292b623cf40118447087d0e6636284d080c7018c0158aa301930724064436f80a64d3cb14862286173e6c31142cbac7625120e1c6ef084906e62f2878e833b1f149ce40c9ad1a26e2031c97d00560b2c0dc8063019259bc2f1840f082a041408f844514ea140444388ab0c121ec40ef939d1481032616581b900c659bc082811f26fa02a40ce8a9680c7133403181c30056178c256840f0826077c520830b031e0324304878f1156278443983db2cd212aa064c99d0f621ecc26d8a5f0e7e032452286df09f10c2e2f187690732131c455873f0c12072426d41c38056018cbd68e4d099a12b43b481c3095a0c2c0de81c913450c2e2f197ad01521da42078415082612ac438887510e6212c44488ab031e13fc30487250f6206f4b2c89948387178c054840f082a104c53a84ab10e2212c0c783ca80c71334256840f0826041408f811d00c6136405481c30bc60c2c53a84ab10e622ac19986088617070c2f183d1095a1da42078415082214042358885110e0e541ce888f11565cac1858609081e12b420a8501111a1f8c3d891dd033a28cc50c83412cc9070e0028a91033a29e2031c11d023e00140e18a911446294c22987b10f6a2adc03189b3031e17bc1b741c3823e047408284ad0bc6070c26e84fd83be292226ec5e3081e10542088501110a221c44788ab2e561cfc30484db8f621ee43d9899d1cf2297a26cc11d023e133426c8a7514320ccc22944d9823a047c08284ad000a103c20a84d91522288c28084530e4a22243d888ff1dee57f44f944d9a70a16640da81c9137113360028a7f15661334082811f1536067405480b113f60f6c0e481a9099226f2266c0051566077c0e48a5d037a26f2256c0050b7a171c53c4445800a111454885c114f111162dc85bb14e90dbe0028a91088a288a0e1c18f039612b20dcc2cb037200ac0e481c31c9a00ac1b781df13390dbe7268005081e10440d38baf29c20e9405b84eb004652640d980730fa2100425f92de838700ac26685dd038626a499b8baf13de077c524954902222a04a4c847f153e0dbc7928a08838700ac2f184cd09b616f42f185dd081e105420884132b2a077c0e18a17132a552408284d91435070e2de85e30a56103c20a8411078e111439284ff111223fc3c386c10e6e402c7fa8fdb097e12cc80281c31d5203c473744db937a2a6c26d81df14b9136e2dc85dd081e105420884132a92041454584d98a0222140d9887b0196135a266c1c9005512b65248445142d11fe10281b288a7170c31644458ed2103c20a84130b861c9422941b983721ec4b0b41b98596103c20a84451c9a59bc082802b0bc62a5c2dc81b888f722ac304446b881e105420985b90ab511160028aaf0883077c52c42cb859625121e5c1bd13510dbe54d87b3153d0b2e0ed802a84a71bccad3424b87be177c165814d00a627b421c86610c45070e03797730aa106f62649548837314040c6d5170c11018e06486df1cf21cfc00284150822104c54285eb0a6e22543f0923d09b900ae55780058cae11fc27a824b09c60014015818d155225d40dc8062831b063401580050cba195c23f84e30822104c0de8a71130a13341e88a8d019e20147198a3b027647744a6419d881e1054209819c837b06342a48656837358842c5418d8056001432e847f09c61554031855914e2094c4b440638056001432e824b1552094c4ba402b88fe092c271806314ce1754031800504962aa40c6847f0b8a103c20a84db0055063632b847f04960424086893d2cd62882015c02b00c6092c32b8005155212c436f887d1506104420984d90be6032ca9989ac8057018c1258657000a2aa40158aa709621b7c0c6847f082a104420983cb10fa13545414063800a018c2f781b9037a070c1b7813b12990dbe32b800500c606e40de85ef0386050451d847f0b8a063432e837b23ba597c1d28ac50b660d4a0e1c47f0b8a063432b840f082a104429c84fd11221da44438ac5088213fa0dec5ef08fe17140c6865709ea103c20a841100560dbc39f8537098e22443b4888703862524280966b021a28aa0dcc47f09c61564536406389c629b423f80050cae156444189bf09620dbc36f873f09f22692002c65708fe103c20a876b095a17b4002818d0b8a165c442806303721564263850109fe1d24082810d0e42220c4cb81dd132906e627188831341018e27181ad2c0e001425685ed0ed6) (ReplayFast.packedGroup 6 0x4dda303c4ed0eb9148602480450a4116c627685b08be75214aef83548b631d442d84549a712152415b45e5819a17ca2eac5e5019a17522f2cc2d01a22ffa2e4c3b90bca5c2c2a645af8b5e1722302c28b079e58449c445f58b5e17922f9c0cf1a5d17c60ca93b88bd32c8c3d98b208bcb16b438e83b88bab033c69840a7851a029a2e4c4ed0e3a4ac401345b38d565bb22cec0d1019a30a22cbcd751ae610846b845658b2e159460a4597819e03445fb456d8bfa59ea26bc5e5092e135a184c67d061115a62dc8bca87db0fb461d4565819a34422b1c1390571157e2ff863528c9156e6d580af17611526026942283571dcc14583b882370f6c103821b023606aa29ec3db265d029635c80a509410e3e29e838f1aed14f61c78b3706d2352229dcd4f1ba21c946df4539860618c411d450587b606441dc92b105161bd227ccf292c3a462221cc6250d0a10e424a44d5ad9256ac24a43af875e14ea21fc28b087d134601084ef2bb110fe1ed939e840f02d4103442b8afa4d9a18bc1c903aa5a345ba968d062e10763018ae6862f13e418b43ed985e1c946034317ad1a0f6c21f83ed05160724215936f2f020b4461d84d503920f6c0d38c2f0bce07246038c0f0e4a3c441e3847311f223fc2aa8563120e20ec18b960687db0a2c2fe86f3083a1d343a984d0862f13341ed83ed05e21e7439f9367062e13f699784fb8b36551a18bc3db020a044418b802303e202d415a443f887e13e6215968d05a20b740e484dd987a1ecc61d43ef87de034c1b7443f887e0b74215443f83924cdcb468c2503925a3426a843f17f913560e48c3c887f5a340e4826b185110aeb46841383be0f060e48c1a84b709ac60a40a7816a029c2ce825a877709ac6a6420f87b6083a1ccc0051d020bca183c01b001e04ca179c4f9060e1354002937d05e60c6605b87c908350bce00282f309a90c1e26e8dc485e7584c161947a85b3208c1de83e305120c1c1d142078172008a002ce1f09fa0b641dd8005040e51f41c28398840f14146e24005877657fc6e284dd08260eec13e84fd05b2174cb39888307b64cdc9d68041266a4cbc263873709f602a40828dc507820bac215843f282a23e447f8901120e21ec41d887701ee071c1fb8c03184e30cc5f08c232bea0c642d485f1092e58dc3cf8207044a020c179864f000a429a209c41309f914de0ea8bce8a0b0ba4677441388263712280c3db099a11fc163c111058d0c569b0831489fb387c229c45309f913fe202941c88a70eec270845289fb13fc0dd8c3088a70eec27e87cf09fe066416c95fd1d7e59640628453098e1cdc8a144ff979e0eec04c84fc89f313e46e244fd9b8a0eec44184f889f7170c2e38dea89f3071c61844ab884212aa26ec1d3179d0eee70e81d507762f3a26dc12303050eee26a81c9066630c426a83f507760b6425483d126e24e74b31936f1c06136c2668424898f131c6b144db99de0aac6f944d59c3a077c6e244d183da5ae49b440878d56021cb5244cd87b65c4a235c3d108d50eee6e28e1d03aa2f3c0e48c310392075426682d91c9a06741dd84d52b2a06d42f08d3909a2380c7928cee88d706d423581b289b302ec9c744d59a7237cc47e8cee899b30c416c93371c9a133416e83bb1c0634e42f284d104d637ca268cd652e9e11cc70944cd823a06f2263c7251c2112b63e2967a884b0a2c38087071fa60adc3128210882b105421244a98bba2ebcaa4811108fd0eee1dd819d179d11ae2cc8fba88a7114c05880af1715114e66e80ad1779111608d80b92f5911063ba93d283fb07f499d443f87ce0f94619442b8f6a3882002c00511ed109600288a0882b00143ed42d996b20b640e08c308797555c3ec946e85b3220c1e542078dc21e6c33e84d480070a2c1ed81931e9e3edc10381eb05b2103406b80d520c2167c001441385ca34e21a2c2f106890f2e1e58e1c8823035c0f7440fa86611fa1eac737254d0f2e0ed8b5887771ecc71043a98bca38121cec1c903b62bba1ccccef05ce326211ac23503650e5eaee9694872b07b41e4436f8dca57e2185c3792b6d0b462ef83f8859707acb5c414d8bfa13a42eb87710f124e5c39683a900125a7c3d6402b8cca10c2002c00503aa00aa031c6eb085500160028063155d021e04382d10106008a07dd3610b510326401853c80c725f403180fb01920f2a094c3df06de0e4c185814c817702dc05d802281f703ec55d806301f60b2c2aa963b128a15a453681c52cde04a44dc42cb95762a8c2af82ca81f7018c07d8441072a17642aa9549128a15a42af8a6d154604a40e289b8872b25142b28a9681f7077c2de8413082a1da4031860501f60e5c47c884b031e0e542128e4d073252644ce4397872a181c2de83971c9a069c08f83bb0f061c848c481df148229347c9855d14790e660ef8a5e872f0e540ef8424872b181c30285bd0ed2103c20a84130732114c1ca884b10e212ac054843e872b0e5c302860708a616f420886c10732128c0c7839d08d62b040c7839d2b1e11142de8607072a1e0c3908f11144e04741ea446b93de26342ab968d13e10e769d68e4d03be27821cbc6050c0e114c2de87690aaa103c20a841308d602a4255887110ee212c1cb87830e424e34207818f073a04749aa8ef50b3213ec0da89a8873b0e7454b446b8c0a181c22985bd0732)) (q (ReplayFast.packedGroup 6 0x56540e5c1d516e9068e05f856d2efe0f3433080bb0c060c5ca1286c7271e06442ee8eef265e5cf418e84dd0346072c2f385bd0d010c761e687730f8a17f43d6831d080d1b1e0ed8af28397076c57541a383b62bd205fc0bf0176068c0e58c308347371405fc1c901761d4c0d187b70e8e02fc61e41a38ea61c7433080bb03ae1d345ba856d184a0c5c1eb811d034602a43638bf28e9b30ec3a6974a8ea702ec60d474dace215b23a3cc1b0f7230ea38ec0bb2e6256545b54661817607245fe43ef97fa072c68b40bb83be02ec1f78cfd26de345a1f7c0bb07dd0eee31896c683a323ec3308d548177074405d81df07761ec4afe8d4e87770eec05d82dd0ea50eee05d83170e8e07440ef83bb079e57f49d187cb0732100c35b8621046a1c74632874d1ada1d246a4474d85c6494c0ea821717291c7699b93ad1ada5cd438e85e30d02356a1ddcd510ec24cdc1dd8d4a817707443b180bb0f6207443a9819d07a21d0c9d9846b858606ca05dc1d10ec602ec0e881df0e9902ee05d81d103aa1d9a05dc765017611aa17ac177037902ee3a3876507a20b1c0e8938f01761ccc0d9807107a256dc1c2971f18ca0b8c17a939c8ecf2e0c5cf8f2517311d960e881df1aa232d47928d4c8ec707545ce476183aa2e5a3a9c1d103be353a3a6c19d1a9d1d1e0e881db165d1d0e6b687b31ad51ceead794108e674d1c0d9472980e206ca0e8d49903a2077c0ea87288e5f1cfc101869e8e534dbc394472d910221e49a086088e57155c5e54729976219b608e84c91ea50a5e3a48ba483a3074439487b12882076c336829715b51ca60ed8b6115b61c8c393cb5104d62d32391d33716a23c9458a41d183320744a1b471d8aae3582388c7b71ad91c0e1ec87310bb51bf602194528ad316fc2b443e9ab5e50d21d1c1d517a504fe17883e9074604fa37bc7b1269a100214dc2f10786214414d88392dd11bd62bb81828317062c8df429b8ed2213c428884911f60a6a377c3a506ad1bb61d281028dd7014c21a46e98c4a112a15ed22105791b9e1d696f08dc71f2cb2c46e1874a0d3a275c2fd09d5157e69e8d99042e327a17dc3f50d9a359a12ed4df06ad070e2af95b0829b0eb417d825c8013018c3de814d001102fe3de81c3017d1b6e36887388db30f9c45946d786fe59da366d6ab1935048640083ea8227044c0908022829b15dc274814c8d7f2d6c35f88830d991b3e24b860128963e02366c09928851b2e3a48b368d7f2d045ad88830d7d1ad635a8b5e8d8f1b14363963c8d93553cb1e46c79ef22402361c5eb2d011afe0e38af08957170424b84aa86c31afc1b08af88d7f2bec1b38b248d770e9c1488fec8d1b1a3422546b9818e4e5a35ac7b516c118169d396b92e22181215ed58f05791a3619f868c882f5d9413484168d1b1a34a4282da8d4f06441ed81aa8d4b081c99a46a39d5a360224dc3cd093504ee09e813b1811127e68d849f2d051a865e987b317a9065e1ed81930516065c22086d303da07aca4943c98be204ca0cbc28b07b606449b482b7099e02d40cb83b905aa035c1e442bf857e3ab234fd7551aed1a763a491f48d371d2404b46899152241c68b8dd3254a36d22ffcead181d0ea62f183a88baf2ff43728c288adb02cc0ed8b4c829b175cb50814c816717fc3d880b30ada076c5b085ff03b61a243db8b408d13076c2ff80b31d021ec42b6866c8bff10742ff831703b606dc58a868905862d441558b5e8d13180c59f8e810d120aac0ea8ad48d335a546da468f83922bc2345c1cb16811a0e0678db4846308c416d46778002065a330cd6b2c7a32f2309d3cf17c917a63d89342895b17f425643ef83b62c7a059c67701660674a1c40b381665a340e481db15d102ce33b8e81016507163e5939c816702cc18b81db164217a458482ab163502ce33b8e810cee0c5c34581c52b62032c1f7866d273a02ca1f7c677038a56c4065868b03a24e74341866117a907160e28b61038a2bc40e2866d07dd07160e28c3d038a137418b86128d170c5c3d881db16be23f458a4613987607145f9963d0c2623e2059c0b316a11a260ea8adc81670dbc58b8b6315be58f436280b3072d0fbe1f78b508d072f541b78bc4815f02c40578b8e863b55dc18e4613920e4a946144489ae8222d45a444538e42184a1b7c3f106dd090e1219474841f0e0c10743298d160ca21f2c77908a50f8e14595ce877f09bc244431ba6e60a2c1d983cf0635055e1df8156812f155c04b413787be04da1eec3dd0dae1e4211cc3e307ce0f945ff40bf8f7a018c1ec8683017e166c3c586d1018e08e480a468387b202fc3c6428f8c061002146c28d051e128233bc1df0ced1a0615f92a48cef0c5cb9897490cee076c59d8b19161a2cf41498287168a1acc5a146778cee0c5c3d8974903b6077c1618b0d16762c6447e8b428cfb36ac0588cce8cef0c5c3d897312a6619da24fd76f1a350a5624f82948cef076c0ef8b45161a2c647928b3c80bb119c02e41978516065a32ec28b0cba3f4a10fc21f2a32153a336cb5f0f662d82330c7b30cc1181e303854e8b3b167469680cf17f919a635580268cc307445e94395a15a039489c4197845a0e540cb83b88cbb084437c82b68a930a2c1e785488caf00dc4e486c128050e5617f822f07290c6e18d82b48ca30eb4081821a8c6b17f4a05462d8c52) (q (ReplayFast.packedGroup 6 0x301a1a9c37b030d0d2e0688374841b0834b9d82a1105d083691a820d25450c760e481d516d10c2661e85ff18610b4e0ef80d107810b1e2dd84e70a06222c43b8698857f072460b4297839230720ebc3c303e6075a104c7251bed03ee07d83e12ef9075e1ae96e8837f1c9478893fb0a0d06360688c2e82eb1b141cb8208829b04d40ca851a81a35264068814d02ea3934b46853682eb0534b4682f2829b05d40688e4d031a03440ba8e4d2c7605340ef8dab1b6a0aac6e8414d81a205d472680f9029906360ef8cce829b05340ef8dd282eb07545c781d5052e0344301817517aa3a040c68ead174a2f040df82ab178906fe0da85990b460dec0eb81bf0b0613920c6c90b11f606341d1429783aa0a5ca1482bf0b7a0b1c26f8bb6858f178c2ae86091152241c43d888f1d5a2e940d98bc5019610f430085950b420aca15fd77f17a50a5e0ea8bd4837f061c290811588fe04540c141b9892e575a0c6cbc12c7a2e3a0a3c35d028d04ae1de829681a352640688dff031a179c09580d12d1a06cc0658d35254a1b947928911073a1cb20c6c0d11c3104ae06881bf01f204ac6768ded055637fa095c0d1037e087470b40d181a2063409581b904cb5a341cc41d19bee3c4447c89070d4506e605d85570bce16e423982bf1a7d04ae0df812b08d5063609580d12d1a0e640c681b903be155c2f385b90c1211cc45489071d5a37440e880971c15074639f82b31b3506e62ab85e70b7200fc30481d1115506360df968d0732139c2ab812b01a2179c2dc818d04c904aeb4681b9037e03e405d85dd01a20e642ab84e7029a5524082812b1a7e139c2ab812b0bce16e415fc6811c1505360ef814c854b34643408db6837306fc06880f903be5dfc0a6cdb51a2e3c9466740f9975e11fc0da8111058e168c37640d1ad1a077c0a681bf0732178c2ab81b901760afc2dc82d30c1211cc45588ad1baa33e46fd8e0f104621cc3f783c305120b8405880d109560a9407c8de703e207cc03c8ca5070a5af215fc1bf029a077c1cc937d015259bc08281b90176155c2f185b9057d06e627385570bc616e430488a91156208c4438265037211cc6ea8cf91bf6383c1e89371078602c424b8ca505ce07cc152839f07421b0a0dcc03f197e35746ab81b91add0996b3785df2d324df41ef810502223fb428182910e423b441328622829b5a340ef81bf0bba00fc1cc831d2e9e139c1a580bb06a60c24aa4810502990d4e01f834b017616e4b37937d020a02a415fc47b09ce208c443850319ee350439083c305120b8415f434b895208746a8830988e63752169c4731a850afe9ee862285770df4b3f41bfa93206fc0ea8bca837f07540df41d797263c945e341bfad1a0e64b46831d07520aec0eb8bbb007e0afc24d8e81037d0afe5e084e7018a0f345c28bab0ed602c424b80970c121d243a088a9036621ec42580cb0c02135c1848e7c85770fd40ba429786b61b62101c29717a9075e0ea9499179600fc0ba968d07525dfc00285e303ae06fe0df837b2d1a00141d48403074a0d4c39f85e3012e2e642398bc683af5dfc0eb968d082e00120ebd68d2efe00142f1803f037f2e7c2398bd682eb077c5d8414d825638a2093c3d30d6d044e2ab81748167155c239403f807e16fc2dc85bb0226049c059814d1dde076c0e48aec829b00fc2df85b90b76044c09380b327bd049e0ed8ad31dde2d2a059c11301663bbca1c40b3822600fc2db814d07ae4cbc18280b3022e049c23f414d8b7216fc0ed8ad6822700fc2db935503be16ec2df811326de2ea2089c11326de00fc2db935503be16f43818394822700fc2db93550ad100fe0df803f2881011e0ef8c12807f00fc9aa84c9080d00fe0df8b6b29320c140df8b6b01765a3401f81b505ee06cc10183772c66168c06a834f022608bc16782d3008d00fe0df8603007e1f441e68b6b2d1a0bcc3af81d7029a1574b7584df018a45fc0ef855a829b06fc15f403f860a06fc5b580bb0c060f640a682bb06ee00fc1a542bb837e053415d82bf96d65a3415f82f285770c145b580bb2d1a0bcc2aa82bb0aba04949ac873111625ab4b7585250df23b5c216974508190afe0df83cd0bc60afc0ef8ba086975a340d980d501ae044c0c1817f0b0e5a1c17c8088829b06fc1828b6b01760e0c1a593590e625ab475a937f0da208140a6434b860a02ec301834a880f06fc2094047820605fca77840d008e0cd21e6c1d503be2ed20ebc72f03ae0a5a1a5c3832d1a06cc06a80d70226101c0c141bf89ba526426e830526de02cc99f83cd0c06181c777968d2aa20e6474097470b120d2c3af81db0c060d2c0df90e901ee4aa2303d36f287113769b7841c893707545ea8417978a1a6c5d243758392072a1a5c3750696126a203c587011605fa1d4c72b179d0e76677855719d90e560ea8bb286974cf43e842bb85e65ccc0e9872a84d35d9420b826906960aea18ec5e7075108c63db8b60837f1b2c5b041a38de208c2046c06d011903b61ca80e901da414a05fc6070a9502ce05986610176076c05f831d080e068c0df8adf2baa0e72203c1db017e0c7429586031dde1624ba38af116c257543af8b3702821a721cecacd01262b5218ec68b15e1068e0ed8af0817f58bcb9840b3817602fc059839d0dc60012059c0bf0346128c9b780b28347072405d81a3184a) (ReplayFast.packedGroup 6 0x3eec05480cd03aa33141e182e105120aa4410882b2b9236220eac1410e9246020e8c0031c29030e06180d11ba207263e49616818702ec0e48c1d1a3236b406193ad19a20a4c6db41c9ac764df405480d12c261f24b1f81c918262fdc5f6829318290726360876b0392343c6898d1109ce170424c41c99b56072466582931b6107262e08175849236d2068c0031b95030e6d68dc10b8209246db40bb8176030c0688e29007e1f34b0b40d187a21f040e440c39ba2000c05d83df0186373c18c95ca8187000c32a8dca8177030c05d81c91c5102ee05d87b101a2030a090cdf90227139c2e084991d8e138c1d040d1ac7e4df415783d10ee20644b3791dd02ea3b42061cdd101761ec4182963f0d8202cc068963b26fa02a4061818d1b8636bc66984970b820f0c2578f5b093d030e0018da91a2a36f466684970b820f0c17082891ecd02ee0018305017617ac06f80c307a2393408981c91c4e30fc6fd8e1b0baa1f3c0c784970b82139c76f91dd0fa604846cf41c9abc6011a089c3d103221dc49be966f0f963b44b1f91dd055e05d2061cdd101be4df4b1d80a901861f24b1f86c1031a307c6e18daf0baa139c2e08edf0931030e0018c191b52373c6de80cf115e139c2e0963f1dbe1b0424c40bb8176044c0618e0f0006578c70440c387a206443b8937d2cde5a643e580c31da2477404f817586420ee2089cdb701a336e4182818d012d02ee05d82dd05a2383a05dcdb70167000cb09839b1b9d025e0018db2808f000c711403f9c4a000e0ef81d5012e50e404b81d1017603440ed804700064cdc01f8b2f00061774aa48105008e0f4445387790d1e5a340028113081e2d5a001c28f008e02cc0e4817500062cba0e4c047063a00fc1e8819105160c6c7a78fb7059502ce1ae8779000a0f4420e80b316ae10440d94175807e2c2c5988b29165602c40ba40d183b6025c5a040bb812e076c58f804701761c8c20640bb881a2c7c0238726812f074402380d1046207241ba80bb26de5e040d980d501ae105c5ce80470ef2034418b8005051e080c2f185bd078e2f1404b8ba51796144c06e890b122223ec44081b50f0618242d1859908a502ee118804701a207440e4837527460f3c3bc8317000a02ec20b86b7051e2e445d2825b1082144a12dc203174a0d145bf41c98462011c0e8877901a20c5c002828f275a4cdc0e483cd274602ec0de81050226598c12d8d23191237c46be8de9052f1b940a3425b808e0a3c6ff8e1904d634d20e4c23103a2072402380d1275a30bc0e480470b7a1de40688317000a178c2ab86091152241c1479663061108c60e88bb1008e1de40688317000a178c2de828f275a096c28082bf0aae0724118425b808e034499b93ad0ef20c5c002829704b602ec21680b31b6209ac6d3425b808e1de40688317000a4eb499b82970392304c12d83ee852f07241478c1f1b8602cc05d42318166182423d88a9120e57ca0e8c23103a22f4c11881d10c060a5c7408b3e852f011c06882970f9657f214bc231176207460ed839516be0e5402380d1275a4cdc18b8399052e598c1cf81b301960f34b9a85e7008e02ec1b7855703a2182445489071c163ab41358d0c852f011c0689337275a5cd418b85e7052e371c1e682a4872b0714a20804701a20b441ca850108250e5602380d1062e4eb41689733266e5d842f3828f07290dbe147804706de38021e6c0470a020342118c28f03b6101c1e68bd715be1f2c1184407851e38a40e28406822b136c08a447b8a020a2c1ed81912cc6300408e83772b0e0004a074473851611040f58439851611049bc822f0cee07b415b442d9a3202cc6894417851e2f52206c28f16c1101e1478dd287c30f6c10393688167178c02380b2851f0a3ca4c841287830df4b729689040d0d76023856d062e0342199c28b0de65ae218ec1c915c90b1e1458604851f06743e294390463011cafe80d0808f0b1c199828f008e076c18e967104610b1e199831d058d011e1998046851f0a3c199c1df063a0d741e04047863a011c3888d4e851f0a3c18ece810bd20c740238742863b0ccc1ae93df06ba011c9b7831c86bb011c3d8934d0175011e1f0835d008e1ec4301840103be072420d937d013a06cc60d43e186660d7602382c71d020d721ecc8372bd90b1e0ea82c686bb011c0ea86a0868f02b41a342c797621edc5ea413785c60b845ec406384062f3a023d4990392011c3d881d5273a2dd2023c7b106ba077c02386b3284d011e0ef835d060a1ec4b9881c916d64df4b3783df1da258fcb0b81a70152041439086c1008e0b1c17985fd00c63b44b1f9693026e1bec1a8435d839252643a3434586ba0d121d4cb332ba20692118c23116810b7e16f8dd28747113403981b282d70434210816b2bcd0b1e2959753058e305a1d0c4212c0d0e763d1854c872b1a24304436f9c3637bc1b78d36828f0bc40a341bf8b8606fa15ed55705790d2e1fa86cc84af170c12b42df8a561a7a16cd72f20710b4e24485668457198467d41d785be0b620cac19509a1072e3488438831b18ac11540158eea0052068c1c905a6034472681ca81a307240688bf303920634068803f073a0d2c1ca839f0e4a3c4447f883b03920b4c1e880d12cc6303c0eb937117c90e7e0e48c3a839703440e5439d85a61f2c9ce834a872f07cc62943958392))))) (q (q (q (ReplayFast.packedGroup 6 0x77e34183ea826f071c5f240c78006359c001852b018e0f44726937103be53d4740939d06fe1cdc3af81470f62011c09b82312e3e082c0f992428463031c02a81df07a24e749b88445084904de00183c718de323c09b8c9e8417000c1e38cc319d633cc09bc7250b8604da101c01b280259020f8c0031935077eb3180c6833b3e047ad82a6831f0ba409540c7800603440638055033a063c07c96fe833b000c3bc819c831f000c0c796e101a2031c3bc81df06fe37d40ab93ad19e1077e00180c701a2063cb7087790a56077c0f894990fa21d7c0a392d307124adc07b84e5011643ea0f8c003078e30340ed82e902ae09841ff8d7f0b260a6a0efc003031e5b8406880c70ef20154295850103be1f443af814726564eb439b41df87b60f1c35382ef06664f1c9b481f10d820c4c9bd93f0831f000c02a818f01f2030a0c7c003018e1de40ef818f06fe37d49d68cf10556381a0efc00301a2031c3bc8055033b1bdcb7f418f80060344063877900aa063c0ed82e9033a0d2c6fa815785d21b1405881572c790676111837d033a1f4495a96852de61c5c355873483b7000c678418f8006015406880c703220f6c1458501031e110461c81db0696517413082eb17c5076ead3822306fa16cc0f5419d8de6088c1be93cf0e9e0b5c3aa8291010e09da0c7c0550de606441ed828b0a021a9c129843906660bf4b0c83e10022583c9e340c78006015407d821d1c4502ee11196d48127000c61a405580aa02ecb398cfd017659cc02a80c711060f44af18c071ada1f3c6ad91dd01263522063c0bb2ce601540ce9499018e063c5888d6d03b632f47928d5a818f02ec0ce80552ce6031c6b541dbace64cdc6aa826b1ab5067605d8055033a02ecb39805503af071c603419dace6353a0c7c0bb2ce601546a74137aa9e1e0a05dc0550176000c0da859926aa359a07dc00301875bfc06840bb80aa04dc068936f013f000c6b3405580aa220c001809f1a7502ce00180bb1b31027e04f877900aa14ac05983f5018610043e882e501f61d7c0a392b681f7000c17283f50ef21f4420083c70ed20c140d980fb034e047c9d694e1074a02a4a2383e90e5201ac1a7835906fa1464aed88511f56471cabc81d7189503ee00182e507ea1de43e88401060a1b5a059c003013e1de402a83050a5603ec05987b1080257f4b8c83d11c9a18841bd838505ea1cdc1bf8147046a5c7c87c92732a7e490a059c003013e03ec3bc8055060a14ac0598e4d0e6e0dfcb31875f028e56dc95982f502eb03dc87c40b3800602cc6e740fb800606746e5409f813e34fc02a80fb0006027c69d40fb860a031a04fc09f11060152063c5d30bf60644b1d937d2d321f24b098ed10e2a58fa061d49900a902ee6c3826b1afd02ce0599601199902ce00193370175027e0018055013e526471180550bbe0f7c05987b12c2e108c06140b3800601541fa83bd060a14ac06380b3028e5b8428c884f120e00fc2f69630816759bc082937d2c760f7c3b883bd060a06440d9950f00e20b0c36a85db11e61c84b4991d729de0ee41aa82ef06b202ca063c0032cde0414b1d85df05ca0ef4182852b07ba1c84b4980fb29de365c00185df07ba1c849be966f0222081c08283bd060a1ca41e0835705f60bbc059c3150a31027e001805501661ec471183050322177c1ef963b26fa106c768963f013e5a4c00a80c68167000ca4c8e23000602cc235977f2c11030e7dd81b28167000c2ef933707f202cc05dcda904d636ca02ac055017605d40618c3d17fa1ed40c78c2f275a2fcc7928c28831f030c0ba8c3d0bda02ec02a87b504723c4447c89070bae1e7a0bac0bb0ef20c142958175018618fc271858101be0b1439b8c2f0b3a30a46108725087a46820bac003186a030e0e3805582ea39340618055185d030e06181752bc60f443e791dd1c9a015469a8dff1c32024c6c6405582ea030c06f95eb28fa05dc0bd80550ab2199a0bacc1b018602ec0ba84e11a2e36ac6da8287199d05d69d681751b7d063607b906e82eb02ec0618d170b864cdc9d685d307b64cbc182804100364cd429581750ee617e43e187ad1d4a0284b2695c482eb374c0ba8daa818703440018e4d060a02ec3bc873706fe0f442959663031a53d43af814701850636295819d0ebe051c95940cd8006033c0668d2a82bf000c69d40c381de03d407b91b522fa030c87c414780065afa061c06b288902ee06180bb038e2ff2061c0c31876071c05d40c3818602ec182818d0392584c0e38c3d18522fcc1498c24826f000cb7f4113838e30ea061c0032dfe02ee05d80c3022634fc05d80c302260f4402387cf01be477409b8c1118561b940a3966717cd04de1e887cf23ba0fc43b5818f0bca04dc6cd809305e20facb7b8ce8826f0f443e791dd1c9a1e4c29593370ebe07546c18d8b0986363a089ce4d07a20c142ef977f26fa59bcb4c824b0f96590c16880a9020a58fc8ee820b1f761b0409b81df02262fd45ed81db17d1044e29587930ebe057c08981410e9207548ed80cf072d044e6838d031a0a033c089415f82be075465441df800631546588d0b03b70b9c188413787a21f2c8ee937d2c7e590c16886c10152076c09b81df07860a2415488211056572461441df97de2fac14b8bd883b70f443e591dd0a561e4c3af937d2c7e1b042ef977f05a2) (ReplayFast.packedGroup 6 0xf8c01480d52b4e3a6c01b804d0256094c0f582ff0a0a0ecc1458441079e02741be936300420ae40ff812d04ea1bfc111950d2786581c1348b730dde1c4c38c87512862162a04ed5a7006e01340f582ff1d6500a6ad386ff006e569c02681eb05fe088c1a78037057207fc1d9828b2b4e01340f58441079e3a6c095825305fe14149b183e304460df413a809d0052220c59f40298e02036c0398b7309c64f0c1d78028813b000c1be86bf04ea100427193c30dde1c4c38c875111065004096809d0a4e162c0ae409d8c220572026c6d32ddd00de1f1809d009a06441ed8037040211ca0c6c09d2dcd0136ad3804d05620f8c04e82232dce5ad2026c3e3013a0a2c01b82b7009a030201bc6c10da600dc2394157880a406209bc5d326aa029a095c7750eee009a089c1132746046a063c7d10802031a08dc00317a2074c6e540b3800602cc68540c38236030a090c0032e0d047e0018bd08227008c1c1820f023a0be4b298207010605fa067c51d053e0a8489140b580aa0992053c05507325a3405485d300aa0e642bd80a7023e138405a84e90a4213e205ac0a900aa0e642bd85f70ba6186427080b50f62008c06740a78152138405a80a900aa0e642bd85f70ba618643d88023014e033e08980ce823f138c0544113838e30ec6128c2905562fca067c67d019d030e85b80eb232902d602a8399015217dc2bd85a4814f047c2bb8180810b000c6668dcd1b5220a468a4041897e555a012c0031bc1008e012844500aa0e64b4683db0322008c14593712cc657f42fa8085058e029c02086f926ea133c15b80b5063e0ee2053c5fd0739021601280232bfa1ec4b3183db26e20a2c222805507325a340c8857d003e0ee402082030605010631486310cb9008e01280550732008c2bd85f70ba61f3c30c4023814e000c06181210226008c012844500aa0e6472696632dae08dc316821105a20dfcafe95b706b2111499b83db0f620214020812b0222194438382b682570f6c10d82070569030e16e8024810b000c06180850302059c0828c8b18de318c64e85c72c3d04860f18024823703dc077906e80470094222805507325a3408980b50222008c99b8055073210ac272411380aa0e642be80a7a66e1392011c02301be029a061c447010a135205ac3db09f901061ed859b09de046c2fa402587b601541cc8191015215ec2fb85d30082069c99b84cd0c324cbc3d88105004a0a2c05a807300d65c0c2a7854b06b216b427683492b821a9c05f86250d0a072caac82690f92048205ac025015201541cc85f70ba615ec30c804104fa1c040d180b505b601d405f402581520f6c2e9932f020a01541cc85f70af618643d89337034e010408984e30e1218f4061802500e601acb81826906b204866bd8d531bc6095c6ee4077a54e03dc873402580aa0e64054804107b6069c99b85d3265e17dc2bd86190f62044c271863f0e1218f4061801f0e0e1cdc00d9335032256c42e482ad051a19ac2da84ed0b5e11242a7924f00ee05dc041802517ca071c63c40c38af6220c06f812102ee0df4061821f0b3a187409b412181be1cdc9a4859d024204a629d81c707d9048609091ad138e4672090d1b1255a2f7c8fb40c38e6e14ec2b280c28227584c05440c3831a4652054c00300aa0e64b4680c280ab01549b780a88193000c6cb40c7a1f603dc95b40a9815219b402a40a980060154b3980c280ab031c04c80c7110600540eb8d4e802b00543d8939d002a031c0ab805509c602a444180c8819f37446da8ccf1b5614ec0dc40c9819208743da8112819335dc16f8c1b1ba636d46d181410bde033c21e88050362165406440a9818e00543d8815700aa138c441963b2cde4df4768963f2c2e106c094810501521c84360809d025604840e38c0f185e30a461083d90b51048661e8e0d02423862095c52b0ebe35dc60d8dd31b6a033c0ea405582ae00543d880c700aa220c095818f0462031c00a87b100aa04ac271820b1106063c63c8db503be4eb42708ccf1b5607cc173819c83bf14ac34681de84170154063801502ae220c3d8812b031e14ac7c3868d0416077c118c7b5043b071c61e41df983636d46d180cf087a077a105c37d1106174c2c093ad29c213849a486bb0461077e39b853b23424a6c07a80f709c2459412190da831f30ec0e38dd082af031c13e80548243033c090412b8ba606441ef963b1da258fc32f873908820a2cb0b86ba802b005404c80c6802b031c02a827d002a077c0e3818f02ae220c2958309181e242c09588fb05d23c445f993ad185d055e6ce8c3d06b6140407c8cf702ae37e20c7c27d0416063c4418c3a831f220cb098c0f031e2fca105c8831879077e00a8055018e09f46bb8dd303be306c28080f9043a333c6d586c91ba1077e02a827d1ba635dc7568911100e077a00ac055018e09f44418015041608e40e38c3d0bda09247888c2f275a13845f9963d1849092613e8c3d07ce0ef447c8905120e214c3cf96310dbe1cfc05a8bf305d20ffc1ac83670c2508e6441811284635074ae7420b80aa031c00a8dd104624eb410542319106306c13e8dd307e617b46e88dbf1e2223e4483879f0dbe02d4105cccf041613846d540b583220f6c99a80b50871072638d86f10eb500562e9819107be58ecb0981c90f921aec00a8ed10db658fa105c2ab1b69)) (q (ReplayFast.packedGroup 6 0x51c3af87d1261610f404e42d9ab621154346947b2efe5b3400281470ebe027421e91a301de4a72168c1472d61021e1be808684d309a401242cf8ef2011a163c1ad04710b16210802485874e1405342ab819604fa14cc299027f04fc0f842978c5a552a012c025052e368a012c02505562eda012c025058657fc66c42c38586378c01287cf015a3764b0384e11bae125caeb9343002a073475f8b488587596c01242ab8132009214bc02507ea07640e98b49026e2eda128c44b0c6218bc10f420da50e46ac1068cad2545092682e85312091087e226801900361632107c3651a89042688190fd0a5e4412001c003041e087c08682488007000c08481d4846b0e140544217886a51642194209aace094446241938dba1c2a0b5c1db01974e8c0f883cf0d6e064c0b580cb2bfa08240d984df0e0e1522104c0c902d64e8c11a82dd2d1a057c1e782e3042e100c310814724a5064e1e786b702d657f4b4693a326de064c16082350411064e3d8801f03260f3c0af828b03660ee406b870126f214e4009842484130b8c16e875f028e5dec064416b8242032e9b78022802b05ac1f6829b0052005410480cb179508260148725039a2f4a0b5c2c3038200560b5801516ad05ae14d872502d62d7a065c0cb039a2d5a0f2c1c107d9032e00a80a7052e2f2a00ac29b1c2e0a443e780cb07da005426385f70af607941044015802a08260dd8bca8197138c6ee968d2bfe51ec2708e1119da032c6f686cf1bfd05ae14887cf09c60a6c3928de305562f4c2e281bb07da5a34aff84e1000a33d410484e70ab205aa155c5d3002a581470f429b85562e7414d81bb07d90aae14885d305561ec46b582c50a760b1cb028055098d0b161fa80a705890b1e59782ab0f6207349ce8b9c85570aac14d8128858b076459742c3838e14ea155cd5b1ad60a441628cbd05560b0a162d5ff05210b0e2708d548537220c148429783a614ea0f1c57b0301073e0e780d0808f078c10580471d020aba146d68d028d0a1614280d0819b0334049428982be0b840ed428585ca057a0f1c285287d02c605780b103c50a161429399008d0a163e58046823b0ddc08e4283a76a4eda13cc73d17a509d68dc815920e9094e3148cd483af0eeca77412b82560a0a067c0cf2d1502c605880ad03ad042e1298640820f041c0858bca84a70cb4029934484971aa43344243a97e186210ec5732c150426084821c847302f40e6820a845744e40cd91c28437185c7718016842311f4a9b420386c20dac59341f3850a4b120c2c3770309077e09286f4839713a42778132837b11e4227409b813610520d1c1a7087a08e20c7c69f05be37220bad2210ac504fe0ed81f3013d045e0e681c1017b024c014811e8167106474340a3876200041974029ad1a00a201bc327075100a605980a3017a0e6402a8883036606d4a4c8599270a511c39980712b6e4e741ac87b1034605d401b824b00520b8409e8f171e36045c99f821b028e04fa0bac8830732015405180b329324e743d881a3017a05d40c782531e4a080a0d1c28902ba0844792828c82eb05d41cc813d036a178405988830e92183c756890d0fbe4d740d18eef025a3c9411841a383be3c940d14175873204f40da85e12932028c44180370e92183c756822b121a3bbc3ef935d0485045e14b81cb00f641e2059c39900aa4cdc14980a3017a220c1e882c529321cccafe81470ebe1ec416580b3027a03dc84240a387a2028c14582c501720b0c23f40a3817a0e6402a888307a256dc16281bd022e012caa8829b04f609d40d9949908fe104406b9435028e1d7c16185892996128c24280a308aa05d40cbc2d9041505d6934931b255248e498892e90cf60dca08bc1bd009605d408b847e82eb06f40e280bd1106012c0cb9499028e1d7c0ba419787a2103a0bac2910e6e05d495940bd8732015444183d1036606f40da8599270a012c0e280bd032e1044102962d2aa21624161811716660b3c148873702ce09e403b40bd836a16649c2949911060b1c05e95fd0f6209ae01f8277013a09ac0af42cba17205648f242c7910652641e884090f6200fc0ed815f1e4a0272162c4c903510b0e0da83d10b32169c2f89548857f02a45b942b1a87e082c157c0d101520ab60e9811e83d74a9404e411d85ee015408e83d71dde59c41cc95872bee060c1aa817f0afa1d12043c2232de65b4c37382ff01aa591404381ea85531d7c20087d1028e47ea153d73f28e50a962458049086d05b60b6828e853709bc046400380062f2214bc0030abd0a4e00186be8523000c1bf41438006050a147c00310b10a360018b128513000c58e428780062aaa13bc0031be90996001856a84c3000c2b7425b80061eea12bc0030ae1094e0018d0a8497000c6cc424980062d52121c0031a6508e60018bcc846f000c6024231800632ea10fc003165908760018d5e8437000c6b4421180062d72107c00315b1082e0018b5a8407000c66141ff800633920f1c00319bd077e0018cea83af000c5df41d580062e6a0e5c003193d06e60018b7c8363000c70441a780062f0a0d1c0031bf9063e0018d8682bb000c5a7412d8006356204ec0031c0d01360018c36806f000c69e4029800633ca010d5a70df600dc1d9828b2b4e01340f58441079e3a6c095825305fe14141f1802901aa00842718b728043) (q (ReplayFast.packedGroup 6 0x50c90d82cf076d005e1399213002e123c23a84812112483c906867300be1924018803b029e1f5c3f588c328c100ee1498017091e42240ac91d4806300ec018921a8077005c247908904e6484c133920b2abe08fc7f283468063005c247908904e6484c240920d0c9211d4907805f0ce6502445d93ef05f214d48ea40178062138401d920d006212f425f82b9224212ec00b82732426019490782e5211205f40bc93f9241646ec0d29219066a08c418681d480cb00c401d920d097612cc1148f470a820194374846e80cb3d1c01d920d006212cc25d82290a823b2c13980650502557c25f91bb224206940cd81b880cb3d1c01d920d006212cc25d82290a823b2c139804900de26d201dc01704e6484c17a82dd2112483c0be947723aa482c90d83411a3e17cc0644031802e00c4844817d04e6484c01d920d05ba483ca3b920b23aa486c1a08065013e185c2bd921d08163b2c1fd83550b2d027e13992130062422401d920d05ba483ca3b801702fa482c8ea921b0682019404dc1d1058a09da032c5810aee032476583548077005c018908902f246ec0be920b27f2036490c94050b02027a018d1d5002e09cc909807905ca0bd402d920f241a43d44ec91bb243200c407e8647007614cc0208325086610c42bd85432242485400786252436549431c86710e1e485c8c182870d62026a01dc01704e616042bb8ecb2abe0a040f84017a3aa005c139921321120bd4906803b097e0d2a01dc2732426005c84482f5241a0a4c87a8152802f09cc909827f2416005c8fe83bf0692483200bd1d5002e483401d858f09c2036201dc017241a08442b9851523760544105401780ca084413992130cea0b74324920f28ee01bc306921b2996485c1a191210076005c27a857306a203241ac8635094600fc214809d10ae1b94110435984ee129c383921486a3485c90d921d06a20d6a00bd2172436163c30b921d002e1e5470c84e1058a37e2108d1d504e6484c108920f05ba483413f920b2a1246ec0a8829286af00741a194e284ff0d64139827e86930b74a42920e84ff484c04a827f00da5214047920f00920b74906427384e60d5c84494670526482c0ad91d484e709cc30b921d06ae42242498349241e05f42c0857b2416102c15283fb241a0bcc07c8db1058a13846d2427386ae4224a33870908160ac20aec7090dfe485c04a815d04e6134ca1e8e930e76460a096c0f902590d6e3ca803e813f0c3404f4231a41646ec90c8335061a02b411843578692483c24682df241a56341a5c0f122410886070822082a7054c8dd4349a9ce4224816834781d6460a1a2c2d1004a484c150920c86330fd418c8137049b076414941f3849a07cc9608535259d07ce29781f2866700a4197c1c101250c9e0e08238855f138c03f42ab8ba60154b02839882ef010c2718157855605dc02195eb02fa1f3c1908e812a6e13840ab888326ca001427095ff26660abc0778108864713ecb024321ac0a0c7e2cd84fb2bbe00b218ac31516c90c760dd8c1a862306ec188431b83a60a7a18cc1c716d90c5e5d681c716e10c560e38b7a861333fc18442afa276445c297913885570abc67f82ab055e0c22189cc1503a62dba188c1d3182d0c265ba81d318350c0e944929705b24a8217fd28705c24a12157c13700850aae4418042819f0dec1574043855e07c406580cf0702032cad282ab00860e040bb8e4d2cde1cdc148921885570e0415540438196076c1c080cb2b4a07c408f809f068e010ca2981b30241098622a826085f71154213425788aa095a17cc45508850096232802485eb119c01242f188c6009203fc07f00490bbe2b0802485cb118401242e388be0092170c45d00490b7e22d802485bb116401242d988ae0092168c469004908e611c943c841319d4104421b88ea086a146c48705190b0e7ab82c2843b17dc10e4175aaae05d2051c3ab01450a9632d82a4858f37e43da8df685530db41b4836318b5080e1b0820315f90a8632d86ea853f304c0dd8ba8851b0a4c2c093d6848717dc121407d80fa00920ccd36f051902f60cc80bc851b02a49b7811a850711b4a424219830e0a4a0d1d693276d063e2e882ce829700049e18139027f12cc9e5405180a2009207cc43d0049033e17381da812f025c26f8024812f138404b406180c2033c892829f22c5033e14e82a12459025ea4c82d1012e011c3bc80cf051a052c06340cf812e011c0678779058e0a34b468621000a027421e929d01ee437204bc4550506052c0238779019e0b6406b80f903461f4404b838b02fa0a341b882a926424c2c2978004812f086459f8371012e001207cc45501f24dbc50540f9835a08e43bc845502fa0dc40658385000a0c8c09f84ca819f0b6416880cf01f25a34270804705621de4b6680cb000a1d7c0a3809d087a4a7407b80f521ba1bf48b3406380c6074c0c740cf819e1384a1e933d0192082c1af809e85a31154141d68d0d19033e16c80d708aa1384023877905a21c2438382dd29321f4499e937308060e9c141838d097e3b1406742dd85a21c1c38084e105b21154a4c80470ef21f44014937308061bf41d382d70e8a033e06781da85a313849a682dd2d1a0b4216ec40b0347011c3bc86f6812f051c3af87d1261610f40d181d3012d0b66a3d95b105b20bcc22a868d008e1de437b95330ef2) (ReplayFast.packedGroup 6 0x101427f844d20ca0b748334065a8fa1f3c2bd84e10dfe5de41cc84b10c4257f4062904920a614d482e4061a0d6020c82b4031806201a42c0857b006a04dc03280f501de03dc03090470082138483282c500cd0186179813700c20cfc07c90530107138427f4069806a0afa018c03100c704dc02fc035061100c601882b100be15ec1798137006a01a468f806280d303e4030406786360c6414f406586220c5a031c0ef0c2e46941fe831d1761018618981c703762eaa02fc03502fa020c2c0857b026e037c13e844d283a017c27080d90ebe0bcc07a806322a2456c88f916707ee165c07c81411829017e05d82bb03923aca02ec57b030d00d64418034809303dc07a9054806b00d402480cb0509012614480358092220c07a80f70366526401a968d008e1de40028055012e051c3af805d018a063406580c680bb5b7c82e40358092220c07a80f700ba021c441803501a101760da85990b4606cc06a80d729325a34065936f1d020dec15986b72c2a094ca28834d045e1d6c02d817f01ba067c148905a80b705e428881e101125502024c8832d1a03d407b8049019600a4b668e81000a016c043803080b7025c0a3875f018a45c488f824909ca14bc23c91668093220cb4682f300aa046a01dd0550a5a138c2269052806b0bac0e980350372220c18a403580aa04dc179968d17c500c60f882eb05ce05ac0684017802e5de400b8705000e00c401a8687276e003cbab90ab290a40b484c90630dfe42d416d82c902be34d427082c51a4900d634393b7001e5d5ca42852b205a00948f08f911f1e462c924803502c2091401d86270cb24a3c08791c10092039489b40498d0e4edc00780190092151426081a10181012625a84a0807749248c5954b0dfe0b6c94680e5059244dc0af8b1f09c20e141c180a7080900d6019928b23c24924948864f048a0d0c33f801d102e206c40688a303f608f43a58305251e1c34a534031802e52148168705006a009401d964905da0124ac691e123164924018929080930bb427a852b057201240ed80e523250126228912d228a445c00e81610092206a01dc0170e0a00d434393b7001e0064a4280070a8e016c32d958d015608cc15c84e1007602cc0ed405b804a00cc27a852b251647847c88f8f2492193c0b0805b048a0a4c1328f29113220340fc93eb1cf644da01ac687290a40b47288e53006a151c01d805b036e41ec81690631ca6394434393b70032521402e85450b9a06bc049405da0c64f6c16d859c80b713a4bc793cb28e61c4c24e824a807704fc0554035a13241ec831964921720bb4018c343013a024c06480d304ba057a00bc705002e0b8c16c90ab2b1a001c85982b905c60b64855958d209e0a8c37f90b503b65634827865b0e12138421a8ce72666004400784d3049e036c8314017a15a0094942958d22721c1415c806103b61384150946f2665001e01d9089000e005c90891d502c20862003c03b2112005c9088031241e001c168802524264834ac6902d224203948c140078062483c23b803b2112001c8dd8031241e475400b921102c2484c147846d2419001e018920f007642248ea801724220584033921305a211b490680350c92019402e921923fa0cac02d921b2aaa187c130823f112e53943fa833b000e0a4c1bd80a719fd016e0339213002e484401d908923aa0584018920f05a211b4906805d23fa019490c805b00be4efc3eb852b02a61fa202fc23f00bd019e018920f002e484401d908923aa05841148f4700ce00941a2920d0cb611c402984b324324b4421b91fd09ea143c2a3921b2aaa1c3c33f834304ca09543a54067806211dc9074031807642248ea80172422058401882928093226c132403b809211e4907803b002e48440248491242601a49058485241a11e4907867301164f9c11f884323fa05b48dd8045011a053c8ea826100ce027a045c049002e4844034920b1182226c0b9826080d301240458293012a08fc13791fd009211e490780690922484c242920d0c9219cca3088bb01c24fbca5282f9027a475204ac049011611e4907803b012a12449098485241a19243399408812b0124248921308f2483c3398485241a005c90888bd11764e549f7885505f246ec02b852881230f94023403b802e00ec9084049802e4844048920f05c20b64909920d1d9e1384024827b00860252024c0172422024490782e124260b6490680491e8647f4905815d02c60cf48ea415d802e4844048920f05c2484c16c920d1d9e1384ac6912113860ae417780f902ba07fc02a80ad034d058e00b92110122483c170921305b2483402482a50cb63d0c8fe920b0336486c34284f523aa058c132889701c2529411f86ae83371cfc296854f0731050e2fb93ca812302440378017242254dc9dd95df089e484c31282f1241a0bb42a84091889e01bc00b92110d0e1a5490991fd05e248348ea80491386485432282092416023c0488385046a046a045c08b02ed017e9c9955e8063005c90882e3002e484401d8031241a017c0a780172422120c0a14153913609820a1d21301fb19cc130809faad60be2018c4e30061019627b8f0310ba226c12b40318062215c00b843b00f2107c24a921127de017c37f92170cf20be401dc52f23a900c600b843b00f2107c24a92111e06486401a814f0e0a485432682fb09ea)))) (q (q (ReplayFast.packedGroup 6 0x174b2f80b5019d0176035857b0bee01743d8801f026e032c06785cd09d20bb406a960b0eb251449db862709c2006420284a1139216d2067c06b01a61cda065c06b0f920172035c0cf0196001407d837b0d6e53741e99529290a01aa067c0052baa03ea065c05d0e6e1f2c158405d80ba033c065805d05624d0c0938736819701740028577019652142a7960b0ea21d642cc806b0d720f4c07d40cb80ba1b841aa87510eb215dc065960b0b321ae4035c5770ea201840ef944f2d8a01aa065c5770be6061a02ed5e100ba0ddc065873680bb02b402e40d58af617dc1bb81252c1617cc0c240d3831259cc068c8830611032e2e89604816b15cc2fb837b2f26520c0c38691037902b62bd8320811702bc66d80ad1771016e011804783820a4a011c02309c2011c3e782ab266657fc0114047804657fc011947d06f600ecb3381770f9e0aac27080c5209e06ec1578b7e807f01f410540238382082c03481bb023e4e3c25f83d12ade5dfc03280611c9a565408887370522136494791e326e2100c0d78043232a01cc069400bace6008a002d499011600a408f81cd2d1a0a4c0d9837b00c2032caea8e8100d21adcb0a840b000a54a410a87291c7a1ec439f825303ae011cad7815f288e137c109800700b6041401f81ff036202b4005403f859a00fa02dc22b03165c340964047ad1a022c014811f039a0a4c1bd86b72a525854349875b2baa3a040eb8729074a06d42cc85a30366011c275820501aa045402d812302fd022ea1f80d1008e074c08f8eef014e082a005c5cb00161fec48381eb007d02260ad90c0808f022c05a80e1008e1de4b468088811702d408f80e12baa022a070d68d0332011c3bc82b12c2a4e8439b8291000a018494d91e30a5e0384032858681fb0e8c07c929c81c301849b7829107a902261488589032e0222066c0df00c203348ca4003823e0a4439b800300c2129205ec19901c20a4c0e080bd285d03d610f86310895015e154805681c3220c05ac029016a50f2069d29b05be42da064c0d30191036606c82e3004a4b7a06cd0df05b2434a069c0d321a20b6486d40d785be4bfa069c2e3004a4b72064d2e725f60b7c87340c78cfe1c3c1ab4085810a4a52060c5451011005e00b820d227502ee3d886150ca502ce375850f0137189404d8019276d02c605880b305c20b9487140b3a1b20b4497b40b1a1da4c341719300815702a487190cf05e243b2054c0a925c60b4497640a985ea0094986409f813e436487182d9219d027e04f92e305c64b6204fc02505be4bda04dc627085e128204bc27502ca05448414093858e36aa046c08d0af60ddc18f8186811b024c08f81bb011902562cc859b0a95024e2ee85d90ba6063caea811d05a6163c17b8093012e026c04a40978b32166c3ab854c812b1f4420092ea81270f5c1c987d92e590236b4680928117073c10540038e6e000c0988291222603d48e240898e6e000c09891cc810f0a2c9ad83c8810b42bc16f928680df0b8c16c90aa80d70c0c17f82dd05e24a52034c4e500cb01ac034806509c6137c042806f013a011c0b5827705320672042d36f00df0c9c149406b89c6021c27180d109c60ab2034c4e3059e0224035806f09c6137c03482ad010901a603784df09c6022405880c500d61ab411f8065058244f45b986f7228e1c0438387d1228244fc3c98068811301ac2718087815250f2035c0890616022403786ad047e019427184df018a02c489e808701161ec4380806a81175b44044408787ea1e4c3e2808681130fd403786ad047e019427184df01121e4c3e2808b018a02c489e8087810e451a045c0890f8a1e4c27180470ef201bc356806509be00a404584ad0de6396c7d1969b0325022e1fa823f01be03348c88087232d022603784df09c6019404180b1018a0484b46875f028e4512041c02907a2024c0e09371052501be271808300dd021e4ed825b114a2302041c0cb022e0a4a037c4e3287a138c089406b84d60de411196ce80d319bc3228e4111c65182032c4e300c20a4c19784e3035a018411c40638d6a2d0202cc0af0019015e101805718ce0d7c62e405786d6083a024c06100c600ee030803101ee03bc07a806500d200ec02480870106022402c806f00ae01aa044c1770305020e823817728f9012603084e3007600c401a806526ca060201dc06900ca03d407b8061006200d40248083283a021cb30947d0f9e0e0406f94012e2204d4740827d2bc21d7c002803b20b9021e271806081070124034806500c2138c07a80ef01ee01840189661208e0164035806f8e121384afe80c480d741ac17082f120ce41943e79525098a1c2a024c06900c2006c007804900d659b409a406b80d203d407780f700c201ac0378057208d01ae018806100d203d407797930732042402bc4e10809012602b806900ca03d407b80610062053c035807100e6061c1c0972501060124826904920a614bc043930520960904bc98c98810f414c82b80fd05c1020e00795ff28a501a603080678f9e0aaa032d66700c300d4090806902d60b9c1e8937103e100c601a80310b0a15f402a8120806300c4030806507a2100c0bd956f09c9019601a812080c315ec030805580aa0e62030c03104c603d407780f7006215ec2c0803500ca01842708067208e5c4419f843320a60b7482840678082) (ReplayFast.packedGroup 6 0x600286170812008400080270ee600a400f8771159e018a014c005005a008400080270b4e1dc42c087370052010c0be81b5025239c2021c0050ee2160439b801f008639c472a83fb0a75010e00287710b021cdc00f85a70ee605e407981b51702331c600402d800a010c2c0861700f200b40108001004e0ed427084090062011415e8f9105ea3e72022c0050ee2007c3b980930b021cdc2d380c5015e3aac0da812880870a4c0108001004e01f2016c0210002010c013c0050ee21614247857f0e6e0a4c098802702ca3c240e682790535009e3b887371ce2390c083829a8003019400280210c2e00041d8802d008a009c1e2829308122b3a022c02d0087001400f80210c2e00043bb83b50eea1dc43b984e10e0a092c15b84090c360314049807f015e38ea013c00503ea008400083b50eea1dc42708043056a101426781ed2e7e16042b98293089a01f40134043800a138400f8045000a138401086170ee21dcc204870b00b2024a016c0050c2e00041da83b1008653a419b80a302fa519ca6582b509c201140fa802d0c1a1c2a022c7770ee25aa2021c02100020ec400d804301460cc40bc85172bd1010e00285a7036a008430b817d08122b22016c005003e008430b8001076a1dc43b994e9014605f4a658409056a138404980af1d2a3a7416e8e908043001401096730526169c0da942d0053001430b84088043001430b82ab05260014014857f0b3e220c30b82ab0352070427080212df257f4a154021800a00a42bf807d0b3e220c0d4861703b200b4b5b80212bfa037c2b28e3e805b00142cf932f005215fc2b9839900fa391c28a81ef089a38fc72e802701de14d40aa82ca805300142cf932f0c2e0aac18396f505261dc439b85a7036a00a2013ce5d1cca0b7472c4021800a002c02e8307007e009c010822d00ae0e1c0368075005a0bcc1ed888303220a4c021857f0099010e179805b00d207ca016c00507b6174c99780050042002c021800f00ea0c1c0e585730059010e00286a5000a009c010800b07b60644009801b09de03fc08c8043000a17dc34986950aa5010e145823b0882021c09586d3099d009e00280210016174c21f8223044a09f42ba80270bee010c92786370eea01140308573032a04ca030c00500420894111800b004e010c13e924f008a13b411396db087e00b4030813305060cb2030c0050042088c013804304fa493c3ba86370bee15d42e98194808b00143ba86370bee15d41ed85d3272206541034043800a009c21f800b07b6174c021932f000a17dc0334043800a009cb098021044a10fc00583db0ae6018439b87a1040e04cc9c84027800a4cd400280210086088c0058293044a10fc01f83db040e0114035838b004d01ae002822509c6023a022c0052c260114030c22703da3d341368201000a185c0f4404589e20c0438f95d30205010e002827d04461d7a010c00500160a4c002800b004200fc1c5838f008601840224069ac9606aa033c1cb0a99013603e806680870014005829300c2008401f8883071e0e2c02182f3009a019e83e81d90275010e002800b004200fc1c5838f0526018402188830ae615e439b807d0252431a02bc0570405018600283db0516220c2e981a92cea0b5202ec00507b6586a02dc2f30ebe07ca010c0210087584c0024021800a0f6c2e98021265d00ce24a8268804f010c0138032808705cc02240218042001402180b92669010e99b8005001600fc1c88042808b009cbca4043800a0f6c2e981910516110400582d705aa02941aa834f07620bf4043827100e60874a4b83290a16186201fc099000900a60f2890e800f0214003806f2509001e042806f004a42b2002c02900ca001c08f81cd04160184b468091293200143af814701fa0272014c121000f0ac41e88403017a00a41588007038a0184726838505221cdc02190b6806f0b4494b403381124202010d3370041001e02d800700aa00a6199820a800f001c02d8029006615f40f8805b00f6082a019c05b00fe07c2014c05b0105001e003807900520d4c1494029808a001e02d806900b602f400383d1114e55bc9c7805b038a00a405b80330e6e020401b8447007d00de39b960b0a9e17f4b7d4033839601e401980c3280204cc25f978e80670a44b27803e800f55bc99b85dd00b601e40e28e4d2b2a018408884d9030e583401b82910e6e001c8f180c300ee00cc038807302ce49445bb929a80b701340338292809b138c03e404580f600a4adb837903822f92013c17102dd000e0228003004e00141a980fa804f000c022808d00ba15542bb800501f61ec438487cb00b60184b31936f023e0a4411b8c2f009a42dc956810d05ea06fa001c045000a023402e80270aee05e407d81dd09ca55bc38087cb0d6e0a4400196dd0199009e03585f3008a023402e85b10a9e1d6404a84e92c161664291851f138601ac272842f0e02009c14a87f301ba0eb484f4095808a001407d936f011a0114002806b01f601740c187cb2cc6537414880b52f21011604687b1003e17dc2bd8615012a01ac2f981832c1600b402280d30b5605340c480a6812b15ec0c3837706f6029c068408d811a13a42bb81c32bc25c1407d408d815a032c2bd82ab2c0a0c8c0f18095011a1d64b9293b6815b02b4065d705056102d611180cc80d70df40bb405d80d6)) (q (ReplayFast.packedGroup 6 0x6407c8db505d2339a00cc0ed2205004e00980ed2319004e07c82e30116413a003c00300aa001c02f8005800a00ea003c00300125de4003800b001b000c02a80ca8013000c004833f00aa06cc1848003001201643219537000a00ec014400980ee002400180550612002e06680748013002401a80368013000c00482f3000a00ec01b400980060154004800b185100260018055001202d4184400981f2000c02a800917ca002e0118cfe8013016401993c300fe423486b8259006d000e02c800900ca000c0c880430586002c044801d27b20352001c0650012003400984310c4a10cc007805d0006018c03693b7017d004e03287b1003e00240318657007202b2006c079001201940098175266605d4006970e8027019400484310c4a10cc00793b700ca000c00484310c5a018c04a40098012018c0328013005201940018048802701b4009805b013a005e0da83088027018c03280b6801301940318709016e018c0328709002e0344382801301721bfc004800300da021c04680d7012a166c1db81c301921dec00c80b500de0a5a00cccff1839005e03180650e1202e437f870500b20024a42902d277a009c20280a7017a061c0fb972507020e0c15c8c45002d002603180a5024a0184274851f00ca000c0368019290612e4389868500121d7200cc06300da02b40438063014a049403084e90a3e0eec032800300da113c9db801b0032520c02c814928a216442a2401d809e014c038401b8036007480080251f9d007616882f51f95006e7318e5f05e2395a009c01b005e007401580b101b20084009829280430114035802f029e059401e90f50a2a12fc25980210175004e02c804500d6018c0338431086618a431380110026128427980ba807b473c17291c8805b016403180670082034a015c01d003600ac07b928b05be4a62015c01b003a03c4ac6916305c645b4a51911102ca016404c401d80b2006c00e80b1013e563482c93c32a9a424c38490b305720a7467080e9015e41b40419710803b007414980312165007600e90ed005642cc04b930500d601640b480ef009641b4a1a942307b60adc1458b86805743140ad90828043014c08093532ed9007600d869701b243643398059278643d44ec90b3212641d487982590c9600f41879622803700bc00e841f004202ac035804d005639a487b8ee3036a05140168293012e006c04790f10f2a070461e401b808a5494a97801b001e01a42a0812f01424d4a016c021003a107c055802b009a00bc734804500d6020404680670c5e016407a402b85ea01ac07580f1235e45d403981b528390086384977900da1a1c19c93bb005e039c03c802100ae023429f8021001e006405d805909421af49ec84050c4e14f435781fd060d0086021802d0809007602c801d00560084017803925da1a1c19c80de8073190c036809b0126004400793b703ce1894218850d012100ae80b8fd50cb608ca010c01d219e43b432d86870042038c21a40218cb639a401797792776003c21b84b30145007601786970042433c734801d21c601f4879934f20ea00ac0549485028a429401c852b00da052c1238663210500ae332802b086a0044007864303ce030a03ece69005e01f40a2854701521a44404809b276e003c04940a9805a12cc060407d803a438c34b802f290a429401c852b00da052c12380c7210500e61cc85312105007600e90f5012e037200ec07d00d204e4849864b2106150c0a2853f00da14ac7348697005e12dc82c948500724294123801d102e20340fd8305018e43cca4a81a280fb190c01780ce804302a403e8020813702cc3ec402185a203840108643067e12fc8d480e522d9008616880e1200e00bc036814b246a097c010806109d216d4259809b086a004400781e6804318cca429265008245b42959007005e00b42598545028a47cc1a1801d10361fdc4f480e5239646a402980210671038601780cf01bb0a4c03380630a65033e022806b0966037405d853f089a112c00d97428153033c14986970152018c19f80df81d6466a06cc0d925da433c17292d881b3036417a82dd21b1033e8f78159219d00de01b80ce81bb018403585090175036698082df21d9035e06883fd000d00de06b82e3006d035e85682e12161034e21884330c52189c00984f301a50356036806109d202ea069c06b008a004400784a112b202ee05d85b500ae00061d5800081a3036497580d721d5033e95090af05ca4a52014c02925124a8401290b0819b0e140ab40cb80ee0c22052c4e90149030e036850c800b0624002400b8016001205dc0bb000902f60f1800481730aac00240b78642001205ad667000902b6bc98004814f0c8c00240a5aac20012051c1430009027609b800481330a34002409584860012049c217000902460858004811f086c002408dac0a0012044c3cb0009021e2d28004810b18ec0024083849e0012006c00d00090206742800480f73b540024079abc2001203bc883000901d6a3e800480e351bc002406f89620012036c5f7000901ae305800480d315cc00240678b020012031c57b000901862e6800480bb1f0c002405b8f9e001202cc4e10009015e30c8004809b185c00240458c220012021c5d3000900b62e78004805300a494382f5215d00a616882f12155009e343948506720b6a010c625086d) (q (ReplayFast.packedGroup 2 0x11a001d443000301940038031000a0004022806b00ce000c02a8059005a195c12880510016005a002c00d00b2001c382804d00ce000c02a80b526de57f403d8005054e031499980152285001e001839900120164003954d00224f5c042800f01b64f0c382958d05723b3c001977900aa518c00980052666) (ReplayFast.packedGroup 0 0x3b8001007e000a000c0051836000412640058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35100 : (runProg 6 (evenMask 217) (s35100,get4 s35100 0) p35100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h75 h80 h88 h95 h103 h104 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35100 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z6630,(R u1 Z3 1)⟩,⟨Z922,Z4382,Z7494,Z922⟩,⟨Z1645,Z5236,Z1645,Z1645⟩,⟨(R u109 Z2424 109),(R Z5821 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z165,Z3686,(R Z6772 u75 75),Z165⟩,⟨(R Z1038 u88 88),(R Z4623 u103 103),(R Z7640 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1855 104),Z5376,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2591 49),Z6046,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,Z6891,(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),Z4946,Z7782,(R u93 Z1299 93)⟩,⟨Z2158,Z5522,Z2158,Z2158⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6212,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),Z4183,(R Z7066 u75 75),(R (R Z613 u75 75) u80 80)⟩,⟨Z1451,Z5088,Z1451,Z1451⟩,⟨Z2281,(R (R Z5677 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3180,Z6434,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,Z6668,(R u65 Z28 65)⟩,⟨Z962,Z4447,Z7516,Z962⟩,⟨Z1723,(R (R Z5274 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2499 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z6811,(R u65 Z227 65)⟩,⟨Z1111,Z4676,(R Z7667 u88 88),Z1111⟩,⟨(R Z1920 u103 103),(R (R Z5415 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2652 u60 60),Z6082,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z499,Z4062,(R Z6947 u88 88),Z499⟩,⟨Z1343,Z4977,Z7832,Z1343⟩,⟨Z2184,(R (R Z5548 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2946,(R Z6254 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z715,Z4215,Z7142,Z715⟩,⟨(R u29 Z1481 29),Z5127,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2317 109),Z5711,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z6476 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z6706,(R u1 Z45 1)⟩,⟨Z990,Z4519,Z7559,Z990⟩,⟨Z1788,Z5313,Z1788,Z1788⟩,⟨(R u113 Z2521 113),Z5962,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3797,Z6832,(R Z295 u72 72)⟩,⟨Z1148,(R (R Z4727 u60 60) u124 124),Z7698,Z1148⟩,⟨(R u104 Z1965 104),Z5448,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2734,(R Z6124 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z531,Z4104,(R Z6978 u88 88),Z531⟩,⟨Z1370,(R (R Z5009 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2220,(R (R Z5585 u60 60) u124 124),Z2220,Z2220⟩,⟨Z3011,(R Z6292 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4252,(R Z7228 u88 88),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z5736,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3294,Z6524,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,Z6735,(R u1 Z100 1)⟩,⟨Z1006,Z4552,Z7599,Z1006⟩,⟨Z1828,Z5345,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6004,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3847,Z6863,(R (R Z351 u72 72) u103 103)⟩,⟨(R u8 Z1204 8),Z4921,Z7748,(R u8 Z1204 8)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5478 u60 60) u124 124),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2804,Z6168,Z2804,Z2804⟩⟩,⟨⟨Z574,Z4136,Z7003,Z574⟩,⟨Z1418,(R (R Z5055 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2251,(R (R Z5635 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z3049 u124 124),Z6392,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4327,(R (R Z7333 u75 75) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5202,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R (R Z5780 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3335,Z6566,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3467,Z6640,(R u1 Z11 1)⟩,⟨Z927,Z4395,Z7500,Z927⟩,⟨(R (R (R Z1656 u80 80) u88 88) u95 95),Z5247,(R (R (R Z1656 u80 80) u88 88) u95 95),(R (R (R Z1656 u80 80) u88 88) u95 95)⟩,⟨(R Z2456 u40 40),(R Z5830 u103 103),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z182,Z3710,(R Z6794 u88 88),Z182⟩,⟨(R u29 Z1044 29),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7646 u88 88),(R u29 Z1044 29)⟩,⟨Z1859,Z5383,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z6056 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3881,Z6896,Z472⟩,⟨Z1321,Z4952,Z7794,Z1321⟩,⟨Z2164,Z5526,Z2164,Z2164⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6224,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4192,Z7101,(R Z617 u80 80)⟩,⟨(R Z1461 u124 124),Z5093,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2291 u124 124),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3205,Z6444,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z6678,(R u65 Z32 65)⟩,⟨Z970,(R (R Z4460 u60 60) u124 124),Z7532,Z970⟩,⟨Z1737,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3758,(R Z6818 u88 88),Z247⟩,⟨Z1119,Z4691,(R Z7671 u88 88),Z1119⟩,⟨(R Z1945 u40 40),Z5419,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2661 120),Z6089,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z503,Z4074,Z6953,Z503⟩,⟨Z1348,Z4982,Z7849,Z1348⟩,⟨Z2188,(R Z5560 u103 103),Z2188,Z2188⟩,⟨(R Z2970 u60 60),(R Z6266 u75 75),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4227,Z7153,(R Z721 u80 80)⟩,⟨(R u93 Z1487 93),Z5139,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z5720,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3259 u95 95),(R Z6488 u88 88),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z6715 u75 75),(R u65 Z65 65)⟩,⟨Z994,Z4527,(R Z7568 u88 88),Z994⟩,⟨Z1811,Z5318,Z1811,Z1811⟩,⟨(R u49 Z2525 49),Z5974,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3811,Z6839,(R Z299 u72 72)⟩,⟨Z1167,Z4904,Z7712,Z1167⟩,⟨Z1975,(R Z5456 u103 103),Z1975,Z1975⟩,⟨(R Z2756 u56 56),Z6132,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z536,Z4115,Z6982,Z536⟩,⟨Z1390,(R (R Z5018 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2236,(R (R Z5595 u60 60) u124 124),Z2236,Z2236⟩,⟨Z3018,(R Z6356 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4260,Z7260,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1509 29),Z5173,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5742,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u120 Z3304 120),Z6536,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,Z6741,(R u1 Z104 1)⟩,⟨Z1017,Z4568,Z7616,Z1017⟩,⟨Z1838,Z5353,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3852,Z6867,(R u8 Z356 8)⟩,⟨(R u8 Z1215 8),Z4928,Z7752,(R u8 Z1215 8)⟩,⟨(R u109 Z2110 109),(R Z5486 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u56 56),Z6180,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z579,Z4151,Z7008,Z579⟩,⟨Z1425,Z5060,Z1425,Z1425⟩,⟨Z2260,Z5646,Z2260,Z2260⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6404 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4336,(R Z7344 u75 75),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5208,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z5789 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,Z6578,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z6650,(R u65 Z20 65)⟩,⟨Z933,(R (R Z4410 u60 60) u124 124),(R Z7505 u88 88),Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2472 104),(R (R Z5840 u60 60) u124 124),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z190 u72 72),Z3718,Z6800,(R Z190 u72 72)⟩,⟨(R u93 Z1082 93),Z4655,(R Z7650 u88 88),(R u93 Z1082 93)⟩,⟨(R u104 Z1863 104),(R (R Z5400 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2615 113),Z6064,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,Z3885,Z6912,Z486⟩,⟨Z1328,Z4957,Z7821,Z1328⟩,⟨Z2175,(R Z5534 u103 103),Z2175,Z2175⟩,⟨Z2916,(R Z6238 u75 75),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4198,(R Z7112 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1465 u124 124),(R (R Z5112 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3209,(R Z6456 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z6683,(R u1 Z37 1)⟩,⟨Z981,Z4476,Z7538,Z981⟩,⟨Z1759,(R (R Z5300 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2512 113),(R Z5890 u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,(R Z6823 u88 88),(R u8 Z263 8)⟩,⟨Z1138,(R (R Z4700 u60 60) u124 124),(R Z7680 u88 88),Z1138⟩,⟨(R Z1950 u40 40),Z5426,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2682 49),Z6100,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z508,Z4084,Z6962,Z508⟩,⟨Z1355,Z4990,Z1355,Z1355⟩,⟨Z2199,(R Z5565 u103 103),Z2199,Z2199⟩,⟨Z2991,(R Z6274 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z750,Z4234,Z7160,Z750⟩,⟨(R u93 Z1495 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5725 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3264,Z6496,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z6721,(R u65 Z69 65)⟩,⟨Z998,Z4534,(R Z7575 u88 88),Z998⟩,⟨Z1815,Z5330,Z1815,Z1815⟩,⟨(R u49 Z2530 49),(R Z5982 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3820,Z6845,(R u8 Z310 8)⟩,⟨Z1190,Z4911,Z7725,Z1190⟩,⟨Z1995,Z5462,Z1995,Z1995⟩,⟨(R u120 Z2771 120),Z6146,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z566 16),Z4122,Z6990,(R u16 Z566 16)⟩,⟨(R Z1408 u95 95),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R Z2240 u75 75),Z5607,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3041,Z6368,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4302 u60 60) u124 124),Z7285,(R u16 Z790 16)⟩,⟨(R u93 Z1529 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3313 u124 124),Z6548,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R Z6748 u75 75),(R u65 Z126 65)⟩,⟨Z1024,Z4587,Z7625,Z1024⟩,⟨Z1847,(R (R Z5360 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6020,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3857,Z6874,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u29 Z1255 29),(R (R Z4934 u60 60) u124 124),Z7761,(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2820 120),(R Z6188 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4163,Z7020,(R u16 Z583 16)⟩,⟨(R Z1438 u60 60),Z5066,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2268 u60 60),Z5653,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6414,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,Z4347,(R Z7363 u75 75),Z883⟩,⟨(R u29 Z1568 29),Z5217,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),Z5801,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3413,Z6586,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z6658,(R u65 Z24 65)⟩,⟨Z957,Z4435,(R Z7509 u88 88),Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z5851 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z194,Z3726,(R Z6806 u88 88),Z194⟩,⟨Z1095,(R (R Z4664 u60 60) u124 124),(R Z7655 u88 88),Z1095⟩,⟨(R u45 Z1880 45),(R (R Z5405 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2644,Z6076,Z2644,Z2644⟩⟩,⟨⟨Z492,Z4052,(R Z6922 u75 75),Z492⟩,⟨Z1333,Z4968,Z7826,Z1333⟩,⟨Z2179,Z5540,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z6246 u75 75) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4208,Z7130,Z671⟩,⟨(R u29 Z1474 29),(R Z5119 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z5701,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3229,(R Z6468 u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z6694,(R u1 Z41 1)⟩,⟨Z985,(R (R Z4504 u60 60) u124 124),Z7550,Z985⟩,⟨Z1763,Z5306,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z5954,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3774,(R Z6827 u88 88),Z290⟩,⟨(R Z1144 u88 88),(R (R Z4722 u60 60) u124 124),Z7688,(R Z1144 u88 88)⟩,⟨Z1960,Z5434,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6114,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z516,Z4095,(R Z6973 u88 88),Z516⟩,⟨Z1359,Z5002,Z1359,Z1359⟩,⟨Z2211,(R (R Z5574 u60 60) u124 124),Z2211,Z2211⟩,⟨(R Z2996 u124 124),(R Z6282 u75 75),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4243 u60 60) u124 124),(R Z7183 u75 75),(R u16 Z778 16)⟩,⟨(R (R u93 Z1499 93) u95 95),(R Z5157 u103 103),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u45 Z2330 45),(R Z5731 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3280,Z6512,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,Z6726,(R u1 Z89 1)⟩,⟨Z1002,(R (R Z4543 u60 60) u124 124),Z7582,Z1002⟩,⟨Z1821,Z5339,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3830,Z6851,(R Z347 u72 72)⟩,⟨(R (R Z1198 u88 88) u95 95),Z4916,Z7736,(R (R Z1198 u88 88) u95 95)⟩,⟨(R Z2000 u40 40),(R (R Z5470 u60 60) u124 124),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u120 Z2776 120),Z6156,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z570 16),Z4128,Z6996,(R u16 Z570 16)⟩,⟨Z1413,(R (R Z5044 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2244,(R Z5627 u103 103),Z2244,Z2244⟩,⟨Z3045,Z6380,Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4314,(R Z7313 u75 75),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1533 93),Z5193,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z6556,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z6766 u75 75),Z141⟩,⟨Z1031,Z4603,(R Z7634 u88 88),Z1031⟩,⟨(R u104 Z1851 104),(R (R Z5370 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2587 49),Z6030,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z3873,Z6881,(R (R u8 Z376 8) u40 40)⟩,⟨(R u93 Z1286 93),Z4939,Z7778,(R u93 Z1286 93)⟩,⟨Z2151,Z5508,Z2151,Z2151⟩,⟨(R u120 Z2868 120),Z6196,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z606,Z4172,Z7029,Z606⟩,⟨Z1444,Z5074,Z1444,Z1444⟩,⟨Z2273,Z5666,Z2273,Z2273⟩,⟨Z3158,Z6426,Z3158,Z3158⟩⟩,⟨⟨Z906,(R (R Z4360 u60 60) u124 124),(R Z7390 u75 75),Z906⟩,⟨Z1624,Z5225,Z1624,Z1624⟩,⟨(R u109 Z2411 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3430,Z6594,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z6632,(R u1 Z5 1)⟩,⟨Z923,Z4384,Z7495,Z923⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),Z5241,(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨Z2435,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3688,(R Z6774 u75 75),Z175⟩,⟨Z1039,(R Z4627 u103 103),(R Z7642 u88 88),Z1039⟩,⟨(R u104 Z1856 104),(R (R Z5379 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z455 u75 75),Z3878,Z6892,(R Z455 u75 75)⟩,⟨Z1304,Z4947,Z7786,Z1304⟩,⟨Z2159,Z5523,Z2159,Z2159⟩,⟨(R u120 Z2877 120),Z6214,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),Z4184,(R Z7083 u88 88),(R (R Z614 u75 75) u80 80)⟩,⟨Z1453,Z5089,Z1453,Z1453⟩,⟨Z2283,Z5678,Z2283,Z2283⟩,⟨Z3181,Z6436,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,Z6672,(R u65 Z29 65)⟩,⟨Z967,Z4451,Z7517,Z967⟩,⟨Z1733,Z5279,Z1733,Z1733⟩,⟨(R u49 Z2505 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z6812,(R u65 Z232 65)⟩,⟨Z1114,(R (R Z4683 u60 60) u124 124),(R Z7668 u88 88),Z1114⟩,⟨Z1924,(R (R Z5416 u60 60) u124 124),Z1924,Z1924⟩,⟨(R (R Z2653 u56 56) u60 60),Z6084,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z500,Z4064,Z6948,Z500⟩,⟨Z1344,Z4978,Z7835,Z1344⟩,⟨Z2185,Z5552,Z2185,Z2185⟩,⟨Z2953,(R Z6256 u75 75),Z2953,Z2953⟩⟩,⟨⟨(R Z718 u80 80),Z4219,Z7143,(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),Z5132,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z6478 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,Z6708,(R u65 Z62 65)⟩,⟨Z991,Z4520,Z7564,Z991⟩,⟨Z1789,Z5314,Z1789,Z1789⟩,⟨Z2522,Z5964,Z2522,Z2522⟩⟩,⟨⟨(R Z296 u72 72),Z3799,Z6833,(R Z296 u72 72)⟩,⟨Z1154,(R (R Z4728 u60 60) u124 124),Z7699,Z1154⟩,⟨(R u104 Z1966 104),Z5449,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2742,Z6128,Z2742,Z2742⟩⟩,⟨⟨Z533,(R (R Z4110 u60 60) u124 124),(R Z6979 u88 88),Z533⟩,⟨Z1380,Z5010,Z1380,Z1380⟩,⟨Z2223,Z5586,Z2223,Z2223⟩,⟨Z3012,Z6350,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z783 16),Z4254,(R Z7229 u88 88),(R u16 Z783 16)⟩,⟨(R u29 Z1505 29),(R Z5167 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z5737,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u120 Z3298 120),Z6528,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z6736 u88 88),(R u1 Z101 1)⟩,⟨Z1007,Z4555,Z7612,Z1007⟩,⟨Z1832,Z5347,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3848,Z6864,(R Z352 u103 103)⟩,⟨(R u8 Z1207 8),Z4922,Z7749,(R u8 Z1207 8)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5480,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2805,(R Z6170 u75 75),Z2805,Z2805⟩⟩,⟨⟨Z575,Z4146,Z7004,Z575⟩,⟨Z1419,Z5056,Z1419,Z1419⟩,⟨Z2253,(R (R Z5640 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z3050 u124 124),Z6396,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4328,(R (R Z7340 u75 75) u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5203,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z6568,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z6641,(R u1 Z15 1)⟩,⟨Z930,Z4396,(R Z7501 u88 88),Z930⟩,⟨(R (R (R Z1657 u80 80) u88 88) u95 95),Z5252,(R (R (R Z1657 u80 80) u88 88) u95 95),(R (R (R Z1657 u80 80) u88 88) u95 95)⟩,⟨(R u104 Z2466 104),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z187,Z3712,Z6795,Z187⟩,⟨(R u93 Z1070 93),(R Z4643 u103 103),(R Z7647 u88 88),(R u93 Z1070 93)⟩,⟨Z1860,Z5385,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3882,Z6898,Z475⟩,⟨Z1322,Z4953,Z7796,Z1322⟩,⟨Z2166,Z5527,Z2166,Z2166⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6228,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z618,Z4194,(R Z7108 u88 88),Z618⟩,⟨(R Z1462 u124 124),Z5096,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),(R Z5685 u103 103),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3206,Z6448,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6680,(R u65 Z34 65)⟩,⟨Z972,Z4463,Z7533,Z972⟩,⟨Z1749,(R Z5290 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z5874,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3759,(R Z6819 u88 88),(R u8 Z250 8)⟩,⟨Z1121,(R (R Z4697 u60 60) u124 124),(R Z7672 u88 88),Z1121⟩,⟨(R Z1946 u40 40),Z5420,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2667 120),Z6092,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z504,Z4075,Z6956,Z504⟩,⟨Z1349,(R Z4983 u103 103),Z7852,Z1349⟩,⟨Z2189,(R Z5561 u103 103),Z2189,Z2189⟩,⟨Z2979,(R Z6268 u75 75),Z2979,Z2979⟩⟩,⟨⟨Z722,Z4228,Z7154,Z722⟩,⟨(R u93 Z1488 93),(R Z5140 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3260 u95 95),(R Z6489 u88 88),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z6717,(R u65 Z66 65)⟩,⟨Z995,Z4528,(R Z7569 u88 88),Z995⟩,⟨(R Z1812 u103 103),Z5322,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),Z5976,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3813,Z6841,Z300⟩,⟨Z1172,Z4906,Z7713,Z1172⟩,⟨Z1989,Z5457,Z1989,Z1989⟩,⟨(R Z2757 u56 56),Z6134,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z537,Z4116,Z6983,Z537⟩,⟨Z1395,Z5022,Z1395,Z1395⟩,⟨(R Z2237 u75 75),Z5599,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3023 u60 60),Z6360,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4274,Z7273,(R u16 Z787 16)⟩,⟨(R u29 Z1510 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R (R Z5744 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3305 120),Z6542,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,Z6742,(R u65 Z115 65)⟩,⟨Z1018,(R (R Z4578 u60 60) u124 124),Z7617,Z1018⟩,⟨(R Z1840 u40 40),(R Z5355 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2574,Z6014,Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3854,Z6868,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1218 8),(R Z4929 u103 103),Z7753,(R u8 Z1218 8)⟩,⟨(R u109 Z2116 109),Z5489,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2815 120),Z6182,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z580,Z4155,Z7016,Z580⟩,⟨Z1427,Z5062,Z1427,Z1427⟩,⟨(R Z2265 u60 60),(R (R Z5650 u60 60) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6408,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4338 u103 103),(R Z7346 u75 75),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5210,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z5796,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6652,(R u65 Z21 65)⟩,⟨Z934,(R (R Z4412 u60 60) u124 124),(R Z7506 u88 88),Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5259,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,Z5842,Z2473,Z2473⟩⟩,⟨⟨Z191,Z3719,Z6801,Z191⟩,⟨(R u93 Z1083 93),Z4656,(R Z7651 u88 88),(R u93 Z1083 93)⟩,⟨Z1864,Z5401,Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z3886,Z6914,Z488⟩,⟨Z1329,Z4961,Z7822,Z1329⟩,⟨Z2176,Z5535,Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z6242 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4200,(R Z7113 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5113,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z5696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z6458 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,Z6684,(R u1 Z38 1)⟩,⟨Z982,Z4479,Z7546,Z982⟩,⟨Z1760,Z5302,Z1760,Z1760⟩,⟨(R u113 Z2513 113),(R Z5907 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3765,(R Z6824 u88 88),Z267⟩,⟨Z1140,Z4703,(R Z7685 u88 88),Z1140⟩,⟨(R u104 Z1951 104),(R (R Z5428 u60 60) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2708 113),Z6102,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4087,Z6965,Z509⟩,⟨Z1356,Z4991,Z1356,Z1356⟩,⟨Z2205,Z5567,Z2205,Z2205⟩,⟨(R Z2993 u124 124),(R Z6276 u75 75),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R (R Z771 u75 75) u80 80) u95 95),Z4235,Z7165,(R (R (R Z771 u75 75) u80 80) u95 95)⟩,⟨(R u93 Z1496 93),Z5146,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R Z5727 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3267,Z6500,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z6722,(R u65 Z70 65)⟩,⟨Z999,Z4535,(R Z7576 u88 88),Z999⟩,⟨(R Z1817 u103 103),(R Z5332 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z5984 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z320,Z3821,Z6847,Z320⟩,⟨Z1193,Z4912,Z7732,Z1193⟩,⟨Z1996,Z5463,Z1996,Z1996⟩,⟨(R u120 Z2773 120),Z6148,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z567,Z4123,Z6992,Z567⟩,⟨(R (R Z1409 u75 75) u95 95),Z5036,(R (R Z1409 u75 75) u95 95),(R (R Z1409 u75 75) u95 95)⟩,⟨(R Z2241 u75 75),(R (R Z5614 u60 60) u124 124),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3042,Z6374,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4304 u60 60) u124 124),Z7286,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z6550,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z6757,(R u65 Z127 65)⟩,⟨Z1025,Z4588,Z7630,Z1025⟩,⟨Z1848,Z5363,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6024,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3861,Z6875,(R u8 Z365 8)⟩,⟨(R u29 Z1261 29),Z4935,Z7766,(R u29 Z1261 29)⟩,⟨Z2133,Z5502,Z2133,Z2133⟩,⟨(R u120 Z2822 120),Z6192,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4164,Z7021,(R u16 Z584 16)⟩,⟨(R Z1439 u60 60),Z5068,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2269,Z5654,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6416,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z894,Z4351,(R Z7378 u75 75),Z894⟩,⟨(R u29 Z1569 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3417,Z6588,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z6660,(R u65 Z25 65)⟩,⟨Z958,(R Z4439 u103 103),(R Z7510 u88 88),Z958⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5265 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z5852,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3729,Z6807,(R u1 Z195 1)⟩,⟨Z1102,Z4667,(R Z7657 u88 88),Z1102⟩,⟨(R u45 Z1885 45),(R (R Z5409 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6078,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z496,Z4055,(R Z6923 u75 75),Z496⟩,⟨Z1335,(R Z4971 u103 103),Z7828,Z1335⟩,⟨Z2180,Z5541,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R Z6247 u75 75) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4210,Z7132,(R u16 Z682 16)⟩,⟨(R u29 Z1475 29),Z5122,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3232,(R Z6470 u88 88),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z6696,(R u1 Z42 1)⟩,⟨Z986,Z4511,Z7551,Z986⟩,⟨Z1765,(R (R Z5310 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z5956,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3793,(R Z6828 u88 88),Z291⟩,⟨(R Z1145 u88 88),(R (R Z4723 u60 60) u124 124),Z7690,(R Z1145 u88 88)⟩,⟨(R u104 Z1961 104),Z5438,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2720 113),Z6118,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z519,Z4096,(R Z6975 u88 88),Z519⟩,⟨Z1360,Z5003,Z1360,Z1360⟩,⟨Z2212,(R (R Z5578 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2997,(R Z6284 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4244 u60 60) u124 124),(R Z7203 u88 88),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1500,Z5158,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5732,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6514,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,Z6728,(R u1 Z90 1)⟩,⟨Z1003,(R (R Z4544 u60 60) u124 124),Z7588,Z1003⟩,⟨Z1822,Z5340,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z5994,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3839,Z6853,(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z4918 u60 60) u124 124),Z7737,(R (R Z1199 u88 88) u95 95)⟩,⟨(R Z2001 u40 40),(R Z5473 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2780,Z6162,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z571 16),Z4130,Z6999,(R u16 Z571 16)⟩,⟨Z1414,(R (R Z5048 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2246,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2246,Z2246⟩,⟨(R Z3046 u124 124),Z6382,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4316,(R Z7318 u75 75),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1534 93),Z5194,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z5768,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z6557,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3680,(R (R Z6767 u75 75) u88 88),(R u8 Z158 8)⟩,⟨Z1035,Z4604,(R Z7636 u88 88),Z1035⟩,⟨Z1852,Z5371,Z1852,Z1852⟩,⟨(R u49 Z2588 49),Z6034,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3874,Z6883,Z406⟩,⟨(R u93 Z1287 93),Z4940,Z7779,(R u93 Z1287 93)⟩,⟨Z2152,Z5516,Z2152,Z2152⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6200,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z607,(R (R Z4178 u60 60) u124 124),Z7030,Z607⟩,⟨Z1445,Z5077,Z1445,Z1445⟩,⟨Z2275,(R (R Z5669 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3169,Z6428,Z3169,Z3169⟩⟩,⟨⟨Z907,Z4363,(R Z7397 u75 75),Z907⟩,⟨(R u16 Z1625 16),(R Z5227 u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2412 109),Z5816,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,Z6596,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,Z6634,(R u1 Z6 1)⟩,⟨Z925,Z4388,Z7496,Z925⟩,⟨(R (R Z1654 u88 88) u95 95),Z5242,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u16 Z2442 16),(R Z5827 u103 103),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z176,Z3707,(R Z6777 u75 75),Z176⟩,⟨(R Z1040 u88 88),(R Z4631 u103 103),(R Z7643 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1857 104),Z5380,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2603 113),Z6050,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3879,Z6894,Z459⟩,⟨Z1307,(R (R Z4949 u60 60) u124 124),Z7789,Z1307⟩,⟨Z2161,(R Z5524 u103 103),Z2161,Z2161⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6216,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z615 u75 75),Z4187,(R Z7095 u88 88),(R Z615 u75 75)⟩,⟨Z1456,Z5091,Z1456,Z1456⟩,⟨Z2286,(R Z5681 u103 103),Z2286,Z2286⟩,⟨Z3182,Z6440,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,Z6674,(R u65 Z30 65)⟩,⟨Z968,(R (R Z4458 u60 60) u124 124),Z7522,Z968⟩,⟨Z1735,(R (R Z5282 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,Z6813,(R u65 Z233 65)⟩,⟨Z1116,(R (R Z4684 u60 60) u124 124),(R Z7669 u88 88),Z1116⟩,⟨Z1931,Z5417,Z1931,Z1931⟩,⟨(R (R Z2654 u56 56) u60 60),Z6086,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z501,Z4067,Z6950,Z501⟩,⟨Z1345,Z4979,Z7844,Z1345⟩,⟨Z2186,(R (R Z5556 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2965,(R Z6258 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R Z719 u80 80),(R Z4223 u103 103),Z7144,(R Z719 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R Z5717 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3254,(R Z6480 u88 88),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,Z6712,(R u65 Z63 65)⟩,⟨Z992,(R Z4523 u103 103),Z7565,Z992⟩,⟨Z1799,Z5316,Z1799,Z1799⟩,⟨(R u49 Z2523 49),(R Z5966 u75 75),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3800,Z6834,(R Z297 u72 72)⟩,⟨Z1155,Z4731,Z7703,Z1155⟩,⟨Z1968,(R (R Z5451 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2754,Z6130,Z2754,Z2754⟩⟩,⟨⟨Z534,(R (R Z4111 u60 60) u124 124),(R Z6980 u88 88),Z534⟩,⟨Z1382,Z5011,Z1382,Z1382⟩,⟨Z2229,Z5587,Z2229,Z2229⟩,⟨Z3015,Z6352,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z784 16),Z4256,(R Z7235 u88 88),(R u16 Z784 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u120 Z3299 120),Z6532,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z6738,(R u1 Z102 1)⟩,⟨Z1008,Z4566,Z7613,Z1008⟩,⟨Z1833,(R (R Z5349 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3849,Z6865,(R u8 Z354 8)⟩,⟨(R u8 Z1209 8),Z4924,Z7750,(R u8 Z1209 8)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5483 u103 103),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨Z2807,(R Z6172 u75 75),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z576 16),Z4147,Z7006,(R u16 Z576 16)⟩,⟨Z1421,Z5057,Z1421,Z1421⟩,⟨Z2255,Z5642,Z2255,Z2255⟩,⟨Z3051,Z6400,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4334,(R (R Z7341 u75 75) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,Z6574,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6644,(R u1 Z18 1)⟩,⟨Z931,Z4399,(R Z7502 u88 88),Z931⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨Z2467,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2467,Z2467⟩⟩,⟨⟨(R Z188 u72 72),Z3715,Z6797,(R Z188 u72 72)⟩,⟨(R u93 Z1076 93),(R Z4647 u103 103),(R Z7648 u88 88),(R u93 Z1076 93)⟩,⟨(R u104 Z1861 104),Z5397,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2613 113),Z6060,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3883,Z6900,Z478⟩,⟨Z1323,Z4955,Z7818,Z1323⟩,⟨Z2170,(R (R Z5529 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2893,Z6230,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4195,(R Z7109 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),Z5097,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z5690 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3207,(R Z6452 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6681,Z35⟩,⟨Z979,Z4467,Z7534,Z979⟩,⟨Z1753,(R Z5291 u103 103),Z1753,Z1753⟩,⟨(R u113 Z2510 113),Z5883,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3761,(R Z6820 u88 88),(R u8 Z261 8)⟩,⟨Z1127,(R (R Z4698 u60 60) u124 124),(R Z7675 u88 88),Z1127⟩,⟨(R Z1947 u40 40),Z5422,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 Z2673 120),Z6094,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z506,Z4079,(R Z6959 u88 88),Z506⟩,⟨Z1353,Z4986,Z1353,Z1353⟩,⟨Z2197,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2197,Z2197⟩,⟨Z2989,(R Z6270 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z724,Z4231,Z7155,Z724⟩,⟨(R u93 Z1493 93),Z5141,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z5723,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3261 u95 95),(R Z6490 u88 88),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z6718,(R u65 Z67 65)⟩,⟨Z996,Z4531,(R Z7571 u88 88),Z996⟩,⟨(R Z1813 u103 103),Z5328,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3816,Z6842,(R u8 Z308 8)⟩,⟨Z1173,Z4909,Z7714,Z1173⟩,⟨Z1990,Z5459,Z1990,Z1990⟩,⟨(R u120 Z2762 120),Z6136,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z538,Z4119,Z6986,Z538⟩,⟨Z1401,(R (R Z5026 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2238 u75 75),(R Z5600 u103 103),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3037,Z6362,Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4276,Z7275,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1527 93),Z5178,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),Z5745,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,Z6544,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,Z6743,(R u65 Z117 65)⟩,⟨Z1019,(R (R Z4579 u60 60) u124 124),Z7618,Z1019⟩,⟨(R u104 Z1845 104),Z5357,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2575,Z6016,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z359 8),Z3855,Z6869,(R u8 Z359 8)⟩,⟨(R Z1223 u56 56),Z4930,Z7754,(R Z1223 u56 56)⟩,⟨(R u109 Z2121 109),(R (R Z5491 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2817 120),Z6184,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z581,Z4156,Z7017,Z581⟩,⟨Z1430,Z5064,Z1430,Z1430⟩,⟨(R Z2266 u60 60),(R (R Z5651 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6410,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4340 u103 103),(R Z7351 u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5211,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R (R Z5799 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z6582,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z6654,(R u65 Z22 65)⟩,⟨Z936,Z4416,(R Z7507 u88 88),Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u104 Z2475 104),(R (R Z5844 u60 60) u124 124),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z192 u72 72),Z3721,Z6803,(R Z192 u72 72)⟩,⟨(R u93 Z1088 93),(R (R Z4662 u60 60) u124 124),(R Z7653 u88 88),(R u93 Z1088 93)⟩,⟨Z1868,Z5402,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z6068,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,Z3890,Z6916,Z489⟩,⟨Z1330,(R (R Z4963 u60 60) u124 124),Z7823,Z1330⟩,⟨Z2177,Z5537,Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R Z6244 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4203,(R Z7115 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1471 29),Z5115,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z5697,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3216,(R Z6460 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z6688,(R u1 Z39 1)⟩,⟨Z983,Z4490,Z7547,Z983⟩,⟨Z1761,(R (R Z5304 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z5935,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3767,(R Z6825 u88 88),Z281⟩,⟨(R Z1142 u88 88),Z4704,(R Z7686 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1954 104),Z5432,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2713 113),(R Z6106 u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z4088,(R Z6971 u88 88),Z510⟩,⟨Z1357,Z4996,Z1357,Z1357⟩,⟨Z2209,(R (R Z5569 u60 60) u124 124),Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z6278 u75 75),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u95 95),Z4236,Z7170,(R (R (R Z773 u75 75) u80 80) u95 95)⟩,⟨(R u93 Z1497 93),Z5147,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3268,Z6508,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z6724,(R u65 Z71 65)⟩,⟨Z1000,Z4536,(R Z7577 u88 88),Z1000⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z5988,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z3823,Z6849,Z340⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z4913 u103 103),Z7734,(R (R Z1195 u88 88) u95 95)⟩,⟨(R Z1998 u40 40),Z5464,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2774 120),Z6150,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z568,Z4124,Z6994,Z568⟩,⟨(R (R Z1411 u75 75) u95 95),Z5037,(R (R Z1411 u75 75) u95 95),(R (R Z1411 u75 75) u95 95)⟩,⟨Z2242,(R (R Z5622 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3043,Z6376,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4305,(R (R Z7308 u75 75) u88 88),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z5752,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z6552,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,Z6759,(R u65 Z130 65)⟩,⟨Z1029,Z4595,Z7631,Z1029⟩,⟨(R u104 Z1849 104),Z5366,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2579 49),Z6026,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3866,Z6876,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u29 Z1267 29),Z4936,Z7776,(R u29 Z1267 29)⟩,⟨Z2136,(R (R Z5506 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z6193,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z585,Z4167,Z7022,Z585⟩,⟨Z1440,(R (R Z5070 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2270,Z5656,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6422,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z904,Z4352,(R Z7381 u75 75),Z904⟩,⟨Z1606,Z5223,Z1606,Z1606⟩,⟨(R u45 Z2398 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,Z6589,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z6662,(R u65 Z26 65)⟩,⟨Z959,Z4442,(R Z7511 u88 88),Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3730,Z6808,(R u65 Z221 65)⟩,⟨Z1107,Z4668,(R Z7658 u88 88),Z1107⟩,⟨(R u109 Z1905 109),Z5410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6080,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z497,Z4056,(R Z6926 u75 75),Z497⟩,⟨Z1336,Z4974,Z7829,Z1336⟩,⟨Z2182,(R Z5543 u103 103),Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z6248 u75 75) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z696,Z4211,Z7134,Z696⟩,⟨(R u29 Z1478 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2315 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,(R Z6472 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z6700,(R u1 Z43 1)⟩,⟨Z988,Z4515,Z7552,Z988⟩,⟨Z1770,(R (R Z5311 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5958,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z3794,Z6829,Z293⟩,⟨Z1146,(R (R Z4724 u60 60) u124 124),Z7691,Z1146⟩,⟨(R u104 Z1962 104),(R (R Z5440 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2726 113),Z6120,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z522,Z4099,(R Z6976 u88 88),Z522⟩,⟨Z1368,(R Z5004 u103 103),Z1368,Z1368⟩,⟨Z2215,Z5580,Z2215,Z2215⟩,⟨(R Z2998 u124 124),(R Z6286 u75 75),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4247,Z7214,(R u16 Z780 16)⟩,⟨(R u29 Z1501 29),Z5159,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z5733,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3292 120),Z6516,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z6729,(R u1 Z91 1)⟩,⟨Z1004,Z4547,Z7590,Z1004⟩,⟨Z1826,Z5341,Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3842,Z6854,(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u95 95),Z4919,Z7738,(R Z1200 u95 95)⟩,⟨Z2003,Z5475,Z2003,Z2003⟩,⟨Z2785,Z6164,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z572 16),Z4131,Z7000,(R u16 Z572 16)⟩,⟨Z1415,Z5050,Z1415,Z1415⟩,⟨Z2247,(R Z5631 u103 103),Z2247,Z2247⟩,⟨(R Z3047 u124 124),Z6384,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4318,(R Z7323 u75 75),(R u16 Z796 16)⟩,⟨(R u93 Z1535 93),Z5196,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3326,Z6560,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3682,(R Z6768 u75 75),(R u8 Z159 8)⟩,⟨(R Z1036 u88 88),(R (R Z4611 u60 60) u124 124),(R Z7637 u88 88),(R Z1036 u88 88)⟩,⟨Z1853,Z5372,Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R Z6037 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z6885 u75 75),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z4941,Z7780,(R u93 Z1292 93)⟩,⟨Z2156,(R (R Z5518 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u120 Z2871 120),Z6208,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z611,(R (R Z4179 u60 60) u124 124),Z7034,Z611⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2277,Z5673,Z2277,Z2277⟩,⟨Z3175,Z6430,Z3175,Z3175⟩⟩,⟨⟨Z920,Z4367,(R Z7489 u88 88),Z920⟩,⟨(R u16 Z1626 16),(R (R Z5232 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2420 109),(R Z5818 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z6598,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z6636,(R u1 Z9 1)⟩,⟨Z926,(R Z4392 u103 103),Z7498,Z926⟩,⟨(R (R Z1655 u80 80) u95 95),(R (R Z5244 u60 60) u124 124),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u16 Z2454 16),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z181,Z3708,Z6793,Z181⟩,⟨(R Z1041 u88 88),(R Z4632 u103 103),(R Z7645 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,Z5381,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z6054 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3880,Z6895,Z471⟩,⟨Z1315,Z4951,Z7790,Z1315⟩,⟨Z2162,Z5525,Z2162,Z2162⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6218,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z4190,Z7100,(R (R Z616 u75 75) u80 80)⟩,⟨Z1460,Z5092,Z1460,Z1460⟩,⟨(R Z2289 u124 124),(R Z5682 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3183,Z6442,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z6676,(R u65 Z31 65)⟩,⟨Z969,(R (R Z4459 u60 60) u124 124),Z7524,Z969⟩,⟨Z1736,(R Z5286 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z5868,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3756,Z6815,Z244⟩,⟨Z1118,Z4687,(R Z7670 u88 88),Z1118⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨(R u120 Z2660 120),Z6088,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z502,Z4071,Z6952,Z502⟩,⟨Z1347,Z4980,Z7846,Z1347⟩,⟨Z2187,(R Z5559 u103 103),Z2187,Z2187⟩,⟨(R Z2967 u60 60),(R Z6260 u75 75),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4224 u103 103),Z7152,(R Z720 u80 80)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z5718,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z6484 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,Z6713,(R u65 Z64 65)⟩,⟨Z993,(R Z4524 u103 103),(R Z7567 u88 88),Z993⟩,⟨Z1800,Z5317,Z1800,Z1800⟩,⟨(R u49 Z2524 49),(R Z5968 u75 75),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3810,Z6836,Z298⟩,⟨Z1158,Z4732,Z7704,Z1158⟩,⟨Z1969,Z5454,Z1969,Z1969⟩,⟨(R Z2755 u56 56),Z6131,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z535,(R (R Z4112 u60 60) u124 124),(R Z6981 u88 88),Z535⟩,⟨Z1383,Z5014,Z1383,Z1383⟩,⟨Z2232,Z5592,Z2232,Z2232⟩,⟨Z3017,(R Z6354 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4258,(R Z7237 u88 88),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1507 29),(R Z5170 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z5741,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3300,Z6534,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z6739,(R u1 Z103 1)⟩,⟨Z1009,Z4567,Z7614,Z1009⟩,⟨Z1834,Z5352,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3850,Z6866,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u8 Z1213 8),Z4926,Z7751,(R u8 Z1213 8)⟩,⟨(R u45 Z2084 45),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2809 u56 56),Z6178,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 Z578 16),Z4148,Z7007,(R u16 Z578 16)⟩,⟨Z1424,Z5058,Z1424,Z1424⟩,⟨Z2257,(R (R Z5644 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3105,(R Z6402 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4335,(R (R Z7342 u75 75) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5206,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5788,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6576,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z6648,(R u65 Z19 65)⟩,⟨Z932,Z4402,(R Z7503 u88 88),Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2469 104),(R Z5837 u103 103),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,Z6799,(R Z189 u72 72)⟩,⟨(R u93 Z1077 93),Z4649,(R Z7649 u88 88),(R u93 Z1077 93)⟩,⟨(R u104 Z1862 104),Z5398,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,Z3884,Z6911,Z483⟩,⟨Z1327,Z4956,Z7819,Z1327⟩,⟨Z2171,Z5533,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z6232,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4196,(R Z7111 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1464 u124 124),(R (R Z5099 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2294 u124 124),Z5691,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3208,(R Z6454 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,Z6682,(R u1 Z36 1)⟩,⟨Z980,Z4474,Z7537,Z980⟩,⟨Z1755,(R (R Z5295 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z5886,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3762,(R Z6822 u88 88),(R u8 Z262 8)⟩,⟨Z1131,(R (R Z4699 u60 60) u124 124),(R Z7677 u88 88),Z1131⟩,⟨(R Z1948 u40 40),(R Z5423 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2678 u124 124),Z6096,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z507,Z4080,Z6961,Z507⟩,⟨Z1354,(R (R Z4988 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2198,(R Z5564 u103 103),Z2198,Z2198⟩,⟨Z2990,(R Z6272 u75 75),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z729 16),Z4232,Z7158,(R u16 Z729 16)⟩,⟨(R u93 Z1494 93),Z5143,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z5724,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3263 u95 95),(R Z6492 u88 88),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R Z6719 u88 88),(R u65 Z68 65)⟩,⟨Z997,Z4532,(R Z7572 u88 88),Z997⟩,⟨(R Z1814 u103 103),Z5329,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z5980,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3818,Z6843,(R u8 Z309 8)⟩,⟨Z1186,Z4910,Z7716,Z1186⟩,⟨Z1994,(R (R Z5461 u60 60) u124 124),Z1994,Z1994⟩,⟨(R u120 Z2764 120),Z6142,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z565,Z4120,Z6987,Z565⟩,⟨(R (R Z1407 u75 75) u95 95),(R Z5031 u103 103),(R (R Z1407 u75 75) u95 95),(R (R Z1407 u75 75) u95 95)⟩,⟨(R Z2239 u75 75),(R (R Z5605 u60 60) u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3038,Z6366,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z789 16),Z4293,Z7278,(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5746,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3310 120),Z6546,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z6745,(R u65 Z118 65)⟩,⟨Z1023,(R (R Z4580 u60 60) u124 124),Z7622,Z1023⟩,⟨Z1846,Z5358,Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6017,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3856,Z6873,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1254,Z4931,Z7758,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2818 120),(R Z6186 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4160 u103 103),Z7019,(R u16 Z582 16)⟩,⟨(R Z1437 u60 60),(R Z5065 u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2267 u60 60),Z5652,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6412,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4343,(R Z7357 u75 75),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5214 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5800,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z6584,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z6656,(R u65 Z23 65)⟩,⟨Z941,Z4427,(R Z7508 u88 88),Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u104 Z2478 104),(R (R Z5850 u60 60) u124 124),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z193 u72 72),Z3725,Z6805,(R Z193 u72 72)⟩,⟨Z1091,(R (R Z4663 u60 60) u124 124),(R Z7654 u88 88),Z1091⟩,⟨(R u45 Z1873 45),Z5403,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,Z6074,Z2628,Z2628⟩⟩,⟨⟨Z491,Z4051,(R (R Z6920 u75 75) u88 88),Z491⟩,⟨Z1332,Z4965,Z7825,Z1332⟩,⟨Z2178,(R (R Z5539 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R (R Z6245 u75 75) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4207,(R Z7117 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),Z5116,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3228,(R Z6466 u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z6692,(R u1 Z40 1)⟩,⟨Z984,Z4492,Z7548,Z984⟩,⟨Z1762,Z5305,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z5942,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3773,(R Z6826 u88 88),Z282⟩,⟨(R Z1143 u88 88),Z4707,(R Z7687 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5433,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R Z6108 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z511,(R Z4091 u103 103),(R Z6972 u88 88),Z511⟩,⟨Z1358,(R (R Z4999 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2210,Z5570,Z2210,Z2210⟩,⟨(R Z2995 u124 124),(R Z6280 u75 75),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4242 u60 60) u124 124),(R Z7181 u75 75),(R (R Z774 u80 80) u95 95)⟩,⟨(R u93 Z1498 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5730 u103 103),Z2329,Z2329⟩,⟨Z3274,Z6510,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z6725,Z88⟩,⟨Z1001,(R (R Z4542 u60 60) u124 124),Z7581,Z1001⟩,⟨Z1820,Z5338,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z5990,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3825,Z6850,Z343⟩,⟨(R (R Z1196 u88 88) u95 95),Z4914,Z7735,(R (R Z1196 u88 88) u95 95)⟩,⟨(R Z1999 u40 40),(R Z5465 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2775 120),Z6154,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z569,Z4126,Z6995,Z569⟩,⟨(R (R Z1412 u75 75) u95 95),(R (R Z5039 u60 60) u124 124),(R (R Z1412 u75 75) u95 95),(R (R Z1412 u75 75) u95 95)⟩,⟨Z2243,Z5624,Z2243,Z2243⟩,⟨Z3044,Z6378,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z793 16),Z4309,(R Z7311 u75 75),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z5192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z6554,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3675,Z6761,(R Z139 u75 75)⟩,⟨Z1030,Z4599,(R Z7633 u88 88),Z1030⟩,⟨(R u104 Z1850 104),Z5368,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2586 49),Z6028,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3868,Z6877,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u93 Z1281 93),Z4938,Z7777,(R u93 Z1281 93)⟩,⟨Z2150,(R (R Z5507 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u120 Z2867 120),Z6194,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z605,Z4170,Z7026,Z605⟩,⟨Z1442,Z5073,Z1442,Z1442⟩,⟨Z2272,(R (R Z5660 u60 60) u124 124),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6424,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z905,(R (R Z4358 u60 60) u124 124),(R Z7385 u75 75),Z905⟩,⟨(R u16 Z1623 16),Z5224,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,Z6592,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z6664,(R u65 Z27 65)⟩,⟨Z960,Z4444,Z7515,Z960⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z6809,(R u65 Z226 65)⟩,⟨Z1108,Z4671,(R Z7659 u88 88),Z1108⟩,⟨(R u109 Z1917 109),Z5411,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u56 56),Z6081,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z498,Z4060,(R Z6930 u75 75),Z498⟩,⟨Z1341,(R (R Z4976 u60 60) u124 124),Z7830,Z1341⟩,⟨Z2183,Z5544,Z2183,Z2183⟩,⟨Z2942,(R Z6252 u75 75),Z2942,Z2942⟩⟩,⟨⟨Z714,Z4212,Z7138,Z714⟩,⟨(R u29 Z1480 29),Z5126,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2316 109),Z5707,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3235,(R Z6474 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z6704,(R u1 Z44 1)⟩,⟨Z989,Z4516,Z7556,Z989⟩,⟨Z1772,Z5312,Z1772,Z1772⟩,⟨(R u113 Z2519 113),Z5960,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3795,Z6830,(R Z294 u72 72)⟩,⟨(R Z1147 u88 88),(R (R Z4726 u60 60) u124 124),Z7696,(R Z1147 u88 88)⟩,⟨(R u104 Z1963 104),Z5442,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2731,(R Z6122 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z528,Z4100,(R Z6977 u88 88),Z528⟩,⟨Z1369,Z5007,Z1369,Z1369⟩,⟨Z2217,(R (R Z5584 u60 60) u124 124),Z2217,Z2217⟩,⟨Z2999,(R Z6288 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z781 16),Z4251,(R Z7227 u88 88),(R u16 Z781 16)⟩,⟨(R u29 Z1502 29),Z5160,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3293,Z6520,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z6730,(R u1 Z92 1)⟩,⟨Z1005,Z4551,Z7598,Z1005⟩,⟨Z1827,Z5342,Z1827,Z1827⟩,⟨(R u113 Z2553 113),Z6002,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3843,Z6855,(R (R Z350 u72 72) u103 103)⟩,⟨Z1203,Z4920,Z7740,Z1203⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5476,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2787,Z6167,Z2787,Z2787⟩⟩,⟨⟨Z573,Z4132,Z7002,Z573⟩,⟨Z1416,(R (R Z5054 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2249,Z5633,Z2249,Z2249⟩,⟨(R Z3048 u124 124),Z6386,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4319,(R (R Z7332 u75 75) u88 88),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1536 93),Z5197,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z6564,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3684,(R Z6770 u75 75),(R u8 Z160 8)⟩,⟨(R Z1037 u88 88),Z4615,(R Z7638 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,Z5375,Z1854,Z1854⟩,⟨(R u49 Z2590 49),(R Z6038 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,Z6887,(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z4945,Z7781,(R u93 Z1293 93)⟩,⟨Z2157,Z5521,Z2157,Z2157⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6210,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R (R Z4180 u60 60) u124 124),Z7036,(R (R Z612 u75 75) u80 80)⟩,⟨Z1450,(R (R Z5085 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2279,Z5675,Z2279,Z2279⟩,⟨Z3176,Z6432,Z3176,Z3176⟩⟩,⟨⟨Z921,Z4378,Z7490,Z921⟩,⟨Z1628,Z5234,Z1628,Z1628⟩,⟨(R u109 Z2421 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,Z6600,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35100 ok35100)
