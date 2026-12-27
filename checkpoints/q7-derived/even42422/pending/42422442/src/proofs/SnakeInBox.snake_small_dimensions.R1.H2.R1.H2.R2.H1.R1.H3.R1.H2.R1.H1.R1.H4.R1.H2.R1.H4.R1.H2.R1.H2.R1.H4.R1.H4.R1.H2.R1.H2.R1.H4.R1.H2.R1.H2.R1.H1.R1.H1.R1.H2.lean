import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 127554489745446) (lf 57349)) (node (lf 7181033515) (lf 14228676692) (lf 7181033515) (lf 7181033515)) (node (lf 936859236700815496) (lf 8855220876281263800364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856897071) (lf 138001864065092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13355835527) (lf 3309929) (lf 135253218738246) (lf 13355835527)) (node (lf 11879702701) (lf 819747494782369808) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 9298113871936450363438) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 139651063988240) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 1144050653250650128) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 843843) (lf 138552693194836) (lf 843843) (lf 843843)) (node (lf 9372063017957968232630) (lf 936845488912203788) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 95119098552453) (lf 1116987276527599660) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548465) (lf 1135024762163740702) (lf 1548465) (lf 1548465)) (node (lf 62129454243881) (lf 1130494775330652172) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249050873) (lf 114359142055956) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204359) (lf 3473723) (lf 140750777352262) (lf 1204359)) (node (lf 11068532865973856059404) (lf 1144030862041055299) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040730767) (lf 109962706092076) (lf 16040730767) (lf 16040730767)) (node (lf 16040943791) (lf 138001863180344) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520455) (lf 3375481) (lf 135256305746036) (lf 11342520455)) (node (lf 12282388627) (lf 810743593928343568) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 109963242962996) (lf 761939) (lf 761939)) (node (lf 139104664576181) (lf 1152999579059339272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670933) (lf 1597470) (lf 14295670933) (lf 14295670933)) (node (lf 1007677) (lf 954857684640038942) (lf 1007677) (lf 1007677)) (node (lf 1990819) (lf 139654889193596) (lf 1990819) (lf 1990819)) (node (lf 1153058410315284712) (lf 1153055654421626892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 56628540203047) (lf 954858789453594670) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 7895981175048344272936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608430249) (lf 138000521609230) (lf 128108608430249) (lf 128108608430249)) (node (lf 3383707) (lf 891795194289520662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 1108016362028974190) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 138546787385379) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843385361) (lf 1116987273641721900) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363565) (lf 1130531062973005892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1140957189) (lf 3441023) (lf 1140957189) (lf 1140957189)) (node (lf 93091568025196665124454420) (lf 1135006070465789968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728667) (lf 9298059833138968330294) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 936845488643768328) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870385950048390) (lf 810740302842593320) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 900818886352863262) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 1144046255204073568) (lf 15638241445) (lf 15638241445)) (node (lf 14020088513050138345532) (lf 882802293517877262) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322024707295297670) (lf 13087703092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 810740298346299432) (lf 14430052551) (lf 14430052551)) (node (lf 9150666052578913616040) (lf 1130512368188047382) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277077) (lf 96768029556772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 140753058463800) (lf 1006706695)) (node (lf 105015240155303) (lf 1144052854756982908) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 9150404811357684154414) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 1130537660848177232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 1597456) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 786448) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338079) (lf 9372026953419035902006) (lf 6510338079) (lf 6510338079)) (node (lf 136905775538359) (lf 127552476479496) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1288081174635470862) (lf 1144006675268616232) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091053) (lf 1117002666804314142) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 137997836550152) (lf 7986798663) (lf 7986798663)) (node (lf 141304358953183) (lf 8707754993589701623822) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 128104447402149) (lf 107214598307894) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 954855486422417448) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1130511269750145062) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522847) (lf 96768163774502) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 1153056755678101542) (lf 90119)) (node (lf 15772000427) (lf 1597536) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249731208) (lf 98967589650476) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503521126143666995246) (lf 114361021718608) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7305658333200028598407) (lf 3309933) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 16174686383) (lf 963862685005709328) (lf 16174686383) (lf 16174686383)) (node (lf 12617996332616565440534) (lf 1080959575597514798) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867093) (lf 140754334580840) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 94568939094046) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 810740295393411102) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925349) (lf 136353804124246) (lf 1925349) (lf 1925349)) (node (lf 2039929) (lf 1107982274752593932) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 1144008874291871788) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 138546787385374) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 936833944040112140) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162371) (lf 792724803948953622) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3547567) (lf 140751448440912) (lf 1335435)) (node (lf 130304007577771) (lf 1117010363385823299) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845511) (lf 117659287601196) (lf 16040845511) (lf 16040845511)) (node (lf 17114718383) (lf 2056248) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490266249) (lf 3506553) (lf 1153056760509939822) (lf 13490266249)) (node (lf 1482805) (lf 954858784151683088) (lf 1482805) (lf 1482805)) (node (lf 12765696389844770111562) (lf 131953475846196) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028021) (lf 7305586267904576503816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327059) (lf 13087014942) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751533025017898) (lf 1116987273641295902) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852597349) (lf 1144030862041153620) (lf 7852597349) (lf 7852597349)) (node (lf 140754200461544) (lf 7674521152677973508110) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 100617059377319) (lf 107214061436974) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 9371720700947792756776) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835899593) (lf 936833944174329870) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326217) (lf 108861718052886) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 140753998577782) (lf 9463472261)) (node (lf 1433647) (lf 139648916504672) (lf 1433647) (lf 1433647)) (node (lf 16107839688) (lf 9372026947921477763116) (lf 16107839688) (lf 16107839688)) (node (lf 132507192074417) (lf 1130538759554515012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 94567463469188) (lf 1597475) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996881045) (lf 954863182198259728) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 138550679928886) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 1098975075229401096) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1220745) (lf 11275624488) (lf 1220745) (lf 1220745)) (node (lf 9224227824150015983770) (lf 1116991671687872542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 9372081032898448162936) (lf 16443547845) (lf 16443547845)) (node (lf 139104664527069) (lf 1044931880103510030) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112241189) (lf 1135006073083625524) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 109962437656616) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 1130538756467507222) (lf 15906726091) (lf 15906726091)) (node (lf 3326231) (lf 140749300858916) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1153030369411907652) (lf 1543626759)) (node (lf 96218744414351) (lf 95660598870032) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 900815589428756526) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464106941382832) (lf 16846225512) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11745222791) (lf 13087014928) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 17046683664) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 136352864600136) (lf 1827031) (lf 1827031)) (node (lf 136905775440087) (lf 792711609138135052) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 14362001438) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1130517864806744072) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099734106334) (lf 127552879132686) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121808009) (lf 1135007172595253302) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532530700077023300) (lf 1116985074618466344) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507057823917) (lf 16845684774) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211559) (lf 1044931881714122790) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 130853695766584) (lf 548883)) (node (lf 8633859947400709554314) (lf 16912769148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027415751) (lf 100067101294636) (lf 14027415751) (lf 14027415751)) (node (lf 140203907735783) (lf 127555161251944) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 22541129293829) (lf 3408241) (lf 1153049061915164752) (lf 22541129293829)) (node (lf 16174686377) (lf 1144006672784883728) (lf 16174686377) (lf 16174686377)) (node (lf 135804116066455) (lf 9298239972726016966702) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 140754334695542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704425477) (lf 98959536447518) (lf 5704425477) (lf 5704425477)) (node (lf 66524279119913) (lf 1080956277062172702) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925351) (lf 16643981408) (lf 1925351) (lf 1925351)) (node (lf 66528306077753) (lf 140746884055052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6641602578041397330052) (lf 878300895061114926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1144046255204073502) (lf 680003) (lf 680003)) (node (lf 108807751456828358694338600) (lf 1130531059214909452) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227907) (lf 96767090032662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 16510222454) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 1144031966183538774) (lf 103915728511141) (lf 103915728511141)) (node (lf 999913480043151502) (lf 138550008840236) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129856946257) (lf 138005084799032) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1135002771930857488) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 9298122882434240004148) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 1153011673687425032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 136352529055774) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 900815587817930782) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 1117010363385905238) (lf 7315693637) (lf 7315693637)) (node (lf 2072827) (lf 738668407972724750) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 1116999921649516590) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 95668786282536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803241) (lf 1130533258372415502) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293455) (lf 114359276273686) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 13959299128) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1135039060579942512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430150867) (lf 98967723868206) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 1130533262130511942) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 94567463469188) (lf 94568939094032) (lf 94567463469188) (lf 94567463469188)) (node (lf 846776247694688404) (lf 1144014369366392848) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 8855401025763917086774) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260727) (lf 1044909887320424456) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 156134677839884) (lf 1080956277062172707) (lf 156134677839884) (lf 156134677839884)) (node (lf 499757) (lf 954863182198259742) (lf 499757) (lf 499757)) (node (lf 1892455) (lf 1130481580922486792) (lf 1892455) (lf 1892455)) (node (lf 9335178535360133824700) (lf 140749300678670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338833158153) (lf 900827140072210486) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 9371846801737359360040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023324234301610) (lf 90170355810340) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 107763145932836) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 129755526299716) (lf 4764917767)) (node (lf 131403384938639) (lf 245776) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 11677728814) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 16846274670) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 44531361898505) (lf 136347495194640) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 1144030862041055248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401457348688) (lf 1080973869248675912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310421687) (lf 6125057699778824273932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 16912449566) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1130531058946473992) (lf 16040911047) (lf 16040911047)) (node (lf 9408965512754617893054) (lf 1153049057485979662) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 792726454291169416) (lf 13423108168) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 110514274869385) (lf 9298239969427482083368) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167084) (lf 1130534359494672422) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375401) (lf 11140530214) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 13154779204) (lf 1204357)) (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 8855256905078282829868) (lf 16040730823) (lf 16040730823)) (node (lf 140203907735727) (lf 138005085290612) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 129757942218856) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 954857684640038928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108003719927611542) (lf 9372080992216517935150) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028083) (lf 6051171642093026263048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 100066497314846) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262892584) (lf 783720896249823262) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1990891) (lf 138554572243056) (lf 1990891) (lf 1990891)) (node (lf 141303956300021) (lf 127552744914956) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 6715389554328785485864) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 140747891376140) (lf 132506789404873) (lf 132506789404873)) (node (lf 3416479) (lf 1044931880640380950) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 140753059053672) (lf 2483101701)) (node (lf 130304812884133) (lf 131954482479200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 963864884700430380) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171728) (lf 1130512371275055172) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 12080021520) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 1144013269855109172) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 91268592222216) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 139651063988254) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 1080959575597105182) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 9372026971011221946454) (lf 6778560549) (lf 6778560549)) (node (lf 2072701) (lf 747675607227482126) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 1144009971319988270) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 9150368779262130241576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150666052579048063144) (lf 1130538756333289492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490065) (lf 792724804888477732) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 16375513144) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 1135043456478969976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 7822239238048180518958) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347121) (lf 16846028880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 17043571204103) (lf 100059182293008) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098981675319459988) (lf 1135017065582231568) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16913244372) (lf 1116992771199860790) (lf 16913244372) (lf 16913244372)) (node (lf 113039213253971786519593014) (lf 108860778528776) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1279072875734794252) (lf 1116985077504344104) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548461) (lf 1135007169977434142) (lf 1548461) (lf 1548461)) (node (lf 7047274535) (lf 1130494775062216712) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902398014) (lf 140747018272782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10920940888539839889416) (lf 963877534855512118) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 40136939708425) (lf 131952670539816) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 96768164585510) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408159) (lf 129753378816036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 1153049061109858372) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 138546786844688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098995421161226388) (lf 139649654702126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 2097307) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023080250851336) (lf 138551552344080) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418967) (lf 1117024657037197328) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556802128) (lf 9372081006510169096264) (lf 193520556802128) (lf 193520556802128)) (node (lf 140204310192311) (lf 747674507715854348) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88253503491431971867082756) (lf 94568939520044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 1135023662652096542) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 140747891343368) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969585) (lf 140749300727828) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1044931881915941000) (lf 1144024264971190339) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 95669054717996) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135039063399366828) (lf 140754334040102) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 129753513033766) (lf 155653)) (node (lf 90068884478223274941366282) (lf 14362894422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560226109437932765320) (lf 9150368781461153497132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 108863463579718) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11208417415) (lf 3342697) (lf 17181491270) (lf 11208417415)) (node (lf 132503030849709) (lf 900812289282998288) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907479) (lf 9371900848231422787630) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727597867123) (lf 1130537662458789992) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 92369915805726) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 1144052852273938448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942147) (lf 139652204838996) (lf 942147) (lf 942147)) (node (lf 9150697582724241866934) (lf 11812306956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125905692598437) (lf 1135001675037114412) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 1144031961552699422) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 96766419492876) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249050865) (lf 17181081620) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335431) (lf 3506491) (lf 13960085584) (lf 1335431)) (node (lf 11068532865973856010252) (lf 1144030866671910996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681671) (lf 9150485875051465343020) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 138001997414456) (lf 17114718439) (lf 17114718439))) (node (node (lf 13490004103) (lf 3408249) (lf 17181868148) (lf 13490004103)) (node (lf 16308953267) (lf 819750793317302288) (lf 16308953267) (lf 16308953267)) (node (lf 1007709) (lf 9298059832039456702516) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 792714907404632072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 116561319460894) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 963864884028997662) (lf 516139) (lf 516139)) (node (lf 8929278100447367282850) (lf 1080980466318442580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140754200477940) (lf 792714907807285262) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88859811084653856798556166) (lf 954870335063883822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 774711501327269928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 137998239203342) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 140747555143702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 140753461706862) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 138549404860512) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 1135001672419639340) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 1130533261996294212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3020038157) (lf 3473791) (lf 3020038157) (lf 3020038157)) (node (lf 99517816152213) (lf 1144013269854748688) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 117659958689846) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 11812274184) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237141) (lf 819747502097350696) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 12080021534) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 1135043453861691488) (lf 16443613413) (lf 16443613413)) (node (lf 114852565098911132447113276) (lf 891809492772634638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1384489) (lf 98966986031156) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 100066832859176) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 16845553686) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 11812503588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 140753863868472) (lf 1543577607)) (node (lf 97318524477583) (lf 1144052856904466556) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879364) (lf 9297978763947629002798) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419117745) (lf 1130538760359821392) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961448981879765196810) (lf 116559171977232) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508519) (lf 16107044880) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 9372080996614564446262) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672231) (lf 17180983304) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551960982613777367054) (lf 1144021519011135528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 1135017065582231582) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 1130511267736879112) (lf 7986798631) (lf 7986798631)) (node (lf 141304358953151) (lf 9076689875064563744782) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 97318121824393) (lf 1080963977066709046) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120437257) (lf 8855392010868080934952) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1130512369261789222) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178789) (lf 891809494383247398) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3506479) (lf 114361021104184) (lf 286727)) (node (lf 11745452171) (lf 16107724912) (lf 11745452171) (lf 11745452171)) (node (lf 1486246156182241290) (lf 7896017206044386557996) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 140203907735787) (lf 138002669371472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1122313) (lf 3211631) (lf 134154378182736) (lf 1122313)) (node (lf 11879686313) (lf 1080956277062172688) (lf 11879686313) (lf 11879686313)) (node (lf 12618104422856248672278) (lf 1116988373153349678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867061) (lf 1130537662727225452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556941843) (lf 107213926793246) (lf 3556941843) (lf 3556941843)) (node (lf 31339772813353) (lf 900812289282998302) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 138552827412566) (lf 1990885) (lf 1990885)) (node (lf 66528440393833) (lf 140749300662284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229502117) (lf 1144008871808360492) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 139646433230878) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 1130517865075179532) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3178821) (lf 15570698344) (lf 1597579)) (node (lf 95119232770189) (lf 1117010368419266646) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 11543511084) (lf 14966907023) (lf 14966907023)) (node (lf 9372026984762366017710) (lf 127553751547960) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638579237) (lf 963865983540641808) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 139650057355316) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 6125057697579801018376) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47830836371475) (lf 131952334995486) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 1135001672419213342) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 9372062998708729348180) (lf 7047258181) (lf 7047258181)) (node (lf 1024123) (lf 82472901722126) (lf 1024123) (lf 1024123))) (node (node (lf 96218610196615) (lf 1080959579020197934) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 6641611585233067819048) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899561) (lf 16845488142) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 140750642249784) (lf 10000343173)) (node (lf 61026049810471) (lf 139651063988320) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 9298276000423524368428) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 140754334285892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9463480452) (lf 10938990608) (lf 9463480452) (lf 9463480452)) (node (lf 134702859460773) (lf 1080963973643681808) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 1107982274484158472) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10067542152) (lf 13087604776) (lf 10067542152) (lf 10067542152)) (node (lf 4094074925) (lf 1135006070465789982) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 698134917183275016) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345131196) (lf 1071953477867782158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833174537) (lf 1144013272338382900) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 7822320299542938452008) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 140754333909014) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 11006312484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 114362363281476) (lf 2617368583)) (node (lf 131403384971431) (lf 98959536406544) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 9298059828740921819182) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818463007429755056) (lf 15838961772) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95667109314694) (lf 131948911812624) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424633159703) (lf 1080980466318344208) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 138551887888456) (lf 17114587351) (lf 17114587351)) (node (lf 136905775440055) (lf 792714907673067532) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 417827) (lf 819749701120606252) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 786462) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 10402988040) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099734106302) (lf 130851414065166) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104984289445) (lf 1144014371850010678) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532530700077023240) (lf 1134999473396383784) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 139104396091565) (lf 1044926383417786406) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260711) (lf 1098975077242667046) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 134152230699064) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 16912449603) (lf 1417261) (lf 1417261)) (node (lf 16040730827) (lf 7822239236948668891180) (lf 16040730827) (lf 16040730827)) (node (lf 16175194343) (lf 138004279984232) (lf 16175194343) (lf 16175194343))) (node (node (lf 40134926016521) (lf 3457393) (lf 1153051260938453072) (lf 40134926016521)) (node (lf 1080961229026328744) (lf 783720896249823248) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951430) (lf 9372026949020989390894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582389332) (lf 6124949611188743929864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5704687637) (lf 98966985670686) (lf 5704687637) (lf 5704687637)) (node (lf 1405154423445291048) (lf 1116985074618007582) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1990887) (lf 16912449632) (lf 1990887) (lf 1990887)) (node (lf 13872496543863466164280) (lf 107761535320076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526040113757855906) (lf 819750793317302307) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1135043453861691422) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487591464) (lf 1130533258238197772) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260675) (lf 891809493309505558) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3342661) (lf 2097328) (lf 1089541)) (node (lf 97318390243469) (lf 131948912312355) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074081079438) (lf 139649520484396) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856913489) (lf 138005219033144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 1144009971319816208) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 1080962874132398132) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 792724803009429512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044238822162438) (lf 138549404860446) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056381) (lf 11677319198) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 1135024762163822678) (lf 7315693605) (lf 7315693605)) (node (lf 2089211) (lf 7305649321597894688782) (lf 2089211) (lf 2089211))) (node (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 7822203205952626606120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 140747891392526) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375377) (lf 1153035863883120662) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 140751447654456) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1144046257687216240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309199059) (lf 810743596881182766) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 1130534361642156102) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11543879812) (lf 95668450738192) (lf 11543879812) (lf 11543879812)) (node (lf 1098981675319574692) (lf 13422362640) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 9298122883533751631926) (lf 761941) (lf 761941)) (node (lf 65428660084791) (lf 140746615619592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 156136825323532) (lf 1080956280485314600) (lf 156136825323532) (lf 156136825323532)) (node (lf 8389107757) (lf 100062001020958) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 1130485978969063432) (lf 7449944167) (lf 7449944167)) (node (lf 2089087) (lf 891790796243009550) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999397) (lf 12215148598) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 116559507521576) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 11007123492) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 108862657576996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 130855037943876) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 116553869934608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 131953073193006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 16375570548) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 136350381572112) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 1080981565829988368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556818524) (lf 1117002666804510792) (lf 193520556818524) (lf 193520556818524)) (node (lf 135805995245751) (lf 792723703766220812) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 954857689941966892) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 17046683678) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1130533257969762312) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002361) (lf 1153056754067488782) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1044931881915957412) (lf 13423370312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035271) (lf 9372026945722454507560) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080994218402152620) (lf 1130537658029604902) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457321) (lf 1044926379994841126) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 140750643134532) (lf 1335429)) (node (lf 11068316684945203691532) (lf 116561319559252) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027382927) (lf 9150404810258172526636) (lf 14027382927) (lf 14027382927)) (node (lf 16175194287) (lf 135251742646390) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740205152082650513412) (lf 3211639) (lf 134155988795496) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 1116987273641295888) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 7822239241346715402292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641320661) (lf 792711608869699592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283283) (lf 109962102112286) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 819749693805658142) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 139654083887216) (lf 1925315) (lf 1925315)) (node (lf 136905775554793) (lf 17181016076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 11678277678) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 7379472340983537303592) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 747682759824424974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3449251) (lf 1071953478404653078) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 1071986465498316908) (lf 4630585349)) (node (lf 130303739076749) (lf 136347495694371) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150548925446248644652) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 1130517868833275972) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 954862082686615568) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 9150666023434607001652) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 8560036922513145774088) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 774711505823563816) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 1135002771930857502) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 9372081014206750490710) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675347548) (lf 91268994875406) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322024707362447522) (lf 1144021519413788718) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 9297942731852075089960) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 1130494776001740822) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522833) (lf 747687701855387684) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 16509747256) (lf 13221798021)) (node (lf 97318524510375) (lf 1135043458626453624) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 7896026214343152943150) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 1130531063778312272) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 25840603766799) (lf 100066497314832) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 1144024264971190288) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1135007169977778230) (lf 1826911) (lf 1826911)) (node (lf 113038991888536552793096246) (lf 1153030365385375752) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1288063580368977934) (lf 1116999921246863400) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2072765) (lf 13422362654) (lf 2072765) (lf 2072765)) (node (lf 7986864231) (lf 96767426232328) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544365527102) (lf 107761669537806) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10920940896786378424328) (lf 100062001020963) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 136350717116456) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 138000521805862) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440927) (lf 17181212708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 114362497499206) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 139646432690192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002017000365523092) (lf 954858784957300782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 2097275) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080250834952) (lf 139646432731152) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015642742935) (lf 1135039055815114768) (lf 105015642742935) (lf 105015642742935)) (node (lf 843877) (lf 117661971955796) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 8560036924712169029644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 94564442988588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 1144030862041055262) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266164902) (lf 140754333794312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249067257) (lf 1044916484390191124) (lf 17249067257) (lf 17249067257))) (node (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 7822203208151649861676) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 11812429880) (lf 1957999) (lf 1957999)) (node (lf 3326251) (lf 1153030367398641702) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 17181229094) (lf 286725)) (node (lf 11745468587) (lf 1335392) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 9297942734051098345516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324271) (lf 108863463317574) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13355901063) (lf 3195245) (lf 1153049061244076102) (lf 13355901063)) (node (lf 11879702697) (lf 11274616848) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 963865984212058158) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 1130538761970434152) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 107213658325022) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 774711497837576222) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 14362083414) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9372063017957162926262) (lf 1044931879969292300) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517145063557) (lf 1135014320024813612) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 131948912312350) (lf 2105521) (lf 2105521)) (node (lf 66528037642281) (lf 138000521592844) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018097) (lf 1153055654958497812) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1044949474571255888) (lf 1597575)) (node (lf 97318390292645) (lf 117658683703382) (lf 97318390292645) (lf 97318390292645)) (node (lf 13624729743) (lf 9298059827641410191404) (lf 13624729743) (lf 13624729743)) (node (lf 140203773452463) (lf 138002668585016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11342520453) (lf 3424633) (lf 1153052362060709992) (lf 11342520453)) (node (lf 16308920467) (lf 900815587817930768) (lf 16308920467) (lf 16308920467)) (node (lf 778323) (lf 117659824472116) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 6124994647185017716744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087049461892) (lf 117660831105054) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 94564442800158) (lf 1007679) (lf 1007679)) (node (lf 1876069) (lf 1117009263874277460) (lf 1876069) (lf 1876069)) (node (lf 136905708437736) (lf 792716007318929422) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88859811120682653817520134) (lf 963877534318641198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 9150359772062875484200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388489) (lf 882790748645785614) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 107762206408726) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 1108019660563857524) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 138546787385411) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884049936) (lf 1144008871808598060) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419363561) (lf 1130534361507938372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3020005381) (lf 3506559) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573477) (lf 900819985864507408) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 12214599734) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 1044931879700856840) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 900827139132686376) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 98962489376798) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 1144050653250650208) (lf 15906676933) (lf 15906676933)) (node (lf 141304224719085) (lf 936845489046421518) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833174565) (lf 107214464090164) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 819747497601056808) (lf 13490512007) (lf 13490512007)) (node (lf 7315742763) (lf 1130531059885998102) (lf 7315742763) (lf 7315742763)) (node (lf 3211543) (lf 1044931881579905060) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 140753998102584) (lf 2617319431)) (node (lf 131403519221927) (lf 92361661333520) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200348022960848916) (lf 9371765740242601426990) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464107210014896) (lf 140754334384208) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961448981879765196806) (lf 116561319460880) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424767508503) (lf 16643981328) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054815) (lf 13422559304) (lf 6376054815) (lf 6376054815)) (node (lf 140204444672215) (lf 1153049057083326472) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 303139) (lf 783720896249823267) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 1144024264971190302) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1130512367248523272) (lf 6912794663) (lf 6912794663)) (node (lf 141304358887615) (lf 114358739402766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128104984289447) (lf 1080963973643788342) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 963862685677174824) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 1130517866820010022) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195173) (lf 936845490657034278) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3277107) (lf 1441848) (lf 548871)) (node (lf 15772016811) (lf 16644333688) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 810742497369554988) (lf 1925323) (lf 1925323)) (node (lf 16175194347) (lf 1441947) (lf 16175194347) (lf 16175194347))) (node (node (lf 22541129293831) (lf 3285391) (lf 135253889826896) (lf 22541129293831)) (node (lf 132503030833321) (lf 1116985074618007568) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 1135002771931267118) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305913909) (lf 1130538762373087342) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5704425491) (lf 95668450738206) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136309) (lf 11274616862) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 139652339056726) (lf 1876163) (lf 1876163)) (node (lf 66528440393785) (lf 9395699724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125905692565637) (lf 1144021519279570988) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 1117024657037197342) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 10403020812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195139) (lf 7674593214670058078230) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3195205) (lf 15839133804) (lf 1335443)) (node (lf 130303739125925) (lf 1135024766928781398) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 131952938975276) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 138004279394360) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 1080959575597105168) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 954862083492184116) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 792723703497785352) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650327047) (lf 131954482479134) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548467) (lf 1144008871808172062) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 9372081013107238862932) (lf 7047258149) (lf 7047258149)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507))) (node (node (lf 127005338443943) (lf 1080971124630487086) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276696404162) (lf 6715398561528040243240) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 1044920335231418382) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 8707754997987748134934) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 13288128568) (lf 11074084997)) (node (lf 61026049810447) (lf 1117024657037197347) (lf 61026049810447) (lf 61026049810447)) (node (lf 7718232147) (lf 9372062976718496792620) (lf 7718232147) (lf 7718232147)) (node (lf 141303419363505) (lf 16845946950) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 94567463469188) (lf 107213658325008) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460757) (lf 1116992771199516688) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 954863183003811894) (lf 8389402717) (lf 8389402717)) (node (lf 66528440148023) (lf 140749300629512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269907) (lf 92369916264488) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 1144013269854748702) (lf 499765) (lf 499765)) (node (lf 15369543845) (lf 1130480481410842632) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513900345000124) (lf 1098975075632054286) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999399) (lf 1144013269854871604) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 8855337967672552390696) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 1044925280483213348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 1153035866970128452) (lf 4764852231)) (node (lf 131403384971407) (lf 100059182252048) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 116559910174766) (lf 134705007206597) (lf 134705007206597)) (node (lf 1990771) (lf 16846258284) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 131952334995472) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 1117009263874179088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2089183) (lf 139651399532616) (lf 2089183) (lf 2089183)) (node (lf 136905775308983) (lf 792716007184711692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351843) (lf 11543085091) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 16107044894) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 16845438984) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099733975230) (lf 135249460641806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447385737) (lf 1144014369366499382) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 1144006672785342504) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 1130531060959739942) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309863) (lf 1107982276497424422) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 135251742343224) (lf 1106053)) (node (lf 59926403964965) (lf 16913031292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027415695) (lf 7896026213243641315372) (lf 14027415695) (lf 14027415695)) (node (lf 132507192058031) (lf 138004548419692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9740061023700435124228) (lf 3482023) (lf 9076897076931306881104) (lf 9740061023700435124228)) (node (lf 1466419) (lf 819749693805658128) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 9298276001523035996206) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 792710509358055432) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981059645083369476) (lf 107214463729694) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11511308765289750364200) (lf 1134999473395925022) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892547) (lf 17046683744) (lf 1892547) (lf 1892547)) (node (lf 1693419988264484920) (lf 108861046964236) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1144050653250650142) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205353373736) (lf 1130537656284774412) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293443) (lf 936845489583292438) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1071984266475061352) (lf 872488965)) (node (lf 130304007577765) (lf 131952334995552) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978771065159822) (lf 954857685445673004) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129722695761) (lf 17181139000) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 819754091852234768) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1116991671688233012) (lf 1827027) (lf 1827027)) (node (lf 139104664330421) (lf 747672308692598792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 138551552344094) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 963865983540641822) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 1144031961552781398) (lf 7852564549) (lf 7852564549)) (node (lf 2056435) (lf 8560027918612425900046) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1135014320159031342) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 783718700582027304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 140754333843470) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408145) (lf 127553416003606) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 15570108472) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 1144046255204073539) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16309215443) (lf 9150395804158429397038) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856689) (lf 1130538759688732742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1171471) (lf 98966985670672) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 109957605818384) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1024093) (lf 9371909859828724056118) (lf 1024093) (lf 1024093)) (node (lf 69826975162455) (lf 107761266884616) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 156136825651220) (lf 1080956277062393896) (lf 156136825651220) (lf 156136825651220)) (node (lf 1024061) (lf 1080963973643681822) (lf 1024061) (lf 1024061)) (node (lf 7986815079) (lf 738675560167014408) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529118) (lf 9529917454) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112224777) (lf 954863187500105782) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 117659019165736) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 1044925283906158628) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522845) (lf 114360215797796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 135253084520516) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 131948911771664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990909030104334484) (lf 136351119769646) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 16846323828) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 138546786885648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 131948912312336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 1135017065582428232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323415) (lf 1153011673955860492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 963864884028997667) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 116554675683358) (lf 2089151) (lf 2089151)) (node (lf 16577781959) (lf 1130534357481406472) (lf 16577781959) (lf 16577781959)) (node (lf 141304359002353) (lf 738671706507608084) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1044928033423917192) (lf 963880284506996808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 9298275998224501112872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399415980) (lf 1130538757541249062) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3506473) (lf 140748628885542) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 936857585956028486) (lf 1597573)) (node (lf 11068532865973856059428) (lf 1117009263874179139) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040845521) (lf 9297978762848117375020) (lf 16040845521) (lf 16040845521)) (node (lf 17114718443) (lf 138005219508342) (lf 17114718443) (lf 17114718443))) (node (node (lf 9740205152083120300038) (lf 3252619) (lf 17181769832) (lf 9740205152083120300038)) (node (lf 12148170899) (lf 1135001672419213328) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 819754094670823476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 639585917635510280) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 1335326) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 900814488306286622) (lf 499763) (lf 499763)) (node (lf 1925283) (lf 138555109113976) (lf 1925283) (lf 1925283)) (node (lf 141303956300009) (lf 1153049057351761932) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 30239724216359) (lf 13087653934) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910847266882) (lf 94569274638376) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835915977) (lf 1130494775464869902) (lf 136904835915977) (lf 136904835915977)) (node (lf 3482023) (lf 1107982275423682582) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 140753327489132) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 136347495694403) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 9371909854331165917228) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 13154607172) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1140957195) (lf 3383707) (lf 1140957195) (lf 1140957195)) (node (lf 93091568025198314593337380) (lf 1080962874132037648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 9372062981116543303732) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 1153012773199069192) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429905047) (lf 783718705078321192) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 1144009971319816222) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 1117024657037197408) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675347516) (lf 1153012773601722382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8486285992611741450374) (lf 819754099167117364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9371729708147047514152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 138000521674774) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178773) (lf 91270471270436) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 2097208) (lf 7231862348606289805445)) (node (lf 97318524510351) (lf 1144050653250650179) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 819750796135940142) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 1130533262801600592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 25840603750411) (lf 286736) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796967) (lf 14227767312) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510338135) (lf 1144014369366736950) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672243) (lf 114358336749576) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1288081172555022350) (lf 1134999476013858856) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12685058221) (lf 109957605818398) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 138000521560072) (lf 7449927751) (lf 7449927751)) (node (lf 115457101795695841518534718) (lf 108861181181966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97318121824421) (lf 100066497658934) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453641) (lf 138549740404776) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314408036) (lf 91269867438118) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 1153049058962374692) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 127556637229126) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 783718697226534928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 8855392014166615818286) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 2097403) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 139648916504592) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 1144046255204073488) (lf 135802505322663) (lf 135802505322663)) (node (lf 827459) (lf 14227865684) (lf 827459) (lf 827459)) (node (lf 9372063017957968363734) (lf 1153012773467504652) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88255274414891845003001860) (lf 1080958479508570156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564849) (lf 117654187327518) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 698136016963354636) (lf 1908841) (lf 1908841)) (node (lf 17249067249) (lf 107762072190996) (lf 17249067249) (lf 17249067249))) (node (node (lf 3154485291) (lf 14227767331) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 7895990184446622285868) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 11812167736) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375405) (lf 114360350015526) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 1153049059096592422) (lf 548869)) (node (lf 11611234443) (lf 786499) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249747592) (lf 9371729710346070769708) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584177088541573222) (lf 138001998282822) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13356032135) (lf 3244397) (lf 127557308317776) (lf 13356032135)) (node (lf 132503030849705) (lf 954855485616750608) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672326) (lf 9150548926545760272430) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415221) (lf 140753058881640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 94560953065502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 783718697226534942) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892581) (lf 131955757547606) (lf 1892581) (lf 1892581)) (node (lf 9372058511608756486326) (lf 1098975075497836556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 1144008871808172067) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750240579760) (lf 136347495694366) (lf 140750240579760) (lf 140750240579760)) (node (lf 62129453998121) (lf 1130512367516958732) (lf 62129453998121) (lf 62129453998121)) (node (lf 1157564759124410608) (lf 7305649325995941199894) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1062963873080770640) (lf 1204363)) (node (lf 97318390292621) (lf 117660831187030) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040681615) (lf 116559775957036) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 1269816) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490004101) (lf 3449251) (lf 1153056760107286632) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 11677319184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007711) (lf 12080382004) (lf 1007711) (lf 1007711)) (node (lf 139104933028053) (lf 792716006916276232) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 10939531294) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1080958476085461022) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 1135023662652194900) (lf 7315726437) (lf 7315726437)) (node (lf 140754200477928) (lf 7305586271203111387150) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88859811120685952352403462) (lf 95668451147822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 9297933724652820332584) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 1130511268139532302) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 140753864360052) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 138551552344160) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948553) (lf 9150666019036560490540) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 1130537660042870852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322573461) (lf 12214255632) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 131953610063926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511283) (lf 1071953477465128968) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1237129) (lf 11274616867) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 1080962874132037662) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1144052852273938528) (lf 15906676901) (lf 15906676901)) (node (lf 141304224653533) (lf 11812323342) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 22542605918217) (lf 1080962877555081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 8855256902879259574312) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1130537656955863062) (lf 16040960235) (lf 16040960235)) (node (lf 3277079) (lf 1098975077108449316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 108864805060676) (lf 4764803079)) (node (lf 131403519221903) (lf 94560953024528) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879316) (lf 109962840309806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8892402629997261095088) (lf 15570526312) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11745222795) (lf 10939531280) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 16912449552) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 131954818023496) (lf 8523603999) (lf 8523603999)) (node (lf 140204444672183) (lf 6124958620587021942796) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 319523) (lf 783720904101576748) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 14227767326) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 936833943771676680) (lf 16040927463) (lf 16040927463)) (node (lf 140204310388959) (lf 1153035863346249742) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 128104447402121) (lf 1116999922186387510) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 1080956277062631464) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091621) (lf 11141341222) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162407) (lf 11812519974) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 127555160834104) (lf 286739)) (node (lf 15771984011) (lf 16644595832) (lf 15771984011) (lf 15771984011)) (node (lf 1663115) (lf 9297969755648862617644) (lf 1663115) (lf 1663115)) (node (lf 132507192090799) (lf 2056368) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 40133315338247) (lf 3309935) (lf 17181573200) (lf 40133315338247)) (node (lf 16174686381) (lf 1134999473395925008) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 1144009971320225838) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329300533) (lf 1130538762775740532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3556941829) (lf 107214061027358) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136297) (lf 92365419511838) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 16107044960) (lf 1876131) (lf 1876131)) (node (lf 66528440295481) (lf 1044912086343680012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125906229436549) (lf 810743601377476654) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 1135039055815114782) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 16845471756) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3219847) (lf 1153012774138593302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3227973) (lf 15973351534) (lf 1597587)) (node (lf 130303739125901) (lf 1144031961552699459) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978771065159878) (lf 136350985551916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129856946281) (lf 138004547862584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (node (lf 29140480991253) (lf 1116988373152940048) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 963869282746941492) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 90169080578056) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836371463) (lf 136350381572126) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 819750793317302302) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 1080981565830070358) (lf 7852630117) (lf 7852630117)) (node (lf 1007731) (lf 792723703900438542) (lf 1007731) (lf 1007731))) (node (node (lf 100616656707719) (lf 1116988376039227438) (lf 100616656707719) (lf 100616656707719)) (node (lf 954873085387358340) (lf 7379481348182792060968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803273) (lf 1130531059349127182) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244303) (lf 9076689879462610255894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 1098987168514752568) (lf 13221568645)) (node (lf 61026049777679) (lf 1117024662070427760) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 9372080991117006307372) (lf 5839151123) (lf 5839151123)) (node (lf 132507191877809) (lf 1130531063107223622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11543879818) (lf 94560953065488) (lf 11543879818) (lf 11543879818)) (node (lf 134702322458773) (lf 1135007169977434128) (lf 134702322458773) (lf 134702322458773)) (node (lf 794717) (lf 963870382258569270) (lf 794717) (lf 794717)) (node (lf 69826975260759) (lf 9127264264) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269899) (lf 107213658783784) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 12214255646) (lf 8389107765) (lf 8389107765)) (node (lf 9003074085041038983332) (lf 698136016694919176) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445872513899808129212) (lf 1107982274886811662) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112241161) (lf 1144021519816441908) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 9298059825442386935848) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 138000521789476) (lf 16040943787) (lf 16040943787)) (node (lf 3440925) (lf 140748494667812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 127556503011396) (lf 2617434119)) (node (lf 105015105872015) (lf 109955994861584) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 15973179502) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 131954482479120) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1135023662652096528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401457348688) (lf 9298122893429356281928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310421719) (lf 1153003977374351372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 16643981342) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1044920334828765192) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099197104318) (lf 17181032462) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128104984289417) (lf 1144021519950659638) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9150666016837537234984) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399416036) (lf 1130533259983028262) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326247) (lf 140749300875302) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 17181311032) (lf 1138821)) (node (lf 59926403964941) (lf 17046986878) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966988999) (lf 819749696624312364) (lf 14966988999) (lf 14966988999)) (node (lf 17114734831) (lf 138004682637422) (lf 17114734831) (lf 17114734831))) (node (node (lf 9740205138888510980100) (lf 3506547) (lf 1153055658985029712) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 11543085072) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 9372062977818008420398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434528969722038816768052) (lf 1152998479547695112) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12147925139) (lf 100059182293022) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262908968) (lf 1144006672784883742) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1892515) (lf 136355548954736) (lf 1892515) (lf 1892515)) (node (lf 1693419988130267192) (lf 1153035863212032012) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8412526037914533249156) (lf 878301994572759086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1144052852273938462) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 1130538755796418572) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 11812388886) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1108013063494090856) (lf 1409359877)) (node (lf 103915460010125) (lf 131948912312387) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065127054) (lf 9371900847131911159852) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577312605488510992464) (lf 17181925432) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 900818886352863248) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1135006070466150452) (lf 1827019) (lf 1827019)) (node (lf 134705544077493) (lf 7305658325498614562824) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 139648916504606) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 95663954444318) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 9150666042126304673878) (lf 7852564517) (lf 7852564517)) (node (lf 2056427) (lf 792724803412082702) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 1144009973803499566) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 16845537300) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457297) (lf 17181098006) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 15838576696) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1144046259834699888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 100067235512366) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347153) (lf 140754334302278) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 17043571204107) (lf 107214463729680) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098977826827436180) (lf 1080973869248479248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353237) (lf 1080963973644025910) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 1153029265873731592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 156136825651212) (lf 1080971124227833896) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548469) (lf 1116992771199516702) (lf 1548469) (lf 1548469)) (node (lf 7047274567) (lf 747682759421771784) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902529086) (lf 1044913185855307790) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57728185999369) (lf 954863182198366262) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 11275075624) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930661) (lf 140754334023716) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359007) (lf 127554355527716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 17181474884) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 136347495153680) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269653364884) (lf 138550143057966) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 16846340214) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080250851340) (lf 138549404860432) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 138546787385360) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818512) (lf 1144024264971386952) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310323383) (lf 792724803277864972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 94564442800163) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1080980466318344222) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1130538755527983112) (lf 16577781927) (lf 16577781927)) (node (lf 17249067261) (lf 747678905762365460) (lf 17249067261) (lf 17249067261))) (node (node (lf 1044931881915957384) (lf 1135017070347386952) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 6715398563727063498796) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 140748629696550) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3244331) (lf 107763280150566) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 13288996934) (lf 1138823)) (node (lf 11068532857727317475340) (lf 1144030864524427348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966988943) (lf 9371765739143089799212) (lf 14966988943) (lf 14966988943)) (node (lf 140203773485231) (lf 17181925552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9740205152083120300036) (lf 3342711) (lf 17181818990) (lf 9740205152083120300036)) (node (lf 16308936883) (lf 1144008871808172048) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 9297978767246163886132) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 8559928836122088685576) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 548894) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 11543085086) (lf 499755) (lf 499755)) (node (lf 1990851) (lf 139654620758136) (lf 1990851) (lf 1990851)) (node (lf 141303956283625) (lf 1153051256375050252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 30239724199943) (lf 954858784151683107) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953868501719538221060) (lf 7822194198753371848744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835915945) (lf 96767426281486) (lf 136904835915945) (lf 136904835915945)) (node (lf 3514795) (lf 140749300744214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 1099009162774216814) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 136352529055840) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 1080958476085887020) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 16845930564) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3020005387) (lf 3408255) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 1116991671687872528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056403) (lf 9372080995515052818484) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 96766150508552) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782145171) (lf 878297596123529256) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 819754091852234782) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 1135039055815114848) (lf 15638241477) (lf 15638241477)) (node (lf 14020088513050675216444) (lf 96766553161742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322021408760414342) (lf 12080930868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 98967321215016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579047833768) (lf 1130511268676403222) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195157) (lf 1153012775078117412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1071984262045827128) (lf 1105927)) (node (lf 131403519221931) (lf 1144050657881211000) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135158293) (lf 8855256906177794457646) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419314353) (lf 1130534362313244752) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 25840603750407) (lf 1335312) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796951) (lf 14362001424) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523620447) (lf 9298239977124063477814) (lf 8523620447) (lf 8523620447)) (node (lf 136905775538391) (lf 1153035862943596552) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1288081174635470870) (lf 1135014319756378152) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 16980091061) (lf 1080973869248479262) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 85221278416904) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953199) (lf 8560181040999756775438) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 92919941079177) (lf 100062001127478) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 139649252048936) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749317144620) (lf 137999849816102) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490079) (lf 9076897052742051069988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 130855172161606) (lf 11208351879)) (node (lf 97318524526761) (lf 810740295393411088) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1130533264412213352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 139646432993296) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1135043453861691408) (lf 135801968320663) (lf 135801968320663)) (node (lf 942183) (lf 131955623329876) (lf 942183) (lf 942183)) (node (lf 9372063017957968363702) (lf 96766418944012) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413531813) (lf 1116987273641295907) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 1080981565829988382) (lf 2105535) (lf 2105535)) (node (lf 66528037642343) (lf 1130481581190922252) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304224751857) (lf 108861583835156) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 3154468875) (lf 14228414548) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747652) (lf 783720899605282860) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574823) (lf 16845766712) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p37085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9be7038e0300be3cec0a08027020a03ac1379020811f002c046808f00ce3694131842102de04f483f841e9e7702d413480ea9b4b002c033901e8017002c07980651b4a3ff2704c2a3069136960058f3a81730e541f9856b07a1003614d83028017369417a82fb05fe02e40068e0901e6023403081431eca15e40b7805f04c606f407581e503ba053c05a800b1e534144843870f2119002e0058e251b5b0e041a4400b801600047c08fd5210e0ad4296831502fa369e89a88189b4b02e400680f300c2017c893910c817300340799022801b15e4030805f0836003405c910d072a017c09e83d107da3d6a05cc00d209e018402f8f4105ea106c2bc8395027a0f441f68da71b4a3d4a006d04f083615e40b7839500be3ca41e8841107e6003488681bd05fe07741cd80bb00c2022c02f8143026a3db402e8f270062053c05c8207070a44ca006c57900be0e5479483d107e61064827841b1e820bd417f808d011e01847b68f271b5a00347b54dad9b5a36bc7a9c38104c13d062bc805f209e05bc89c4f29a09e02ec02f8f29027a4432794c3c1027a4492793cf690e1e3d523b8c7330ee1206e446881a9c130b6c079808d011e018c032806700c2017c00580011c123ca47d38f271f263e2c131816f038206e428385110aa215dc2b681dd1f5e3eac7c38fa10a5a1c3c2c8887b0f1e1f940bd8213043244fc7d64f2985b6018c032806100be1f0c7ca8f8d1e5244323e1c06300c21f0a704c0f300ce3d04704907a876b0e4c1da4e099e8201940338e091ff13cce1c9816d00b600c2165c2c505960d22704cf411c120b6c046808f00ce018402f800b000205bc89881c10372141c28885510aee15b420f8f431ec63d7c0ee8f331ea614b4387859110f61e3c3f2817b042608647b0913f8cb617ca20fc16f00be07042bb80eb083e005c01381410926114483385150a0e0ed2898cf411eba019c7a08263203d40861a4838320413d0616d80f300ca018402f8f41221a3ff416d91309e8301940798f411e763ff289ec54507693cee03280611e753d0607980611e823d9413190228f7f22b43df513b8822105c246c48d098d3d067048f4105b6017c0b7857922730a140df513787821122899c72709f13d0616d805f02de15e40df839500c2022c20d8f4107da112489781f90cba3d42897c54d00b60ec2418c85d1061382670482db225e03cc033907b01e6019402f910d1ff944be16d8e09011a023c032806700be44bc8998f5d01d600a4210907f21030e147fd507f80be07042bb856d20fa420483f5135915a1f92840d04d21021c3c0064f5d80ce01847ae513380ca018402f9131a21a3cee20d8f3aa25f0194033806100be407c886841b1e6d44ae33987029e57040c1a447c388363caa3cbc7970f85449e1318f64a24b050c1cd806500c2022c02f841108363cec1ca816f04b615e40df83d103ba04dc02e80312223053c05c426184c2096c1a4504f80c2106c7a3501d88a20502794cf2904c63e32704d04f01e6023405d80c300c2019c031911106e60e6c16d80650116017c80e8359040a08f40b68e09040a0d6411e816d06e6449489084491fc610140f0912aa03b2c7c8938c2a9c13382c7048f45203a3e547f2834901ce0e542bc8105037e44b60c08030a243106c890512b837e15b42bc84048faf13542678c42823f047c3eb51298bf609e2888c28122220a145d1912782b6133c27087a0a24b0dcc1ac90dd0cae0e1a3d0c7d70f42448e42f84f4a243106413c511f8e6607042b985770ee144762bb81bea23705bc0e051198cf6148a88bc20504fe09e208fc8bd10bd046608c811f0061413e02f8067011e023407980c306ce0d94599836706d20d8c16d80bb22222dcc39984ed221e18a43bb877b07061dc458f820521ba09e413a823d02de15dc2a381bf21ae445c1a4867b16b62dbc5b88b430e061aec345830d0782413a88bce090836380a88ac20504f1444e87f84f4a2230a041428b04a21f1ccc27686290edd44360b78579038100362a9800ca21714ac298863c8f8322343e04887913a221a884c6730d71441e398874ea20b22b441651038af206fa428c8bd10a144063dc88608fff22cc3ff50ffa17a218242ac86910a9214e3cd8852a1fb0a141c350fb86b2437287cc80f114e1f3a87bc5b50e4d1dae399876a801b0034000852b0742164487ac82d115a21ea879c68b069e1cfa878c1771f8943be40788a7116943b610282748b83060c11f45bf8b7e141c2e050eb847a0d240ba8295057943a685888b6a1cf02ec2e990dca1cb15bc37f4893916217643cc88910c791e763ce8892a19f0d4486750e3a16e22ba870d0bd0f9b0d343e650df82e205cc1a450dd840a090a86dc32f04e9431e39590c6a1b31e8440882f08f9b1cac26a868b0e7d1ee645987cc8f3f1e7c3dc50d782fe0d7411e50d5872e0e6426350d38896122a85fd0bf0c7943462ec8220a19f13542ec8740a19b0a6c865c20506ba0d22864c4d502a9431e26a873ea18b1f8c436c8ab0fcd1e2e3c5886d0a09430e3ad88c3101322544044805917a2012860c45108ed42fe44890bd916622c285dc8bd0fad42e646287df90d21f7a85bc8bd117542d61968302a1670d7411f50b18f3e1f4a857c0c302ae03dc856c7cd11661ed227ccc2f01862b9227bc4f9093e13da855c40d085d) (ReplayFast.packedGroup 6 0x1cc7f1452d83a614b23c7c3930f1d214e3998852a27b0e4c89e4da58ada369279dc07f1e75041e0a681068cff1cd433f421182e208423b4c7330ed11db6399876c8edf1ccc3b741bd82de06f20ddc16f037506660b68198832f05b40cb419382da064a0cac16d032906e60b781b8875f0e4c1d745d18e6e17423a6c7310e991d2e398874a87a30e541e842a782e60a9a22dc39908b506460b681908ea31cc43a850c786aa431a1d8c39307610eb61c983ac85ff020c17f4dad89da36b27a9c5751ea5461e03f91869ed30de47b4510d810e4432897c393225d470e19e8337060522ee018851503791eb63d6882a834b15640b388bb034947061638348848f01e40b781e304c606f2120c241065e091a8dfc4af086946f6317858aa37715148c650cd86ee43323e9c7d3065221a441147ef904e1fba8c8c1cd23210e8602083a0a35f15bc8d751b98ade171c291511d839a1c3c04e88bb9176164217fc16f05fe44728dbc4bd0939212e459884aa36b009c092446fa2de1bf2235c46f08d50e8e1c583a2a367059c0d2519182ce15648c851b186be0d228d7c75f0df90706041816f05fe07028d6c557077546ae0738030a35302cc26351698aae45a28d3c5c9098d469687a91449b5b18a46d651a38fde14144138876a34310ac2634f53872a021424883d090df07bc43748ad827a0c1a44fc4df1ea5003e2ad800e910b0dc4182486f8c9216ea21bc8ad110910ce21984b7086d20760e587e785c61f9c04e47ad91561eb23e4c4ed21a91b6e45e881d0651003e2e186db1136227c456882710de1f24282800f0265467e33986fca33b14ec2e3863f0be5466e27d83baa3330b848ba510382de440a23ec6ed060d11e623c84ad08f9465e376849887670e4c1d95195897a12dc249482d867a09ca2b1c82d115a01cc2b1519380a204928c8c2e10349463e25e8492a31b0e4c02a83b08c130924304409d82ce02728c5c5c30bbd462629f85b8a30f098c20f51858a2a145c0185171a2e220e241ac4e9098d1e8e7f187a31069460e2ae83baa3030144065517f8dba148a447c4ed0ee11e9e0f286550b710bf617b82fd0691181e3d3888f0c0d45f6456886f0a0906fe0b781bea04315ac1f7853f0b79223e42e888e8ac720dc7f1409f82ce019404ec5632041000604e8001013d45ee8b185eea2f31ee43ec5177841a0d228bac1670aca06928b9c265083d220e44187ee8937126c04d47a391561e8c04d517190ba1fb2850c56f0ebe42848b7c5190c5545b62938590a2d716448b4c3bb22cf3e3443c51658be2458e28c86b889371ea4413883b07750ee61c683b88933126425a849aa2c3114424b515f8ce61524291400380c604cc001809aa2bb00ec04d515b80a24202441c827110616328acc561090a0ef28abd14500ce220404d830990ba1e9a183c307066a0c228aac049226114b60b2852ca2a71ae414f85f8a2a3059c17181cd034a22ec2c947af913a1eba3e3c1670396068c7d3809a85b322343e34123830a048c16bc2d9065a0b5a8a7c72d09be0dbc3ac914da172057a8a5c4e90782124a881c0872205443e1bd910ea29312c425583790ed91b0e37387c28d7b05b402981908bf31b0c28586bc8beb17e428485f4900322544005147886e10bc05b80eaa28b155c2c851438a9a0662235c46b098d450633986baa27f19cc2a486baa2730ddc180508ba116421a89ac50721871424315417b84ae1cb4861403f82ca00fc10c817aa117422c3889050a26702c4075513181620332382c6730d7d1c0638085130e09229619488a5115d449e0b781c18aee07027b0c3731ec1231e4638825865220a441251259182204e4538812a14315bc3af86fea11b08fc123820701951d963b283730c55420605880caa0ff053c065445388a619fa44cc8ad1131380e701902aa0b705c41038030a09f1d7c315502185c606927fec0230a453f8e2b283bb871a0eea7d8d0a10e22416a7d7c38d00e60ef27d6c29b06913eae0b785730a453e9e43687a2957701d47b547e58fca2b043448aba8fcb1a2c3468aee8f4b1f9445687a4917721b443c4849917622f44244fa1840a09ca426c8a710993e5631480eb086119e629187350cf2131a458c5670b71229645e881c8f3322c43cc886109e51e6e3cd88a49f270e2c1d04f8d915620d27c3c16502f51cee395873a8e7b1cac1a7873c8ceb1cd433a4f6d871614ac1f083a08ceb19d4263452d856a14b4021817c8fcf0c543f388ab102d3dae10280b501d5034e35a874c819f033c00b80d29ed31ccc27586f90ed93d961ba87330dba1dec3b64f638d621a7c2914f61840a0a0413c485386ea1dba245c48b10a61f6a7afc40d0e6e13b430e876f066e17423a7c7310e9a1d3c33985430a453d7614486648f1f01641d7478d80261e3c3c64f558e661b743b684b50cfd3d4e27a875b1e8342dc42f4e03a01a1c3c8184dad86f61dc26d2c54103c216ea047c52d02f5002e0058063011e019c7d447c386f21daa047c00b01e6018c0478fb088db0c1424b829b08a20492047c7c3001703cc033800b20f6002c0328067011e42047f1446988d211b4263426f8f420572047c00b1eba002c033805f1e76023c137826301d6009c0a7814105f60bd47268dac883f05bc2b681e5037909be033800b1c0e380c047805f1e7609bc17d82f52041)) (q (ReplayFast.packedGroup 6 0x1a449285297835600c21e7c3cf08654a56354874c909b213423341b3836644e2949c5e90bc6148a939c4e324e54a4634090c6a0bf161482f528f9172491a237c301060604f4237505f85b606741878ff3248a417a946c34f0d221cfa424c44b0d92119c4248758a47313941b786c92472491a945c6030eb54a260bf81f0a50f0a6c16a52858b0a403a941c4e7247d4a060cd82eea4a30d3c928873ea4ff0d9c27281310d9a058c178927d90261f6a93dc549076149e60dd910d0c4610ca922c57303751c4e3658759248a1c4a93bd0b70eb549d60e38fe8909f1f5442752738d921d62938c24324df08f485fc547032d1cee85f873aa4db0d5426a85d30e8149ae0bf926724d31d1411f526782fe0b4a932c451092944963658297033a1d6489282eea4c70f2c29152618d020b5292fc19d05dd4976187900ea4b701fc018481584b2202440a5259852e06743fd880904a5495e1b6836f166149561b7875921720582929c0bb02ea08f23c9c7930a09494687782bea49f22fc85e8828a49b0cf411f524b866e08fa924c4d10d121cfa923c689218d438e871873ea48b1e6c460524386e609e2920c6d70eb148fe1b4923d8d961d6291dc2970db548e68718758a46f15b40dd485590aa231291ac54b032548ce11e82090bdd48c602c90aea45f150c35d922d8a3217ba915c1270d8a0c127c5c1a904e53ade2a081929d531edc3ee4ea59f163aa403980711d493aa67c58eb700de3aa27c5c06300ca019c7c552298a82489e0268194a2b30fdc8ac4da782fa0adc6d352218a7a48828d8c6bf0d720a6c8d8410382060a9a8ebc07f23ad0006000809aa44b201c12b522390121fea910c5670c8a1c7c2dc46478c8e16ea1d1c46107450b2e00b80b50596065a44ec07f1139487e0298194a43b00540cb521b8692486633b82a6a42f206c18a5215837a43340df521380ae152c1678196875f01541d752118a9a016c1da45cf8b9e0842005c143060900060058000a41f0fb489751eb83c247aa900c53f2401468621291a082fb0adc0be520d8a7a1c7c2db4fa78abe00d40768fa682fb14dc0be520b87b20eea904c66107f216ea903c12105a948162b585baa4070a6c1824da79b4e0c523e3c2490f8d3e9e12780991f4e068a900c3ef076147fe2bc81bc8f571e24063c7ab018d47f603782e1236547ee1eb807122d547e62a58196a3ef0a6c1bb8304a3eb12ac24b51f386ba4372860c121218147c609b8106a3df15040ca51ed88a220d218cc2b50a5a369c18c51718ace45c28f5c56d0a8247a60df81bd032e43340ca51e78a9a065a8f2c3370485478e33085baa3c315340ca51df846606528eec04d0321476e2748492a3b301ec1fb80aaa34b14ac8d28534a3af09c42b9911a913b09c444e5151a2a214d222cc4590cf6041a8eac85f09e5038605680e0a3a70dc41c348438082210a8abc8010ff52116279881f10c1210e2228845108644147c69156a3a30a6c16851cf8aee06f2072c20d0a45038e25a84bd08690026072800901c5473625d84c50861472e23883b4a2d7155c295916aa39314442f751c78ace14ec31f85b8a38b192445851af8a7a15a438d85b8a3370de41a451918a4e18d42c54fe380de46423d6c6730e3246ba1cfc8791f1a3f8a070c0e10f5a0e7a8ccc5290e22164229ac0411ed90e8e29a83a28b2b165407050f385c243ca8c1c0b3019545c632285b6a2bf079c03c80aa95e715a438d919e91572b2c0988af28f5f22ac7e045958f5e1e422c9c1e300f2229a27dc59509f6164a43ac70f10e9456603d8894967f2cfc187830b16912cfe5ab8311167d455e8cd8f92a2a343d488e511fa176057a88ec52b0b1d43ce7f190d1a2e2450a85ad0b5070d433e39486730e4d1fbe3f78fe2a15f15141d848bd807a1e32459c4b5097a10c241dc40f00611fbe41d87ef034522ae7e281cd1f71229e132889d8ae606f2446c4ab11191f063e08012912f15e41e848958ad60f42446c4af086121de26784f290eb15648a847c780ca1f1a439c3df22ad21c61a890ae87430e2c1d0486f8ab24472237c56f08dd2076032881c90d305bc88f486786a6434242ec56710dd1e9e29d87a690b70e4c8af4859871a45620b2c0732331023e0b2808e81a71cc406947438e561d0a0bcc16502f105f60b2817c873b0e2c1ce439f87160e7a1d2c38b0749069e0b381a6877b0e341de41a382ce068a3abc72d0ead1d76396875c8eb31cb43ac47558e5a1d52423c72b219d20a639590f28e7f1cac39f43bf871a0efa3a0c72b0e811d6e396875a8fc320a43f047d590521f523ddc8290f75209e43488668f27209c3c947a9904e1ea2406c85d10191e5642e87949073217441c47b190ba1ec241ec89510791fce44a87f28f6f22543db480f914e203a40fc8b3103d1fe645987f8895322f42544811917a204214cc88d0531102e44e840a8fef22743fb4841913a211a3c4c8ab0f1119c644b86708a0b21dc282483f90ea1412411c8730a092086438850489532164254481f90b612a2205c83f08152036420840a8653208c19447fb90420ca23fcc81f06510a66406829884071fe410147f78fee080a3c9c7fb0405004e3c980128f231e4400947898f12004a3cac795002545963a2854322c945d60369182a28701cc8ba453382da450a229c73508a500fe299803e9fc7) (q (ReplayFast.packedGroup 6 0x154c8de520b80ce482a957c379255d4b4622b92d0a4cf0d74933520980a2460a397c53f241119c63978670853305ac14c420382d2080a3fbc1690fed102e1c7840a901b0e3c406535d89ce4dba920c36924814d561af935ca6770d549aa46e389da1b8a946c07b267538ae2b78e2aa0b3134494643a3808a0e8a3d3c56d0f4d216603888589f633ec4385870f20b1472e2a491caa65f0e5499751e180b64782914c1ed2451225e04388968a67016c29951b986ea214c8dc876ca6e30dbc85d90b709ce4dbc0af86c5024e125a8ddd12f237608f29b7c36f0eb149861aa84d50f7242f40aa9261218d447e3408719218e0c144578127223d4db61af81210d6a0b529b5c1a9227149062719240a6d3134c96c536789ce42ec85b815f05ca1d629b2c29d24b54d8e3be88529b1f137443b4d8d9b1e3634263448b8916057a754c1611d5203e23e0c0ad007a1f0286dc28921b60e1a9b0c4e10e5a13d444f885f0bf642ec7b080d502c14d7e2798f410eb13e2e1bb8f8aa6bb1aa43a5535b867a0cb40bf823ea4b709d413c80b124b54d661ae924d05a54d5e1ae817f249a499a9aac4d502ad1b8e31186e30ed14d4e2a08244a6a3055c9a7c7d511721d029a6c07f224d4d2e26784f4a693187429153478f4205829a2c69d0a4545fe371917ea6870b74128534180f2078c05552a9809a07a4954533d8a864c4a99dc3f52661472e02c91caa37b149c8de433f86620cfc29185b90d3a0b528bdc54322f54cb617081a4a6371a9c3a6517380fa0502889c07508611fbe03987ee8a73011c29c8f869ffb020498d4e6f80fe03aa735c0251ff91fbe2b287ee9ccf14ac7c94e2b8b8e1d7c320862a9c4f444c3a04d6b9ad638326f3ce1103ae37ea6eacdd9039637ea6e6c0531bcd35ae7358d6b1baa37346eecdd31aa937366ea81c32552015c6e6853b046a19546ee8deb8a2217ca6eec53b046a064c32a85b90d5217d26eacdd5038639bc2b688a704ca0094041932d0375375625d85fb03864cec6b784c51baa0fce1f984349bab35bc26284bb0bf610e205cc4c5097602e421a4dd180b64aa26e6cdd303860cc419f8d5505aa08d475b4d6b9ad639aa6b7c07f22e5357e6af8dd51c55357e6af933d1add35ae6e98d6b1cce075c7134d579ba235bc6ab81cd1abd35566e68d551aae07146af4dd19bd64d026e6cdd103a2072c6e64dd19bba071c6e84e2b9c5607546e84dd583ae37529a0ce2b039e37726f5c1d7039637aa99ec1d303ae35526eacd6f03a2375299dc6550ada4caa8b9c14f04c603aa6f3c547047606526e9d33d1c4e4d041fb8dd31c1a01e48b94dd38386379c0e28e0d2676374a9a0c1c3268202ac03a807b1c1a14ec26284bb10bb217421c534183864d0c9a08e26a687383432a853b0ada029c2dd5341809a374c0e28de6a67b399c99e8e0ca67f0ffc055533d83864cec6e981d31c4d4cee02692a8a673195429d85f2a64f05340a79326a66f05340a7851b0a3a00c2954c23525514cd62a0866103d616ea999c3430662053c06580cf00a608fa8b9c4c50976461c8b98438a6630124055532f829a053c0b7808700614c7606a8430973b2e745425305829a053c98e4b9d81862e728ffc4e702c136a602b93049b13149c0e7858e9afb13546b3c3550e81353e04391fe9a97353c6a580ed01de359a6a5cd4b01e236226a7cd4f1afa03cc6d447c18f820452996c5c706720cfc29d91c71f561b84182532b8a7616ea994c6e509254c9e286850f00614c962a2804f07f60ec2991c395085d4c863768304a63f1dcc3a6531d82da0134018531b86860ce40a780eb085a09d292ac4e724a94c667a9814aa62f04f40a553158ad610e297cc05725f1000601a8000a627171c7d5531187260e54202530f83a2026a986c1cb013546160a6814f23094c2e28885f6a5bf138496f53098ada06f2983c39508714c160a6814f032a05b4286803081a7135c1af80d2a60706a40fb53018242052a97fc399072a125297ec5450a8611ca2e6c7370b9a131a97dc17102de09ca40fc4df0e5a133c40f52f9859e4b5297bc20b04f14bd62f385e10a454bce35086b30a454bc626f923d1e8213ca977c287035244e40fb833d0c8a09d2976c4cf25b148f61b4923ca5d7133c96c910109e54ba626792e7a5b24b9688084f4a5c713dc07b87bb8f7621aa970c4bd096e125a96fc1610447047c279421f84460c7c10f52dda16e42ec1b792ad02c217ec06a8438a36f13a48db8438a5b7114427483c1229612548a7c6c5024e453a96cc3510186055a96bc3e307c23b92836d06d1dae0f9c83c503b8c0640ea96ac54b03314b4e314827684f71b94275876c84ef09ec19b8276a5a313a4967c137092d4b363728daca59706a418352c38c324b0a964c6c506054abe37c92aea58f06a4962d1c304e94b0e1bd876ea58342f492352bf8aee06ea95ec4cd10514aee22b8106a57305dc18885851f994ade1ad9106a56b01fc0dc52b3a20610ca426c84d11694ac630192aca55f04f418252ad86de139c3ad52ab901e0af2888c40f22214aa62a38194a4c30424930516f8a2645ba463c72d0d960a5c4638758a54f19ec081512981aa44a2952c4ed10a54a8e2a38192a5431cb43958cf8a53f1f7c405529d833a0942877d0ef05794a6e3018756a533064c2a585470ea148f626f923ca4a3) (ReplayFast.packedGroup 6 0x3d2c7c68601077d52ae646911b01b652aaa7ec17f06ba53f40a480a905ae0b4429e920d23924d6aa7ec17f148e290c1ae81f30292029416b82d1067a0a7c14e935b21ae4cf492d94f11c0553ee5c4817f05160d741c38335066e0dd41b982d121ae351c646810901764ecc3ec81210f72349c2698152a9f33c0c76180ed1e8d53de3dc8152a9eb07e438f926705ae0a7c14e805129de496aa79c1f903e653c603c9126a9df05fc2d5859f0e3e148c2e39358a9db180c9d994eba1724ab2a57c37b295d53a6271928aa61b17a498654e7867a0b42a72c8b30929538e95f910d0372020c24c54e19d62072477253818536510c86687352701537e1bb820506ba05fc0d4823f21da18fc0f954dda7662e22080c29d02020b42a39d47319b5536e37c8770a8e32fa4a388bc4a9b320043ee54d784fa077413c54d5964a4ecc5ff54c399164ecc5c342ef902242dc9ae94c305dd534e96c8c2aa9a303548ff54cf83be052aa66cb2526d22dd2a65c603248a4042a64c5eb0efe4d52a63c7b902a953168bc93b2a5371b2c94d54c3966e067458754c1888e10229c0c29b219a0ddc39b9380a97f13a444b53878ba64e1aa5ec6af27ed52ee35794b982420b5aa5bd3691a4d52d62b78706a68b50c49a282d6a6ff0d749bf82d0a9674e947fa54b1a33a1ca2a57c6250c3e4f3aa56c7730dce45243a654ab80fe3cfaa54c6ad030e0b5aa53c109024205542698d26879f189c01891ab079d4f1661c84e527895296168834902ea07ec10d54a3841a4f4aa50d3cb0929527e3628770a93b103430e85d0a937036c7a854998aea10e2a4bc3c1080152567ac92b51fe9524e85d80db29230b9c2538160a91f1f64a05548d99162e1ca058d30a847508c5da548ba1aa1d3aa44c6c505dd521e0c282d0a90b061416b5483821204840aa815109a6030c61a4ccd982e4da46665481987e4da4691547f98f60674666547d8e8a0b5aa3dc7330e62351aa3cc617285d51de8878d46a8eb0474168547397d606746465471a5062c3aa37d12f08f151b663480db16b951ae5da80db161d51a63628722a8cf518c5925465a70a3502a31d385170951862da8728a8bf4e1466b545d828e4c0aa20d441182d0f2609d83c909314d9619a833d26c9516e219910304f951668a6935ca8af4d74915815ea8ab1f640ad54538b621992a28c21b289f05d416b544d8dca1db2a25c17327a151265e29367161d44a6956912923fd4d4605d9350a88f42f43dc84d526761d0405d85d323e54fb69f68c88a88b1cdc1048348a8870d740c586ad05a50b9e85d880505ce1b6aa20cc4125062c929d9c4e7276550fe06d8b8aa87b01d4055543b8dce4f92a1ccb8510ce2c92a1bc80904b14fc69f88c88a86b052416b543386ba0d24168818920b550c60c586ad05ad50be276876ea85b1de4361542ba7122c92a14d38917fd509e9c48c16a84b05fc0f95423961e502c5f25421852a1b6aa0fc36b02c146ae07491aaa83b053414e90caa8370b44a0cc681282f042426a835528120552a0ac80b0fbe056aa09c251064e0bcaa08c42d08420ffa9ced39d22fd503e0c4811d05ad3ece7ff8fb305c2414aa06cf3f256a3f82a05c0db06d64e5293cd2b524f1502687490c6a80f20043e85405a28e028c2035403900e1ee48645401848a196411e53ffa4c21f629fec08303794fee35c82d4a7f30cf413a53f785ae478423c53f58ba2148a9f9c35d067a0b0c11e53f181b62e129f7d389187d4fb69c28bfea72f4e5c9f5c33d24c14e5e9cb8242a7d30a6c93053e783f60d229f2c4ed0ed94f8e69e938518814f1660b8c39278a2c929f0c33d065e0d0c07253df867a0cbc16953dd8a1e143419e832f04160b541698057022e00c29edc20d081a17d42e85307872e4c1a9ecc14305a94f5e9e4833d065e28e29eac29f0cfd28e616982d500ae065251aca351472148a7aac29f0d3a3d529cec6ad27394f4e20685d0a7a30a7401853cf86ba432c86f829f0a450b9e12882e702b54d3e1a984d5269e4e229cfc6f7273d4f3605d87b926754f2e25e842ea79309d49de8278a78f15d438153c58262057a9e1c33d053a09f40408030a7830dec39986f70de2039686f80e506914efe14a833d05de066c13e53bd80fe06fa9ddd38918554ee67b5913321ad44561bd9114a76f0a7c1a453b587260e541ff53b381b605829d8cc8b01b62e1a9d7c50b0a0e1c0a9d6c34921be08242915323872e4c8a9d5c08310d145d643c8f8d22e94ea62768768a74f02ec07d53a580f206e29d1c32704a54e863128522a73f1bc4291539d8e521c8c2d4917ea737431c084868108f14e662d982870ccd4e5e05d933aa72b13940b05393851a05fc9ad82d0a3bf014c8ef5391826213940af538f821211e29c6c18703f14e2e622938989aa4b629c3c2870c1e19929c2c84709aa43a496c538389aa1d029c0c5230dd606d4181537f867a09129bec68522f94dee0ba821e8dd71b843758522a6f310ec04580faa6ef18343098522a6eb1a04357874309a234a29b9c17f03f14dbe2748434a61b0d74141818b040a08fa30ac3c10931183e30786150a450b2e0a782ca8e270da4389484387aa210a44fc72d113d436e1b990da9b1315646c451a580ca4c328a8c3db23493e9e1f0915080d701ac7d3516b87ae45aa945c36d2515434e26e90d2a37b)))) (q (q (ReplayFast.packedGroup 6 0x5c0754f5586ce056c3ee87db1012204c12c94130bf6527a6fbc28b17ad333ea8d8c5c944b116c26342f3851e002c1c295271bee3d5413d946904f63d549fa8ccf04f63d541b282f3273a036c0988a25144e0d5427695230ede50c42fd9402a73b3d54493892909da548c3b6850928624e740a48b5d01263ae2a01c2590212500aa7ec5fb25490bce1b282f301b6056c3ee87db1012204c12c94130bf61b143b542f386ca3d54493892909da548c3b686c505e551a64d389a918ba321459b8367026213941aa952502bd4fd613d8f55033a333e4f089dd16a6333ca0583552a493e3e99d90ad01e937de6fb8f8f18ba323c59b90051f460b8482e4fa389ce0dbc7d1815f05c61f7c462935c9f1f54848024df79f1e049c0a3813b028650c46fb9521191e2cdc1b784e702be1f643ef90bd118a4a44a34935c9bef0d746fc8df71d7a541486f8233044a08d477e834901da03cc14f82c51e7a3ffc39180eb08421054374802b27e93e3ea94951f2a3654847c78ff51bee0b9480494fd2a0a5454161814aa9fb37dc6fc835d029253f41128349053e0b1438385690e5154a60a395289b3736746cd8348aa530d74a8f95211d7a37e4a828df70466089477e834901da0a748b98f3caa4f002c1458385051e253c4a683552a2e3d5413d94232a4b1f643dc90c9021250c4a91c4ed0dc64d243b75521833a546aa8fcc5d190a323c59b951d89ca0dbc92081312299546e66b8b5319ba54661b594ecaa2f2ed45f38bc5161e2fb41b294ecaa2b0d74a8a8349044a0b4ca828af3039a072c77255159af6072c6fc551386da49caa88ca4b144e0db4271947aaa1f142c2dc550d85860d22179c3552862510c084829521920bcc40887caa37319cc8dc550b837a15dca84c1470609541e084814aaa0b3fd475e81d11f7d53f67fa8fbf05ae074c38d9006a9df510c375547b8eb2498445f544d85361b9c18154378bf61dba9c0c56f22de1bfa93fc049047948860c585b8902b036c9d98603286e1f72405c0db06ce202c6a188150fba202412c85fb285d205606d940b02c234cc26d944c90170d9c187927f1a6613ac3b6876f0d8a17ec40a925e8017291c521835d24420a6c1b8800b070e53f440581b51cde1ccc1a387350e6e4e04291930d0f0d39be70690cc90170dc41c38b89191a0daca778b89191a036c40592550d8a1b24182813d1a65202e5c48c8d01b6367c1b5819b28f6351c1a481fb04a24abc4058d330fbe502a6cfc14f1cde367aa81cdfb1e7e3cec1a454fd86ba48841b8800b070e0a6c5c483032a0653f464655038d8a081487682730ebe035492a8d46a9fb488414d837106061b14180800b1712291c06d925528f604d409c8e0d2a010cfe6fd94fd1e7d002e910837105362e240058281051e323469f836b29da351c19f877b0dce1b0c18283030106229a19fcd43070a0cfaa80c35d069250cc08e905a867f2e241408c8d06d60a3c69f94ed1a8e51ec06d922106e20a6c005835d1ed234cca0587dd10120cfc0cd8e8784b209442fd81fb0ede12ec1a4433f97d634fc2c2829b148e290c1ae830306021bdc0a1813502720b44a19818b03123a1c99b833ea9fb0d24a0ac07d1ed548865c4800b148e290c1ae8cdb06ce5054a7a8373040a0e1c910877b0f0a351ca7594fd27923d8428385110aee06dc06a92550dae34cc07392d1006253fe0c485ef047d53f666d800b17120d9ca0a94f506e60d741c392210ef6351ca75910309ce17ec2b992ad037e231400f808300f21f7c0af81311a6613a424a814b097e1304865918127e553ae102827321da03542fd94eb23fd48861ae941500162e24a7a8373070e081466d8d432442351c3c386cb24aa53ee06a94af8c3609e2910ccdb17d6350c187835d06e60e1c1028a470efa34fc2c28dfb201e48849e4856d04e9488639994af2442471c0c59358a9eb336c1b38beb191a51cc06d94b3281a0c3ca77cd430ef61e146a394dfa9da34faa59cfef256a3d42a0acb8919b60d9c0058281051e323469f94ed1a8e0dd41c28b89191a036ca398cdb17d652541878d43282a52ae92292bf0ed550565c48c8d01b6291c5218f3d09da1db43b784210c3a3ffc9ce844119e94ee613c82730ae6445e03c81be82f352cc769400b8516291c521835d171205e41b883872772351c1b7800b1a7e445c3c3400ba772351c0bf835d02f20a6c168837105162e24a6f8c8d01b64954362800aa7730a2c0bc817f295607c40d481790536499c0bf828b148e0dc41ae8733295607e429e81f1035e066c5c48a43191a0dac06d93b91b3e51141a4939f03f60c141288127282952ae0bf835d05363d2e0a482d082f32e245238a4319b60d9ca7d81791a8e3d2c3c28d3f222f53b464683730516081486b817f2956445ca7a54ab82fe0d74102823f1c1a07cc87685ab0b3e171ca778735279d445e10290d7009205fc1ae823f035a052416893450b8e4d927a5cd471a861e1c365925501aa036c64683730c36445a0bccb8919b60d9ca7d817f0516070c5238a4306ba084c154873306ea1dec3be8d431a7e53f40f881f9033615b40bc8205283a08fc86b853b1c1a52bc865925b1ec20a5408e80d51b5a1b140a5812702b63d0e93e82f282f3336c646910d223652ac06d805f00fe020c7978f431e4a3a6c172813100723d3c0bc875f0fc6) (q (ReplayFast.packedGroup 6 0x81413987c5216e4ab45a9836924821d5c5be86c52a4f10b424c5525961e2f141b394eaa88f0d54a23552185360c02765cebf1d660b8c765551f9ed60d22a8dd4092675542e45c8742a91f032c11e44838d96323a179c14703e1017e179800b2392017c179848300153d1674d8ee901e63d12a3fc4ab095e10e241dc83b0871379e6d093e704a1359e5f3951917d9120e638835d070e508c241829b291e0c146b38577037a01fc0128d4f02de379ca85947f0b72545632e95118c8a10caa3fc35d28fd542e7a4950181b62daa7a4ce9b1e923cfa6b3c6c50536359ca358b0f0df249545f64de785360d74a7786ed0e3a51146b38d5b9bce356aa47c29b28460d740418143027a04d40de82d11ace14542b6818920b646147cd8348a8671f640af4f9b9aba37fc0eb8e128907353c0cd81bb248a4afc0dc92b50ada020c2418f9b19162ed462e830f202a1b348db8c849f371deca71951e8907120c7cd935101b64ec45a991b7061e2df436690149f372f14a358f25281a0b947a744838f0a1dec7cc951706ca4d4406d93f1171646dc3e2860316fa42dc7cd904109061d6aa11d3a500f20a6ca8553f59d363a540778ec0a7b31ae416953519d3650347a4c1d71e91017e1ae82f3070e017c753c17f03e23a9c0f951c982fe0d741aa91c924ce0b443408109218e43a486451c989aa0d5419e935b21ae174c9a84ea782fe0d74054814905a20b5c9ad871f0a7a19448e485b680bf002c02f829b06060c043628ea7166e26a44d3829b06ba04e40a1813505a249840c488bf00624d740a78c8f0e6650ca753c05f05e63a9c00553c79d663cdc0768ef69d0f3a1c6ff4ea785360c040a3830306ba0e1c09c8143027a04d416882d50f5a359c6ec8dff1fc24044127833e9bb3062c7438ea7278e376479b950101b624a29e3c1cb1d36093c7634ea7859603aa743cddb039635726b3d3ff284531a614d835d0e324f6202fc2f3001631a402f8c708f8b13541aa835d0f9622bc864933b25221d0408480bb05aa174c19e824280bf0d741c38d671d0e2f145a980db278e541c1ae83871f3233645a98bc500be01f43e28fe127ea052a3e2ccd9178a0d741c387c51d66075c0e88fe91f72062c4ed8cdd0efa13b4751c8b10b72277e2b4877093b70dac06d93b324aa1f6438695108f8b036c4ef89db06ba072c9fa8f8f1d4e3a8c05d80c1017a03f4121878d067a1f14930948f02653a1e743934917ae06747598fe11e6e075c0e8830f00fa3fa47dc8b871f12062c17292551fda35142b4877d0b71544685e90c69acf0d746b38bc516a6036c9e394e12a0f3cdc74d81cb1e7d53867b5913304854f1e26a835506d6036c2e98741115e22dc85d90b102b6432409395069f331e143bd951a9acf0d741c38e8717ae06747f0830f1a2131a6179835d070e051c6b3807500f6028c9e38c6918ba2ed47cc8c8b29430c3c8064f9998ba1e143bd8c892a3e161c24c871d201e3fa41708f989acf359c638549f9c5612626b3c2f306ba0e1c6b393c6a80b1b2c92a53c79d0e3d1c9a4d46b01b64ec45a98e9f833a0c3c7f04d6780160bcc075801701560d7455d9133047a062c12185d3016e03540a4808b070e3a1c6b38e9f238e0fdc328842f09da1e1a74fc0eb016e053c0158029004e0bcc74f873309da50cc14f93c70ee2188c9a453c79c56501474e93c69acf10ec07c84d50f6a42f46b34e9f8f0e111c3208e9d0e02380c6884e9d87823a66274842e9d0f1e143bd95172a423f9a6afd4e11d791dae27494a085e70a2c14782f302de1dac14d8e87070a527c1828577037a009403f80791abd37de74c8e9d03a63a7a6afc29b06ba357c6fb85b928ff062c29e82d29bef357c14d835d29de1c6ca2282d3046635e66bc8db29abf0a6c1ae8d5f288a53bca3f8df706924fc49d882250b0a3b9483081d11fb953be14d94ee9abf357c1198df71af335e40768d98a93f0e1414582f30ed63a1c14d8083083e06f40a3949e9baf38dc74481d31bad527e1ae814305a206241129185069251fe71b8e8903ae35ea7d9c57700fe06f2743c29b03360a3c1ae8bb517ce51ac587836b2a322fb439983851ed2508c3ee88091d0d1dae14582f31a9e0a3c0dd9245257e4e940dc92b50ada020c7d983850ed641968329403a36e547a832cdf72a364fc406d8b8b236e180c5be86d721513ecea8b83850ed537de7508f7103ae3d62179c28f0516002c1798df71f660e1414d830106060d7409c8135027a051c0a182d505a219cc0c58189044a41943998a3d1aae0d22832c6fd0a2a4614a8095151c6d3ece14d83030d8a0d74a268fb3166e323c7fdc36f09ce51ea7d9c29b06061bb4a21944d0d8a0c041ae814702860b54168871b02da355ca2295110dd537de179829b0602049c145800b06ba2ed4a358b0f06d64ffc0ad48bd833a3fd2179cdf705e60a3c0058385198a0d7483288bd18e128f62dc88b10ad21daa51dc4ed1ea922f60ce83650e563fd418793b1147628f469e8b871e7a0d54276876f1eaa17ec210842d024e04c4096812905be09647d98ffb100e11041dc87b90ff220dc864933b03fe22f2832d4031912323c6458b3706de1b2c273830f0b0a51ec8329061053e51a62b486fea80754841b28ff5061e34f45c394ed1a894fd6084812128fe4a3e1aa90c90faa4a3a9cec0750156) (ReplayFast.packedGroup 6 0x472414d926705a249ac35086b302e208240a195210362148c51a89a914960db4a768928a393002c02f835d05164a6c1c3817f268a1d149ef91c905ad4d160bf835d26b608fc9ac82d104121a84359814903e207e42b68e6b22354a6e0bf828b06ba0cd419b837105a2472686b91c9029207c2942c7830bd6492e9258386a4bb0d9494d4ff39d5a07247594e6f876a484402a823c80bf2f5c005805f05021cc47378ff29c2316147084ff38016017c102828106ba0dcc1c392850eee1e0c3c08731283a3fcc92e8173053e51ec2b981bf003e00949a29313019647caa3dc281040a0dcc7b093c90a2a46aa942c35d031249a4a07525d840a43b4a3d949924ba37546a292851a8153be1ae818924fd52661ae88b1238e062c11f547ba8b237545c3830f16a551666a2830f19b93fce102835d1d8f38341a44d9fa9321bf26abc5730c55017e5eb805f06ea002c3bb835d070e0a3c7aa8d9f1d8e28f40698731198a355c0b78a091bb1355e14d835d060654843788143028e0b4416a8d57044a46c26ecc4ed0ede1db430e939e9b3f002c02f87771eaa0d741ba8387051e37644938929166e2e14a7e8d9f147a417c5c34dd985b652ac0058f551bb228f46388d0f033a344418785851fe5508e31192f29eab0d7435985ed0e953766005835d0d5209ec6ec874d02e612ac6cf89a9144e036c0ce81311ea94c56a22862a80bf2dac02f828f18e2345494ec36b244353b46874ec79bb205cc14d89e11b3d379e2b685b89bb30d743549355046a0b4a6cfc35d0d524d542f685e5046a0b4c14f87290a4615a4391405f80be2daa6b3c1bb248a4e942b68ec72022075c81a405f80be4c546cf8d671769367e02f931500161cc41ae929d0f020dfc667829b1b3e323c5248a4b1a8a350406d85851bb2508ca3d81bd28b201fc16992211e91376614d835d2a4211bc0a18147067e04e409a82d11bb20b526cfc29b00161cc41ae836f2806066c63880db2766367c3ee834910123cec6f3547b8aee15b470154598d660d7497985b91c225112a01c4e706de0a6c181952126a31b140939458a62b002c1ae8783253b0e1c1b88cc480bf002c16d836700be2ed45f693b309ce1f7c4629517129a253c1ae87830bd653241c3874b256e2fa419b86a10d6612ac25786cb047e090c3ae81890bf6420498a405f85b6017c0cd910d0376491495f92b503724e942b6808326a2036ca0144838f0617ac332405f85b6002c02f848328f64a7418786cb202a49549f88585201e53ae2b4950f0dfd51ee6478e9f1a894a761b38d3d1916067440a44838016017c1ae86a90f021d343a58387095612bc26485ed0bca0cd416a81090e461ca42b485bb0c560fcc06a8d1506ce47fc3ec87dd0f7220240aa831f253a31c21f9c3f30871017e16d835d0f0617aca649107070e1d2c25584af066e1a84359823f048605b40c480cb210200ac02f8c8b061e4c54872848320294c5633285d1262a148a02fc19d1fcd002e02f83730015511e2fd92ac8017017c1ba800aa87f22e439f5433821245361aa90c89e970f0c219400b80be0dc4005914d066e0cd41ae8f4b02fe435c16891c9a302007c88d81490ada07e27a5c05f06e2002c0cd914d03764ad49d2856d06e231c4a80935117ad002e8a6805f066a0d747a5805f06e2002c662469d88aa1b7c34e93d48fef4a4c3e2d3d30a451e463fb87908017017c8a6837f06c60cd4005835d288e1f147a891c9287e323a8e4c05f06fe3fbc02f8363066a002c1ae819d166e139ca3d926105d650ca3e2c05f06fe45341b880d50f8a472464747c581aa017c1bf837106c6002ca5980d5033a1f12a23cbb5161e2fb49ff93b29e9705fc7a581f0a8871c7c3c353cf828e12628e4c19d29651f1659b87c523fd45361be805ea23f18a413e4be586de139c8a692ac80bf017c0058be5050247227fdc2d70a7631a60a481f897cb31a402f8ffb036a0d74140838702de002c5f2930d0efa186c7b080d5279e24a488f8a4aa79f39bc39a87370a452f9602f8ffb17ca0d7414083870f0e1ccc737525d970a2d4c5c3858524b93fee634805f17ca0d741408387040a002c75387870c363d849e480d50aee34547fd911f86de47fca2387d89ff72c3c5a98b87061e3b2e36590149d4f18a46d6857727912f961ae805f05020e1c3bd8c6902de002c5f281b51d4e1cdc7374ea78536510c1ae8ea7060a050c16a869d0a4624a4525836f09ce447a753c29b06ba1b14a7789291ff6292a5f2c05f050231a41028be504f215cc0df8205268a00943108e6b0e6a38349e74be598d2017c1ae8281070e1dec3c28205277a3a9c5f247c5a1761f125f2d3bd0ada15dc28a80d502de46ac14e8117283a4b4425f8107028e3e6c5f68b0f178a2f9436b92549d4f1444283835d29fd31a602f828106ba0e1c753835d00be0a041c390ed001631a47655345802a007c1ae818b291d3b2e314861b0f0d37561b794ea98d30d74140838718d21dec102827321da54ac6ea8bed14962924743941d235618843138189023a4d12634c29b060631a4a904dd5a1da17eca9287c5216e4ab44948b5306d21d5c74386c51d96188431395291baa050ca1893ceaa57081413980d521da051c0a494312a4254a45c58a4b149233741b387c52176058427286210c4e10b469a85230dbe1262a94d0ed0bf6))) (q (ReplayFast.packedGroup 6 0xa6c16f837306ae502434082d50286052409092ef17c150861b3942085d30da4273935d05d2057aac6cd4506d2336297dc35706e64bec13c827725ee0cf416a8109023a045c090958d148e4a5c5f5558d97c206ac0188a3f251e286a5f0cbe10d122fa29dbc735276d562e028805305ad521e19e820b01920144a435589974650245f55587988a3104a028c16ab07560c13c5585a262032400f820b25ee560e1398573037d4c7e1af86a9263d4fd60618c2a8b9f02d42e74f45a7ea3d1407680f11e0156060678f0aaaff1ee496c557da17620140ad8251024e066c180557b85aa55d433ac6750d71498e21a8433081a498aabcca05141200c290fd575243e0b42a6fd53d29bd55de457873ea987530c6a2545789ce0dbc85d90b728ad55d6168854b05a955c6362849caaa3444401854938bf6214aa27d55117fd4dee3ef8328a5930b4c2a38a38a17307cc0fc807922350b7e85c835f05be31c4ab8877726f60d4406181fd289e524c14a829b25921b6c3968d14a6f755c49bd8c71001630fc85c8777188a54645925571801631c485c835f05be034c3a585d32ae230aa9f3d3e7292555ce85b935ca6f742e41af82df0f06034c3a585d326f6558cab8c351018607f47769407a80e08829bdc2df21720d7c3c1874d0956034c0058bff01863bb43e587d1217620049bd8c8f0c2e4d8a9bdc2df21720d7c3c1874d0e96174c0058bff1352269c25784ab0bce2cdc273836f02c20354ab8937b05a555c619a829f070e4ddc32d8434aadf066c1815485823a5212ab6c0a90b6607daa27c3510f961ff40a8944f0435524e1a882d305aa05d40849492aad7030cab3c1fd0435552e3628756a927552c0a8544f8212513aa28c6e7060942e600590b927da0d5c16f946706d6558c1a881fd27fe514414d949328c6336aaaac0db24b9518e1739462a9070424090928f18694fb69f68c8ca17354ec85c54818b5e1ca285cc35718e2520485c545181860d4400587cb0ffa520ca2850b985be002ca9e90b906a207f49ff82950536559aa6ec1fd06a21cb436d87f90f961f649c494dca7ff030c1a8800b05a60b540ba954b290542e600593ff053642e2a40c78518e20d5c16f800b290254f414a829b2aaa0d440fe9567aace351c9c58b8b2ada1f2aab3c3510e5a1b6c3e593891a255556a9e87d7296f3114ab394d4a9030b4c16a811d0e5216c48f75437a71252da12bc60304ad4d0e3969342a5930d941b68cdc85bf5554ab1956b05be4b24493892928454b263bb837503fa1ad406d925d0f963bb292ec36b217620140b0825709b650da16fd5632ad607f435a86a906ae002ca9e82df24ba0a6c1b89481171653345c287cb0c0642dc40282530eae066c964548181b607f41a880c32902350469484d326d221c43e587d1100a200412b8631044152069d987d90f725464a40525daa7a55bc5c38b8b299a2e145a987cb216e4972ab7c1fd06a255b43e593692902546469442df8f060b7c1c382912a7a07f41a880c31dda1f2c3e890bb100a1edc400821b16d6036c9d9825101ea071c5f642df86e2033ca9e81fd06a2030cab482df1dda1f2c40282512ada2e2c5a9872d05ba1b6aab6d0bb29264ecc66e4eeda6d233f216fd53d01b64ec45c58b53299a1cb4365830f0f9651ac36d829105ba0b7c77b8f0903823bb2ab5d5630d6a1aa44d389a918f655aca11c77728464a92ab5d3690f9642dc85d8c8b166e323c273836f02be049c9ae86c50d963174442c29b110955a61be8efeaacf1f643dc94d2aacb0dd4a3c5563801630aaab0c5770dfd557e85888c48f7b1ef408a555d85364abaaadc1fd01864e243e587d121762004a0588671a5d5566340940885cf0d4c395836b01b607f406193890f961f44173880110ce335aaabd5512a7a519c0fe80c327121f2c3e890bb10024ecc4338d40aaab1a04aaa94091a255556340800b2aa7310c3eb90c7116e42c4a6954df9a8e537c5c45551988a2c94a8c8c3ea81350249c4554f86ea1df41c3554d915e4a42a20cd47171250146a150b9988a535485c9440a6874d0c9d9554ba80e086a9a1c7d90fba1fe44049342a7ff002c6218c4527fe5352aa4d45f182d551e0ce830f281955160a182d0aa87074c7f4550b8faa542a74dcf2f1e7e3a6c0e293a51e6d519ea338b88aa83030c7c7553f86e254c274dce9b1e7e074479754c5a98a4e22a9ec36b06da2e2aa9dc3752a6154e60ce95049d77030c6214eb581863112755ceb51d56074c75d553781862c92796c7d90fba1ee43db80f51e5a4cec5f54f2d833a3ce40e88f2caa6b12ac23a5533897e12c423a55318efa51e2a97cc8d17fe50a4a96c0c32a571f44400821eaa53336ca138cdd16a61f2c1b690bb2765549606d8b8928562c941aa950f8fa2030c0fe8801043553fe5f68bc5161e51aca028be89dd3030c77449df8ace277aa76c5770e415266225848b89ca122aa3dc20504fe08faa11c61d28454d1685680faa53744cc00a9080a4eb440c21c4ff39fe63f1493a8ec49fe73fcc0e781d51f7121f6443887ca50b44443138031036e09f2935c07500f209ca933c1390365472619e82c5047d017e0768ebe8017002c1ae805f051605fc8e48373040a0e1c93590d7047e0a7c2f6874505ae456c8c0827904e600ac98951c986ba002c02f828b02fe4a1494d83870eee) (q (ReplayFast.packedGroup 6 0x3c360a48a409d7b03d43d987b521761ee4a668cf186de47fa1e7c00b148a1e3406793f517ce0b7c1b981b306be0e1c06983511dda1f443db8801079e1d2c75e8e96879f06cc35986a100164fd407a80d501f610ec16f837306be0e1c3988cf1067a0d0c0b8820b04be5294219811d022e0e541e780e499e306cc35986a100164fd416f837301f603d421d80d528b618842f992b7140a12ac25784c919e21edc07d80f5087603544468713072a0b725f3cc17174631041878f108f1b06cc3c08be700164fd40678f0d05be0dcc0d987812ac6002c0d9835f0d521d349fa878d053a0a6c19e8173099212bc25593550ba60b7c6788801043e05d40e882d7129e04748d594b10e253af60a492a905ad2f9e00581b306be1aa43a693f52ac6132425784ab26aa2f9c678c7d125b12f9e3db80fb01ea10ec06a94b10869291616f837303661e0c1af8289070d2906783804d05a128de041827c90cf289c27490d48e2749d413e43b9a70a30e20d9c71317121c4c0d982df070a51dc005871318860d440d982df050a0e141dc8357148e290c1bb829b2806515c13187cb294e0b44aba8f07009a219c0298d789467073475e486785360ddc13581b504b64edc291471385be06cc1428289070a0ee41ab800b28ce1c4c887800b27c60b7c1bb829b28ca4bbca2b94ec8e270b7c1bb829b00161e34389868105be0ddc14d800b28ca515c45790c68f1b28e416985410e511c4ea2682650d850ee638981b305be0e14144828507721e3468947d78a8214f416b478d85be443caa443b985be002c3eb8a41148a310c66d8ebb17d62e249a7808d0122024c1b387cb19ea443c85d8d4723fe139c06b815f025204c43c683b91a651f5e16f910f0016519c3eb945f06a6002c1b38a331d6a4e2c5f68d410f961f443ea85d91022200445c8867043e4dd419381d1038e52243914a3380164e142738369146628dc5f393ef0186023404880930f9633c485d91ff02be035c09481310f1a34bc1dcc83707820ee40678f148faf002c5928c170fae3112389c1b305be0e14887954d05be06cc1428289070a002caa48cdb17d6350c5c48d471a7e0c3c2c284e71da61c4c83081490d0248a416b554980160aa4aa4946727c651941b386cb09ce4a0c92a88bf118a42dc06c87b9217a1f7c0af812929da25ec4bb835521924cec92387c0aa9b06cc16f8385221e0b7c0d982850512002caa68c4319b63aec5c48d471a7e4d3c1b384e70f961f4485d87b723fe057c07d80d5024e04c421d84411a6633d4ac6c3c128a9553616f81b30512002caa69465a8ca3112aa6c1b305be0a241c2800b2a92519c1b387d72a9a53b63e593888faf0d9c00587d729da55369b3905ca9db002ca72c7cb29a5515627494e4a88f17ec06a8276a5674acc13b54378a32144438153ff8aee1c0a9eec59729d908563af8214a7b7082c88852fb82e205bc13a5297867a0a746d4517789d61dc2176d27d05d93c260ea8ebe9e0f0b44aba81949b5346ac1399111252d360e139958300f23d12691c5470be131a666b8d410e1a2e125f0c6d70eb909ae39b9176842b09ac18141b39a2631a40d982150536558c1ab800b27c62f84340868905aa04849c28d2297c35024ab141b3842a0a6cab182df06e60d5c0058be10386556416a82d31472050c0a4854103663e6c6d493dd069131a610a829b2ac60b7c1b98357070e002c3c2955905aa0b4c08e8143029206cc9b59139060a4b2451c8da923de4f7417e8f9b1c2a17645f342dd8c42189c2914269ab164ffa10ac2df06e60d5c1c382151e121e1c3148215286e002c75d8a4714860b7c1b98357070e3c243c387332ac655340e18269290a4ffc7068f0727ce511c97d426980160b7c10a8f09286e3aecaa6956306a20dcc1ab838728ce336c1b38a4714861e1c63480d527b607ec13494871dee360c77f82dd05c21fe4a2a53db86e609d40d687331b5a19ccac6829d058a46ac05281f90a7a4f6c291558d86e60d5c7634c69948e1ccc1b9835704f209dc19e8343035a36b433980e50a9631a2aa6cd3f1a86336c1b9835717d60c3c2c28eff201e5614a41853d1bce047402994e704e9511e14e91aa98d355d429e8c68a86f0854ab193851a1d3c26005821528ce558c7848d128e1b42dca23870ca69f0d440059437294e52f2386c72d06ce42ec85b91ff05d2035438686da9e130b7c1b98357070e1dec0059549269e3c242fd9389270a1f2c6a09441a16e4ab2784c2df06e60d5c1c3877b2ab252140058f0927ff0dcc1ab9131290e09e29a7c2df06e60d5c1c3877b00165524aac94831e130d9c0619389270a3bfc3e593671a811c360fd8278842b558c16f837306ae0e1c00587852a9e085466d8d431d76351ca208b890d960d4406a935d117e186c3dc87ff04f2529c19e8343068a529210ac2df2ac64ffc30d835705be0dcc1c387852a9e502434094850386002c97d80d52262383434083530e560b7c061938909aa4d3c77f8d85216221c42e993e708760a5419e829f0cce09d42cd81e10dfe3bcc78482150e1a563419453ff86ae0b7c1b995632ab2186c9c4934f0fa2174c3db93fea907562cac253ff81860b7c9ff833d04ea09e49e480d50ada03dc21d8666a7ff0b7c00593ff147207ec28393c8a5df0a6c592948328ae553416a4be186ae0b7c1b983870f0a) (ReplayFast.packedGroup 6 0x2fb4185836518a53396177800b070e0d8c1ba894d199e2fb47f0819d18a62ffc0bb80c31f821af4ab44ccfaa5231725f6c00b0616314c5a28c0d19720d4406d81fd2685253e29e86ba929b4afc0dd856d0a26141c39386ba85df0bbc42dc37305020e1a15fd0f9057d0bbe5f68387051e1a0400582ef03f6216c5e08bb517d62c3ca359517069e497426a957690b707ec1478681129a52ac42d880b1919216e0fd86810016253c42d8c9d16a60d3c26a80db24ba55da42dc2250412081c0b881fb033a333c55d80eb010213b43b6876f0ce6188c210885b1cd614f4755840301263392667c3650e56333c1a794fd24b1333e0ce800b168a036c79e494f8e561a040058c5318ba2cdc1a7829709aa0d9c412943e929b002c796872b199e2534a9e819d129e2d145c58b85069e180c92c494f8e56036c7d18251069e0a5c911494d8e56314c647834f052e0da445290c685df2fb41c3828f1d3644dc122854305de25344a7951709da46e43b642ef8a86174c0058d6b05de1ccc86f83490cee486435d802f2a450bbe0058f2d199e366c0dc82ef033a3fec06d8fa30616377c79c834901d6009c90c4fa3801632e4a8c8cb285df1a046298c8f166e4a5c185829706d2431c1a48ff5115e48640828fa305d60bba6cdcccf0016008490c8349252e366c0ce8075256a541294bcc53061638da89bc681001602ec89b8bc1252e2faa89bce9b226e02ec95492ef1017002c65b8cdb28e62e2414b880aa5df44dca5580bb0d02002c9779539252e3272977d1370e66002c024907f0692486401380caa5531a040058c53191a4a5e1a784d526761f54a1f521f8d56148a89bc0bb0d02546c7964d9b999e002c01092191b3644349d292bf0376419692280830ada419274dc00b02da152c8fc8017003a006400a80eb24323a6a6cdc19d1ff6036c6cd4ffb968a3fce1858ff49af335e41a44e9b8372002c74d8733069212ec3b686732a461aea74dce9b2a2d3cb66468d4706da205274dcccf18e20674a808d9a97db1a04005833706c60dd41be8bed2a2e367c2e98815199e3a6c11e80bb1ddb13541aa950b26753a6e6e691f9009a005c00a81b901d64f1c02f819d0616314a40acc8d28e6351c5c488151a7d367e121823f00a647e26ccc0db17112fb60058bed29fe31c46cc8017002a06e407593491d360134a834d99a3f208f484080cb003e06e49a48e9a97db002c5f6823d048605b490991f9002e007400c8015009a03ac6cc8f450ca61c9a6ccc6731b3d2fb605d8da91b323bb400b80150092014c02881b901d61c9c2d7814b024e3fcc5da8b0f178a2fb4a358f2d09ce057a7f9d50728da024c7614eed9b52002c84080cb23f2007c013802b016608fc7f987271dda08fa7f9c1250d361c9c2cb92929ddb18fc3298eed26de0502776c5af1d7b02ac0a54da98052006c0654d998e3619cc95f800b1b52032c8fc801f005608fc949856f17ae19a46cc8ff29b53007400c80150092014c028823f1b3f052c94986e90281366622393309b070e641c98472948b014c02882d080bf3bfc02f8f3e8c3f187c9d04867a26e10e21e7c5c908710b7e0618f0a84d30d7c964875084bf033c9fa8f1083670074783400b85be06cc00580898eee443a005c2df06e606cc1af825f050a002c14d936b0352051c0a1813d06064c0c57982d4801706cc16f837306be097c14283870e62002c1e787451c1a521486f8d8304d202246228a4b1d6a4a5c9f3408980160b7c0d9835f04be0dcc1428387079e1d14a428d8304d21cc470690df0e8e022419e829d10ce36a2044c2df03660d7c12f8373148a0a141c38781079e1d14a428d830e62383486f874705aa0d240a18149022e082c044886792522784a8e8866811300c48d581ab011209dc0fb8571078a16da134c2851c1a0dcc13494870f1a44c49db931304e5360e0c38ffa879f345400593f5079d1e36015801d01911c4e0c29474879f002c615800b019e06cc6668d831dfd097e00582df03661cc41af8373079e1c4c14d8a4504be4b2435987450f192f9e273836f02bd1e369fa85f31b3209aa12fc00b27ea097a389c29b243e04740a180c922720c140a7820b05f9097e00580cf03660f3c3c682df04be0e14781425f86be0a6c9b683730e620e1c3a592b70d421acc25584af096646c4130825f04ba5484181813d1b3d0f3e3c6800b079e0e143898bed1d6a51640678efe8e270f3c1c2878d0016291416f837303663af43a293f500160b7ca418eff03660d7c964833d0ba61c4c09082d70a8e17cc28885c727ad1c4e005871325522f9a75ec3cf070a1e340d98ccd0016033c9fa8eff0e26360e77687cb16d649d46624ccd86be1ad426b875097cf002c16f8ccd1d7a03ec06a843b1b051c4e60b8ba3061e31021e7c78d079e002c06793f50e262fb4a2c8f108e27002c9fa80cf0366034c5f387130ba63c44954c3511dda1f2c3e888010442087c19181d128911c4e00580cf27ea2f9c16f837303660d7c1c392b7095612bc2598f1100164fd406781b301a60d447768ccd0f961f4485b88010e2607ec10d81d128e11c4e0d9835f0e62437c3a5808b01a60d2416282c703661acc35082df2552528c38980d501ce098c07b843b085e4c8c9e192f300ba0f0c1d652a985ba24a493a89e0999b1ecc3da87b9299a333493ac36f26cd))))) (q (q (q (ReplayFast.packedGroup 6 0x174c159824303f60ca23abd53d0f961f5485d88b920b2056c5c587571709056e06d815a8eaf180c3e587d5216e22e494594e90eae416426d8b7d0d8a2dd409e916082b7502c9d9816102b634d426d81271a521bb48b04bed8a820902173c00b05ce0a3c5f68cb7191a310c1a681771a661ff440190bb21624b6424f8b892a4a507a5f6c2e7051e0e140bc837117d9366e362872697db51e435e835518e22fb4a9e835509aa366c6224d4783a23cd25f6cfbb27111af60058c53181a3a6c5a28bed27110b9e0bc837100161af41738cb7191a310c75d834d02ee07f469983110ffa350c3c2838717125494196836b2af90b9e1aa86bd05ce405c3be87851d363fec638953d1a8e50ac9c493b3188243843ec42e78d7a05e4894877d0f0a0b9a894c371070e0cb4a3c9128a26f0c0c1828573027206f2894ce9b18e254f4894953d188a4e2c5c581fd0f96036cabe512986aa13546cdd4d31a8f1f2c3e890bb10025354699c1772ad51af60bc837106b2553c1c387850d7a366c6a38d43191a0db45c480db276649543ec86c50d921ee46998f2d027a13a48b08d26a1f304f47ccc4e922c1366e35e817906e20d641c387852a9e31c4a9e8d110f9a22bc85d89db96d64ecc68a405f8486090410391f9002a0134075805e8d7b0d64aa7817906e20e1c3c2800b196e32e465a800b18a60db45a280db23fe49543ec86c50d9242f46579247027a13a48b08cac85cf002c1738cb70622350a173c35505ce0c4464593b1170e3514a9e894d23fd0b9e0058c53197232d44ed8b4482f32f5c0bc800b06b20e047cc8cc502f20cac19782e706b20e0c1c08d9b0d792faea7d91fe8d7b002c60680c327121f2c85d8beb1dfe1af4ac28fc1002a0124ac18ebf03aa071c8078fe10ada4ef25f5c00b193a2fac5a28367221e186c65c94d104f1439e8648fcf05770aec86350658d561ca2173c17900160d641c082e71f3332dc66d830b1d75366e185901685cf05e41ac838107060cac173901697db07f4aaa87ca85cf002c6cd8bed0616314c60682e7168905e60bc8bd69e5b0d34269811302a93aae26a811324a10bbe1aa84d50f7242f4755417982f2002c1c282ef196e336c185900c9d7732dc6218ebb02ee3bfc35e8fc085df0bbc6624ea786e63a9a765c36f22510bbe0bc838505de359c7cc83731d96519c796877b27c61a2ca0495529e5b13541a794650e1a5392765c34f06e63b2c7968ea7840a3a9a796cf2d1a293e8e1b393909f330dcc3be878506163e8c7fd8f990f9622bc9c487cd18813fee6228d450d1650227d1cdff1bf6002c1028ecb06923e646a2868b0c36404c9e486770a0e1aea7ccc34f1e5b1c345b54ea79d4e18a48764ecb86aa13543e588af1d574cec87387409acf002c6534c8f803e005406542ef82f20e1417794f517110bbe662817905de0e141bf800b191e3aac6b3877b09da3b2c0ce8fe1257e49143b84ecb9916322434585852026403c29e8ea29acf31c40ce940d1fc2036c9f88d670c062e2a755c00b18a62d14755877b1f45323e3be87851d56323c0ce940d1fc2036c9d892bf1d962e2a647cb37191e322c26a924f25053aae6298b45196a036caa342ef80160bbc64e8c5d1f32335e1888cd885df002c185830f18a62d1465a877b0f0a3e8a0bccbd702f2002c1b9838705020bbc65b8cdb18863aec18581771e221af47e742ef82f20dcc1c38281176a0bbc5f58ba3221e335a6ccc0c32a564e2266bc34f0016519ca3290630d164f8c39187290d8a3adc9ae8fcf117e135415d94c69747002c5d14beb97d62fb60058c9d19ae305ca1385d902ee54b25f5c00b06162e8e6069385196528ee0058a3b18a520560ea90609017016c8f34179801605e465b8c8d19b60a5c1858365069a2e8c1be880b051e310c75d8f2d02ee07f4a55821b1a8e1ff439686da9017336c0058cb706162e8c1be8cdb191a0d944058814974751cc6468d99281905e600581791746327460b8c5d284e0d3c7dd4ba382f20bbc5d1837d052651e41be82931b360a4c74d90630d162fb40ce949517d63fd25f6c68b00162ffc64581770e523adc7e74ba3870e0d8c1ba8bed202d28ee5ff81772a5d05e60bc8cc4929b1f6445ec7b9217a432415c90c682f30bbc51d894d17461a2c14b901706fa0a3c0bc94ab117a322c59b827b06ce1c8c64286c505e304c427282f124fa057a0bccc71033a05e47fa808b221a4afc0dd92b520ca06e25f5d3b127ba06ea5d1c00b18a606745a280db292928ee1779063129b002c185830f18a62d1465a819d01b625340058c5301b652ca4a6c28f06fa3e8c13d8caf026228ea177c68105de56244a682ef0d022e8c60b8cdb01863bb42ec8cd7176b0a241b983869747002c1779235129a1a041b9838705122e8c1858bb517d6310a5dac68106e60e1c1448bb497d705dc7e74bb597460d3c18582972aa605dc75593889747002c65b8cb3181a030c2ec8eec929b0bbc4a6800b17822e8c5da8beb178a0a5c672c1fd06a64e241b2872b0fa525361778ce506fa0a4ca3c82ef19ca0df41498d9b12993eee0bb950e9e5b310c75d947302ee3be435e8fba929b0bbc0058ccf129a3a6c14b8f2d188632346a3953d29b93cb614b8681117a0d3c5ff942902ee3aae95587ce9d37002c65b8c53168a303465c953d2989366ea3c800b199e) (ReplayFast.packedGroup 6 0x305c1b3835509aa3114ac384e727661f643ef90bd118a16c414887850e4e1ca436286810eba31a43a1419f97fe513c61f800b181a09641ba8b2501b6002c6068c17052e0d9c4bd897706aa1354395877b29fa09ec9e28c390fb21f743ef87b9217a1fe4404933b219207fc10082550182042c0d0819f0f2a11343478687107d11363a185d7107e1b4c2268670865b0884592800b181a28ec1b8832d050a1c343c987850efa3fec6208b5d10e11c3614281a90016303438687fb04b1292e0ae812725964dac3af93f88ff70dc43bd86e721691c3669982e6865b0dc4110832d2a622c945ff836b09aa52da196c22100163034a278d4504b331043459552844328ec11082592a7609649c487d511720cb469f8ba3221d0cb6a3193ec84b30cb49c487d51172002c1488ccf04b2310c1b987d511721f2c1aa800b198a1c345f5425986e60a449c487d511721f2c0618785176a0cbc12c8e9b0ff629245258ce520b234a23fdd0bb0ff53a6e9c487d51172030c493892919ca41645ba4ce58b621c9c39486810ce61aac9c38eec999f3a6c667829719ca31c2634c5fb0ba61992196d55727da0dcc14293890f960d549c28c6884430884a9f832c9b330cf49b5432da7121f5445c8d4517463da4196910f27d935161bc86e70ef64f92196d3890fa2200406181fd2ab650e2110ca3b27121f2c69987d511721f4440087b701860d540058371052208841968d450f9a2fac5ae8b869a8b2d145ae8cb88f2706a430d90da865b4e2426a8e9b18e254f43c9422194760a441b885b10f0a08841c3832d18e23506a2e936a9a67555ca3393ed050a0ddc5ae9464917b0d5445e42a185424daa2e7d0bd218e1a04394426d84da173a155c7cb0fa21b6c40082aa97471e1c6998ba29a7b03547c54327809a4b52155c3270556086a110c1fd043634f41104d3f8ef6443a69ec5d302ea19ac9bc81f89a671df43e693e299e743644574a3b80be2f5a35ec2f504e5017e02f8d1288a708fc0bcc05302b715040cb40f78d36114a02fc15b070a1af402f817906e2002c07b9467174628eca32877b27c60c443459013246a3f040bb8c3f0b0a1d5c8074a3b96ba0b9e3e593ba81ef056c1c283830d7a017c0bc8371040a0b9c399877b1476002c65380f706aa135439982051ad61d0486f8349116e0a8c858933b0176437411e8547032e007430f827505fa36b207bc2ef0f6a1354102800b0ba6437411f80bb00a64cec0cb87d50a82153445c88291a663e3c07b808b012610ec31a86311e9233cc1ff842d206934ce06a8629222928ee0058cb31a7a0d3c18887cd0d1622d445b880f21624cec05d8e0d21d50b9e02f815b070a0e0c0bc8b6b06e20b9a3c8c149020d0b9e4a68d1482b7056c689425f84b6470a0adc6bd00be05e41b88d3f0502443c0bc94670492097c0ad82e703a235046228a3b217633c20adc4d502b64e243e587d5216e22e45d1946528124d7441486810d8a1c8c9f1415b81ae03641aa872b001630fc606897b12ee311451d8d3302b60dbca2b85fd21920a54085810f0f221b6a69fc6bd00be05e41b88387065a0cbc1ac901702f2443ca338d3f05ce07446a08c4528ae28ea6a0d3891b321f2c2ec90bb19e23502173c2e7217628ea69fc0d504f217ec699ca3b2882519235ecd1302f2017c35e828920193226026819698872d143e68b8697d732e43e68d4490e322bc3e646bd8d7a1df488747fba9f633c235ec28906e2002c35e83830f0a1fec438894d14762d7685d90b728ae0cf47654a3b86aa002c3e588af2712432486382b91819253610282ef117e1f64765487199720c446a247fb968a0c445c346bd85120dc41c3832f06b209641888d1109aa1af40e894d3012613543e587d121761edc40094af01aa25346788c451d6a33dc3fd8870929b54dc5928b5d01ee1fee10f85af0876174c33546bd89aa534c3e590bb29f60b9e1738cf12a823112173d5371f1d09660058c0d168a32e49c4836f0f9642ec5f5405f9a2605e4173805f070a359c35e82590ff6343c1c28d6706e2002c276876d0de23444345858520c6253c83047fd8f961f5485d88b9105252323fdc38506470dc4a1d42599ed20d3c1b8831128762534a46425584b20c8c12a46bd85ce1af463847938f961f5485d88b91052530a35ecd0f16d6546468a44a78dda04f423e8d4f0931056e1b784d5069e1cac3e587d5216e515c45c92ad052a1d0439f85ff0bfa1b6c2eb86870f25017e173817906e2002c02f815b196e32346218b89069a34cc0fe80db06d61ff4400957d21760a540b084a70ff5056e005815b2aae1af43bd93e317460c443459013246a3f040bb95528d7b056caab8371070e0cb47b486bd1476519caad8c410622405a51dc6e7226e1b0a0adcbff14761764644405f85ce05e41b8800b06b20e1c02f8cb7191a34fc5c494df01b61dec6a183110b0a3cfc80784ed13be16e42a0853b047e0cf4a0a8f3b0601017e0bc837106b20e1c173800b1ace31c40ad877b00be2e145c3858506221a2c80790130eaf14f42dc85130d75017e00587571dfe02ec688868b202648bc02f4eff81b63cfc26a933b1dfe1f2c3ea9133217622e409c807f281620a418386f91a611d5e1888d1082b70d54a9e87870eae432499d8f2d01763aec0ad8b6a9d770d5426a872b0fb21f7c85e8741218e)) (q (ReplayFast.packedGroup 6 0x65c95b874b003212cc34c8929854e0d22178cd6706ea4f9402f83591ace0dd40a881c314761a941408f052956002c39986c50dba24a46aa90df05e22784a9142f19ace09ec00582f12a4524a66b386dd00be0d640a881c314761a940058f05050226a449489e1938a0c2c4f049a99ace1b74362805f06b20dd40a881c314761a9413d800b05e224a2352c5ed0d4a1d2a494c35906ea1ccc88a952302e2437c6e9824485e324a44e289a913c2289c1b582f0a22b36a4386802b2a453c161918d669def07cc0f880a90b6d3a5677b8e95039e3c1287ec37506b628f429e853b0e950bc614b82f080bf359c1ba805f06b60e1c6b390fd02a13f361888fcc820b041487050fd8386443c14950eb830a02940f850e18cf60a9a02fc1510386017a86cc19d061e4e8c92f42a189ae11ca12cc1350541086e357920682b3096410d81589acf34546b3835910b6343c86c8b6a89470d3425150d9aa3231c25f0c36917c1432606d8ea8a0c746d48c04ffb86da4eca5aec37716b9359e7fd8d66995b1a246564ffb98563fec51d815102ee002c1ad90b50186418a85ad23525461d2a831c0cf1de940d614b82be8ff70d6c3fd4ffb838605427ddc24f1fdd3e6602b823c9f1f13a49b84f4985d6057a79acecb0d813bfe22a84c69d971b7c22a84929d771b7c37492928cf315d433c4eb583fa0d2c3fc4dfb869e1d0a433c5070a8e42e23ffc4e910ce4dba158c37703520dbc273936b26a20c0a10ec7ff0ff20ac410e42518fb21f743fc8809052a55bc1284c3f86c21a643a64a47948e30fc6ccc36106910aee15d90c88ffb060c0f947938a8e17ba15fc34d057e3cb239ec029004603aa300c37909da1ff430e87708aff18042bf863a855b17942f6939e82a31e4c156808902a21e4c1568bd70016329c6cc837506b20a0474d82050e66344c688868b0f9a22dc8588cc5267602ec706830d0e7936663148c68855b1e4c1ba8151055a1ddc5eb8b8986b20a2c1c342ad94761e4c0a882ad17111cf61a790eb0486203c2e988b50e792e265c48d129a4f1a346934b899ace0d54395835905163a6c5c48c8b166e317434587cd052e0d9c18688af116a22dc36d880f216207ec6cc4b8986aa1cac1ba83590e663ad499d80bb1c1a344434587cd115e22d44078cc506ca0a5c18686db03f643aa19fc5d304810ae61b2923a855f19dc35d42ad8016329c3c98151067e344c1a6835905163a6c39588bd0fb23ad499d90c905720ab486388af171207ec36d82af18e12e261ac8375051602ec8e9877d048608f40c184ed16d617bc2e387710df23b2c63847fd89da148c9cf86230ee10cfe3c9815105160d641ba87331bf60cf43fe8c8d1712036c19f950306011ff619e92af06b20a2c74d84d50ffa0d340ab815518e202ec75d87cd115e42ec5b58ecba816341275dcb87291a0dac75d4dfb8f260544689828b06b23a6c1ba873305160d640058dfb06920a8c75a933b017608f40c186bb20261a2c6884eb58faa22e43e68d109d571be48b04e9b86ea366e3bd83868f271e4c68a467d8cfa115c1534d99a676494c15e47938f262f5a699c5eb1b3e1d2a4a6c28106e60d644a64ce585460c0a667c4ab237d31a613f81a906ee43b2622c2a70cf61c92621c735054a0d2261fc51f005e0a9a5ffc0270032032a3c9cbff02a21e4c1b9800b187e329c13f834d16d634442518cc4988342ec85b8eca8f2709fc1b983590f26344c4a68b6a987f07fc5b54c358cee0882606c5fb0ea92ffe5eb8d1518e22ffc0a88b6b2a7a4ecc3ec87b900164a742f58783256e135c4bb8ca697c3138c5f04bff82a22ffc68a800b181a314c6458c8d166e1f344bd836f09ce22bc63d90bb216e057c939935d024e32143628f98981b359c689834d2a7a0d641458b6b27661f643dc8c0c97ff2ffc68a4c0da676432405d8eba97ff31c45ff85b10f0a2dac06d8d9b24a92ffea9e922116d52fae1e08406974719ac2108664970b1cc426b8451234212524edc7b91e5925ee79690e920b125de7968cfc9183060405281f890e305b40b781f28ff7135c98d47938f020e1a15fc113057d1c3602480ca8da7141c315415182a230aa251c6cb094519c685d90b719e24ab406a8670864f07cc19381f68ce317ec13e44a386d20c3414b84e726ba495446388c101aa07ec409928104e505465eb8151019e030c1428f02889b19cc37f432d8ba64ada173c37321f9067e148954e82a30544615419b86f2536a0a8c19f03361e0c638800b2aca329c0fe953d02a21f644ed419b8016329c0cd8c70855715ac291419b833e066c3bb837509da1dbc2fd950105560abe1b58b6a833734540fe953d02a2201c3ec88bf06a24ecc5c2860304a6066c15792d9093e4a2a157c72d0f961b6c14a829716a60dc4aa58302855707f4912815181861ee40a884a325b1086e15a82ad22ae086a12cc34b0555088626b86be82a30d443dc87ff0ff20544157821a833f067c689421583523e2c13b833d042908062da81f683ff0ddc0d4828503fe1f7c462935d255a1b142fd92c483ff0a141b784e719e2057c06a81271b323e2a0d0c77b0ed9067e110800b181a09640cf8221164a0cb460b8d3f0016303414b8367188a139ca8e8c3909d20b9c85d90b726ce057c9ae8eab024e1b148b08c34833f08841968a3b033e54ec5928bff01b6) (q (ReplayFast.packedGroup 6 0x4c2e21283ad06ae4c2c7ab512ba7961272246d57b0cea0d0424650f3a2562f223c7c1bd0a2643ca1d6d12f075a1e3c2a482d6a1e701fc0de92b50a0e0a6c35c8a389e6340347cb8eb31fce3cc4879901ea687402c76081cb1fc94cbe9788ac6a637166c88d51638a86458c2fb530ba0be44c2977c53d0a820b4a7abd0231eae3b0c78180f315a53d2602c82d6884b10941488f48a5c74b645964f49884a16cc2238f48a5ab2ef47878b16a3930d748e452a780fe5382212c447084a101c9538447084a16941da8400a547137c26792a2a58b0a740a052aba646512a954c23f00a2539a953c425088e101c00d801d0ca216642d291ff2946148c14f8357254e016402d82d0a54f111c2128400a54713cc42f90bb19e229c281ac4ab206910961c284249e732a3454892f1150119d6512957a88b7137c9af442b80324a8a212c42b084a111c33a85af0812199c2a28e0d08b60ed233ac4470cea4a9c3288f38a54f4aa43c183c1010210ac2128395088e199c2d292a6a5534cbc7fe52a786ae0dfc26c8f75144a55ec08b91190062538405a8a39276e1ae233ac3c108561094223811d06ae1e0c7068675254e0b4402d84088ceb169433a4a25853a289222dc3c1088e116a953c01909b2289222dc0190b5e1dfc204854509b24a9c199835d08b6131a953c77f0032016402d84d9144a0b4233ac01909b22894abd80570ce928961a0829f14494a8e02d91d102814a760e08492a52f049c111528182da05bc0fa527d818625ba93cc6510b36169ca519124a37f05b48df426f89c209ba92fc6510b4e4f4c892525d8762006c291525985360de418052538a1e14742fb52278a8e489a8f8c29d23e14946283930a948b090411f908d067a2912555caa31f462aaa910d12f244148ee52280caa45f1adc169477180fe1dc2912c4cd15cd488e8f0922188ea0b3c239521f88120e9c2fb51ff802e00540754b9d973a4b8a8fcc12108e9479e1ae93ac8ceb19d416951bf82de07c28dcd07b210e0f7c76e477189da49e48e783790ee146d68e582d288b717dc28c845a8c0f0de43788ce4812f40bc8168fe720323b0c2e1855f007601943038096a33704c4111517380f60134055411f823e057a111c4e10446057a8abc04d2879454e399829b233544de26e84f2a25710fc5425129a25244ac0e481d51d7144ae75781cf1f7944a67eb8ee1038e40027f4c0a908053afe0c5853d26b13ace75f8fe11fd2075c7594ebfa2523b140e68ebea253073c0e5900ea24b148c97d8704a233045c08e91aaa22b01f403f95209e933d240fc4ceb887e33aa87ed0df27a20d22861c4e109e9417e522958b22a6150c29e86669eeb05b40b98f74a06b12bc2174f7b80fa01d40a54f778b121c5a7bac5210a1e4f627abd0231d860f8c80c4f49a422102279cd13d08113cc68158ec307be407a787c36b25bd3c167f382e11f2d319e21f8c669da30d9492f4df7899a132c6804ddd897a10e26e9c2d50ce6359eaba93fa9aab209c27b4d4789ba121a698c51f0a2a1c0a693cf2d22f23e8a66bc021002a049234dc69b243d32ce28f850d0d7d32b60418494948f0c2c892432d89660cb46b54a3b82ee3f22403c8b10ace430a19fc3550f7242f499d938301760cfa3aec7cd1a610afe34682be84a7180c273829706d21cb475a81fd117e1f64403875d1e92094a513c2971d69278617b826093534a9c1a449778a961aea3d9c7b31a4e32da3d9c68b19591d9e79d82fc8e0b1cf46fb8522863f020c88d42f981da3c5a178c22122e5041617c8104855b47e40cb85470e9508c6024908082a3150451e405f82a2359c1ba805f06b20e1a110c027004203aa0a8c2f100be359c1108231046a05440e1800b06ea28ec95b874b0956135c2a587050ed908866b3837527ca359c1ba805f02a2070c51d828105e2002c11082ad063e15bca17431f9ace070c1ba94ab21fa0d6418f88530bf61d9c4d4830b19ad0c7e25584eb22561d32156cd6700be0a040a881c306ea0884a5582f106b228ec87e873900161ccc39e84ed10a617ec2b7861d1ba612cc3b382ad0e9617b41148349148e4462156c4d712ee1f2c94d80d502a2002c3408749048a07ec7b58021002a04941568b3f0616497462e42ad82a2070ca55800b13c20c7c1564767838632cc64e8cb520be314a18fc97702261f2c92e8c7a855b2d145a9903516e908866b382f102a2070c02f83591476002c3788ed1055a14242e392b704421d2a156cd6700be0a041ba815103860d6451d82f121fa1bdc5138ed10ece1ccc6e984b321be0c7c3a58a0905590c7e6b3837502a2070c02f835914761ccc37b82f1050243f45138ddd1da21d9c6e984d70992002c4d487491aaa05440058d470116051c180833d048a02ec07a87b30f6a1ee40ab8977063e2d1492e8c529ba74adc6e985d31ad6437a4d4c9a927e24ec42c290549da34a946b34ddd8dee1bc41ac83750e7a4a6c27688530c3a377412285ed055a37de735802b01d5377619e94150601374ea458ddd256d289e0a881c3001606f400f801500f201fc0658a271a8e35569d88311168a036c6294d479bee075c6a34a27944e4fc49d885851e1e03b47684a279e623d5c0ea8df693c33ddc7bd81c91ee926a679c8f3103923d5a178c05f06b2359c1ba81510386002c3998a3b1e0a1a941788235044a) (ReplayFast.packedGroup 6 0x333c0718395010a11dc23a86af0d6a1adc351838506ae0dfc07082c705e24dbc1e5840d24b90bc67a98085112e07dc0068f28858f10cc1ca8895204213a48df926281c310cc1ca83ef0752033c333921f1c1a009c17840098f0a002200bc08507a10026070864d0c9600241ab8783058e005a214c01f002a0322163c64d0c96101c20483c10852108c90884d91c1a19d451291b481c31e1407086630876002405a877d099e0d5c3c1837f058e3d24067912529f2442414d82c303f23ce27a4c4cf0296049c030c13d019e53e49c3806115d10b1e7a49163024e052c1639108a2c7033c26794f915d20184538411f823e13d27a4c4cf019e19b47a481f91eae0b0c884c0cf29f213dc430926115cd3d5e0a582d501060a6c9624f49819e2a2689294f915122a345478a87152248e4532466d9d6607dc1d6d4f924ed038607083ad0cb2005a2a2c5790a450eb600483850ccd0386004844708121e0c3c283850cce151490883b522c63d22030c36f0445002632e865f0012005e1d680cf1ead002632280b50cba10cc2b583950ca2197c3be83d30b5e0f041e285a507de16cc05c87c506ae1e0c1bf8a3922121ae428c866d276e3dd406784cf08660e54a7c801704924acc97b8305026a00c40198ae529f23b0c7a390191e06002403080e115d22b9c91c8ade802f49e41088017231d1f160b987c4a43f487c92985cb2aa149e66a792779e724d44548525fa6de0f428c7d1ef26151f1619e829f0f8945d617f849285970d740d9935905aa062c1655129a2ea46f2892d02b1d86075c80647f78a4608243fb4a4586ba291288ad38b205f3b549c88ee0a03b12f4257847699db33b421f8ae89e630d440aa4b9d86be1d423d8d27710bd1e3e759902320563b0c7a383e701e22a0a212c33506560b4a165c29f26ed06168c7843880133d148179031203240b47a380090ab60e2c29885c30f62237441f40b5816a190430d86130c1a19340c2835d084a0b2c9ac818b0e0a0a7c9034425816a1934322864b0c3610b494d8407270506ce0b693a0830b06cc05a860d0c26186c3258645085a0b2c203818485971adc351870483671e1405a864d0c1a184c216861b0c9619143be83570f060dfc1368407036638349c693b70e0906ce44e8eb321e61e3a05ac0b50596198c32b93b1016a0b2c3318657036610922f1d46f26b10b2e21280b505960a3c07483730242081413a930d06ba4ec432885e326e62e74a0082d121020a6c14e8055220640d40a5901d08e92e76706812103120d7499783b108f254cc16290ca859702d4212828f173a194470685e90bc60dfc94d82ca9a8301fc9b342cb82424dcc8ff835d02963dec997941501d60ec4a0084792a660b2a5cec0b5084a0a3c0d9c35d29c204847bd41018972130c21740b5884a1df4080843b088e198c32b865d0f0a33341ab80b506e6048470684cf030a1a8c35b868101aa052c093826f173a048414d8d4105a23c1c8f0801d2a6603940da8eb314ca2c54a048b04816b0d5c1bf818523fe1adc1d8812101aa54cc05a8b9c830b0484a3782d682031e1408040b585364454075814f016a0d22080c425070a04040d983570f060dfc09080e701d2199c0c2814a9e53046c0a041859c1a4944794829b053a4dd40a081f909d206149554f2984d655d42fb42f1a76a3cc20d9c425070a04041ab878306fe04847bd80eb016a052c09386671c1a06cc8ff80d524a2133c85793c52a6611e47a983d1069204f416292a3256a44a48798f2904de2c4a0d9c121080e052c90f83c10e6e172c7d682f082031094328837f06ae0e1492f80e9294606cc7069125024203a498093991e7607840d493b70202050493c84e926454e6613a81f1067a44bc16a86a324f20e641ca903508e9449609087d7023616f42b5856d0ad240d413a800d067a0b44910901d029506ce2cc85a527324dd451c86a3024206cc8925375867a0a6c9e4525f884a0dfc1c291ff02421f5c9e385b30762497a5cec4cf26ea13dc42f886121761ee45ce525f8b36048423c8f7b278a1a8c0758395016a497a9e3c42502421f5c32891ff06ae3c1c19e829f27a61c142cc856b07624f129bad37521f94f1681a8f7b08ea12d48a353c3a21a07da08dc019053a046c78353bb82da05c4a0052a9819606249544b9d899e2e7496c93bb25be33c41b38c1ea7772cb458d92f116514ece1b78bbca70f29b453b92f114f54cbe203931101020f0c7b593b7224943f6572932f15d13cc6204921f07521cdc2e590fc9bef015423c44258f0a37dc147835d084a195c32e841b2762538403e807f1e61109621283ad1bee0d743c1828f270e039c82f8f56a70f4a6c6fb828f270d417e82f80caa7630d74073820523e608fc02980caa75b0d740c4940f23920b429d1c6ff09394e2e9c5906f07b241f29d0c171047d4e461eb8ed8a7170f7c1f290669bef1e146fb530ba01a3b0c0e88fc2a54707dc3339251223537de3c18df6a3e3115c8f84df78efa4c2c21d80d51bee13dc43090bd0f724bb49515387884a4e0e1d68f569bef37dc5389379a69e2ba29bac43f16b64d3c6765367a56a473c901535f89962b7296ad23d189d4a8e6188c2f248e309a5ceca7119e22ba23c7c0d50f1e37dc75992d5173a4a8a9a8d40314c91e3e03f878ea69f0dbc96f530b870a4c2a9a4c13d2a41)))) (q (q (ReplayFast.packedGroup 6 0x10942b483d30b7619843ee4697884a15a41e985bb0e3a1a5c57a8c9f0cc240ca64fcee320ee0f8c8474c259dc60f6483b4697884a15a438e8af5184a31ac34b903298d741dc1ea908e984b1c748ec908295eb10941e983b0909b07147f7469787fa1a5a409c5651f5d1a5e0f791e289ff1a5c27f91fc8fbb1c7481947db82ee3f6a372d0831ea6440c7db82e12009110638e905c884b1094426871b0a761c7479c85a31a31109637284410e3a1c6c2d485410b4614ec7a4884d084a3ce457b843d0fb91b96220871d0e36150429d8f49109a3ce47ed81d11dc650d485182b71581110638e871b0b5215042d1853b0b563d2442684250882024c3ed86e70dca204c79c8c25286a017c8878af50616318c6698b5906d613748644c259d5e071475c910f257d2bd62678cb1193e1374278885f21763e8c5a548138b461c742d487dc8fb71c742d485410b4614ec29f884d0e363d24212844100be1f6c3ee844101263ce47719435197e0c2c67186ed1a76137426784f110c21ee47968ddd271e34b23eec44920a51f6e38e871b0b52150429d884d0b463d24212809308821f743ed844920411f76a1a8ee28fb71c7438d85a90a8214ec79c884d0b463d24212805f08821b145a584cf13c1109679c87db1fca10946128a3b19451f6e79c8ad90d8a33d45b18443099e278467c86e70dca3304677836702623e8c3ec87dd0fb61ee4404881325da30941408c6b01b60674a0949e189c213d47a0935c909b425c38e871b0b5215042d1853b1e9227846b5943515c632a44268fe5185a2bd42248177087e3f52426c71d0e3615042d18f4913c235aca1a8ca920ba3f6c0e28177109a401284bc5a90b462784673505f897a12bc2394ea986d6036c2708ea8a0af2b8c21f8ce695eb017c57a442586ae10941c350219faa425c15b9052a007110c21e8ad29fb31bb48814d6ba0ba35ac7ed49e19e921c742a089e10bb241747ed81c5200a40cc4268d6b83a23b8a426c5ab0a7e16a438d856900f2457c0df91cf00961bb414087d708f230a46138c0909aa112c089884c93c33d242d5853b0a8215a438e8d6b1cda3f6482b9021038a3b8c801902d00f206fc8e7838113c140867ec81d120ad3d262d585a30b521c747a44fe586b2492a7abc337070d3d265ec8bc917ae10f4224908e9e730d6c3a54f298f0a5202787d2fd0bde1cdc8d34ee1a29a45e40af47178b0a0c3c38b4ec18536481a75fc29f05ba4d9231cc6390f3a21923fdc7810ff539ae31184ed085d389e1b79272909b4164348884c9bbb0d340aa4c4380fe4c225c1d25f08652aae1b6845a951306ec0dc85072439064e0c88193002a141c0df4483851e120a352c3610d49291607393da944b1884a5148c786de4d8245dd2fb24b5212627392dc89c7138c424489786d2231a44ac4cd1c4d20ee0a68c428f63137c3d884f28f8b4e2c8dc8ed507c23b823d6c3530e7d1e3e1a881568ceb04f48cb466d824252f2309c4df09c22c5a2f1c16f117512d608b91f0891b3b040e38fe4885715a4895441789be138426e8b8287df12e421843d18a920ed21d6c0db1e1d0bc626f84e114f50b2e3dc933b01760d749f58242858f2aac53441b389d210e205cc0db283d02d627092ea80c312e42618434802f54442034009801202d43be80610876111c331864b0cae19749b987830f0a0dfc2678a45017251fc0709221002e04240a1809709ee21843dc8a890176054a00bca4528fe0384910818906ba06cc0a582c709d247c400b42c7948a4dcc1ae8a8926664aa4115801f004e4edc0a0829b1acd02e603084470012198c32b8a45225e06240c584cf0c9602d47b0837f0f0a19749b9835d03661df41ca8d4f1d6602e409085e30d4654cc0a591c90fee02148c2834904560eb205cc0610cba198c32580b500123d849b98d4f1d66104420b8783099e0dfc3c2835d08761df426c80b90212353c27b83ad10c202eca7b40b982963834246409789d21252030c009051e018400480b50efa1e0c3c2837f012e190430d86130c1a02e416388b3111a4dcc1ae84cf148a4884165802b004a4aa40de866c859729140c5835d03664dcc291829f059606f40dd8083003e0c1437992a915110b2e9b9878e858f002430d9373016a353c3c740b98012025c3208061262210241ae81b30c1a184c522818b2422148c09086a30595025e030800926e60dfc05a84330cce3d846a78e0d012e1e3c219839506ba3d2c2049293053e4edc11682d123964f7a04bc35d005205b40b993bb23020b42030c009016a197c3228651086615ac3c280611d7e16f40bf8a4480c31df400480b50c8a333c21983950ad60dfc7b087850f06197c1ae86510366038c1e983c1078a16941f785b301721fdc3e28d4f276e47e4267820706ba18b482f8a450312416c08b8107024e04d4a7c938704460dbc04b401782764c1c41d4009816a1df40048017088e198c325865d0f0a04840a5812706ae0dfc267806105e251fc070847708ea1adc1d880150855038625a8ddc802f002405a80e10c9a1834309861b0c8a04840a5835706fe0b1c00b813b027a446c0fb878e802f005c44688b308ee11d435b86a30f5a0e4c7358fab0a4600340168140858f04840a58407262210241e083c5074e0ea4163928103ee4ddc3518f56858f046c783829b02810386090814b0866) (q (ReplayFast.packedGroup 6 0xce714803319aa01c401a87111ce900d67148cf90afa07dc0198cd500e20f7c0e18de9013a00d40cc85270a523a2c04a91a4833300d4439407180e211c4908409d99f215f40fb809d19de1cc429385291b2a3a2c1199250813b070c0198cd51bd20f7c1cf8c2480e301c46f440958612026c440862d09f501c61ef806703861e8c01b8db6806733bc2a8854d072633e42be81f71c52070c39b84c3068e12e419d84b10e660d040b680331ab235940b386790ae20c0c6bb8d750e1e0b8c41c8d7b00e2026c67089e51ae6149c2e18c5b10f645f436783cb19a101c6677855119f2070c14686590a6635cc1548c5b242e21fa019ccf90afa07dc01980711ca2026c32c8e5680e300cc7148cf90afa07dc2a683930e6e130c1a384b9096205b433c8e6d046a026c299865905523c4c6fc881d1d2100ce0e18e2919f215f40fb80331c9a33bc25c854d02da0e4c258873709860d1c33c85270aa239dc6f4870f1106027a019c62d01360e6c691862f1cd9000e39b87330c5609243f740019c5201c400081eb1cd100060388003006637a404e809b0bf61c3c2aa8cd50d8a070c032809f0fda21b4184887918b620741548001062e390a000c09b03d6070c677857b0a6608cc6c98035000202541f380ed1cba106c6d8409d8e1e33540e1862d051a027427d83e707ca0f7c18a81991c76198c7254199833214ca18acde51bc2483c6f1409d8e1e21e443f888110da206c184809f1b76018c1728315062e0aa42998de08067000c0388cd5038600cc04e83bd9be219346fc409d813a019443a83e51b710666154881c8067027404d81990a4e00cc6f741998e1e15542c6887910da0ef41f3809f033237c21decde900ca21ba04ec70f0aaa18b404d80331bde36ec6f885270c6a018c0cc859110f222047c6830910b20c5c04e419987ca0f7c04ecd531bc5026e39b8731077900ce032809d10da21e43f683090e1e155440e82a91b7a21bc04d800122da14940198199046a08cc6c94dbd80ca02743f68309062e36e61ef8d229aa715c46778e169a47393471f8e710ae233ba66accf91ad920e639b87310c5a18bc6b983bd846a348a0b2c4191ae9000e03881eb06820cec1808cf90386000c6b68de902ca15d473b431787ca45720b2c065072a1cdc39a873302da33bc29185250a96059473483bd062e1c1a1decdc91d1e1c44996431780ca1cd425c8733097e125c37f8709265a370a0b2ce6907ca38fa001c07103d60d0419d830119f2070c18b8cef1e923a9439a873302ca000c6b88d591aee358c17086ff0a561c240d2400382ca000c41c41658e6a1ccc6e28dc91b8236fc66987070dfe11fc38483bd22ce31aa001c2e1000605947f18e4e80071cd439987eb0fda0b641848003013611fc01d87071c9120e639a87331bda378c6fa8de10dfe14ac01d870910e50c5e6f4855119f23a9403881eb03860c5c2b78e851aee372472a83df1fc61fb4436830910f2000404d91991b2e00dc747823325f236e218bc55119f23a9403881eb06820cec18081c30e6615ec18b82e11aa637146e083df19aa1c048b4883899ab12e425f8494862f12e425f8495062d316e293862f0b190c5e0e1855123661fac40d83169073354c6e283df2332372c38c8dc6862f1ccc3808709062d01c61a0833b060233e40e184b9097e05b40fb85411e2a38cc2a8859f0b36159c2b5849d1cee3a9419d8341060237fc7038345067609d439980711b7637c4172848518b633543018cd080e302743f6883900e236f262dcc6118b61b246324e3382da0d0419d830119f207dc2a08f150e6e1cd46778e330a4527664f789d90d92279a719c39506820cec1808f491c6616d47148de9072a12e425f849d1b861ccc17089ef13b2279c3648e769c6712e425f8395093a0d0419d83010e6627444fa89fb0dae38cc6fa82e11b913d266b68e4d07b238fa78ac7370e6a12e439985690e0e4bfc2914f139c6e1c3c7484e17883238ea69dce4d07ae38fa696c70f1c5133e60f48e0e99eb15c470b4cef8e6e1cd40b683930a9a148a669c5570ab2378a660cf1507ae3c4a658c079009a077c0554c9f8f0a2ed264dcae30bb22b9a635c52b07ae4512612c5590b2101c60388485077d2bd62b386450b751af619e86bc9033180c44f48178886036c3d247dd86a6176444a47a589c213349a3469789c2225229bc5bf084a15a42dd448f904e21da0d0c37503410ece38e83b3091e1f740f2900489ff3094841417d8f4a05f21d9c7090e3a1c6c220848f076614dc0e183d30ad241dc851908f09fe3094771908300763d4c7db82e12066369c99a8fda8a6f10ec27f8c9e8767123c38e83b30d2e40121d9c71d18d60ecc57a848f09ff07bc81943b38e3a1c6c85183b3091e3f6c0f590328767110438e83d31ea63edc170848f0386109438482b70a6e326c1d9845d062a206440b889910da13fa64dc0331b4d016602c804f029531ae24785b10e5f0f4c224469783ca40ca247c71d0d2e123c02c804f0ad231ac397903298d70f4c98c8af59dc6420c1ee908e8dcb54140e581c51d61123e34b801b003a10942b483d30b76110438d871d15ea327c025804d1962456436f86ed091e4ddc93185230dca195451291fe8dcb0b5c23c8c6b20360f4c8518f831fb61b9415b8461193532c6635908299470ad415b8f8495eb) (ReplayFast.packedGroup 6 0x16bc2cc895b0a45091e36284b90e6612fc24984e2808b0e3418980010e6e1cd4398873302da091c02283030a6211c42a0855517922f744a5894717be3e4c291882b0aa216742b385690b322f6c5ec86310baa3a34363878a8aab01cc72c44718606091c022810900e60c4c00084b1097e15542a5847b0b2211c42c68e6088e33db487a84708b233a0c2c6c46117a515561818531048e0114039838d0626000439b87350e621ccc0b6858d0aaa396c5ee894b128e2f7c7c98bd90baa148c41586310aa221b4740878b1f5615bc6f68e850da2450a2aac58d060600042aa863517b115562ab83030a62091c0228073071a0c4c00087370e6a1cc4399816d0b22477c2aa8d8b0c5e0e8472f8bdd1296251c5ef882b220a1754291887b0f1615bc63586c71cc516460398e0a8b1b0c0c2988247008a01cc189862d0b1a155c2c7887b220a3db472c458d8c5a0c0c2988247008a01cc1db831300021cd40b68bc912963e4c201882f009a221c0ca821323164ddc74045558a62155c2c7887b220a3db41d08d8a860701cc72c8313000205b4181854b03321c242aa87370e6a1cc47368e690bde165c2d789450a45155600084c3097212c425f91510a5339b46e68d8c8607091c084953300e60edc1898001060615f41ff8bcb08c239d2181c247021254cc0008bd308c20c0c74144e397be1b245ea4247800212c425f8db7242611cc12344718aae18d488e43f380e60edc1ff42478002091c5e9439f876e0402181ce310002252c39b873506760d040b685410a4615b42b483031be63a3c1718bc2848f0004039873117ba13443998bdf12960c4c5e483b70e6e1cd425c833b068212fc0b683ff0a82148c2b6859d0ad20c0c5ed849317861a245ea836909c506662a5839e80e70c4c000807308e20fcc71f8e291cee1c440cc81d7039a35b46f48e0f0aee026c2c982471cda39c48948daa833338a43888e770aae466443d8879220a21b47c681990a5236dc6b685551bd20bfc8fd8dc28ac325449be8be28aab3f8c2aa455d8c9e13ea2acc233019d14a62ab920a88e301cc73b8e750a960e7c38c8e7c812311c42c7407380e6383c3318e7c80e738fc1f980911ce214ac18980011c5234b42ac8c6b10f23e340398de9113a14a2039c07310dd15660e68e0f09f637a22aac1451b8515166f686c506760d04716830303960b8c5e34529862646b40368daa89f71cdc39982651aad11c66bd81cf1bf10eee384870b073e39d2048c3bb07e634b471f852b0ac21b14048838d062639b431785c3237a21e42388e750e4a19bc526878a88e30c4c1f98d2d1cda46f443d91051c7e14ac00092131b6e01147c943f3812239a21ddc09b1c1d0246707809b012239b42a0839f08e2000433088b11ce238fc2e185410cc200042dc85690aa2379c1c685311cea39dc6f4866f02ce45f43f48e29013f072c04f439f80021cd439892132a661ae2048c66101360e7c23885410afa10ec18980010e6e1cd41998731068205b42ce8523003a06540ad8a0b0776024450a863b24c222421ddc733143102462ae85fb00ce180c1dd8837220a130c25c873107e6461c0488281136902464a584fb0bae23840488f931c7d13ee6f781cb1c5d0e7e23884fb073e1984224439f800215041cf808b06260d1419d87330a52369413a8e8717a22f343018bae8a53197470f44fb800215041cf8e7088e335b42a083b70002130c25c83fd073e455c21c43178b3a148a189c3d3062e0c4c8978f48873f159c3234313862e0004026831302b6202c1cf8d3b1c9d0e7e18b80010626202c026815b073e0f5c734439f9a763902189c39f055201dc03c84711c5237a46e182e1039a3f8c3f5881b062511c62388e69073e01d418b83d3098612e42a0885c88e30e7c03a84b9062e130c2388e130ace10e2238c39f004a1cdc39a816d0a461504734439f800201341e980aa862f0c5c1e9839e87cf19e473b43a38e1e38821cfd12f1c7d0e6e2e1862f0bbd0c5e18a83e507a635b40009172862b39a404ac16d0a820252184c64b1cad000600081dd1c1d0b3e01d8f6c85571cdc39a83950a8907ae21b937d0bb9069639a87330aee1bf20ccc3d7074500ce11a85f6800300cc73481eb0002167c2cd833306760e1c04ec7310e661e1a000c16d0a8202540f5809d1c52000467c87370e6a33bc29181991c7200ec7a481c30e6a1ccc15581a50e3a395a155cde31caa027c3f683092349066625c833b0e660d0425f8e3f07b20aac1818e1d033216d44fd89d10dae124c4fa419986820cec18181c30e6637a417189ef13ce1b240cc42ab85561c7473e42ab8e6a1ccc0d2c6fd027a1bfa0ccd0d1102502760198cf91ae207ac6ae40958e6e1cd41ca82aa806700cc66a407180a608cc8984033806633e42be81f703860254038806722d60f7c2ab809d033213ea04ec3df00ce45a2038c095006633e42be81f71c5200040e1816d00e2378471c80650ab2027404f886d10f206941f38e3b0832391462d8e430137196c04d41a58ab221d40ccd16d0c5a026c721409d9c721cd43998e49006a12442ba8f530a4a1c1c1e982db034901c60e1809507ca14ac0388309110230946f44071838601c46f44095806638a439a87310e121c4473a854b0d7225dc167953280e3019418b40358e6e130c1a384b90962392471c83950cf1))) (q (ReplayFast.packedGroup 6 0xcc6f081cf01360254001808b008a10ec1898001006900ce02280050c6a000c18982cf220a21ec6c4803303ae377a019c313000600140228635059e441443d8d8900022f6488e855307790016001808b01360254022843b0812026c04a8003008a10ec189800109862f2400280331cfe073c6f78d4f0af2021c45382631705001604d8095000605b47098e15039e151c1558dda8007000c00280951c0e001400180951aca48a41098e390a82011421d831300021cdc26184b90e6605b401991df1ca2361c29883a1105e221c048862d0c6211c472940918e6e1cd48c58e530ace19245058522800b011421d8003000200146b2804d267e011421d84c30972444a002c0050122027c73683950e6e1cd40b68547006633d4291409f813e390c0198e00813f154c0228633062614ac04f858b10f6441429a8001098612e425884bf0a51027e3848199072a1cdc2618347097212c40b68e6d1cea151c38583e68123001473f80331c2500160028d6d1cd238fc022807b087600040488d4f013e0186453826300c1027e0b680910556152c70c816d01220aac2a584bf096211cc02286351ce2027c23081491b6d027e0008d4f0c3633fa048ce0f1ce2011431a8de902da1cd439b83950ae2148c2a5800109621cc425f8e29039a2f645ee864d08e61ca45e98bdb0d1239d2039cf9b006b10245e44005808a0c4c0008631000a35c46b185531aba00d46a68fa70a6a20bc42080731aa202446ac82631a9d02460e68d6080e718c41cf4035808a17ec21d807100c1001671f80350a9639a425f84b108e601141c585530a4e170c18987311cea00141ce89fd1a0220ac882878b10f61a0c8c840058716154c29386310b860c4c7148711237a21ec88281eb000a3db201ace69009a011431885fb0ba60e5421d831300021cdc39a816d0a46065401a82330cce0f0c6734035809a00040ca82130a4e000c189816d00e600d41d191bd10fa0e6a039c04d0002065410984b9072a05b4258873709860d1c33c85530a4e0114189839b111210dc418887b0a6a46441dd8d96808b026c18a80030122011471c8d531c8901160488e59008a01cc04dc0031c9901ce0398164808b024472c80030136394c02280031ca6022c2be83130002388c0eb840506122f32022c03b008a149c00183130e6e1ccc3168e070aba378c66980651c4621bc72a856f0f8e18aa04dc0911cb2106473840919c1e396404d80910aa601143178d6d0606441418b80450a4e000c189816d1c52075c2c7887910da0fbc723854b055600d404f8de087df0c4c01d8e66862f3964022809b0c5e154c0488d6d0606170c0008e290d02149c2be873103ae1c4418b8bf117ea198c39443178d0212fc25884731cfa198c4aa85608607154c31785c30a4e0c4c000887b1116163c6c481d71bbe18246a742679b12376a04dc091008a000c71c8e071aca154c31785270626388c0eb911d10f644141d085591b0d02460018e4d00e700040394045808a026c736407387ea45ca022ce1509c6195c70f400380e601140018d8b1c160edc26184b90ac5000e03980031c7e01140488e5b076e099c73083171cba14ac1898001098612e41d0910510f638940e687111bca46f41818e5e862f00cc70542678a560c4c00084c30972152c705803323be39746c583a1105e221c13382130736397c1818de5039a3892133c54b000206540268e2503ae35a2048c073076e04040228073076e02443228e6481231cdc2b384c309721ccc315843104ce382a022c073076e000439b84c30e6a12e4399816d088a01142a085670a4600748f780910c5610c444e826706761ccc50c8dd51241024632486451c3d01162228e3f00e601140488e1309c639fc298831309f637b41f980710aaa3642048c04500e60edc189809107fe339a048c445008a024427d807309c6000c1db8001098612e431a8def039e35cc18b8430812301cc02284e3076e0c4c1f7809101161632048ce15080618d46734045888a01cc00080910b2237340198d910bba01146bf4591888a16443268e13088a1644326809100e60edc26184b908620116000889d1b0a376c029800300e60edc00081cf008a35722c8c091088a000c03983b70002130c25c866b060616442ee85df00e236040e783171a99177e6ce81cd1b4517761db84c309724c722c8c3b7098612e46c8856380a608cc8988430812318b42228e3f000601cc1db83130002130c25c85910bba0c0c0488e7f1bda14c42aac5630741024625c84c300020edc0398445060638fc2aa8535220a21ec71f852b0aae01cc1db8313000236d418b80908bbb18b42aa80010c9a384c6d0889d1bb607346ff4591888a19040198e1e8b1b01cc1db8001062e35722aac06d01de210a271c7370e621e4a238c5670c56099c2184445876e01cc08043f3876e0fbe26183ee873f03bc22240338e6e1cc42a38032862f0134022c075267d000e03980450e6e1cc40018e430a8e17bc1cf86411c95000e18980011792000c1f94303913a10c2001c04500e60c4c00087370e6a05b42a08303000639242b4894b0a450c0e1db87370e6a251429182478ace0402001c54100e6011471d831300021cdc39a816d062e091c18186311c8a38042b384fb00063782123c001076e091a18bc3b71c96191408043038606255c18b8bee8607) (q (ReplayFast.packedGroup 6 0x3c0a023c39b062e026c1c9804707ae023c0f18fd0811f023c109839d07260e6c02383d720e20e5400e802b04320334660408f87360e4c1a0804707ae3d6c036855701360c5c0e181e91fa20e7c04787e31f1a0efc1cd839307ae0c5c04d847f034641d424281471f490e7e1c98043073d07a61cd83d701360c5c1c981e383d240620d1c1c30726068c0f18ff683471f8c436806d0aae145428f83930346450c12782db20e61c1c3af9076808f0e4c1ce839b062e070c04d83d3003a41bc84c8531205607a49a090551fae4004023856507423e1c3f1886d23fa051c7da43a1803a00ac1098219019a3c621a0c3410e5d078e0f1901886830e6c1d0866306820f5c81543a1873a0c5c04d839307460e841dd81e920ee0e6c1eb8f191fae42641dec21912e10eee1ce8ba287430c5c1ce83a08747026c8aa83a1851a2e8a1cfc1491ef90e761e9839d0892195c84e839307360f5c83b439d8ca611221cdc09b062e0e541cd8ff903c6407a1cdc39507363f4c18b809b209a407c0f7907d028e05247d48f7f1fc64314296421586f208521cdc395062e026c0f4901e862f007401283d30156026a184d02307aa4062181c30320d60f5c843430387b60f54837409b81360e4c1ca830927160c5c1814347939e044c6ee43418726406218bc65d09fd0c2604d8303062e1974184431787260e5427f431589d6131a189c6a705410c261ca8393205d0c0e1e9844901350a861c9839905410b3e1ca839923b50b2e0a18478813f13b404f409b872a0e4c04d8ed51db20f5476e409b872a0e4c1658395072641ac1ec907a812713841b3811e810f0b3c043809b07c20f541f18093072a3b6483e81ef203d026e16780930136021c1ca907b07b20f5c76e908703de408a167c393013641ac1ca839320ce024c04383db07ba0e4c76a906f03de4062049c08707a6009400e80ab0136021c0498edd072a0b3c1ea8ed8859f0e4c76a42cb87c60f748334093810e252c04988e08137026c0f5419586b20a2c74d409b832a280421d809b0557218427b409b8726026a133c16902d61fe20cac08707a60654224424786d6205a0cac43b03d613dc430845d032a238485e8d7d0ba61ee49c48971051e0b2a0b2c357193d027e1ca83992651021e04381ea81230e541cc8266810f027c27b8087072621840488164810f027c4f9835509aa1cac1c482ab088e07ac46488e11416091c26d84ed09d2021c27a88951432280c490885f0bae17544f0836f08961b3c36a92df0952208406b840a848f027c0f5824709aa1ce41c9830310c2026c26c82ce86070e541cc84f509ba137c501932914310b3e71f8e3d21a9021e1c984db013e1354255808709ea21840b2c09b1401021e1c9839902ca25ec50d80871b050aae04f839320d5099e49293291271091e04f824704ce1ce41c984d909ee026c4304267941e099c084928f229a28043ea88b9218e1a046c1426784ce0a0e6aa88b684cf0d541c98399218e4924340847b1401091e51f84d50e72143428f839311d20594005897b10521aec50d88b708f242c4a19409f813e27ca0f5c02f004a00740159578833302a42dc4195940225ec4e0409f813e28220b2c8e90016271204fc43b07260e541ff8195013e218485e809b218e28043448165141d065621d8393072a100426d8195028e4bfa0cac4dd09c224920b2c5af01e3282c22188e0813f1354279409b8f7242f49cd914c813304f487240958c2e10ba048c7b9217a453423090c6810f506423a4073a06212147cb40718b8e172c13c40678a0e37aa031c06300724c3a032c4512a6a4992030c6b51d8101161a985d9099a1d0201dc7190a861d148a04035806a2c442c18b12806f11d493d8476806b161c2c48b8c806740940e9900a800b171c36985ee800300040028e5880071ba42494001800200cc9098db7000638a46778551062644bc1fd83f907da35b47348e4d006e075c033849a8067000c90880010006202c1998341240d00160008003000a39b46e88e0e800b00cc01a8d5d0002000c8f085d3068a0ccc01a82430876001401d800319de130c25c84310c4e01d48994005800a00ee00183f1225d00d621d800319de00d404a8246806b0004001880b242200d435783850e5100d60018061007633bc39887330f0e00d4002856f008a345a030c00100064784141803b087644bc677833b0682101c03085772a124e92030c43b000644bc01d84072422000440583330682018410d84b906761ccc1a084bf028e0c0424a870080c3000c01d8cef0a9a0e4c39a816d26ee15ea022cf131d1100ee001912f00660fc46b640338876000c677808b006644bc2cc80448067022c21d800319de44bc01d863100c2101c2b8803280c3159c738403b800610ec000912f007633bc2a6839302da018404a856700090186045873709860d1c25c84b1080e0aac33c85451d0900ee045843b000633bc2be803b008b0f0c203403ba25e000a01ac6351d1100ce31a86311d01001621d810080070004022843b013600146a7808700c2026c00080950006022c022843b062601ca002c0331c02011400283130006026c04a80331c2618d4167910510f6099a019c005013602540018313006639046f6803b0a6201947c988330f5200d404c81cb1c5900d604d80950006011407880f31b5e01c46c840338006) (ReplayFast.packedGroup 6 0x40449f89ad0b0a0e1485341018a2a14340668047050200fc28d851f0e0a0e147b990a9049e4022023c0cd007e146c28a850d0a3e011c382810101363d3a080c5150a36147c286803f019a011c382809503d612144d6890f0886133c8248f4f13c21ddc0d1409b9fda093c82040958202158c2b283e7012a146c28a850d072a147c382844507f6026c295848501b64954a8a8f26820315941f3855d03d60254066828f007e14542868395004a00741cb83731ec2081487680d5033211141fd852b03de33c492a843b0fb21b242178101097613a48f4833f14590666066820506e60f9c2ae81eb012a0a3c04d81ef087610fc0cc81e88ac703341ac8bb5019a0f9c147851b0a2a143428f85628acb0f9c066828f0a361454286851f0f0a15842b1c09b090a1c14a4d83fa87cf03341478359007e143400e802b090617ac3c183f30ac615941f34563851e0d6495485628acb16c40cb908c8ac747941c34561819a0d648e9803f0a2a0dcc10282e72791157626781ea8ab31ddc42945578f024d522aac4cd0f59154e6af81c703aa401a2a8c3851f8a3b140e8900e8a8b0e140fc40cd83d6133c06688e0877b55fc43040cd83d6033421d8551077a15122a8c1eb09be033421d84f510c21ee496c89708a8b263449c84e125cd13ee0eb81d31d6111c63d784fb038a550a21bc7850b5e1c9a1dec3bd083f00fc06843bd819a10ec0f583fb09c2133c04392e508e107be1fd852b09c231048914199872a0e4c2d98fe881a31ddc95240cd83de0e4c1ca83ff0a36143420f85f3086e0344066908881a310dc20f819907260e5420092291faa146c28685f30f020074015909301a20ef478b453989be4baa20fc395004a00741c9841f080614e4148933e883f107c3c184370a36151499c90288a8b107c3c1803f072a40d495b441f803a00ac0688437004a15149da85b324523f542a882890cbe107c7ff9053038a252a2a8c51b0a1a17dc81383bd1e0115161ca8393080114e601f851b0a1a19a433387830bed10de21b835b072a07ac01f851b0a2a143428f843301e21c1429ac783176910de1ca81eb007e0e5c21b842f086613b406a8921269e14aa298c7990e810c6e18d89d914be1b5c515448d891a3f5227dcfe10392403a01fc1eb11c213ec26f803f0bf6186c4ce836d0eb623143ef8ffb124113ee27d803e8a5b137c3aa44fb812a286225cc369113d11ee0bb8ef287af3b5c76d83d71dc910760438a50819b033450a43a3810e257a1a3c5d30c7213da18dc9d90d961b3451842a1a5ae41b2047c35f252900fe01f843b03d617ec267808f068e11ec20e84f510be218485b87b90542055408483a314010a8618d834d0eb6273c51186b50541107629481ea868f11ec3bb808f03d6133c01f843b03d613dc50088610746034c3dc81091bba2702047c47b011e00fc20e86290eee0dd43b68449087623840f584f710c21ee43bb8375068e4bb45c48970868f1ddc1ba81eb013e117428a850d072a00bc012801d073200ac2f185b92622022c0a38149012e34c4a90819719663f6c82e8ca313223aa448a408f83d6133c01f843b0bf6146c28a8025003a00ac315841d084214b439884b91272240406584e109ea217c43087b9068e4bb427d8281011e081470690d7242914b601f85fb0a5612e60f5843b097114ae0438a628a53137c270893889f70e541cb898d1092242a048c35b0eee0e1a01fc091007e27cc0ccc39507260662048c1eb0bf6027c50c892103d6024495688c5104e21dc0f544f186de1ec2271c281011d12e6267889f06de24820ccc1990801078e0f188ee833314542868395072606641ff431386ae0e1a108c2111251027e04a8a0b013e11ec04884cf09720c4c233c43b08cd0c4e18988e509e2218443287b90f3a3cb427186a911ad027e04884cf0886027c43284f0813f110c23d80910626133c25c879d09c61aa404f89230a4e245204fc01d08f60c4c01784b908861e7427186a9024a1edc27d809f005e0094191910f0282052c04580f901b6265c4d18d271321149e9728f2c89f7027c50144e386b61ca479c874d0afa174c25594930c6d12e604387731429126e3b98322890b021c4da446789da0e54012839700563e5421743f1a006415a04ac47b0eea025425592c3072a00941cb802b08cd025604a8775090a0fc488344858e66196c70687c888f7021c50a447191f24bb44c244678c2e03ac21c4445810e296a21bc4cd14290fee0438934812b0e541cb84ed01290fd64b1893f120a2334a8c895687e70d842f5874a87e30caca3c43ef9e5a213c23343ed82be45e479643d585360f521f3c50d0a3e1aec35f83e389ae0f863c185eb256d0f763c180d287b70d5c94343d58d520efe1af82d487770a6c1bc945087470e4c1cc83a189ae11d21cfc29b06e20c021ced10109ed0e6e1b687b08683218485e90588123136c26f84e109ba024218bc37928990c260f6819686070a0487d41ef807e27ca0f4c08713ed079e360872883c724b406d89ac834724e406d89ba819b282c2ec897080e701cc80f409b810e23e2047c3731f41011e1b990ec807f026c1c98317073600fc18181ef061100fe18b809b008e079c0f7839b038640347f3803f0fc621b48a181471e0900fe1c983170136011c0f7901903da3f0c1ce902d038614e401f82130f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50741c386c7083e53bc004837306ae0e1c161856304760b5c3a28205276e150c0d190cb0cc209cc363941d083e53bc36886b90d02174c86685ef0f0e14442e4937526e6483426780d5017636b49809437024e3a7421d826f1dda2dc2368c54306e60d5c1c38745193e1c7c2f793730a224dd2363c23b05ae150c3a285c70c8217ba139c27907f609ca330c56305860dcc1ab83870cc21b1c11d947c8d8f0dcc2b181a3219a432c10290b326b6014c36346618ac60dcc0d190cb06ae437c1028661003b42cc0c5805300391b1e8408c8f2b051986161856304760b5c34085d30176002c7768af68ac7068c8668373219608141ab90d7047a0624330856301ce560a34dd103020119e607c866f8f7613d2330c357040a08f41b981a323e6151c9db90df05ba3d8403f8100858708140d1835706e60b0c9f98ec685870dcc102866121660d5c0d182c30692053c9544661834638348668373040a1984283915b04e619bc64781be8cdf198429d814926e515462a8866f03a63c22337cead03ae3f02330c37303463834865835721be014400e465f80021cdc39a81f310e206b415b465983e611c449d465383be445a327d4550866049c2fd8be48c9b18a47b046498f7603e2323c2cf0ed918de37a86ef056d18d627080b88c67030ca0392ec8c5f137c265879920b1187e1e0809680db081413990dd00da08f2269c4eb0ed10fbe269811307dd08e6311861d056d08b611682390691095694f825485cb0b941708fec8c2f3e741718f888c1f017c473460989da3d92300c0a7014600c22fec74d095612cc3b690df0839178e459914a8bbf0d8461f86a5220e179415b42cf8ade441c2e382ce87eb0fd42e3869f0bed15c62e38571056d03d607a90ad02ad177626584f28b2345343e0933a823f138408f458f8ce61c64381458d89da103430e84348b171c0c8a986fc803b007475f457b803a479a2b2c01d0fed158e00e944a8ac3007488c455f803a1a6a2aec01d1d7514c600e860085bb007416e452b803a187a294c01d2509148e00e92628a3f00749bb451b803a548a28ac01d2845143600e8dd8890b00748d540e5803a0392233c01d27c1111600e939e885f00749e0441f803a22ea20ec01d22fd0fee00e931287eb007499e43e7803a4a4a1d1c01d0c1d0e6600e86ea872f00749824119803a04621cac01d25e90e4e00e92f28713007482d431b803a3eaa184c01d1ec50b3e00e874e856f00742914031803a00c20f7c78700bd07ae026830883d3133426f853083c7176470a41b38e6a12c439884bf0d7617e42a48474834f1c642fc913f08e9068e70783851cf9059e0008dff1b9e0adc70c40f18e3e253a068c0011b9e361410c8e14819b1cd4399946881630074121823f016244b204fc37522ed025619e832f05a1021e21285ba80db00742a39312807f19cc672402b8536515a012c6c521a500764708095019a07ac00e809f004a0dcc14082050ac21e04267841d088607ba012c1eb003a027c2948095007e146c28a850d072a147c382802b135a110c2678087136a13d43c087fb10be2184a3f89a3216e1ee40478f2d004900ae0f5809501e202540f5801d013e00ac496836b0a52078c0b090bb10be4d2a015c1eb0a52110c0158939099e00ba015c1eb06d6036c0b090bb10be110c9a5401d83d6007404a80cd149e24c422184cf0056297c463836f103226c2015c01d083e1112012c991139e137c945401d8e12033401f801d0d8a00946d6802b18d20b3c18d402b819a0a040684025803a1b14384809503d600fc28d85150a1a009428f802b0b7206f438281b3070a4ea426783f5085e14a401f839507120e4c221858509ea429483c90851ee2401c83088650abe01b40d18167049e0c3c3ce81a70d8e17f488591a283670074362802b01a3145404a850d0e1216e4701402b803a1b1406681eb007e146c28a850d072a0e5c28f828b0e0a00ac26780d113761b240d989a481a307ac04a85150a36147c28687051e8e078c0d18047888600be1b68818805700fc1ba888e803b1c24066851b0a2a14340178025003a147c015804703d2446c2f1870501a20dc41458b8907321ddc1fd80db07ce3d3a1ccc0d103d6133c0f585290a2a146c28f850d0e0a025401f8395072e10cc21c843b09d213d437e885f216e3d3c0f1928b034507a60238709012a03341ac803f06e60a047b0820501aa07a46348b89073236b43c387310746386c1a443a3805e007428f82a72102435a1ccc70903d6145428f86ff1a621ddc3b08467099e0fec137812725fd07a601f80cd1ec20354102828106e61c2404a83590a2a143401285b9037e0e1c0f483990e661ddc17e841d1c220e8a1ccc2ff0a2a0e5428f8399012e1bf20f4c5150a1a1c242dc8dad03d21214496925514ad12162c2903683d3258c92a8904808f00fc0668101008e1c2404a851b0a2a14341cb851f0e0a07a41c292a50ffe1bf2217c5150a36147c2868705012a078c7b741e9807e033408080d103d2011a048c375012107a628a851b0a3e143401f80cd02021c143848395072e07a40cc43e7807e14541ca83970a3e07a60f481b30df907a601f8395072e1d8421c41999ea23eec821410186e60a0487640d1812a07ac01f8485135a243c22184cf13c203444dd40478e12025406685150a1a011c14582810b72) (ReplayFast.packedGroup 6 0xb4068837306ea03c44e58163131103c6287852100461ce40b386bb01a20dd41b885170dfe00b404d837302da03c44b3898f135e24f40bb86cb1fbd03c628785210e721aec0f18903127625644a084e706a603c20f1c16f033a3faa0b3c02d01a20dcc1ba816703c626244b3821d1275078e0b3802d01a20dcc1ba81e31396058e4db816312c1078e011835302ce00b404d80d106e6078c4c7893d134e0a5c0bb830b21de15520f1c16703c608760ce809b02de3fbc10e8fea83c7059c01681e3128108760b3802d0046026c068837306ea0d8c28e851702de05b43c2871f0c5611c410e890282cf00b404d80d106e205bc0b6896b137a250c0bb8fc91f8e1c7c238402d81a20dc41b98167132a0dd44f5896b005a008c04d89dd0aaa22bc85d8ffb11b508661a985d9087a22520b3c02d00461ce404d80d106e60dc41ba83630a3a145c10c874f0c5621c42be85b5049e08744b389a7135626642668166849f29244e5824f1311087628e850f0e7217c42738257043a271c381903a843b0a5c10e42578cb225f430190430e3e40fa10ec34f0e56147428b850f0a4207f475a8825117e22e42aa928b1469086628b850f0a421bfc35d904502de3fac171901283c7026c011872b069e03441b1829703fa209445c855503c500b60118739013603441b88375121200b44938871099a15f42d885b51256246c0b3c43d0bb21cea016c919126e145c28785210dfe24bc35d86cb2089008e068802306e62434484891303fa0d2c1b8891906c60a5c1ba89370e5a232c49387d325d9008e068837306e20dd40b7802302da00a401689cb131227ac4db816312c246fc07588fd01b63cbc79b8f3f05c23c9415a81451e45058e0b7816d033a05dc7dc402d81a20dcc011802901d60dc41ba83630a2e148401681630dfe0dfc10e816704ae3fec10c88f284af0a5c39687d90fbe3ad44628981247a25e20b3d49b11b5058e01680d106e6008c01480eb06e2006c064821d02c625ac0b388da843b006c01480c912d223540b3c0db1dd1058e39680d106c60a5c0b187d91ff623dc46887fb02ce238a0b1c0d106e20d8c10e8eb50ff6058a016c0d106e600a400d802d12ce26cc4c788d304ae1fec4d081250192030c39b425786e20dcc4ca83750a2e148437f8219135d08764f48983144e272204dc0d106e60dc41ba8363013608744c18a61139224cc4f489b303fa1cb41a582970ff21f647fd88f6843b0874068837306e20dd41b1872b123a095c4e5898913d626dc1a781fd052e1fe43ec863511f9095e12b80d106e6006c014832912ce234c06482de8653247412b80d106e605bc19492ad0e7a06662fd81988653247446287df1ff6235446287df1ff61cac068837111b623143ef8ffb117e03441b182971d6a234212bc37f01a1093e1a9872b13d6294c4db8297008a07f4452421d813603441b9837106ea0d8c4bc8a4913ba269c4e18a4303c707f414b834f0e5a1b6c3e5938911cd026e04d80d10ff60dcc1b8837506c6058c50b89bf13fe274c4cd8167852e0d2c39681fd0db61f2c796416381a20dcc1ba898912d224244b389731e5a1f2c85d8ffb11a1026e34080d106e60dc41ba83630656145c287816f02da078c04d898912d226044b5896712f2137c3468a4712e624ec26b874d0f063bda04dc68103c60344195809b06fe1d2a04dc1e30a4203441ba83710a2e1bfc2e98a0d0d020dcc1b8837506c60cac0b3809b0e9a132426b816309be08744de86cb08b508761a5868d134203c44ea416393961a3450f409b86ea0dc41b9816706c6147428b816f0f061d9404d89cb13d624dc4db834b052e0c3427081fd202a3f848088dfd0652093c17587df02c5026e39684df0136278c4de899525160d2c0fe821d117d026e365923d1186202410c816f131e271c0fe809b04ad0866365830d2029059e524892713ba269c0b389c283c7034437e837506e20dcc0f18383137d078e5308a59139224cc4f489b302cf0d2c27380f183fa225a068c21901e21cc400d80290192494c06840f18f82143c29082190e6203c435d86fd1c3103c63e0821906661cc428e850f070e1e142f880f10f4621c432c81e312b903c628e850f0e6217c429080f10f861cc40b387031c291f0e0b389688f830864199817302da1f043e183870e3e0b4a3e1c21906661cc40b9816d05a204847ba47c184320ccc39887a310e225740b9816d28360b4a0f1c1e312a51e8e0b7816d1c26373c0e48dda843305c40b9821906b63b1a10cc21912dd19660b7816d0cb1086610c87c087071a2c506421987061e8c3e18f0b02da08647e447c3803600a406447c182e205cc76347af9f8e3fac0e38ec88f530c2c7e747a39c1a437c929838320791e4e0b8817306b23b1a3c6c3b108e91d861ac801b02e205b4014828f291d061689d81848b8b17141014755a17a1ee41a788bd21cd106620c84988e9f16c4438473782263baa397c13d08f91c2e71b90de8e0727242ec89c68dfb26044b4868b13051bae37c8dac8da7030c49d46d18bc21b443b784ab096e441c19785d08da30cac19b91070d8f12bc2e846b9888a1f0a269c6f509a51986052818103e1172635a90c08ac706a4006441f99362a5a00ece0d00390b0e25d84c1092500760d18373040a0d5c86f90cb0ac60074330856306e6068c10283570586)) (q (ReplayFast.packedGroup 6 0x1b4e3af82ce8d730f3404b468da3421272269c61109a519c61c8838f09c22112068c4cd01a220a200dc4d70035193e276801a8c6f04241ed43e987160e342c183e887df1a341f7460fa32a3a72300c6f9093117c606a83c10c9d12261c8838d0262122442b87e11f45122e36683670262122a2efc3571f59168e1af86a929590f9614681830b4e07e21efd0611dca072c80343d987be41e41ec908487bf0f941ef90688ae333ac68943bf85360efa2b2c377258d15861aa88948abf1ecc65a8d250d22350a2aec27f1f151556266924f2479154e1b8828526d64b2c0d4833d0d8a303413a453189be13845bd452b9d9a072c7f741c5838a3b3c0e38fca838b07140e58eae80af015c0ad452388864ba21e7c5c7079d0cae2b4871d0b6d006e00d832a89cf006c27345218036155225bc01b096d147e00d86b88a3b006c300451b803615c211cc01b0471145e00d8636859f006c16745158036177a058c01b0161143e00d8564890b006c2b044458036157a20ec01b0ab90f9e00d853085bb006c16e43a3803614aa1ccc01b0a450e5600d851e8727006c28d4381803614521bcc01b06f10c2600d848485c7006c22242b780361072150c01b07cd095e00d83a282df006c1cc4119803604620b6c01b0729026e00d83928063006c184402d80360ada011c0310037008c00d837f1c1e0b8a011c0230036026a011c01b1292008c28b850f02de05b48df8761028e05240f98ef7034600b41bf82e282f70db40bd41e3867212ec3b741c9a0da0a8484883e51dbd05ce38e821c82e307148034167a0c23fd40e48fce819340147ed81c71dc500a62a98d5f1f7e073c7ee401b82ce0a240f18a110a42059c0b781710c1e095c00d88fd11960df4140867111a222bc022401b8a42095c369844303c613340b3851d0a1e05bc00d816d00520e1414083810be203242d186e501160d540b942578a42183c0b3816f02e223b4529892b06fa0a0433887cb04ad1b4e14281668c1f059c1c2910e8a430e143074381870a38d436941678a42143c28e85170e0a0e141be838102ce36cc6da90de8da70e141be83810e151af622187dc8cbf438c71345d9824e55c22d1c93b0da6176478f41e383c6237a234c18328f50d1622891611fb21252139c28904e50cee8f0805708f109ce139861b09fe13a4234833b08a209dc1a291030f8e49921a2c6ed06ee458413c86bd065e0d0c1a285a289ff114427483cb00050cee139861b09d20cec37684ff0f0a436a19dc46904e6186c22884e922c2124c87c87c71ffa0dcc19d93c9067a0cbc2d1c20d01ee03942af85a30e490cee19d8345279113fe228910300064ef2234c61b06e64bea20dc1ab01d209da139c61b050e16c413987850cc909ce2d882870f92186c36f8871083611a432b87290dd209ca234c451199e4bf429142738a86119c1b9827288370a1c2d888710f921bb437486df0d8a186c22892cd09d203543c28ba30e521e4c334839507ce1a0432f843b088e106c20a8e0d098e11a493284c9024e051c27f47d386de0d9c67144ff89fe1f4c3f1826f24aa33da3f1cb1d28122d8a3e9cac515aa024c53747c98b621e1439347c7a20645d23e1d245257e1da23e0c6690b8e19aa17dc2fb05ea0d223dac0fd00d21e222cac069015a16523d1c74522f505f61fe933080c7018c0e8817c8dc31b8415183048f27109483247658e460ecc3944237846e08ac17e403380663f523a7c4eb0e9d191e37690f8896f1de4a1686e70c1618442af872280df01bc32342e1896e0b82116c00104591af619a86bc8e9f04f4755473d8002375a39dc00123d51b463ba86d08e6f0d6442d470386e20032030c35f00c1119e19b846683d715040f5415986a2056237ec1c32a8d1aee1b290d88a53145c294465b866a4efa32cc4e917090aee1a682ba8c8f0734996452389d2148a30bc365148d178e08e93ac8acb147c2b2450d8a76219a1bcc3790a19119e1a284668aab13ac31b876c89cf13ac195c35b06ea0caa211c2a30cfd0e0e21f844317990cce228861e86571ddc3238558865313dc7a08e2684f70dd43bd827a85d71cc46cc42e586f60d22171c7930045093e35f875083c71cc4127836103c6437c3c9838505160b8a0f1c37d1b52078a171c32d12910b8625e84230925093e00d80290192093a16fc00900150ad626f92e884af4bb44be424f8e6214742878023049e0e141ad837d21be12cc95b85f30cb60a2439e8d4a849f093c045927d04ae03ec502843f015227c212bd27d0f6a1ee4502896f099e1e3a127c02312921cc41c2835b06fa0cb486f421d8782178a0f1c17102da0d6c11e802282e749f49a2815682cf266c48e80db11bd058eab987ca81a343fc89b404399e2511c956402da02e1c240b7816d1f3e3fbc7e48f7900de0b8415a80430fce369c824871b208d008e068802302c60cac0b9816d05a60b440a186a90d0200b40b780f10e3621c4238941712b9058e016802301a20dc41ba832b0a2e14840b9816d0dfe55140b780f181e2058c30b8f9082c70bac1728fe081e340541728f9c805b008c0688371065605cc0b6802d12860b440a491be813705bc0b68fc9109a405a016c02d02da3f0a016c02d038a0dfc80b402d82de3f9a011c0d106e2143c290816d0136008c39c802d02ce1aec078896b137a250c0bb8fc681e3) (q (ReplayFast.packedGroup 6 0x208217cc44907e20be2418c59d0b5200b2417c3cb0dd212623ddd2190e491b7e27b87bb01f50f6636f87aa87af0f641eb42f99dbe0be47b348238dda4382410c2090489207622a867e9037038404b4819827a47da40bc45522951e2609d87888bdb17b435f481389d2025c8a78492901b13a424c80970d8a12f492a884901aa217ca2a843b09ed20261878ed08ffb491495f809e8fef06747f947ed8d221a245a4455594d629b42aa8a768f1304dc0114489a28e04ec3b540f18f42162c1ad848909062ed40784483851e474a078c4890906162c1f084d70f121e842c587ed09121fdc241870107e60a3c2f5835b23920e1c19b8243191e48ec0dc8027028203c466147f78b160a3c04847ed8906162c24483e109ae1e8414785eb06b6474c5c48337047e05fc3c4ccc3194a342415f8cfa89071e842c5848907e60a3c2f5835b29921a9434c8387066e367c2d88395090512263d08adf09121cdc3c444898f42443c56f850109ee217c85d84888f43162c56f83850fda34143c087830eee1e8426784170a0213d442f8d0d16ba2da23d0c4cf082e140427a885f216e2da43d0935d1a191fb62c587830eee2b7c3c4c7890a02133c3f647ef812a49a416b47ed9a0e34340178c6e8e8b05fc86b82410e8a4f7a3f0c5fb01c11e2669a8d2f190a54645be45018f12140469742d9836a039215bd4d91ff504ce35282b6802704cc16c8012871b1dcc1c647ab8bda179401647a58886133c3ca475d85fa19ec9ff4671869a055a2c5c3b91a1514de39185370e5112265b4863518dd0ee656f87ab0772162c0058caf0ce230e49c487cb0faa42ec45c875d05120dcc64f832f16fa53ec67884888b170ee4338858b15be4bac614467187722da4a9d894d1a19162e26d8417090f1df496143b99a0a0ee456f86710a022b7c24384e10fc22dfa243c4cd090e13d443083550b164ba43dc90bd0e7e0e3c4148975229a1a04605810907b630541b38093025204b42c887a48ce32b7c1408359099a14041778b6910c2430a1dccadf0ce2017c697877b1a6a0ee44a68b7c8db3203436c467195be1fb428084cd1a7e105c27a88610f7219c23f6c4cd06b20a0439b877b082e0bbc43084f508862dfc4a68d388fd70db426680db25bd1fa63dc93968d27090c3498ffa8fcf10fc97447e3851a1ff23f0d38516451ed679e8f590f6a072c1fe8ea08f9302e48bc92ec8f7f075c51947b59eb23cf40e68f708f6705fc0fa871f05ad1eae26a8d0515be31bc1d68b688f530d4c1c747a19a1a34243658cc28f33030c614479589c21e8431a478b8a823a8a3c4c4431a091c862d887208e6b1cd47044007800e1ed22cac0070b29164600385908027001c0094769800e1e22007c007001d1b7600388208db3001c41f4505800e1412368c00710451a9e003878a8d2b001c3ca4693a79a1f62036c35900d9134626886911bf5199e2d986668ce34e2461446378c6e45322c5cc3b270a34da281d3b70b1514062218d0689fb1e14147831289370bbc4304489aa7634d210ac1a9042a0354525448796461af45bf446382ee1ea21c9c4ed07250fa63b986a507271db436e839287231e64414438fa49243fc2ee438d8dc614521c5c0dd06771ee4003835509aa45340ab80fd007a1eaa174c36f0e5a42ec85b82e90db50c8614d9261064106460c8923506750ac614d82b0864b0d6c29a401d85020072190c7d9117e4d745f380ef8d8a049c442406d851e006e3c291d2800f247c50384cf0ce21cac5098a07099e006c00383210ce1006e50384cf064a19c2003ca07099e138427988610f72055c96f806d140e138426784f310ca20f43388007071e0e343c087770f060e1452e88ff14aa03bc1f4801b1c0901b650384cf1cf619c200dc3c113f10046276801a800f01b4503838f099e19c4243800708ba281c267867109c213cc42f885100da1ce41c785030722140427e838d0912351c36c889b11321a4c008876914b900463538e72800f281c26786710642138427988610f720554425885f10a201b439c838f0a060e44280838d0da212246a386d911361efc44c80071e5a288450e849b13ad001e50384cf0a060e2c0088007072213f408a869508c51b461c78487945e28a43b98e7a80db281c270806d099e19c473d83250446049c279885f10a20e3c1c8838d0eee28bc2448d470d8a0e3c51089ed0da222144e6406d89ae281c270838f099e121c24486710ed227b403680611399121e1c7848680db0d3403687b2890f193c517406d86e20d6c50384e1071e133c33884f325d60c943b4885f10c2262c96f8a2f0f72035406d848702ae26e415180bb050201b47b047b3940e0e3c267867111fe1da63bb8e7a871f281c2678391071e1cb426f88448eb74ab46788be726ba17ec3ad476186d2183a3adc0d5024e1b1437247598c3a1482304c37509da18241c987930ed91c2e34e93550d5205b437487228bfb1cc498f935506be1aa425684ab0bce17842fe82b7066a19fc3b4861102d91c1637486df005913962288f8e868b04f423e8675297e0d12243c4e507220e3485d885102be48ac24346d187220fba305c6a90e450afe14b830d057d11ae30586d0828b0a5c1868cf2819b114404b813b027a13a424981450232525c203814f081e033423546e5a5c24dba307c3c10eb61d642fd86c50c1d) (ReplayFast.packedGroup 6 0x18ec99d8d188cdf01541d5872e82e70f040b9840681f7029c051808b0782133c3dd80fb012e563422b843b0a3a0e2427a88650f6e4e9c88840fb89d204dc3c48389081e444421880bb087619bc07d47bb89be13845b9469b8fc61eea138c033051616d40548270891b08c40fb427183ee07e4118c4e907821014908845124ca07048a540338f0a0d641188033040a0074140837311b6208c246869b04e2108427493c900061304466448d840a1bb409e92d102960c240288f9884e308c4019878506b20a041b988db10461a6c46184e907e23b2c2468271277a3a6425e8002891b0a04080848d1d66150416e469b885a1a6a461c785034608c4019835905020dcc46d882307061e04267827b0c2613d4430837305020074102835909d223b408093c92206141c37484ff0ada230a476c0e709d20354102842d0c4e1884765802d0a8e23b40a59265029a464a476c4cf024e1e241378053067e2c5246dc20524d602ac026927e90471124271837305023d1441186ed0cea04f496894bf02960144236482389c60dcc14082052b06440c411403384621e1413d803301aa47fc9ce88ed07e2112446d48efa176217c43b48db894e538c1c288db1d6612343c4878d0a82103c9028e9891db0e0c46fc4cf11ae1e549d9885891b73acc246871d0a82481424c40338f0a112413d878504620e14019878d0e3a0fc43dd84a729c620d621986e50ad6051c2dd8541091900ce1f887bb094e538c7598033009a45cc0558823827651523ddc4cf11ae1ece3ca8bb08f1b44d457a4231834608c403880b186e60074102828b0f021e141ac827f191e420400c88c10cc202c42d581a90bde383428c82a704d509fe1b9820505160d641818e0d04fe151c2f783490a32171c6348101054e040c323c1df026e052a038c2050aba138c1b9801d0516068c3c0878506b2170432385ab1b4a01c4a3d4647918241fc0658349004e486462245c186e608141ac83030a8e01c603885ee859747fc110828b06b24dcc0fb81251e76052c706837f0f760d220a6c14d1e5508c614587810f0a0d642e085ab059607b432382310e5f48cc12046478b820b2c0f685ab0f0a11243c0828b04f60d6405288db21190b2e2e085ab0e3a1c7c14581a30f020d64323929b23fe13a470683b106fe1e3439782cb22c11cbe8ff822109b20494397814a8f1b05fc9ef90d68e5f13a48ff813d028650543c4831f0f66103c392c8cd098d191e2e0871d0e3e1e14224828b1e8a191c22887250296213c24c8051240211ca392c6470f0a11241458f450b8216ac38f8143231a11e2323c78508920a2c7a285c10e3a1c7c0d1878104f61364323814b25c201448c0802709d210d4092800526ad191e145837f1e8a0d6409e8143063e1ecc0f886611c1a08ac06588cd016620d22e0c7850f020a2c0d183590b824a6c1108e0d0c8e2aec86b823d0486151c0ef85ef0e5e1c6628c82a706fe5112323c28b1c1a0884460835926e607dc79d807f06fe191c1a445c1851623043c2844911da1704360c149028e1b04376871928de53ca360c4510e4a213c355878c8b830dfc3c2844911da028414583590292051c2e0817f284a0b4414d88e88b831e1422488ed05160d640a388c10142068c3c0827b11be41fc3868027040e0d2441187250d82150c2e048df91be141c0c1854721720cf499048df8d821c1410488de8d831c9497086c10a2645bc5c148ed851623040d1835926e607e40fb8f4504764ccc647822b01960dfc1a480270c8f1eec0a581250c8e23a6886912709311eee09e81c10f7506661b68199113d079e86781e691cf071475c48e5a1ee51842da94f311c7152c38248e18a8e090c1e785ee91bf151c12188db800a17bc28c839891a71c8c393853d11a5235e58b8b07005e2c4246ac3cd0931234e27487270926452c1e585ba91a32edc3ca8b108dc31bb437045478486151c11e46e18e461c9c29e86c10a2600fc9fe86e0919b12fc33e83489197133463b48c988aa19f4a22802c918f110c63942fb8e0a4384a22413f827e0e2417d48c39e6a1c9218fd10d0e3a15b418f84988fc7110c5ec45a78b4e1f8a293c4cf0a4d10762d88665083a1c9a247c48f1189172626b85c891771ba428748a5958e06748794663880e101432b86632422090402a908c8d5b1ab4212872891370d749c9489987821daa44bcc8f048502162288493010a4582252c4a50bb922565b68b33008e2dca448c283248d223e37c8306911732f47968d2a8bdb0d8425684550e9a17b488348898a8216da443c0532101220e7968aec84e709cc27483c1088e16bc2448ecb07fe0e9c1ca487f90fe2bc2440c97b15fd20be417861f095a145243fcac312f62c0a43ec97b156121ee5788aeb005e2aa243ccaa515b600bc56b487594d629cc4bd8a7890e714fc1da48718412090a172c733040a0b92437c6630cba3aca436d4450a2d219e224885d87e2423a42cc4e1268d122622383c10911215e2218d1690a70a9c28981be909f12b48fa484d8ba200b2317c5070ad20ed420241c795fe2afc3178aec80d73c6c7b790051dc63f6c84f81c700d5210e26684cb15dd21060ad880b080909fe102827f04791efe3df83de907f359c6e98455093915ee14d86fb0af5192632484f690731154872483780025432419c3850cae090a410c62b000a)))) (q (q (ReplayFast.packedGroup 6 0x190432281830a9d08ee2ce86510476151222cc107191e00fc3c184590092051c38681a311d202cc2d3846d89d24dbc1e8845507291166083803f06fe0a2c22c8c8f11d2052c330928920c511660d1878305160d6409b8c8f09d20b7c22c907f071223341e8445991821984886951488630c1c37d8422820f00fc1bf828b06b23d140a38149020e51541e5842303be090432082a10de61b92211c5a706020a8c28741079e8a02940508e0d11d2169ca2a83cb020e143c32086510dca50940f9845921c208b21fbc3c11119041e120824302fe060c19e83891192041a0f5d11b045d0536117856b03ed00fe07183c1007d038e27484330862465420683f6807f0534274837f0516000c1ac83cb03d6333c0718435081e1c34152819b0f0e1d1401f87a30f560c663798422807f09043a88183196200fc35f42a581c60f341e5910d063200ce2748435081e131428685b7073207cc019822d054a008a18cc3cd079613a42368241048612440c0833d0f220e220f5c3cd07960fc40d1814d09d20dfc14581c300060d6431e846f0176012483f8149099e032c10385df0e6a07ac7ea823f0f46146c29d908b210e414418c8f8083d707ac0c191b10472422c27b88610f72055c1a6853688df0a2c001835908de171c31587770bde151c19e92ae88df0904121818319620cf4104802d0c0e11ba31ec37f05160d6485085bb08da012499981470196423424b820702fe2332236ce0d08d916ee28685c70bde1ddc315446d8482090c0bf818103060e2446492ce829b0a2c0a6821d2b1a525c0e0921103e105361458f4509d2000c0a68433086a0f2c904822f262e4432117c1f7111207c20a6c4e90516000c2b7814d086251540e09194829b000c145856f03463d141bf8359221a04f42ce814b045e38ac028814d08d916761458359027a052c0289181211a009c0bf81248adf07dc0f8854122e114de65d888b005e315228ac4e90862114e207870c87ef15bc82741a7834e11da1efc4c107b3115c1c488cc87a31364065907f2351015e2758869221a32b2001c3590006216c02b42fb8606221c11f42cf81520802043c6a50a2a12bc04386990e92213212ac4530485015e001805720650766761900d03963f9a027c4e907823b2c02785a9106239bc20690ab292e10c400280a329c1013e027872881f74a6c8ff9270810f1d2c1ec872280af000c02b828f05160d64274808708920f0476588db01f5013e1ff804f080d021e001805709d20a3c145835906fa129c0ec8087118616742598514810f021c12a41d989d21a94398863d0e4e1ca416787050d5212cc10482fb118600640108137029a3af2079c72711c61ca2076c3f7279d015e076845105160a3c07d800311a6021c8d784250e0a103410486ed29c613fc2be827b06b2110434d80f307fa0fe4064847308f212cc02b40f384f61eec26783c109d2000c1ac8e9d086203548ff9081104203cc0ba867907a2110c46381d9033a331a1e8c7f10fea42ec3cf80f90886231c31a8b6c80af0df441b8056838b071447381d103963ef20e2c1c51fe1021e374808684ab1c8c469853d097a16ec1e585671d3103ce0e58fff01e63bf2076c003051603ec1e8859d07be16a427483c11d9600b42be828f04f60d6434d825501d90f7ea7193fd0dda0dc444286e084ab09ec147828b0d361eec07d83d10b5213a41e08ecb0b3a00b420684cf01160ff485584310bf6035433c8443118e129c12a889506d6123c30740ed8f76103410484cf01921b1c11a843b27a613d42fd842110c221943da87b90f3a208c0768ee287a303ec147828b000614dc29e871b0b76234c1e58567097a112474c417189822322027c04f07a103ee14580030e4e1bb4a718729051e09ec07d87930d5e1a6c0e78c8902cd03ee14580030e4e1bb4a71827b051e23b434d8167046a089437490cf0e52152c01693d3039e4844a0880fa82cf059c0b881cd03a63efa0e7c3df0f7e3b4c0e78ff491db0a2c00187270dda538c147827b08920fc48298fff0d36073484848e1858a0d22461c3c11d96230c46dc59d0a2a1eac256874b0e36234a461c6a50e4e1ca437686e90e0a1aa4a2288c9020a187a397d00520ba073484e46c79d3a525c00283b524220154122417182e23f7231ec6a50e4e433c37487050f56145410486c682e701fc03a81f6806706040f940038066000c0b940b1850208141ac926f0605000e058827106e60a0400e83590782039c33a80032102460402980551c1a1c344618404800713a476582051c1a151c46682dd00064f22058c2710b6a02c405480010a8909c614087810f0a170464784e31ec215cc1b98281040a13a41e086211d9619d401688312b06060c054854482e700cc3c0878504f60d640b980d5070a13a41e08271011601d4a7084cf0f7600148a3843b0cf109c60198173070a035413887810f0a09ec1ac84cf0d361eec94d84a729c63acc2be871d0b520f248a586150e5e538422881272422174ca4b843b09ea09bc4308865217a1e7431e8d7d171d210675985511a9e35044204255972233846498635033a0952461c71f0e3a16a42ce82d71192452a0b9c38504e200cc3c0878504f60d64253869b29c603ec3dd84cf078213a476581731d6610ec2be871d106213d48a5820910c2219407088e10f721e742fd80bb1047) (q (ReplayFast.packedGroup 6 0xd41e0802700f6110c68d91ff16da101ca4b92db10e501ee9a18c43080d014601a802700060124028878305be2f745df8bb117be2f6c95e84df06da22bc85b860e80a3012400b8035004e1f8c06a83c10006101ca4b84cf00a204f403d40518a7e22c444c404986fe00d401380030efa0f042748407292e277c8c4403fa42219bc89e908c802f00d41e08017006f0f040714035806a00dc3c18448806f012401a843b004e4e741c2800306b200fc3c382df0cae538401b807f10dd00fe01a877d089100d6028878307e2009c02484e9007e01443c18035273a03541c2934311bd01ee46b879510b22ef41b48bac80a3014421f802700924e7400180350f0e0b7c1c2835923fe01ec0ad85511d6642fc953415b8ca2056c846407b975e2f445e787eb161501460138049273a000c01a878705be13a41c28037268600fe6a7889d00fe451a01ac02700924e74013804900a2000c3be85bf070a00d47598382806b009c024805100061df42df83852686133c01f80352049014644e87708093009c0288385028e012403d86570c96206c9469173048101ee2248049804e01440a48147070a000c1ac94551a9e01ec8b980ab0092090411e809502f21df43c1865108e243cc01b41798b7e11c41c1902280a3009c00181730efa1e0c16f80510876192c01b886f1a9e10e201bc4cf0c2600dc27a8861217a05e495e8bbb0f2a2c520bccbab0f2a2c22028c17305be1e0c1c281a3004e000c7a28051087e43cc11795150ad605e46a785bd0ae23284674853d0d161eba117c4e91ab63acc2a88d4f29c622cc09e8237093905ce224817283d704f411d417387e201461c29022807f2ebc3ca8b0a806f2ee43ca8b12806b00d43ca8bb90b062eda013c28b00060d641bf802700a201d40a382211576538489981a31c1a435c11e81df007e1cd418380370df6108c3d58786807f233401f41258df60c1a028c02706fe0a2c001835900a2114409283e505be07ac0b9813d00a907ae2d9844717d505ce11091ff08a2068c1d88e0d020f00fc0a19415020e11e2092c45105160d64092813d0e9e43e435c87870de61bec3d594e0824b47fc228837f05160d64092861f229601f43c4941529c244cc237814f21ae04141164125889206ca059c14b093204949a692888143115437f4051804e0a2c001835900a247fc110929b0782383405081eb0b66198a050c4e9253647fc1bf828b06b2028403e941508de538486b8001054a1d1c26c40a18782187c24c934d0c5e07dc22c81f080a3009c1bf828b00060d6494d8e0d045e0f94028813d014205cc0fb8f6b29c206c4059405186b2000c145837f004e3834117878305be136427491ff03460144152c789282a02dc392422fa53608848ff8449036607ae09e814b006e04943a28786836713a40a681b300fe01f40b9856f085608ba0d9c14d03d6451c2b9856e81671cd415040a18ca2166c33c824280a30f9411082df007e2324466859b02e63daa01fc4e9092e1ae4870951e806f13a40cd86f92a4d009e013803f00a202840548359028e11441bf828b014a052405984ab006d02ce05291610de61bec150842303be4232050c02701520144013803f000611443a780a502921e1c26b80b280a3009c01f800300a201963be8451015202940508147029223a42d383b108ea11e4032884f0aea1132083c1b3243502ce23a84770d620ec2028c003007e009c274805080ef01dc03d926480a302a40a391610892428402884530ffd01461bf828b06b2038c03d83cb078218f41524027807e000c013805107ca04f4228805589d2025c24b83cb0de6143a028c4510516014409e861e80a311247a2874f0f0e135c028907f09ae068c8c191ec80a3114402a805108e9009e01f828b0006009c05985b3091902ce1458451078212348a580e30b4216b41fc90a10ffe103482f85170062510a013c28b004e1244013831903460a2c7a28107191e032c322859b01662e0a18cc28b002a06042a2931b03e1009e14580030892009c7a2423b89d2066c37c8418807f00fc1bf828b00060d6428d813d047602a405284490cae42340ef8430847704f41bf8359063212fc32e83e50cc608ec41983c70cf112fe09e837f05160d641e0861f091a126425684bf0982115407085ad0df215ec35f8e2b0ea21e1a33cc33d04120c14379802c8b3b18ac01687ff0de646522a7c4e903361be440b8238891b12342a24319851611243c1865d07ca0b7c2fc81f70362143c22a83188a3700fc1bf828b06b2146c05480a1028e11240d188e90f06197432585a7284a07cc26c8397103613a41e584111192131a28dc03f0516000c1ac851b0a6e19749e186628a6f0dfc1458359075e04ec09b846f000205fc0c08e0d07120d2446681052295146e01f828b0892124632e864b03ee443421cc4e9087203848ca81c1092911be2a281f10b42446a236c8130fc22f9222cc5ad02fe23221d7c3c10932187c85080e0858705fc3f7414da21a0532115c307060a07849264107991e0a2c0fb81070a26446a013cc8f03460dfc14581eb0a260f2c08385690ace15b4161809f0cc207c49448787019608ac1758027054d041e1bf828b06b223042a2937320fe032c1158027125100fe01f878306fe000c083845904760124054870d20fe068c1d782070166177c2fc936f08da) (ReplayFast.packedGroup 6 0x16fc1e0843308760ff404b8493038215a42dc8541019208ea035c7890c3d00a614780370ffe12f40148017051e051c30f886680530a3c01b87ff0986131400b92a505160d6403582330d360b846a7802880d70a3c01b87ff081e130c26284af097a005c2748099089210441e9861f030a101409d813703823ccc0354099851e00dc00b843307820be2014c233044e00a4a7182fd027a46da029c4fb1dc900de029801700060d64210842d013247fc17a8037273a01d455d913329c2151c8e383ff076a051c19940378006005c029809905ea47fc216842106b20eac01b8407292e471c2d283b529c204ec19943ab8006005c029809905ea0eac2b385bd2536056a1d5c003002e014c04c82f506b2474c8eb91ff085a10841d5866b215e3acc3e28bc88757005c029842110b90bd61ac91d323ae47fc2168387066e0dd48408243062a07dc0a382f4862b171c2b3863f0c550abe7b5913304790266029842d0842005c0018359051647fc18a939d00ea2aec8998099238a471c9a94099851e13a41ff82af226a45bc1da84510666026424942af851e0a2c152854d055d0c66470874a862b0a3c001828b00a61084216803707e2005c8474053802e014c81942f78ae60fec44b911a85eb126441c8096854b0dd43ac417d8de605f2122c3710e6905f609e849c80bb036406b869480a70a3c14585fb000605f489a91c500a608cc64788a7051e0a2c00b81670549014e122800305160a3c0be80530bf6005c1ac82a50002444489a91c522de0df417a859300ba35e217ac1cf028e01340cb84b52692008c87288d4854b1f8c267861311ae13d43ca885f28822ef2122c00305160a3c0be9135238a45bc02985fb06b209142e983fb051e0a2c00b81670fc6133c30988d10c7213d20bec4e900a60a3c145801700060dd47b4876d0ffa187428b82f50466323c15782a50b7e03241e0817d0a290abe7b482ae85eb0dd4147828b002e000c1ac82f502a214ec12242f5a2220bd40c6818b0a9615343c48003051e005c7b4828b0ffa0a940e7814908f20bdc21d958d07e10bde26783af20ba2cfc270879509ea21843dc8f2d18a10bd614780171ed20a2c157c7fd055d08be9788bc680bb538c6a782f705ea08ba029c28f0516005c0018209044a014c02e9135238a0b860b3869a80bb005c147833704120a2c0298225044e081c19e805c855f059c152405d802e1484147828b002e000c02e82a50192059c0a485bf25761472152c7e3047501760a181470f1201741d582f880a7538c7b48d56802f005c1b98281040a000c1ac8e0d00a604f439a8125054a08dc3d582a10dd61e1a152c0170502014c1028f8b09c63d8409e81251c1a0d641b98735003a000c326861b0f0e1cc413fc7ab05fa367c4278750819713ac3af849c80a7005c1408e0d000609fc029823701961e0c320824f8bd2195c080807f046e00741b98281040a0d6407381a306920abc05884af09b23a7408c91bb08f1032e00b8053046e09fc1408e0d06e6081400187870e620bac3a380b186b200741028373119a13a48d084c7084e040405890810032438424940b181d2039c274801d06e60a041028359047a093c18480b10f1220ec0d693a280a7005c7b0861b002e0dcc10282811c1a000c13f878705d63d84271857306b2007446684e90c420a946479583019611a4029802d224219ec24940cb89d21cc43a387ab098e19ec1704053802e0dcc14082051c1a0d6400e88cd000609fc3c384e9054a323cac18f610c420bac27185730bf608fc23480530e7600b406586770cf6103c3a8817909920fdc1f8900b204a13dc42f88610f720c644458c4106290c66387871121290c5627b88610f72222c25c8b56854b1cc47b084e30ae60a041028359060608f43a38653098e104c7a2427f802e09fc15242fba45a0a9a13fc2811c1a0d6417287770efa1ccc00e8ea71b5a039c8708019019609fa152c64d002d04960da8124849f00640c08852846f0a04102835905f5069e22881a7229505e63988178845f538c8db9203114e44d490e41eb89d2126424a881b05ee15dc260931482f3135c8f640f99a9e538c09e8600806b374c44240278e660c5200bc2a5070a005c01a8003088e07ac3c3802708a20ccc8a58143028e070411b83f91d65009e01a81eb002e111c1e082a506fe0e1421d802700060d6427b88650f6e093c06a91ff253603e4045822f027a126442086fb02f108be00184f710ca1edc06a80f901164a6ca7183c7045e3aca127c4470f0e1cc41e08319027a187c40d8499095a130422a8e2b226a15ec1274319a9c60c641e3c14703b10e8624c881b0d8a17ec29641eb804e005c01a81eb29c6111c152837f070a10ec00183a101aa07640458648875f133c636879516cd0e8627494e3075e051c0e2c1c50f163aca18cc447075d0c1e3d5824285bf38ac1c4913523621d42152c027002e10ec11dc4cf0f662c3211bc451074108be02881798b72056e29d8bec80a30f1c2b48498809313ac0cd4037880e100429f88b0802f00d41c28017006e012403a807a8093005c0248034806f00d400b8385078213a41ac803700ea014203dc4e906b2122432094e080a3051c8a3949f29c101260a3958c802f00d41e0802700a2005c16f80490c8a13a42444049870a100c4058550802f01240288017070a))) (q (ReplayFast.packedGroup 6 0x4f4a75417d8782000c25e80e11d3a035421d80ca82f32a2c53e8a9114ca180c278413f807e13a41bf8385000a000c3bb817301da07141e0873306fe000c26783590146051c053861f093212f426084570d8a1d7c37c83891d3a03841a4843b01aa0a5427b885f102205e409f885882f329dc536880914d103b65468a8f150e29941aa84e1071d032e03f80cb06de0dac559403f82e60f0400284a70f020dfc1c2800306b22a1401f8179096a05f421d83ff292e1c74076417d8006001413d8a8507820bc427484cf09ea01fc42f81d90a3a103c4248ae882f313a41e08ecb04f6000c1ac887f10ea204c26084570cfa2334a22820710621474759417189d63da43e1415b83aa3f220a6c4e9118504fe1b3836b1545038e27585bf13be16e42a0815b0a760e9c29e823f08f2081c8c040b3a4da1fa2050d4e3224a310c984808303d5021e301839a80fb2a0c5458a7d152201d621e802e802f11b409383a0800b01d406a801705160d648ff8b89099e0cdc19c836306ea001403e929b05ea090c0a6845109d2000c78780cb095e038a03ec005002e2e241ba83630006133c03a822123fe13a406a83590516474c065843b010e0f0405480b3080e01f4a708315228d021e05092df087a29ba002c01717120dd41b183370006133c03a80d505160d64043929b0486151c00285ef081a032c071c43b1d3a0fc2065c85900fd021e94d8243047a1794079859f062a021a050cacb15fa4bc457c4099a21a4a7203ac0cb01420d64145801723a6000c0548b890132133c19b836306ea17ec89a916f27020bdc8a5821d251211442f6843b00e9032e05083590516005c8e985b511ca433c2848209081a1ffc17b82ce8143005c4334081a6be1fec912407f94ea29a40178a7a80eb227c43f403395f629e49588b02802f0a2c1ac801706e202048ff803300ea01fc1578e0d00021d9c09f861480eb02a40f881f70402060c2d080cb0f0e4a6c050403381020a2c1ac801706e2068c01981b100fe3ceca709133055e38342a3873505fa0fec3d581df03c2027c3c390f9059500ce040828b06b2005c1b8803300ea2aec0a388ad2266151c23e86fb0df202843c340338516005c0f881f7030600ca040c0810152038a075c359047e0904103870c81c70fc4224828b2045032e274819b0c0e08e2040c0170102032c1ac83710782038c2d680eb027a07aa075c4e9033608e422a817c81c70a2c24640cb8892005c04081b105160d641b880cb241a038c075832b0b6e1e0409e822b000a1b92075c5ab0a7644d43c38ccf0ea1038e145835906e209ec37c85b70a7604f411540cb83460fc42248017010206bc0d8828b06b20dc4001854526e6060c0c08e0d027e19e412282fd07320f9c2fd82f1099e13d487c885f10c221ec85b87b9016e4ab47968ac2816f3cb453540818516005c0f881f70306020401940a181421bcc01687ab10e1028667291c3060d020614581f70b4208040f8818306b213a41e0854f0f0e1674104840d079e090c9998179097d00ce19588ac802f0a2c1ac80330442005c03f8f3b29c244cc157911b1c1a435c28982a706fe08b200bc01701520a2c0198abb00ea44cc86b8359055e03ac05b94e10a1a3834274822101aa000c22480a10102451c2898e6b0bf600141538179045a4d7c1b187b125be29ea050c0eb016e0d641578e0d29c208841e580e30e3217ba00bc03323fe0a2c1ac81f103ee060c0bf801704020f042d080a1082a032c3c380e300fa1ae41bf817081c7000427494e11c1a1eac3a38efe81970d641ba81710195028601983c109d2020403e8f7b0666335a040c28b06b253842dd9146802f05fc0c1803309d247fc145835908920cac0d987811c1a005c24c849306fe01f41ec401784420d6404094e106fe005a019c0a1006601e603c814711d100ce05080a90065029689791bb047d00ce22480e306fe13a41f8844901420a2c0018359079a0f2c0a38149014a133c0c282f110f213d442f81890f0e0b0c01983df092d00ce850844d199e00cc3a8418986fe051c0c280a509d20a2c1ac8781031207b41d9908d0b761b920c4c0a503e61b04a12818310ea21fc0b89370830b0294274828b06b209ec2c6818503da16dc286908c830b07cca12818302e2145c24b40cb89d6124c24a851702764cdc082886c814302840658537063e08c42a240cb81420a2c100853681431124274837f014244348e6888d116610cc2e68d572756032a050c37f03461124274828b06b207c40fb8183030205fc897832b01421e0438f859f01c605c41e68497028611e4968878907120f4488840a18ade028200bc2fb0459000e00b8737000505467b487fd039e0544064414d8cb205e405b878881331ffc25e840f01420f0430f919501321e22050c449029a10ca001c003002e40ca04cc1c10cc100de050849880531cc41458359046a089411392b70e960d240c681891869000e01480d50006022c274803700ea0a2c9ce83c1228e10ec3244003851e000c14581850b7e0f04014918701aa00dc00b92a509d2026406485410b7215a402883c9024e451c267843b04de2252113c731046a089418c82ac830b00a406a8037002e4a94147828b06b202648ff81cf0e7a4ad403f8d6f1a9e1d9c09f849881331f8c46f4029806e005c274828f0516000c3ff84bd0052) (q (ReplayFast.packedGroup 6 0x3c625692b681db166433440eba16e42ec274884917ce4d7425e85d881d3215c57240e3859220da066c7730265032e27683e881671dfc385406386e2177a01cc03900c502c600180f081571dcc2fe40a786ee158a04cc2490df9025e1848528810b150c1fa407b86a218ca03cc003152d01de3ba846b06be019404d84ad0e96179c0b6851727a901c645f87d90eb501961af809b0e9901561ae807c809b0d7c359874a807f026c3a5400595c62ba43018aa680070d64002828106e60e1c002800306e60a0410283591c1a00fc09e8735024a012e15082370c363d8201fc003000a0a0470687830efa1e1430d8f61049e08da001c03f000a0dcc1ac82050502383439a804b027a049427480030f0e1eac11b8005040a15742718731050204f4092801d06e60d6439a827e8007012c002803f027a007400187810dda4584026404b800a1bac01fc03f000a00741ac80550f0e01c47b086270c42012c22884d7006211cc23b87512462050c199404b8006133c032804a80e31cc41b98281040a08dc3a38e0d01620baa032c00500063d842fd84f1009d0156274803f000a00741b98281040a000c1ac8781009a114427f8055046e0194706834909623c3a032c0e901ce046411b801d00ca2ffc84092191bed019600e8373050208141ac8547047a17bc28c8621054e040432393c880ab1e041b98281040a17041388c8f00e2560a026c87f10ea2534573403f807e0012013c8cd004d00fe00e8281040a0d643148dad1d4e04043778e0d05ca0a9c081810517fe533c11e4017aada02a42d9910d080d00161ac8005051e005c8e980032a760214026401789d2005c002828f00ca015425a800900ee00fc05583890046111c1e0807b0a2a444202ac06500060014a9d8085002e133c228828f06b2026403c8371027a43e457486b900aa025c55c91cf0bd20c0419e8255048608fc05d91730ce23acc3e584e514c902661f18451051e187c22383c10276033403d83f7034d01e600180052a760bc4042801707c6133c5748ab900f213942aa8a7880f3217c45784f500f22b1c879861715c90196002801708a20a3c053809900ca509409086511135029e228828f027a01542f4818301d60f92032c01708a2001414780992ada019204cc4e9221a026404b4065800a005c04281a3051e19842d383b100ca0884706837f08a20d640834065800a169c00b8085051e19841d8806509d211440fb856f0cba545421a8ccf079a103c08c8474810b0d640028785002e0a3c1c38337066a086c03684ff010a03ec0508273000609ec26780a715722a9c0cc8ac721e622947f940a795662b0c56887f7152102162d8841d21721834079407da17a02ca03ccaaf15624af4550404d899e43f2025cb0115e22b0c15f8ad0802f00141479033000a0a3c02580170cba191432885e30012051c0a4876b1136476200bc07d0292051c1ac8005051e012c026837f0f061e14274801726920a6c6a7883e802f00143c280030f06210c00b807d028e0d64147804b009a03b4178808500f211c4027880d078245ca042cb0116062bc403fc355071d01f600280090095013e53b92f114d901369b9817f284a0524168829b00f1012e00180050f06210c00b887f10ea0dbc11187b108b64b7c09385fb0d8a0354025865d0dc9012e00180050f06210c00b887f10ea0dbc3c2845b0d8a071c3f285f9009500fe026803e80973ec484d403f80960254a774017aa760016002800300fe005c4338ae925b629c2002c07f000a0d641bf803f009e538a01fc07d070a01fc00b84cf007e05cc1998181028e3aca01fc07d070a005c228803f0666452c0a3871d1d6500fe00b84ff00fa0e14274807f000a0d6401f83f108921c743c6932b010a538441a407d80fe005c00184cf000a2a4403e92db14c901fe03f827b0006005c00280f906ea2a140538333028e0542053c5bf07e211248488fff039a414a03fc27b002e13ac00280f906ea0d641c280e3007f000c54284711d6601340a38077066602aa00bc005007e005c0b8835929c60dc4027c13d29c6353c0f58fb30931005e01f813f002e000c00284cf02f2013c1e08181039e059c0a380a70c3e12640be913527020e7c0cb404f8b7e1cba00bc003007e00141ac8a85002e0cb4433814d06fa013c0a3882e809f14ac80b4017807e04fc1ac8185078206241c3833706c6005c21d804e802f000c17884cf042601fc06584f501aa217c43090bb216e057c00b8069156623ec1c58b0283130614001803f027e0bc42678189028e185430f86c502fa17ec0c68ae8831313a41e08ecb0006001454284cf06b2073c064857d0b5220c411a8225081a17442fd818908761b1a0c6c48f0a590626178807f09ea217c43288490f3a18ec57e4185807e219a09fc03f06ea13ac3b782a51ed209ec002800306b2219c09f81510146051c0a480a7264e187c1ec818b0fae059a09fca8d150e03b454082bf1eaa29fa050c4a729c500fe1bf84cf000a0d6401f8d4f29c604f409f80a10c3e07ac44e817c8143000c00284cf007e538c09f8179027a0dfc1c294e31a9e0d64050939d03d504fe00280f9007f0dfc1c28003099e00141ac803f027e1e1c398817902e60f040c08eb308e2028c0a380a7072e187c24c84ad08aa115c0be82df214106061e084e9000a201c0be861f0926) (ReplayFast.packedGroup 6 0x218485b924127d22cba076c0cd00ca2cf464984e1099a02c4559844309ea217c14c90bb1f463192066c065099e31e459980b106de5474111845b024e1b144428c630f02182a032cbf9019a03b403283570365019658c806514d24ba4a04843f0d023ca459840ed819a03b4270873904e62fe40d8835509c2133427a87dd10be218414c87b9217a317c99d8d7d042e0ba2076c0cd16322cf459c84df0d7a29a2066cb33019a03b460280b5156103b63c286a9016603b47948c7906de2a9c26784e118ce047c9a588610f724bb4637813117ed03365998aa709c2231c9748bf88127005c1ba877b012613f40ca80cd025a03ec0588c5709ba0d9c09880ab81563b82096c4cd0162137413f84f510c21ee48a680ab821202aa066c017012602c4066837509fa32441418b3b1562110c1b38131099e047a055d4310725024e00b877b06ea0c4c13d8093077213740559531052604b409a86e7062e0794393413597ee2a8c9c28c5e825b13741b381311dc20424a54839281572c6453492e92a6209fa049c27b01561384a9d8135025a024c0c28ab1180a148c64841858ff6168c62c4093899e04c40d88092826b132c05584e104f604b46c7813510c22ac4abf8c04825b2b7c5fe850125d102ae13d8b3b16322cd453480ab045502b61b384e1099a13cc11192df10c204b43dc833b015a4cea09cc4e1099a07a4279885f10c20ba43dc82172675016e94b83ba80531374975401798ea00a459980170162133489b885f21763e8c430835724c20a6c62b4017805204e45fc8b33030a1384553812106ae4ba4a04843b0d023b04a5c84790a9a016c8f083b10522005a0d9c35309c2133439584f325d621843dc90bd24c2055c3a082950536085c55183670ff10616270818500fe2fea0c2c4e106a60e3c636413980522ccc2708357099a04e422e8185180225945498355088613d442f886121761ee4930829b17ee0d9c049802b02c1061663986bd154d04e609c8c0117f62a4c221889082730d4c1c78c7d0d7a2aa2032c4df2a762cf201ec5850d9a0c3c38a402b80d206cc0aa4029966631dc01483dd099e1e0c270835709e6217c43090bb0f7200ac01e8aaf049e120c0588fa318c100f626784e109e6217c85b90bb06ae0a8401e848301623e8c7138c64807b13841388e2718dd00ae26784e109e6217c85d8783009a01940c282a4805300f4014802b190e325ca8e84cf06de116c63080ef044500ae014803d09c2133c279885f216e00ac0588e2718f100ae27084cf09e6217c85d827100560a92014c03d09c2133c279885f217604d41ab877706ea078c048828b016200a47aa8a3d1f460de4a558167175904d62708777099e13cc42f90bb06ea0d5c0f180910e620a4c152829b00c61c4c1568143027204d48e895750046077410782e30e050ab61ab877706ea078c39880630536024444292590dee06bc0ee91d105a607c4107809a854b138416392eb17fa3e8c5fb42a1899e138427988610f72217c85d847f000609c41b792f108b633c45f386c500d2049c4428c591326004c5fb403d89c2000c5fc92eb154d004e1a8878f017e055401e8012853321841ab93e880570dc401542839a8a318a13fca6908862ce2063c769018d09ce5598c0719261af464c427195664bac60342559196137446384f510be42dc63c924118ad093e9768c028483137c291423fa5d6303a11dc187245d066e221839d25d903fe1b6872d03fa0d442678d8f0f622aac0f4885f10c221ac30286d70bb61b6c3dc8267033603fc0aa42358d92116a119cd2b26d23132118d2ed189508b636b924110aa434a115d2ed0f72218426e84cf118e13d203dc1fd00f5089e62792ed160501f603e822590c2363a110c6af04363b043918729053e165c3834115889e0452100c7790c3219a200cc297033a3e8c09882ec802b006400a814083ef2c941008b4483c712cc25d81f703c5087609886d72931085614d92ef0b72379c2b48702840f04c47a18fa2840305dc5874013821a004a0fbc6d30ed901de0bb8bc480cb1dd42698076809b11ac3ba806522921bdc02640cb8ee6032a0f9c209293907c608b811d004507b685d9490819b1dcc9aa86a90bca033439140f38e26008a065c6a506c21b8c065838d066a07b47af80f30e9507b625685e50f561d24066867e82d7112c1f7416982d205ac36d41eb8d160d3c32f41e18b2e0a8412a41df8b2e19920c6c18d1f450736a8981cc83ab05dc77a41cd97ce33c49ae80fd01be1b2c00941c7a392367a0e2c68b0622404a0d9c0fd0b2106c64638aa680cb1dd423580650a0e06c2026c6f105c605b402641b18c22147a0d3c44314e1066e396836d1556209436786d502f9066656380c31821065e61892d915cd05be105802281f71b0c18b80fb077503b61af86a926aa0a6c2f385e1259205bc390403186b6135c95b874d0bce178434f80ed006106363ef88c517c106261ba8285042a0b9a0c2c3f307c211ac04d84ab0c224d8a0a6c20b0299060619e832f05a905f614c86d082f34904597951316ad023e3c0808e82e72b8c96c8c2c82e30ef427b4151944a00b20a6c3771f5904fe275848681db0e54076413388860496141804482331bb421b4107878203aa081c1f9225e0f5a07dc57327f903e63c1835b0d524d54a648313066a4b22079c6990059))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc29d86ff109e2e7201bd10304ba06dc24c80372ac21134255829f04d101ce00a838506e600043988357029a050c08e81170106003411787010f4212140b7912500e60f142df40158296020c006800106ae0dcc04a80d3070e0cb400a813b01ca0a0c06481cf031e16fc2dc85690a22452c99c80f081cb1cc40df856d04c2014c16280670e95034e0068083070a44943eb8de703b102561b9873105364a1c10a95750d4202541c2832d03ad02567598e0d05b1020e000806186ae14d2006c0010e620d5c11782ed001a04840a6814e801b000411782ed0296184c00680610b92053a030c35703960e14069814e801b1cc41ab83770536018494391d12aea1a848f0821504aa003404d80e5144a459473c400d836a15d4381400186ae08bc1b982ed0f0e0e1c0068001023a0a0c12d8d6b1cf2038a000c001045e0bb43c3800d02960d5c00a813b0345005600a8f0705060a740418140801b0dcc1ab822f05da1e1c1c38001001a04840a7400d845e184c3c3814b024e053c08d93f70d6e1a8c139825f001a069c13e809508ce0f2c16741a781aa0c240d381c9075243ca12fc01502823c1c19e82c8839310eca4b85bf0876072420483831505069e26784f504de218485e81a6801b0994006425da2060abc0df41cb802a3c1c19a829d05e9014e0e580531da5072e0e588151f9d072e0e884fb1fb9068e0e5905c801b13a4881826301c21f1a000c35705da00040d1814c80030ddc1178787070e0a6c94391d12aea000412e8dd3001a39e4130425d80020a6c1bb86a304e609c403180e504be097416f4271898212cc9114255a22a1014170414d8536499c0a681f0845f08bc1ab837b04aa045c08e8143221e18a46d68485070a490c0b78277067a06dc881881b275e163c51c4255845e0d5c1bd814b221e18a46d6838505fe09c413a833d068655d4783825500290bd600a81411e0e3dec041882c85a71df45da42c99ef628da117c29b24ce0d5c399814d03e255d48878dad070a3834217414f8c26053c26585dd045e217c43090b70f720b4c1648523175248f45cc42d385a62e920a7ca8725d62e7a0a6c14f02990bb61ab800917690bae1bb829b23ee44e40da928723a255d4339800101ca0a2470642e984622bfa170ca8325d62e6a16fc575059d0b4e9768a8c859b0b348e042cf81c251fc91141d784c2073a0e5cee30396075c0df856d21390b2e0678a4485932a4491e8a80830b2b3c0c292e9183902be279885f217621841b787b108b633c45f382670b86156c36784810dba2114057840a804b049c012417da17a1cac1aa8d7d218e099c36d852f0b8605f2163d2e314f50b0e221843d15b10afe21e84f4855f15dc24c426d989230649788c46845f2fcc1178bee84d72e445aa92f11719027e31286f5013d09561ab837b0e66095413583490a2e09b404f41a79622069c58242a5a98e2182150c77326a90a663bd823282b740e40ad8ecc839740140e58ee282df05bcac1423b867a08ec2334283839e47bc064427f86a2133c0aa42738d6e1a8c16e42719b5a0bfc9694255867a0a7c1d18274849f4cec3c78a9c806f00dc24a423386ae0b9a115c23316010886266858509ba1b3418787151142228c4548805102242f441386bb1da213bc318831d0e8107b65bb80451641061666f8443159d04e6022938914e904b602283530309004e058812d0026019456f84cf2a76105c5b480b90fb255fc614412d80ca004c5b48d07099e024c56f407b98964bc460e4057989e015c6264079a5e22b3a015c4e115d21f2461940138056019403d836b000654ec00984cf00f211740968ae711ba01f2096c4e101721f643dc819725da1fac6194079aa76004c1b584e1027205ec573807911ba2b74477816102be037c096417b89c202ca09cc4e115d202ce47780b880ff0d5409c401380060dac27083dd0166133c03f83ad00f223745728add0bba4b7c11192f110c2037c009407f98664bac574405780fe30da015c07b00ca00ac267800309c208ac571800500f22ba40fe802f02f610ec2f883f080570194001836b09c209ecaae8057099e088422e822b083e01e446e8ae7158e35f40fe8351115e22dc85d81ed216200ac0af422b89c202e404987d90f7205ca110c4cf09c20eb403c83510271015eaae84eb06ea000c27380910eee156425682930eda1bd437782390702187401f818726720b5c0a4805703e901ee03d8064843b224c022407b800601ec5388b1f2a7614e45b9420fa8124bac26f85310d122e5203dc07b14e22db4023c4cf008d07a626781e480f7000c5b98a71163e2db49c2807b16e2174c3bb83811e7104ce0999409171a1a245bb419b971e29e40cd8b2a83cb137c0438a7525d62c9a0eec3530f5a0e3c340863716a106ce53982f1071d067e1ab819e834f011458a4185971a0e3c5bb413995ce2b941c78adc80fb0d5403e413589be2dca096c4e106aa133427981390026218208fc1a709e903b659580c314f1033626684cb16f1024e2218794807f0d7c7af803e80fb138411192df09e621843dc802a80271ee4009406598a2005e00b8357012601940668785299201b414784fd000602c41b1822100fa2cec64c8c63043a3202066c11f01da0334032835701620c8439c951d04aa2a8a08fc0ed019a019426f84cd06ae02c413f84f510be) (ReplayFast.packedGroup 6 0x138427988610f72217c85d800f04921e3c79880c515de23d4086835700a22c0c04480070312035a044c37306ae138413d877b1b360a6456f8fa3030a0a6c18b9267114e1b0a03dc4cf001e0d4c27084f310c21ee485e87411e6204243c782170f5a1a04022885f0e560d5c1ed926128422b2a02bc43b0ec100de1ab82d2804b08cc003400f804a059403d803709c2133c279886110be0224007858b00ae0a6c1ab837300bb4fa4a2b8c4e80af1384279885f21763e8c43090bd183e306460e872d0886158486383550a5e02ba007c089006e01ec27084cf09e6217c85d80250e12092423f869d00ae0d5c1b9800f183a313c2788cf101d649d42fd80d507960f3482e838504f24bdc19e846703e255d2007c4e109e6218485e87b910be42ec39590c71afa0d5499d92610a5e030405e829500ba307c609836f08b61ec46788be70d0a0364007405d89c213cc430885f06ce088c96f82670db604a402e85c4811334fc012407b816a00da039cfa30b15015e3768818806f00942678165033600dc975938509be34fc5c8403786aa05941ab8b21120e2c9c22184f710c21ee485e93e9267645348638741163602f4084846108be1a0429786850baa0b5c01b8299165a0da43d885ff0db2207a01bd1e120ee0e1480c4025804a13849758036807b06a49a44037899e009427084f310c242f43dc885f216e42ec1b98357000200f42c584b5006e312c1aa9261267645348638741067a0a7c05d81090d02174ca4282d7144a025c0c3802c806f133c01284e109e6218485e8001006e015c15892f100e601ea01bc025099e1384279885f217642dc43090bd007a162c25a800104660a141b98357006e0d9c96f80d50c52106c92192f7067a03ca041c4e109e621843958355071e099c03e403d89c2000411983571f4600dc02b82b11c4e306a01bc4e10efa06240398184804b2c7c000808325d6066c26f819f172d005614d80a7004a4daa000c001000e00540908ccd0d6a489c16b4015802a0004003873106be034c12484cf007a138427988610f7200dc57688f115362b3413f878f06ce043408880cc806f133c398835f01a62b1c9788a85061e00dc574405197ce1654678403d94ca29dc536804f061e29ec01bc77720b9005600a84e125d60054270800706be14d443b8865107a21843dc885f006e12d4000808b007a2e94623844300a20224611822b0b0e0fac1db80ea807b001c1af8535006e12d4000873101a6133c01e80510b7e0224136814f0b0a0c3c82a403d8116306422181990dbd005601b84b50002001c1af808b099e14d400a8171087e110c0288b5e802b2c9c22180150dbd00de01b84e125d600dc00080070e620d7c069803d099e306c61d8367233500f601e87a117423054187905c807b363c42f90bb216e3e8c7138089183d00de003835f0002022c26780370a6a00a45bf80c308861b7a01bc00706be2c8c5828b29226e218c3cd8535006e2c9c01e8b1a80ff014427484e507e2121c67640518596147201bc357012a0002003c05100020aa4267807f08ba048453884e109e621843dc835714820a6c01b88f5153a2b3c127827f06ce02fc062822325be04a400387bc806f0aa4090835714820a6c26784e109e6218485e845d006e133c54a88cf06ce01f203fc051099e000412483570192138427988610f72093c03f88f5153a2bbc13f80c5021a0424520829b01af2b3c1b380cd8446165496f407f89c201fa064c05106e6000453c8a6514ee29cc1aa81b3248e1a243999531116a035c53a879b0e2e29b2028c051024200041ab8a410536032427080cd25d613846258ba7183a133c978830f06ce13cc62792df10be03544088dad0c521b1432d4037806e1eb2066c4e1099a13cc43090bd02424a449fb40c980020144090835714820a6c064819b162a2e4c5ac8289294103260288121019255649fb40c9899e0004028812106ae290414d8b1b16524bc459680c910c2363c27b858b088604fc59340c98f72005499d405180a21384975800106ae3c3402884e101920dcc00084cf09e6217c85d90b710c21ee411880e5067a0a6c60e807b06ce089c96f809f01aa0332072c4e10b163e8c71382270e66035c9758c1c81af0d5c069c29b029a2902064c05109c2133c279885f217600040648fa30b164bac06483571e1a133c1b392df01ae0354111812905b60dcc39584e109e6218485e87b904920a5419e93b90512034c4bf8c4706aa4cec6be85d50ff20304071c05d0405034e16d84cf06ce4b7c06a837309c213cc42f90b72506015c04f80cda22e447a064c37306ae138426784f310c242f442f92eb09c201cc14d94571482015c399814c80e7304c9238c1a80a30004028858b00e6066c59592eb027e137c5cb407380020d5c039809585363c32039c08300e62ca2041d2eb0266083c26d848680e72c1458d8b2111220c3c221900d05122c9a028c0cd09ba13cc42f8861216e1ee485e805116f24da4595405189ba03341ab837300a20a241c3877d058e051c0a4924105d62d5c0ee8b1a80a307b40969247165100de34093f6802b030c58f400d86ce04c424584a1044500061ab80010e62003400a811d06e600dc1c3832d0506096c07182cd00a61e9c3a54037802a00043988357029a050c041800d045e0e1403980371d6616fc02885b90a16)) (q (ReplayFast.packedGroup 6 0x8e7968ab8802b10fc53840098a4629ea003c1310459000626782a90002004c23f800900460054012800709ba13cc01588610f7242f4a9d813880470aa4000801309ba13cc43087b9004600940038017058e03fc015d2eb14f1009658f8007899e0aa40128009000e008c000801706d6004c26e822309e6049c0988861077654ec04f402580460004012837105360d5c1548017002613741d684f310be2184a2b93e91605009600380230552000400b836b00260eb41118131159e03fc56840078552000400b836b0012001c02d800700460aa400080131b1e0dc41ab829b10be017443040078552000400b836b000e004a011c2a900120004009847f002b023c25984ab0f02155c35487310e461ca4212919d0ab200542d8865501f1005603385f30a32172c031870680130aa40008009002600dc58f8009899e0aa4000801309ba13cc43090bd0f72005c1b583ad06ae0024011845d002a3b0434080250f5a065a012ca9d119e01f200ac36b044604c41d68acf11b201f2004c2a90002004c26e8009002a2c7c1a892eb14ee29cc1c78a78802b002426782a90002004c00b836b002a0a6c0128d8f0446218409387b91e6204241ab8034804b133c6c783ad10c22a6454d92c1153900561b584cf02f6363c1118861026242f45678ac9248e2b32004c4cf0552000400984dd002e002400a804d0046363c43087b9058e0db411a8b2925d629da011c2a90002005c00984cf00120054026836b05360dc401c82350055005600484cf0552000400980151b1e217c43090b70f7205e4a9d82c6802b0aa4000801702f60aa4000801706d6133c009822302622b1a004c4cf0552000400980170012008c0f48d8f10c21ee41638001002a0e040a183be8047008c01280088073133c6c783ad10be515c58040258552000400b836b099e004c23f91370446218409387b9073e221400a8f310aee04248cf83be80470aa4000801706d600242678013075a088c54d8127046a2a7c00ac091055a0a4a004c4cf0552000400984dd002e00240f48d8f10c21ee4163802306be299c593844306ea1ddca1783810bf60d1c3a54009899e0dac004801509ba4bac5634015899e466a004c36b000f0eb411181311529000600380150002002401c858b004a00de26e8023a5d629c2000c023006e00940008089001204d45388b4f16e62dbc976955f247d00960048b1e8047001c2e48001004a01e43c34009800e002400ac66d2976061c09086af0302048c1ab837304360a7c14e80148013133c01e80090b16010c89b4009899e0d5c003804300460004027828709c2048427a843b00c20d4c00488af0f5a1d0434085d329720b5423c8187053e44bc12b866680c300f400487cb032d00260278357176a12d4003807f0011010e011800710c21ee442f8001009e0a1c090803700864bb4574404386e60d5c85b90bb1882010c0d680608047133c27084f30002013c143803d09c2217c85d90b700d2162c03d829b06ee06a412c9267060243ac0118127041634f40ae407b9f46306c01b8e27183d01a642f90b7007a013c00082a9000e022403d803710c21ee442f90bb09c2117404b8367012a057c0b0897f00d1025e2728c1e812b21843dc885f216e42ec2708367247a057c0b0898700d301a4094859080f7312c60e803725a9013e02784e110ed01e62fa8078809f217c85d8001007a138403d8095009d01ee03d80010136025a04fd0bd0f72061497688471595026e43090bd0f72217c85d803d09c2001c26785f500f2162c7d18185108e05ca04bc03d009d02561ab818880f7217c85d8001007a13841ab802500f606243c3407b807a00942fa885f21760004003804f00f21e847d18c1080f304841ab809f00c201e4a5c82d5203a061c14f83a3109901e635b86a302a1018611d86a30301013e3c38024807b001c3fd8039800e1ad4090800102464db4a5c8181066a0a7c14e8187002b0b7418494d6801f2d645cb92411701001e00a8b1f000e003c04b807909c2133c279885f002a00e460890bb1f4630f493a8781019e2b7c3cc8f108073001c007807909c2133c279885f002a023c25684ab26e230ca007c007002a003c27084cf09e6217c1b98001050a0254619400f801e001a00ac01500c2001a00ac007002a1aa403d84cf0aae1e0406785d30c161d94394844114e2030c96c8f210fa2200410f817505ae050c0a48eef00723a5a00ac07b099e001c007804f0136137c97584f310be21445398377000208cc00a803d0f41026e04d8b90809f001c03d84cf001e09ac04d84df25d6013a04dc4cf058e29ec3dc8443055501ee003806100f5025e1af8731029a0f5204ad0b721763104021820b041a06b40d5809b03e2060203dc07b19fe13842918adc80f701ec26784e125d613cc43087b90f1e3cc4062810d09c213cc42f90bb04922ba446e805081130ddc01e407b800e003c03cc37b0ee61aa498f82a1095652c43b7400f80021ddc1194007800e2c7c03c835509c2001c00784cf09e621843dc90bd02aa1cfc0848681119e02b41ed8a9480f3001c0078a9c800f001c0078a70800f133c1a884e109e621843dc90bd00f21eb43408f31021201ec42f800f02ca1384003828706e600dc0c08c4116020e3c5784079899e01ec0078165000e2bfc01b8b0303fe01e203dc07b099e) (q (ReplayFast.packedGroup 6 0x15dc22287c1087613d443080298f72065a00ac00909c21f9c00080230ff62b040088785151e06443ed4011801213843f3803315ce008c26b864f0002008c0048015002213843f38351099e00a403c84f3021e217c43090bb216e1ee43c780bf006a23ac57e923d039a2b2c0ff8aac806b002427087e700862ba2014c4e10fce133c57c8b0100ea00d2008c4e10fce004200ac02309ae0d6c00484e10fce00042df92990022005432785bf001213843f3802904920a4c8e98a3b15022a2c1298a90805313843f384cf006a00a42798039152100d627087e7099e2be401e8b00802b13843f38777070a00540148a8b00862a4200acaf9002a2a32008c011013d00ce00484e10fce008c3fd80350012133c2708afb058613d443087b910be42dc1138033007101461488009004600041ad878309ae0e1c3a692b706c61a7c0b6859b064e15e404281030cd2052421d932508ea038406a84cf10b100d61ba877b0eca1aac1c9402982ee16247e640158b0e43c2004c0150012000401482910b6602a40fc8533298100a601a84cf0052014441488b721624bb4538405180c62dc2014c06316de008c0048015006a00040c880290f0a3ca42d784370d02431c45b90b125da29940bb816700a615dc05181bd05123f22014c0ed17262c5402e87850b5e3bd421b805702ce10a414491ce802b0024a9d8b5b000200a40288063099e005453c843f00f5018e0648008802b20a400a88b680a301c4037800900e20144148802300021fec3c285b10e4e1ca486787930d020c9c2bb802d0f8210ec03d8063281229ba03dca79056a2e5a038d53b00110146028806f94ee2d840388b9480a30004011802900121fec3c2819100a2015c0318a3b1615018e3c28765002a1a0445b90c680af01747e440518002008c0c887fb099e00243c280290512014453792a116162d9459880c302ee495c0fe81591f9d014600080230052002414487fb099e1e141a587650d02005445b88030f5a03b402e95671675005626790b1104e029c00a84f480532d345a0807114d500963cd802480132db40048a71270a2dc2004c00900461fec26b802914ea2e3426792ed0f961ee432790b710c22e4491e913716aa018c5bf40298046135c32781350a4629c2004cb6d001200a45b1938514dd00a621e81250335002600480110045002603d8089087a00242678029014e4bb404a40298f721f5443088b909ea137c0284009804601ec0448057087a1fec03784f710be218485b87b9014e002491e928b0052028404d828503520bcc2a940a1804601ec044843d0ff601bc27b88610f72029c42f90b7001248f4014835b00ae000429980a105ce0a140d485530286051c09e8479260615bc5798564814f127c26f82c6814301ec0448009099e079404dc52314d1022653a8b9100e310fc15a405780f601c402b843d0b0e08745cb824114f101ee04d8a6e80e3008c00087fb06b6135c2df9299011201bc95c8a650c264baa037cb9509be148c53b40578c262c5410c8b0a8053148c5364023804600a4613404fa1760dbc67880e30db500de0388c328053008c014803700570d34062402980462c7a012c3111eed008e0118b67016a2b74011c0290046015c05680a70056013c0129059116e42c49764025814e02b402b8023005200ac027806f004a0ba43e5953b020e3522037c0251725013e2658001009e0d4c03784e1071e4b643e5953b020e32f2037c7ed2811013e0008b4b09c208fa015c0ad0002008c015897b14d61384069402b809e2b02014c0ad0b16008c06684dd0002035a011c0a700ae3ca40008681099600a41a9873f116e42c497684cb06a63ca4340873f116e42c40114029814e015c79480ad0f0a00042d781e70a9615242a18525086e1b1426580b70052162c13d811901b22dc4015861b1eb900ae067827b0e120f4c01580a1018601ec77e8f1d00de3c4206ccb4b197e058c96c4029800202b401480b794f202dc56040d7809e034e56087a9157d0336014858a815b033405b80ac819b015c064ca71019e1e0c0618f1a815b000401a84e125d62ae202bc0ad00ae000406680c901a60094270885725d1034e0128b8c8193032405640cd819202d45a340c98886132c0b840ad80ae02b40128ae4815b000455c405780ae02dc0008ca900ae138429180ac80af029c05684cb01924b643e587b9216e21846c78b7f04f60f045c8867509be2d5402b92e88193148c26e813504f62da2056c001015a2ae405bc34b018902b653a84cb016e1ee44308d8f15be09ec178811e814f000405380ad25d613845ad40ad899629bc55b83510159029e26580a700022ae41a58a71018b132c056c11300f1029e21f8170813f2b0c0218abc81372d941208b5e812f2b0455e8219156d025610c8a78811f42f49488764811329ac29c8b4c80ff363c4ed886080fb04dc09e82a6805f00bc01c407b80f625ec3e9407b89c20fb203cc4e1054a13ca034cc4123a9019e270839080c704f41994061971e2ddc02d8b4680bb2d2c0bb8b1480b70d046c74051972201145cb404f804a2202026c29726f63e8a021c4e1099e13cc0438038807b0afc01cc85f21762f9c43087b9099e0d4413f878f018a03f485d872d06de05a402840378002302201ac001168500ae05485b503ea443420240259e5a1ee443084a507dd) (ReplayFast.packedGroup 6 0x2ba2019c8830f720892012c0030021005600a80110006006614083591a7e36b431481011c1a009417240158086006400a8065002202c400180331686363c42f90bb0c6a2ae2019c77706ea13b43b692a50c4600cc1ad803f0a0608a404840438086005200cc0150032010e065801080330064020c0b10021006626e84cf002a006432784d700a6010408f88610f723cb45b34041899e024c028401989ba133c00a953b0c9e135c27988610f723cb467f40158022010400c80030b160154032805b002e133426e80610ef6065400a844309ea158443088650baa175c3dc90bd117a1d543f9933b229a431c15d880b018202f4084810b0d021a1c8258479074a2ecc4cf882b0d4e1da42c0808d03b50056030953b002a010a030c0030b1601940688c7480ab019402d80d1155e00545544019803213b402084cd0022000c2c584dd2a760dd402a877b072600540d0806b084a01bc030844309ea173c430406f89ba02ca02ac4dd099a0d5439583592a7601a4037844309ea158443085d30baa175c3dc90bd2676453486380bb018202f4084868100e201d40398b4900aa4dfc16a818b053e08e41c292a480e7137426684f510ca1e7442f872b071e15fc341807280eb244413383db06ca245a039c6d90a0a12a43cb811480e303445b7406f899a0d645c680d1226e2d1c42f886100aa2044930828b052a0a6c5888b550d9a2022034c4cd0759006602080110006162c034801900de29ac038807514ed01c62668359226e2184930805505360a2c536822114c901be02d806f002a29ca00cc0110006162c26e836b003201cc572877b064601ac55a88ef1f45006602d80710ef60c8c0ca8015003101c60688ae480d3000c2c584dd2a7629d41b58071157a01cc57c877b00d101ce266808280e354ec068805b15f20054575404198ee010403884cf01262dc2020c01114f2133c0398ac100822bfc03ac77b00d50106008807315820dac47a80030b160d641098375226e00344308acf25be088c3dc884b0536035406e80df024e04ac182830100ea0424090815315de112c2328041018d01d614d84ed05a255d40bf82e31a9e0f3c0f94073869a0dac47a80030b16084c89b886125be088c03c87b901ba037c095810f018e19c2038d53b171e05ec57d406f94f2034453b406b86ea13b41c986ad034101a61b58375003a065407d8afb115602aa033c3f30d321a942f5828f009e0cdc014839500ad018e3948727064e53cca7881c125f2052a02ed4f30e4d0116125804480af0a44a29401995522b2400c8a8680a731d40b58c6c80a32b940b58adc809f0d641478386808b0a5c1b3820680330c2c1b58018808701944bd8c7c807b0194641897b193100e626f84cf00d100de22b806a806b0cf40e34025834a0092019c33103c500c60328c528013084c00440138552004a00bc2a9002d00be274868c80530d846994025867a1d72011c2db0131004601180090022133c0008a971862302458f84e1004a30bc06888290b1622bc45b90bd2176209c05c84f517f210ec09f8036804b00940048b1f09c200446188a970046133c2d78f29086e1a0436290c7115e22dc85d90b7104e02e49ae84f517f230cc21d8289040100960048b1f09c200446188023099e00a4610802509ea1e140478860804700240118011163e13842678001152e30b46188c0912da0d5422182470d2e1cac27a85d510be21843dc90bd0ce2377486387cd018202f4084810b0d020acc27c8479009e14cc619877b0ea900960008c3118122c7c0338c2e8023002401184cf0ff6135c3278b1f18660dbc008802925b600946174029952e10fc6104025846a30a2008c0090046135c3278b1f09c230cc3fd84cf09ea217c2728c2918660ca4617400980121384975802f00120094008802300022b94018858b00524b6ca9d8ae88053008c008802f000200240128ae50062162c228914b0d8a0ccc09380290e9e2ae45718ae7158e01141b3814480632ae40688ae6805f008c0048351099e0094008835b09ae193c0148783088e1d3495b80310d3e1954321816d1e960f0c06a8407011600bc06180f4805f133c9bc402989c24bac2678ae906de4b6c56f823501d2133c27084f51a3e00bc68b40258046004400487fb099e009479484370d021b1401494090f5a22bc85d90b726ba2ba425b827b00e62b1a014c0252a76004401284370d8a008c3fd800900524bb43e590b726ba3482014c011004a10dc3628009099e008c3fd8b0326ba00a445f40258046005400484e125d60024574804315c500563bd860880230024270801125d62b4a008c00909c200040088015004a54ec27087e7099e00cc1c884e10fce2b92019c4cf157e2b0c1b78082804b086439c87e7099e025c1c88af8802b004439c8009099e138401180150f0a1d9434086ab0f5a22dc41384f50876009414885b10f8217dc335402580221ce400484cf0046000400a87850eca1a043d688b7104e363c2c5827b09c222bc3f38191068a13945618a9108c62b4200ac4e104321f9c5714011801213843f38011002a01445734015801213843f38ae7002a004400484e10fce133c011800106b61e0c26b92990e9a033c3408033157213cc542802510c500ce55f8a8d09f2075200ac01100121384267802300021fec3c28765002a0a442d88727064e)))) (q (q (ReplayFast.packedGroup 6 0xc1aa80050e721cac00e8029219e1e4c45d858b002a004a02dc00706b20a3c8e98249000a016c54493a5246e056a02dc19d051e3fba02ac04706163f8200ec7530c5a0d6414791d3000601cc010800500aa00740218047193e013c02e803080ab1d4c1ac828f23a60084039862d000601540308c9f009e016c02ec33700ba1a4a00ec62d06b20a3c8e9800306aa3cb400e81130d221f2c3e785d32176203c0448c9f1fca05d41608297009a3fec03840899e5a1f2c85d80451ff6018e39b802c80bb18b41ac828f23a6000c2e98073000a003c00e806480531c9c07b85b103c10086009806d00425014012402180e6036c00d807301b6020c002800f06e6128c012401f8b62433c393808d00b9007679690e909a1002609e86f30546458400e400380ea01cc00b8063000a000c1b08783051e3d5c0144003800a000c003800f019e022c01e847b23ba3adc0c98e948007001c00287310f060d6c1448083216a0cb41be8003037206ec00f80210a26144410840038116033c0018ef1033a01b2001c00901b6000c0ce8ef91dce07440e9830f23fe3a4c77d80870b5e50f2001c00300dd018e03a8073002e1e0c1488325000a023c2d8808900c5023e039801700ea0a44047878301165602047c073002e01d41ad878305220e1c19b83250bd6090c6479133202e00140478f5101b60134023830d0089023e038802d061a00c2044c28d011102360c188ba805f1ccc25e840d0a2e00ba044c77f0111022e061803c811317ac35283f30d32143c1ca81de810f01ac18580428107020c00d40859c1a020e144807301030e1402f407f800a01ca000c00103dd01ee000855e80bf000402f407980022cda03bc001191901d60008d1280e70004570407180023172037c001193901b60008cc480d7000466c40698002336a033c00119b901960008cfc80c300045ba405b800231ea02ac0011a49014e0008d2880a3000469a404d80022d4a023c001168901160008b868087000465a4041800232da01fc001197100f60008c2a807300045e0403380022fa2016c001191500ae0008b8a804b000468a401d8bf2207200dc00118e1005e0008d0e802b1b5c1b5804d008a0632009c00116d500460008d10801f0004653400d827a223a005c7630df226a2004c00103ed001e0008bd6800b00040054003800201dc60b40018006000400e80048007001c0028011040a0dcc140803900062d0a003c0151956000e0038009000a00540088041000608146c7885f216e004c1b98281001a310400740138082363c42f90b7217600440018015001a338c7d1800e801b0014058828106b2126c6c74009800a0ddc00380110082081414083591b1e2184177801300722dc2003c007001200141b98011008208141408d8f0072005c42f4007800e002400a80410ff6347c665800d16e5002600284cf002201041b082051b1e21843dc867101760a041818e0d0a8e1794122802d036a189c08040078082001c00480050022081426784df09e6217c1b982811882005e85b9241169d0026267800709be13cc42f800500220a045ae807f16cd001e00a8b73002a00ac6814005800e2ccc0038005002e002400880b106da133411a8d8f10be42dc9208b6f00da2d3a00bc005000e004400480b1002e363c42f90b72482006ca648b7080370044036878500ce2d6200bc007002200241b680b1099e08d45b7400980a2001e0038005002202c40048065007e547400b84cd03d631d40368c56802f54741b78c63099e08d40368c948013002400880b1000e001431a87df118a005ca8e8e2700d2004468e806d1991005e31a90bb10be004c2669136802700546904009802202c40038005002a00240328ab115660344a8e8aaf00da2a8a004c0050086002400880b12a3a01b45634009899e0044058836b046a2b92003c011000e0f8c0024007800a00240038013004a00441b780b106b20a3ca8e801700363162012c02b00c9004e00a803c800f05ec004800700ca21f455440078012004c2678005000e004405880332a3a01b456440078012004c002801106de133c05880331b1e001c42f886125be088c55587b102561b54367824d004a016c0be402580da2b3a009c4e1002a21fc581800106ba004c4778d8f1f4621849f48ad0802f133c11a80528013133c0028011016200240bd8017004a0dbc11a804700a701940158c7e804b019400a802b19050026002802500120192012c0110162133c01280332992011e3bf806680670dac11a951d159a00cc111845b01de2afa012c36b00220d840588015044604c4568828f0f06474a002c00516da0054012800516e6011c5994051802a2dca012ca71000b001400b801300de2b8c00280170f4a004c00b84e100864a2c46288271b1d00260158aa8800b13840128005001201940d880510e561ce4266834f0b1613d443090bd0e7e1d0434780af007d01460d88065004a138401f8c6f18ee0ca463a87fb0a4e31b201fc01518f1002601286352176217c00495191b1e341a004c0150f4a346a002caa709c200fc02184cd004a2b7c00a800915c6001446e928b17ca22fc9a7812f071500fe553803f15ce2b9404087fb00a2021c55e802b15d501463fd8015158600ac5784043802a2ba201fc02515be005401f8ab303620ca201fc4cf06d6009456f8015046a) (q (ReplayFast.packedGroup 4 0x3fec00b87d90f0a42f403a84d5001e20a400840198516081400c8f8b04b206a433083088033000c010800d8022002e3c0802500ea2534009400980fe000c1ac83750eee002414082050c9a00646d680850dd61bbc17282a700fa2ffc005854709b200bc013400b840a0a0439983590c9a36b404280e7046e002c01d82e508f243840828059006e0292004c0030eee01d40098003001225ec039801d06ea1dec1ac800d0f42006ca0587d9217a1f34019828b06d6036c00f940a801b00743a7806480130074001877706ea1dec03f807306b2011c01c80410062036c145836b003e4e5405c87a109b61d3c006804900124abc2fc807b035e187418d833d1e9a44cc2a3401f89aa0d5439587d90f7242f419f81570e82060c05d85d3048607ec10482e304a1007600187770ef601fc1ac8007051601b4007801100ea0056345834f0e560c3414b87cd09aa22bc45a88b7101e42c415e867102ea02ec11e81fb0db60ae41b38078800701cc02f953b00060d6414791d30042018c64f801a80070d6414791d300da0d6414791d32a760084008953b000a013c02d800f066e0cd41ac828f23a60924316800309aa0d5400285b1002a00ac00f80511a4e3e8c02987d900521ca485e90cf0d021d0ca5a85d300ad00562d88337066a18b41ac828f23a6) (ReplayFast.packedGroup 3 0x1d5c74f81c500d100560168077002a01c200ec1c31d4d00660e1804700323a9c018401980de1dec02180db0045002e18880868003002403f800300021dec3be8777070a005c03a800b001e00442c28311201d002e0e18757001e07140084001804a00641028003070a0dc41ac80131baa06d40008e0d048a012a000c00300fe006400483850026002c039820506e231043e58dd5036a070c1ac809d0002383412283490f560c0c01a80bb0ea21324338800e8033004c00c802500061e0c03f801d00e500660398025002e546400d40098012001c0128019000601cc03f801d0f06005c00d951900250076009801b2a32))) (q (ReplayFast.packedGroup 2 0x5c00a804d00ce5464038401580360024039800300fe0004005802100221e1400b81c3033a0054023802b00aa0c2ca654015833a070c06d9519281a0c2c01f40118386021c022806b005a036c0ce940c80170004004807f00e6000c1ac877b0efa1ddc1c28019003a0054008800b002e070c2c2900f246e) (q (ReplayFast.packedGroup 1 0x20c1478291000a00f4003800f02ee0d2ca9d80250116004c15b95668003000c1c2800100160084001800d0002002c010800900fe01cc00180110f0a) (ReplayFast.packedGroup 0 0xe6000c00080cf01163c0a001c08100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37085 : (runProg 6 (evenMask 217) (s37085,get4 s37085 0) p37085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R (R Z7612 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u29 Z1057 29),(R (R Z4596 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u108 108),Z5427,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2794,(R Z6456 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z127 65),Z3799,(R (R Z7780 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u96 Z1229 96),(R Z4787 u72 72),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,Z5570,Z2205,Z2205⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R Z4048 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),(R Z4902 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2497 49),(R (R Z5800 u38 38) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3048,(R Z6974 u24 24),Z3048,Z3048⟩⟩,⟨⟨Z921,Z4358,Z921,Z921⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5301 u79 79),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2635,Z6052,Z2635,Z2635⟩,⟨(R u96 Z3303 96),(R (R Z7265 u44 44) u108 108),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,(R (R Z7659 u24 24) u64 64),(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),Z4671,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2013 103),(R (R Z5464 u38 38) u102 102),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2829 103),(R Z6496 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z175 76),Z3858,(R (R Z7830 u44 44) u108 108),(R u76 Z175 76)⟩,⟨(R u93 Z1292 93),(R Z4813 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),(R (R Z5608 u38 38) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2979,(R Z6747 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4220 u38 38) u79 79) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1472 29),(R Z5215 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2519 113),(R (R Z5816 u38 38) u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3100 u92 92),(R Z7035 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z954,Z4394,Z954,Z954⟩,⟨(R Z1735 u38 38),Z5321,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R Z6124 u24 24),Z2664,Z2664⟩,⟨Z3341,(R Z7344 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7683 u24 24),(R u1 Z42 1)⟩,⟨Z1144,(R Z4701 u112 112),Z1144,Z1144⟩,⟨Z2049,(R Z5500 u112 112),Z2049,Z2049⟩,⟨Z2868,Z6548,Z2868,Z2868⟩⟩,⟨⟨(R u14 Z258 14),Z3883,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1332,(R Z4836 u72 72),Z1332,Z1332⟩,⟨(R u109 Z2324 109),Z5670,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R Z6821 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R Z564 u79 79),Z4262,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1495 93),(R Z5237 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R Z5865 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3182 u64 64),(R Z7108 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z988,(R (R Z4436 u38 38) u102 102),Z988,Z988⟩,⟨(R u103 Z1796 103),(R Z5347 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2680,Z6260,Z2680,Z2680⟩,⟨Z3417,(R (R Z7501 u24 24) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7722 u64 64) u92 92),(R u1 Z89 1)⟩,⟨Z1179,Z4730,Z1179,Z1179⟩,⟨Z2156,Z5529,Z2156,Z2156⟩,⟨Z2885,Z6620,Z2885,Z2885⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4016 u38 38) u72 72) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,(R (R (R (R Z4871 u38 38) u72 72) u102 102) u112 112),Z1368,Z1368⟩,⟨(R u45 Z2386 45),Z5704,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3029,(R (R Z6863 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4310,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5274 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),(R Z5988 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3243,Z7140,Z3243,Z3243⟩⟩,⟨⟨Z1019,(R Z4496 u112 112),Z1019,Z1019⟩,⟨Z1830,(R Z5398 u112 112),Z1830,Z1830⟩,⟨Z2762,Z6412,Z2762,Z2762⟩,⟨Z3467,(R (R Z7567 u24 24) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7632 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4604 u38 38) u102 102) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u108 108),(R (R Z5434 u38 38) u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2810 u39 39),(R Z6462 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z139,Z3816,(R (R Z7798 u44 44) u108 108),Z139⟩,⟨(R u96 Z1236 96),(R Z4793 u72 72),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2211 u44 44),(R Z5577 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2958,(R Z6672 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z459,(R Z4194 u79 79),Z459,Z459⟩,⟨(R Z1411 u92 92),(R Z5195 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2507 113),(R (R Z5804 u38 38) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3052,(R Z6980 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z926,Z4366,Z926,Z926⟩,⟨Z1659,(R (R Z5305 u79 79) u112 112),Z1659,Z1659⟩,⟨Z2648,Z6070,Z2648,Z2648⟩,⟨Z3317,(R Z7320 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7666 u24 24) u64 64),(R u65 Z29 65)⟩,⟨Z1125,Z4683,Z1125,Z1125⟩,⟨(R u103 Z2020 103),(R (R Z5475 u38 38) u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2833 103),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z187 76),Z3863,(R Z7851 u64 64),(R u76 Z187 76)⟩,⟨Z1307,(R Z4819 u72 72),Z1307,Z1307⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5621 u38 38) u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2985,Z6770,Z2985,Z2985⟩⟩,⟨⟨Z524,(R (R Z4236 u79 79) u112 112),Z524,Z524⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5219 u79 79),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2524 49),(R Z5846 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3104 u92 92) u108 108),Z7060,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z967,(R Z4404 u112 112),Z967,Z967⟩,⟨Z1753,Z5326,Z1753,Z1753⟩,⟨Z2668,Z6138,Z2668,Z2668⟩,⟨Z3359,(R (R Z7363 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R (R Z7687 u24 24) u64 64),(R u65 Z62 65)⟩,⟨Z1148,(R Z4706 u112 112),Z1148,Z1148⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5505,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2873,Z6564,Z2873,Z2873⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z3938 u38 38) u102 102),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1350,(R Z4842 u72 72),Z1350,Z1350⟩,⟨Z2329,(R (R Z5678 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3005,(R Z6826 u24 24),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4278 u38 38) u102 102),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5244 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),Z5872,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3201,(R Z7112 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z993,Z4462,Z993,Z993⟩,⟨Z1800,(R (R Z5373 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6288,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3430,(R (R Z7511 u24 24) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R Z7740 u64 64),(R u1 Z99 1)⟩,⟨Z1186,(R (R Z4770 u72 72) u79 79),Z1186,Z1186⟩,⟨Z2170,(R Z5546 u112 112),Z2170,Z2170⟩,⟨Z2891,(R (R Z6632 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4032 u72 72) u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1376,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1376,Z1376⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5758 u38 38) u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3033,(R Z6889 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R (R Z5279 u38 38) u79 79) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6000,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3258,(R (R Z7152 u44 44) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z1027,Z4506,Z1027,Z1027⟩,⟨(R Z1839 u44 44),(R Z5409 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2773,(R (R Z6424 u44 44) u108 108),Z2773,Z2773⟩,⟨Z3500,(R Z7572 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R (R Z7639 u24 24) u92 92),(R u1 Z16 1)⟩,⟨Z1091,(R (R Z4614 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u103 Z2004 103),(R (R Z5445 u38 38) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2818,(R Z6470 u24 24),Z2818,Z2818⟩⟩,⟨⟨Z153,Z3827,(R Z7807 u64 64),Z153⟩,⟨(R u96 Z1245 96),(R Z4798 u72 72),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2235,Z5582,Z2235,Z2235⟩,⟨Z2965,(R Z6712 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z477 14),(R Z4201 u79 79),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1428,(R Z5204 u79 79),Z1428,Z1428⟩,⟨(R u113 Z2511 113),(R (R (R Z5808 u38 38) u102 102) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3067,(R (R Z6991 u64 64) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z930,Z4372,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6080,Z2652,Z2652⟩,⟨Z3321,(R (R Z7332 u24 24) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R (R (R Z7671 u24 24) u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨(R u103 Z2025 103),(R (R Z5479 u38 38) u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2843,(R Z6524 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R Z4824 u72 72),Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z5641,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,(R Z6805 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z531,(R Z4244 u79 79),Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5225 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R Z5854 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7084 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,Z4412,Z971,Z971⟩,⟨(R Z1761 u102 102),(R (R Z5331 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2672,Z6152,Z2672,Z2672⟩,⟨Z3388,(R (R Z7370 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R (R (R Z7705 u44 44) u92 92) u108 108),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),Z4716,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z5512 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z6584,Z2877,Z2877⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z3990 u72 72),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1354 u92 92),(R Z4848 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),Z5694,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3012,(R Z6833 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4297,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5251 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2575,Z5960,Z2575,Z2575⟩,⟨Z3209,(R (R Z7117 u24 24) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z1003,Z4476,Z1003,Z1003⟩,⟨Z1815,Z5381,Z1815,Z1815⟩,⟨Z2731,(R Z6358 u92 92),Z2731,Z2731⟩,⟨Z3455,(R (R Z7524 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R (R Z7749 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1193,(R (R (R (R Z4775 u38 38) u72 72) u79 79) u102 102),Z1193,Z1193⟩,⟨Z2182,(R (R (R Z5554 u38 38) u102 102) u112 112),Z2182,Z2182⟩,⟨Z2916,(R (R Z6640 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z360,(R Z4037 u72 72),Z360,Z360⟩,⟨Z1383,(R Z4888 u72 72),Z1383,Z1383⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5779 u112 112),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3038,Z6946,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4336 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R (R Z5283 u38 38) u79 79) u102 102),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2613 113),Z6008,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3263,(R Z7162 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4554 u38 38) u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1848,Z5413,Z1848,Z1848⟩,⟨Z2782,Z6436,Z2782,Z2782⟩,⟨Z3508,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R (R (R Z7645 u24 24) u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z4620 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u103 Z2009 103),Z5450,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2822,(R Z6484 u24 24),Z2822,Z2822⟩⟩,⟨⟨Z164,Z3843,(R (R Z7818 u44 44) u108 108),Z164⟩,⟨Z1278,(R Z4806 u72 72),Z1278,Z1278⟩,⟨(R Z2239 u108 108),Z5586,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2973,Z6734,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z489 76),(R Z4206 u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5208 u79 79),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u113 Z2515 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3079,(R (R Z7016 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z934,Z4382,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5315,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z6098 u64 64),Z2660,Z2660⟩,⟨Z3331,(R Z7337 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7677 u24 24) u64 64),(R u1 Z38 1)⟩,⟨Z1139,(R Z4696 u112 112),Z1139,Z1139⟩,⟨(R u103 Z2029 103),(R Z5494 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6536,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨Z1323,(R (R (R Z4829 u38 38) u72 72) u102 102),Z1323,Z1323⟩,⟨(R u109 Z2320 109),(R Z5646 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R (R Z6811 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z546 76),(R Z4252 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),(R Z5231 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),Z5859,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3158,(R Z7096 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z983,Z4419,Z983,Z983⟩,⟨(R Z1787 u39 39),Z5337,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2676,Z6228,Z2676,Z2676⟩,⟨Z3397,(R Z7489 u24 24),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),Z4722,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2128 109),Z5525,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2881,(R (R Z6604 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z305,(R Z4001 u72 72),Z305,Z305⟩,⟨(R Z1359 u92 92),(R Z4866 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R Z5699 u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨Z3021,(R (R Z6849 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4302,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5256 u79 79),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2579 49),Z5980,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3234 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1012 u24 24),Z4492,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1822,(R (R Z5386 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2749,(R Z6402 u24 24),Z2749,Z2749⟩,⟨Z3462,(R (R Z7547 u44 44) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7758 u64 64),(R u65 Z117 65)⟩,⟨Z1198,(R (R Z4782 u72 72) u79 79),Z1198,Z1198⟩,⟨(R Z2186 u108 108),(R (R Z5558 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4044 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1402,(R Z4898 u72 72),Z1402,Z1402⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5788,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3044,(R Z6960 u92 92),Z3044,Z3044⟩⟩,⟨⟨Z904,(R Z4350 u112 112),Z904,Z904⟩,⟨(R u93 Z1592 93),(R Z5296 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2617 113),(R Z6026 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3295,(R (R Z7237 u24 24) u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z1041 u92 92),Z4587,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,(R (R Z5422 u38 38) u102 102),Z1856,Z1856⟩,⟨(R Z2786 u102 102),(R Z6448 u64 64),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3524,(R (R Z7598 u44 44) u108 108),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R (R Z7613 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z1065,(R (R Z4600 u38 38) u102 102),Z1065,Z1065⟩,⟨Z1867,Z5428,Z1867,Z1867⟩,⟨Z2796,(R Z6458 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z128 65),Z3800,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z1231,(R Z4789 u72 72),Z1231,Z1231⟩,⟨Z2208,Z5571,Z2208,Z2208⟩,⟨Z2947,Z6664,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z440 65),(R Z4190 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),(R Z4903 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2502 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3049,(R (R (R Z6975 u24 24) u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z922,Z4362,Z922,Z922⟩,⟨(R u96 (R u80 Z1648 80) 96),(R Z5302 u79 79),(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨Z2645,(R Z6055 u24 24),Z2645,Z2645⟩,⟨(R u96 Z3305 96),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R (R (R Z7660 u24 24) u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1121 u24 24),Z4672,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2015 103),Z5470,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),(R Z6500 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z176 76),Z3859,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u76 Z176 76)⟩,⟨(R u93 Z1293 93),(R Z4814 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2300 45),Z5615,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,(R Z6752 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z505,(R Z4228 u79 79),Z505,Z505⟩,⟨(R u29 Z1474 29),(R Z5216 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2521 113),(R Z5843 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7041 u24 24),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z959,Z4396,Z959,Z959⟩,⟨Z1736,(R Z5322 u112 112),Z1736,Z1736⟩,⟨Z2665,(R Z6128 u92 92),Z2665,Z2665⟩,⟨Z3351,(R (R Z7352 u64 64) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7684 u24 24) u64 64),(R u1 Z43 1)⟩,⟨Z1145,(R Z4702 u112 112),Z1145,Z1145⟩,⟨Z2050,(R Z5501 u112 112),Z2050,Z2050⟩,⟨Z2870,Z6552,Z2870,Z2870⟩⟩,⟨⟨(R u14 Z261 14),Z3884,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1341,(R Z4837 u72 72),Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R (R Z5674 u38 38) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,(R (R (R Z6822 u24 24) u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4266,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5238 u38 38) u79 79) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z5866 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3183,(R Z7109 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z989,(R Z4450 u112 112),Z989,Z989⟩,⟨(R u103 Z1797 103),(R (R Z5354 u38 38) u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2682 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3420,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R (R Z7731 u64 64) u92 92),(R u1 Z90 1)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨(R Z2157 u44 44),Z5530,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2886,Z6624,Z2886,Z2886⟩⟩,⟨⟨(R Z324 u39 39),(R Z4022 u72 72),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1369,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1369,Z1369⟩,⟨(R u45 Z2394 45),Z5707,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3030,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R Z750 u13 13),Z4312,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1553,(R Z5275 u79 79),Z1553,Z1553⟩,⟨(R u49 Z2590 49),Z5992,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3244,Z7143,Z3244,Z3244⟩⟩,⟨⟨Z1021,Z4498,Z1021,Z1021⟩,⟨Z1831,Z5399,Z1831,Z1831⟩,⟨Z2764,Z6416,Z2764,Z2764⟩,⟨Z3488,(R Z7569 u24 24),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3542,(R (R Z7635 u24 24) u92 92),(R u1 Z10 1)⟩,⟨(R u93 Z1082 93),(R (R Z4608 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5437,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2815,(R Z6464 u24 24),Z2815,Z2815⟩⟩,⟨⟨Z141,Z3820,(R (R Z7800 u44 44) u108 108),Z141⟩,⟨(R u96 Z1238 96),(R Z4795 u72 72),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2212 u44 44),(R Z5578 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2959,Z6680,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z465 14),(R Z4196 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1415,(R Z5198 u79 79),Z1415,Z1415⟩,⟨(R u113 Z2508 113),(R (R Z5805 u38 38) u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3054,(R (R Z6981 u24 24) u64 64),Z3054,Z3054⟩⟩,⟨⟨Z927,Z4367,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5306 u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2649,Z6072,Z2649,Z2649⟩,⟨Z3318,Z7323,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1127,Z4684,Z1127,Z1127⟩,⟨(R u103 Z2021 103),(R (R (R Z5476 u38 38) u102 102) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2835,(R Z6510 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1309,(R Z4820 u72 72),Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R (R Z5624 u38 38) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z6793,Z2986,Z2986⟩⟩,⟨⟨Z525,(R Z4238 u79 79),Z525,Z525⟩,⟨(R u93 Z1484 93),(R Z5220 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z5851,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7061 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z968,Z4406,Z968,Z968⟩,⟨Z1754,Z5327,Z1754,Z1754⟩,⟨Z2669,(R (R Z6144 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R Z7696 u64 64) u92 92),(R u65 Z63 65)⟩,⟨Z1161,(R Z4708 u112 112),Z1161,Z1161⟩,⟨(R u45 Z2084 45),Z5506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,(R Z6568 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z3982 u72 72) u79 79),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1351,(R Z4845 u72 72),Z1351,Z1351⟩,⟨(R u45 Z2330 45),(R (R Z5679 u38 38) u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,(R Z6827 u24 24),Z3006,Z3006⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4280 u38 38) u102 102),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5245 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),Z5954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3206,(R Z7114 u24 24),Z3206,Z3206⟩⟩,⟨⟨Z997,Z4466,Z997,Z997⟩,⟨(R u103 Z1808 103),Z5375,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),(R Z6292 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3451,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R (R Z7741 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1187,(R (R Z4771 u72 72) u79 79),Z1187,Z1187⟩,⟨Z2171,Z5549,Z2171,Z2171⟩,⟨Z2892,(R (R Z6634 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4033 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1380,(R Z4885 u72 72),Z1380,Z1380⟩,⟨(R u109 Z2420 109),(R (R Z5759 u38 38) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3034,(R Z6905 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4322,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5280 u38 38) u79 79) u102 102) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3259,(R (R Z7154 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z1028,Z4510,Z1028,Z1028⟩,⟨(R Z1843 u44 44),(R Z5410 u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2775,Z6426,Z2775,Z2775⟩,⟨Z3503,(R Z7575 u24 24),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7640 u24 24) u92 92),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z4615 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u103 Z2006 103),Z5447,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2819 103),(R Z6472 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z160,Z3829,(R Z7811 u64 64),Z160⟩,⟨(R Z1250 u72 72),(R Z4799 u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2236 u108 108),Z5583,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2967,Z6718,Z2967,Z2967⟩⟩,⟨⟨(R u14 Z478 14),(R Z4202 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5205 u79 79),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u113 Z2512 113),(R (R (R Z5809 u38 38) u102 102) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3074 u64 64),(R (R Z6994 u44 44) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z931,Z4373,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5310 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2653,Z6084,Z2653,Z2653⟩,⟨Z3323,(R Z7334 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z35⟩,⟨Z1133,(R Z4693 u112 112),Z1133,Z1133⟩,⟨(R u103 Z2026 103),(R (R Z5480 u38 38) u102 102),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2846,(R Z6528 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,(R Z4825 u72 72),Z1317,Z1317⟩,⟨(R u109 Z2317 109),(R Z5643 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,(R Z6806 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R Z536 u12 12),(R Z4246 u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z5226 u38 38) u79 79) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z5855 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7086,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z979,Z4414,Z979,Z979⟩,⟨Z1762,Z5333,Z1762,Z1762⟩,⟨Z2673,(R Z6166 u64 64),Z2673,Z2673⟩,⟨Z3392,(R Z7376 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7711 u64 64) u92 92),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),Z4718,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5516 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z6588,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z3994 u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1355 u92 92),(R (R (R Z4859 u38 38) u72 72) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5696,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3015,(R (R Z6838 u64 64) u92 92),Z3015,Z3015⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4298,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2576 49),Z5968,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3211,(R Z7119 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1004,(R (R Z4478 u38 38) u102 102),Z1004,Z1004⟩,⟨Z1818,(R (R Z5383 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2734,(R (R Z6374 u44 44) u108 108),Z2734,Z2734⟩,⟨Z3456,(R (R Z7532 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R (R Z7750 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1195,(R (R Z4777 u72 72) u79 79),Z1195,Z1195⟩,⟨(R Z2183 u108 108),(R (R Z5555 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6643 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,(R Z4038 u72 72),Z366,Z366⟩,⟨Z1386,(R Z4890 u72 72),Z1386,Z1386⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5780 u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3041,(R Z6947 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4342,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R (R Z5284 u38 38) u79 79) u102 102),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2614 113),Z6012,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3291,(R Z7172 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4556 u38 38) u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1850,Z5414,Z1850,Z1850⟩,⟨(R Z2783 u102 102),Z6440,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3512,(R Z7582 u92 92),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R (R Z7651 u24 24) u64 64),(R u65 Z22 65)⟩,⟨(R Z1116 u24 24),(R Z4656 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2010 103),Z5451,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2823 103),(R Z6486 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z165 u12 12),Z3852,(R (R Z7820 u44 44) u108 108),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),(R Z4810 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u108 108),Z5591,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2975,(R Z6736 u24 24),Z2975,Z2975⟩⟩,⟨⟨Z495,(R Z4214 u79 79),Z495,Z495⟩,⟨(R u29 Z1468 29),(R Z5210 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2516 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3080,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z936,(R (R Z4386 u38 38) u102 102),Z936,Z936⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3333,(R Z7339 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7678 u24 24),(R u1 Z39 1)⟩,⟨Z1140,(R Z4697 u112 112),Z1140,Z1140⟩,⟨Z2030,Z5496,Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z6540,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1327,(R Z4831 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z5647,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,Z6812,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z547 76),Z4254,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),(R Z5233 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z5862,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3179 u64 64),(R (R Z7100 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z984,Z4420,Z984,Z984⟩,⟨(R Z1788 u39 39),Z5338,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,Z6244,Z2677,Z2677⟩,⟨Z3399,(R Z7490 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u65 Z71 65)⟩,⟨Z1175,Z4724,Z1175,Z1175⟩,⟨Z2133,Z5526,Z2133,Z2133⟩,⟨Z2882,Z6608,Z2882,Z2882⟩⟩,⟨⟨Z308,(R Z4002 u72 72),Z308,Z308⟩,⟨Z1360,(R Z4867 u72 72),Z1360,Z1360⟩,⟨Z2382,(R Z5700 u112 112),Z2382,Z2382⟩,⟨Z3023,(R Z6855 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4304,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R (R Z5268 u38 38) u79 79) u102 102),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2586 49),(R Z5982 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3235 u64 64),(R (R Z7130 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4493 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,(R (R Z5387 u38 38) u102 102),Z1824,Z1824⟩,⟨Z2752,(R Z6404 u24 24),Z2752,Z2752⟩,⟨Z3463,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R (R Z7769 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1199,(R (R Z4783 u72 72) u79 79),Z1199,Z1199⟩,⟨Z2187,(R Z5567 u112 112),Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4045 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1403,(R Z4899 u72 72),Z1403,Z1403⟩,⟨(R u49 Z2490 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,Z6965,Z3045,Z3045⟩⟩,⟨⟨Z906,(R Z4351 u112 112),Z906,Z906⟩,⟨(R u93 Z1594 93),(R Z5297 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2626,(R Z6028 u64 64),Z2626,Z2626⟩,⟨(R u96 Z3297 96),(R Z7242 u92 92),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z1042,Z4588,Z1042,Z1042⟩,⟨Z1857,Z5424,Z1857,Z1857⟩,⟨Z2787,(R (R Z6450 u24 24) u92 92),Z2787,Z2787⟩,⟨Z3525,(R Z7604 u64 64),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R (R (R Z7617 u44 44) u64 64) u108 108),(R u1 Z6 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4602 u38 38) u102 102) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),Z5429,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2802,(R Z6459 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z129 65),Z3811,(R Z7786 u64 64),(R u65 Z129 65)⟩,⟨(R u96 Z1232 96),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R Z5572 u112 112),Z2209,Z2209⟩,⟨Z2952,Z6668,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),(R Z4192 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u92 92),(R Z5193 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2505 49),(R (R (R Z5802 u38 38) u102 102) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3050,(R Z6976 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z923,Z4364,Z923,Z923⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5303 u79 79) u112 112),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2646,(R Z6056 u24 24),Z2646,Z2646⟩,⟨(R u96 Z3308 96),(R Z7291 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7661 u24 24),(R u65 Z27 65)⟩,⟨Z1122,(R Z4674 u112 112),Z1122,Z1122⟩,⟨(R u103 Z2016 103),Z5471,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2831,(R Z6504 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z181 76),Z3860,(R Z7839 u64 64),(R u76 Z181 76)⟩,⟨(R u93 Z1299 93),(R Z4816 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2302 45),(R (R Z5619 u38 38) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,Z6766,Z2983,Z2983⟩⟩,⟨⟨(R Z510 u78 78),(R Z4232 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2522,(R Z5844 u112 112),Z2522,Z2522⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7056 u24 24),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z960,Z4400,Z960,Z960⟩,⟨(R Z1737 u38 38),Z5324,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2666,Z6130,Z2666,Z2666⟩,⟨Z3352,(R (R Z7355 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7685 u24 24),(R u1 Z44 1)⟩,⟨Z1146,(R Z4703 u112 112),Z1146,Z1146⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5502 u112 112),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2871,Z6556,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z264 14),Z3885,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1342,(R Z4839 u72 72),Z1342,Z1342⟩,⟨(R u109 Z2326 109),(R (R (R Z5675 u38 38) u102 102) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z6823 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z593 76),Z4276,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z5867 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3195,(R Z7110 u24 24),Z3195,Z3195⟩⟩,⟨⟨Z991,(R Z4452 u112 112),Z991,Z991⟩,⟨(R u103 Z1798 103),(R Z5358 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2688 49),Z6272,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3424,(R Z7506 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R Z7732 u64 64) u92 92),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z4768 u72 72) u79 79),Z1181,Z1181⟩,⟨(R Z2158 u44 44),Z5531,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2888,(R Z6628 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R Z325 u39 39),(R Z4024 u72 72),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1370,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1370,Z1370⟩,⟨(R u45 Z2395 45),(R (R (R Z5756 u38 38) u102 102) u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3031,(R Z6873 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4313,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5276 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z5996,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3246,(R (R Z7145 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z1022,Z4499,Z1022,Z1022⟩,⟨Z1834,(R Z5403 u112 112),Z1834,Z1834⟩,⟨Z2769,Z6420,Z2769,Z2769⟩,⟨Z3489,(R Z7570 u24 24),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3559,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z4610 u38 38) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5438 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2816 103),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z147,Z3823,(R (R Z7801 u44 44) u108 108),Z147⟩,⟨Z1240,(R Z4796 u72 72),Z1240,Z1240⟩,⟨Z2230,(R Z5579 u112 112),Z2230,Z2230⟩,⟨Z2962,Z6696,Z2962,Z2962⟩⟩,⟨⟨(R u14 Z466 14),(R Z4198 u79 79),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1417,(R (R (R Z5199 u38 38) u79 79) u102 102),Z1417,Z1417⟩,⟨(R u113 Z2509 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3056,(R (R (R Z6985 u44 44) u92 92) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z928,Z4368,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5307 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2650,(R (R Z6074 u44 44) u108 108),Z2650,Z2650⟩,⟨Z3319,Z7324,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1128,Z4688,Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R (R Z5477 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R Z6512 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R Z4822 u72 72),Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R Z5633 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,(R Z6794 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z529,(R Z4240 u79 79),Z529,Z529⟩,⟨(R u93 Z1485 93),(R Z5221 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),Z5852,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7082,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z969,Z4408,Z969,Z969⟩,⟨(R Z1759 u102 102),Z5328,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2670,Z6146,Z2670,Z2670⟩,⟨Z3382,Z7365,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R (R (R Z7698 u44 44) u92 92) u108 108),(R u65 Z64 65)⟩,⟨Z1164,Z4709,Z1164,Z1164⟩,⟨(R u45 Z2095 45),Z5507,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2875,(R (R Z6576 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z3988 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1352,(R Z4846 u72 72),Z1352,Z1352⟩,⟨(R u45 Z2332 45),(R Z5688 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3009,(R (R Z6828 u24 24) u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5246 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2558 113),Z5956,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3207,(R Z7115 u24 24),Z3207,Z3207⟩⟩,⟨⟨Z998,Z4467,Z998,Z998⟩,⟨(R u103 Z1809 103),Z5378,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3452,(R Z7516 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R Z7747 u64 64),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z4772 u72 72) u79 79),Z1190,Z1190⟩,⟨Z2179,(R (R Z5552 u38 38) u102 102),Z2179,Z2179⟩,⟨Z2893,(R (R Z6636 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z354,(R Z4034 u72 72),Z354,Z354⟩,⟨Z1381,(R Z4886 u72 72),Z1381,Z1381⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5760 u38 38) u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3035,(R Z6920 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4333 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R (R Z5281 u38 38) u79 79) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3260,(R (R Z7156 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z1031,Z4511,Z1031,Z1031⟩,⟨Z1845,(R Z5411 u112 112),Z1845,Z1845⟩,⟨Z2778,Z6428,Z2778,Z2778⟩,⟨Z3505,(R Z7576 u24 24),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R (R Z7641 u24 24) u92 92),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z4616 u38 38) u102 102),Z1102,Z1102⟩,⟨(R u103 Z2007 103),Z5448,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2820,(R Z6476 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R Z162 u12 12),Z3830,Z7815,(R Z162 u12 12)⟩,⟨Z1254,(R Z4801 u72 72),Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z5584,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2968,(R Z6719 u24 24),Z2968,Z2968⟩⟩,⟨⟨(R Z483 u12 12),(R Z4204 u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1437 u12 12),(R Z5206 u79 79),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2513 113),(R (R (R Z5810 u38 38) u102 102) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7002 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z932,Z4374,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5311 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2654,Z6092,Z2654,Z2654⟩,⟨Z3325,(R Z7335 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7674 u24 24),(R u1 Z36 1)⟩,⟨Z1134,(R Z4694 u112 112),Z1134,Z1134⟩,⟨(R u103 Z2027 103),(R Z5489 u112 112),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2852,(R (R Z6530 u64 64) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R Z4826 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2318 109),(R Z5644 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2991,(R Z6807 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),(R Z4248 u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),(R Z5229 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R Z5856 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7089,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4416,Z980,Z980⟩,⟨(R Z1763 u102 102),(R Z5335 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2674,(R Z6168 u64 64),Z2674,Z2674⟩,⟨Z3393,(R (R Z7377 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),Z4719,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2121 109),Z5518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2879,Z6596,Z2879,Z2879⟩⟩,⟨⟨Z300,(R Z3998 u72 72),Z300,Z300⟩,⟨(R Z1356 u92 92),(R (R Z4863 u72 72) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5697,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3016,(R (R Z6841 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4299,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5254 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2577 49),Z5974,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3232 u64 64),(R (R (R Z7121 u44 44) u92 92) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1005,Z4486,Z1005,Z1005⟩,⟨Z1819,(R (R Z5384 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2736,Z6378,Z2736,Z2736⟩,⟨Z3458,(R (R Z7539 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7752 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1196,(R (R Z4780 u72 72) u79 79),Z1196,Z1196⟩,⟨(R Z2184 u108 108),(R (R Z5556 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2927 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4041 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1400,(R (R Z4894 u72 72) u112 112),Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5781 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3042,(R Z6958 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z883,Z4345,Z883,Z883⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R Z5293 u79 79) u112 112),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2615 113),Z6016,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3292,(R Z7204 u92 92),Z3292,Z3292⟩⟩,⟨⟨(R Z1039 u92 92),Z4568,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1851,Z5415,Z1851,Z1851⟩,⟨(R Z2784 u102 102),Z6444,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3514,(R (R Z7587 u64 64) u92 92),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7652 u24 24),(R u65 Z23 65)⟩,⟨(R Z1117 u24 24),Z4663,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2011 103),Z5452,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2827 103),(R Z6488 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z166 u12 12),Z3854,(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z166 u12 12)⟩,⟨(R u93 Z1286 93),(R Z4811 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,(R Z5593 u112 112),Z2241,Z2241⟩,⟨Z2976,(R Z6737 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4218 u38 38) u79 79) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1469 29),(R Z5212 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2517 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3083,(R Z7026 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z941,(R (R Z4388 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1733 u38 38),(R (R Z5318 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2662,Z6120,Z2662,Z2662⟩,⟨Z3335,(R Z7341 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R (R Z7681 u24 24) u64 64),(R u1 Z40 1)⟩,⟨Z1142,(R Z4699 u112 112),Z1142,Z1142⟩,⟨Z2047,Z5498,Z2047,Z2047⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6542 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z3881,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1329,(R Z4834 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z5651,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R Z6817 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z548 76),Z4258,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),(R Z5234 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R Z5863 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3180 u64 64),(R Z7106 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z985,Z4422,Z985,Z985⟩,⟨Z1789,Z5339,Z1789,Z1789⟩,⟨Z2678,(R Z6248 u24 24),Z2678,Z2678⟩,⟨Z3412,(R (R Z7494 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z87⟩,⟨Z1177,Z4727,Z1177,Z1177⟩,⟨Z2136,(R Z5527 u112 112),Z2136,Z2136⟩,⟨Z2883,Z6612,Z2883,Z2883⟩⟩,⟨⟨Z314,(R (R (R Z4013 u38 38) u72 72) u102 102),Z314,Z314⟩,⟨Z1362,(R (R (R Z4869 u38 38) u72 72) u102 102),Z1362,Z1362⟩,⟨(R u45 Z2383 45),(R Z5701 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3026,(R (R Z6856 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4306,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5272 u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),(R Z5984 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3237,(R (R Z7138 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z1016,(R Z4494 u112 112),Z1016,Z1016⟩,⟨Z1825,(R (R Z5388 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2755 u38 38),(R Z6406 u92 92),(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3464,(R Z7556 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R (R Z7776 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1200,(R Z4785 u72 72),Z1200,Z1200⟩,⟨(R Z2188 u108 108),Z5568,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4046 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z4900 u72 72),Z1404,Z1404⟩,⟨(R u49 Z2493 49),(R (R (R Z5797 u38 38) u102 102) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3046,(R Z6970 u64 64),Z3046,Z3046⟩⟩,⟨⟨Z907,Z4354,Z907,Z907⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5298 u79 79) u112 112),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2628,Z6030,Z2628,Z2628⟩,⟨(R u96 Z3299 96),(R (R Z7250 u44 44) u108 108),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4593 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z5425,Z1863,Z1863⟩,⟨Z2789,(R (R Z6451 u24 24) u92 92),Z2789,Z2789⟩,⟨Z3527,(R (R Z7605 u44 44) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7622 u64 64),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4603 u38 38) u102 102) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u108 108),Z5430,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2808 u39 39),(R Z6460 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z130 65),Z3813,(R (R Z7797 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1234,(R Z4792 u72 72),Z1234,Z1234⟩,⟨(R Z2210 u44 44),Z5574,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2953,(R Z6670 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z455,(R Z4193 u79 79),Z455,Z455⟩,⟨(R Z1410 u92 92),(R Z5194 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2506 113),(R (R Z5803 u38 38) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3051,(R Z6979 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z924,Z4365,Z924,Z924⟩,⟨(R u96 (R Z1654 u92 92) 96),(R (R Z5304 u79 79) u112 112),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨(R Z3311 u112 112),Z7311,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7662 u24 24),(R u65 Z28 65)⟩,⟨Z1124,(R Z4676 u112 112),Z1124,Z1124⟩,⟨(R u103 Z2019 103),(R (R Z5474 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z182 76),Z3861,(R Z7842 u64 64),(R u76 Z182 76)⟩,⟨Z1304,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1304,Z1304⟩,⟨(R u45 Z2304 45),(R (R (R Z5620 u38 38) u102 102) u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2984,(R Z6767 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z512,(R (R Z4234 u79 79) u112 112),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z5218 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R Z5845 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7059,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z962,(R Z4402 u112 112),Z962,Z962⟩,⟨Z1752,Z5325,Z1752,Z1752⟩,⟨Z2667,Z6132,Z2667,Z2667⟩,⟨Z3357,Z7362,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7686 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1147,(R Z4704 u112 112),Z1147,Z1147⟩,⟨(R u103 Z2062 103),Z5503,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2872,Z6560,Z2872,Z2872⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1343,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1343,Z1343⟩,⟨(R u109 Z2328 109),(R (R Z5676 u38 38) u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3000,(R Z6825 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4277 u38 38) u102 102),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5243 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R Z5868 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3198,(R (R (R Z7111 u24 24) u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z992,Z4454,Z992,Z992⟩,⟨Z1799,Z5359,Z1799,Z1799⟩,⟨(R u113 Z2708 113),Z6284,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3427,(R Z7509 u24 24),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R (R Z7734 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1184,(R (R Z4769 u72 72) u79 79),Z1184,Z1184⟩,⟨(R Z2159 u44 44),(R (R Z5542 u38 38) u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2889,(R (R Z6630 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4030 u72 72) u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1374,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1374,Z1374⟩,⟨(R u45 Z2398 45),(R (R Z5757 u38 38) u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3032,Z6888,Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R (R Z5278 u38 38) u79 79) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z5998,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3254,(R Z7151 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z1025,Z4504,Z1025,Z1025⟩,⟨Z1837,(R Z5408 u112 112),Z1837,Z1837⟩,⟨Z2771,(R (R Z6422 u44 44) u108 108),Z2771,Z2771⟩,⟨Z3498,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R (R Z7637 u24 24) u92 92),(R u1 Z15 1)⟩,⟨(R u93 Z1088 93),(R (R Z4612 u38 38) u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5441,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2817,(R (R (R Z6468 u24 24) u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z148,Z3824,(R (R (R Z7802 u44 44) u64 64) u108 108),Z148⟩,⟨(R u96 Z1242 96),(R Z4797 u72 72),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2232,(R Z5580 u112 112),Z2232,Z2232⟩,⟨Z2964,Z6704,Z2964,Z2964⟩⟩,⟨⟨(R u14 Z476 14),(R Z4200 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1422,(R (R Z5203 u79 79) u112 112),Z1422,Z1422⟩,⟨(R u113 Z2510 113),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3061,(R Z6986 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z929,Z4370,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5308 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,(R (R Z6076 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3320,(R Z7331 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R (R Z7669 u24 24) u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1131,Z4691,Z1131,Z1131⟩,⟨(R u103 Z2024 103),(R (R Z5478 u38 38) u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2841,(R Z6516 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1315,(R Z4823 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2315 109),(R Z5638 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,(R (R Z6799 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z530,(R Z4242 u79 79),Z530,Z530⟩,⟨(R u93 Z1486 93),(R Z5223 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),(R Z5853 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7083 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z970,Z4410,Z970,Z970⟩,⟨(R Z1760 u102 102),Z5330,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2671,Z6148,Z2671,Z2671⟩,⟨Z3385,Z7368,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R Z7702 u92 92),(R u65 Z65 65)⟩,⟨Z1167,Z4712,Z1167,Z1167⟩,⟨(R u45 Z2096 45),Z5508,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2876,Z6580,Z2876,Z2876⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z3989 u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1353,(R Z4847 u72 72),Z1353,Z1353⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5693 u112 112),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3011,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4296 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5249 u38 38) u79 79) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2574,Z5958,Z2574,Z2574⟩,⟨Z3208,(R Z7116 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z999,Z4468,Z999,Z999⟩,⟨(R u103 Z1810 103),Z5380,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2720 113),(R Z6356 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3454,(R (R Z7521 u64 64) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R (R Z7748 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z1191,(R (R Z4774 u72 72) u79 79),Z1191,Z1191⟩,⟨Z2180,(R (R Z5553 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u49 Z2895 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z357,(R Z4036 u72 72),Z357,Z357⟩,⟨Z1382,(R Z4887 u72 72),Z1382,Z1382⟩,⟨(R (R Z2456 u44 44) u64 64),Z5777,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3037,(R Z6931 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4334 u38 38) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R (R Z5282 u38 38) u79 79) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z6006,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3261,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z1034,Z4512,Z1034,Z1034⟩,⟨Z1847,Z5412,Z1847,Z1847⟩,⟨(R Z2781 u102 102),Z6432,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3506,(R (R Z7577 u24 24) u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z4618 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u103 Z2008 103),(R Z5449 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2821 103),(R Z6480 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z163 u12 12),Z3840,(R Z7816 u64 64),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),Z5585,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2970,(R Z6730 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z488 76),(R Z4205 u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z5207 u79 79),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u113 Z2514 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7015 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z933,Z4376,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5312 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,Z6096,Z2659,Z2659⟩,⟨Z3328,(R (R (R Z7336 u24 24) u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7676 u24 24),(R u1 Z37 1)⟩,⟨Z1138,(R Z4695 u112 112),Z1138,Z1138⟩,⟨(R u103 Z2028 103),Z5493,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2863 u24 24),(R (R Z6532 u64 64) u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R Z4828 u72 72),Z1322,Z1322⟩,⟨(R u109 Z2319 109),(R Z5645 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2992,Z6809,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z542 76),(R Z4250 u79 79),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),Z5857,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7095 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,Z4418,Z981,Z981⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨Z2675,(R (R Z6208 u44 44) u108 108),Z2675,Z2675⟩,⟨Z3395,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R (R (R Z7713 u44 44) u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),Z4720,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z5523 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2880,(R Z6600 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z302,(R Z4000 u72 72),Z302,Z302⟩,⟨(R Z1357 u92 92),(R Z4864 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5698 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,(R Z6847 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4300,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5255 u79 79),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2578 49),Z5978,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3233 u64 64),(R Z7122 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1009,Z4487,Z1009,Z1009⟩,⟨Z1821,(R (R (R Z5385 u38 38) u102 102) u112 112),Z1821,Z1821⟩,⟨Z2745,(R Z6400 u64 64),Z2745,Z2745⟩,⟨Z3460,(R (R Z7546 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u65 Z116 65)⟩,⟨Z1197,(R (R Z4781 u72 72) u79 79),Z1197,Z1197⟩,⟨(R Z2185 u108 108),(R (R Z5557 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4042 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,(R (R Z4896 u72 72) u112 112),Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5782 u112 112),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3043,(R Z6959 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z894,(R Z4349 u112 112),Z894,Z894⟩,⟨(R u93 Z1590 93),(R Z5294 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),Z6024,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u96 Z3294 96),(R Z7216 u92 92),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z1040 u92 92),Z4584,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨(R Z2785 u102 102),(R Z6446 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3521,(R (R Z7590 u44 44) u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R (R (R Z7653 u24 24) u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z1118 u24 24),Z4670,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2012 103),Z5453,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2828,(R (R Z6492 u24 24) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R Z167 u12 12),Z3857,(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z167 u12 12)⟩,⟨(R u93 Z1287 93),(R Z4812 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z5596,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,Z6742,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4219 u38 38) u79 79) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),(R (R (R Z5213 u38 38) u79 79) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2518 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3089,(R Z7030 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z953,Z4393,Z953,Z953⟩,⟨(R Z1734 u38 38),Z5320,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,(R Z6122 u24 24),Z2663,Z2663⟩,⟨Z3337,(R (R Z7342 u24 24) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7682 u24 24),(R u1 Z41 1)⟩,⟨Z1143,(R Z4700 u112 112),Z1143,Z1143⟩,⟨Z2048,(R Z5499 u112 112),Z2048,Z2048⟩,⟨Z2867,(R (R Z6544 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u14 Z255 14),Z3882,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1330,(R Z4835 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2323 109),Z5652,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,(R (R Z6818 u24 24) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z554,Z4260,Z554,Z554⟩,⟨(R u93 Z1494 93),(R Z5235 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R Z5864 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3181 u64 64),(R (R Z7107 u24 24) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z986,(R (R Z4434 u38 38) u102 102),Z986,Z986⟩,⟨(R Z1791 u39 39),(R (R Z5343 u38 38) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2679,Z6256,Z2679,Z2679⟩,⟨Z3413,(R Z7500 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7719 u92 92),Z88⟩,⟨Z1178,Z4728,Z1178,Z1178⟩,⟨Z2146,Z5528,Z2146,Z2146⟩,⟨Z2884,Z6616,Z2884,Z2884⟩⟩,⟨⟨Z317,(R (R (R Z4014 u38 38) u72 72) u102 102),Z317,Z317⟩,⟨Z1363,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1363,Z1363⟩,⟨(R u45 Z2385 45),Z5703,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3028,(R Z6862 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4308,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5273 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),(R Z5986 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3242,Z7139,Z3242,Z3242⟩⟩,⟨⟨Z1018,(R Z4495 u112 112),Z1018,Z1018⟩,⟨Z1828,(R (R Z5389 u38 38) u102 102),Z1828,Z1828⟩,⟨(R Z2757 u38 38),(R Z6408 u92 92),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3465,Z7564,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R (R Z7778 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1228,(R Z4786 u72 72),Z1228,Z1228⟩,⟨Z2189,Z5569,Z2189,Z2189⟩,⟨Z2942,Z6656,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z414 1),(R Z4047 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z4901 u72 72),Z1406,Z1406⟩,⟨(R u49 Z2496 49),(R (R Z5798 u38 38) u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3047,(R (R Z6971 u24 24) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z920,Z4357,Z920,Z920⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5299 u79 79),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2633,Z6032,Z2633,Z2633⟩,⟨Z3301,(R (R Z7258 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4594 u38 38) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1865 u108 108),(R Z5426 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2792,(R (R Z6452 u24 24) u92 92),Z2792,Z2792⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37085 ok37085)
