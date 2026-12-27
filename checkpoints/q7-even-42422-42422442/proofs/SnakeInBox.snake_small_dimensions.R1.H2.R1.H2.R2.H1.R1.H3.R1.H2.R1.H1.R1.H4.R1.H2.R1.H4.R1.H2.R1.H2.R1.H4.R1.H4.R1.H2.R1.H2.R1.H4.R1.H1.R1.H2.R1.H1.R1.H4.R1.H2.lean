import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s40689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250849) (lf 1153022669609173012) (lf 57349)) (node (lf 1400875) (lf 864780749122306076) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 16643981396) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196226605860044872) (lf 936833944174329870) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1188989884648439812) (lf 3326245) (lf 7674728341350577111096) (lf 1188989884648439812)) (node (lf 1581229) (lf 900819991971561526) (lf 1581229) (lf 1581229)) (node (lf 15101206729) (lf 9371909846634584522782) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 1130533259983028262) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 3277145) (lf 1153056760509939822) (lf 1220629)) (node (lf 9076653869361651925142) (lf 12885426192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 9150593962542034059310) (lf 761883) (lf 761883)) (node (lf 69827109511255) (lf 140753058881640) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140077751713934) (lf 123156241842243) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 123155906297886) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1080987063388209236) (lf 827427) (lf 827427)) (node (lf 9445854497302812360920) (lf 1153022669072302092) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1204359) (lf 3293443) (lf 8560226081394077073430) (lf 1204359)) (node (lf 11068316684945203691532) (lf 86867056287774) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14564335817) (lf 139654620758136) (lf 14564335817) (lf 14564335817)) (node (lf 7449960491) (lf 1130511268542185492) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740152582149) (lf 3326259) (lf 9076861034940148318264) (lf 24740152582149)) (node (lf 1482805) (lf 1116998271643877440) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 810742496564248620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 1107986673805738040) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650327059) (lf 3195235) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 1135001672419213328) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 9150593965840568942644) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672183) (lf 140754334679156) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 10939432976) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 139649520484396) (lf 8523341871) (lf 8523341871)) (node (lf 1089999768121016482) (lf 9298276029010826690656) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 14020088513050675347516) (lf 8559964868217642598414) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 1153022670682914852) (lf 4630814725)) (node (lf 130304812884109) (lf 963864889196724268) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513037) (lf 7896026204447548293148) (lf 15906513037) (lf 15906513037)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 3408193) (lf 9076861041537218084932) (lf 25840603766799)) (node (lf 103916265447573) (lf 138549404860500) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 1080958476085788716) (lf 14430134423) (lf 14430134423)) (node (lf 16577896691) (lf 140750642962500) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851410) (lf 3375473) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 1135017065582231568) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 8855446061760190873654) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 7674728314962298044424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 10603749406) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 117659824472116) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529118) (lf 8707610878401625505806) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 8707691956389057855526) (lf 1543626759)) (node (lf 11745419407) (lf 1135002774548742190) (lf 11745419407) (lf 11745419407)) (node (lf 1958031) (lf 9150368773764572102686) (lf 1958031) (lf 1958031)) (node (lf 69826572574767) (lf 1130531060825522212) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898509) (lf 3293515) (lf 1153056758496673872) (lf 44531361898509)) (node (lf 30239992635415) (lf 1144037461594194016) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 7379517380278345973806) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028083) (lf 1130531064315183192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 109961632350236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 9298239982621621616704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956300009) (lf 9076770936559321677832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15637733541) (lf 14362632278) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908967) (lf 1130494775330652172) (lf 1908967) (lf 1908967)) (node (lf 141304359002361) (lf 9076734911060837531662) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 90119) (lf 9482770506747171700960) (lf 9076861015148939018260) (lf 90119)) (node (lf 7181033515) (lf 1116978477548462108) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 131955757547606) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905372803301) (lf 1130533258372415502) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490004101) (lf 3260711) (lf 8560226100085774745656) (lf 13490004101)) (node (lf 131954281660588) (lf 1080963973643788342) (lf 131954281660588) (lf 131954281660588)) (node (lf 5839167571) (lf 9371954882630858309662) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 140748629696550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182836931262867980292) (lf 3391835) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 15033171984) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 8264961099116549947444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260727) (lf 1099008061853302892) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075613) (lf 89620666875920) (lf 15101075613) (lf 15101075613)) (node (lf 16980091053) (lf 139648580960286) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 1135039055815114836) (lf 942147) (lf 942147)) (node (lf 9445854497302006923448) (lf 5534689832924518449166) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1335443) (lf 3449251) (lf 9076734915458884042774) (lf 1335443)) (node (lf 11068532865973856010252) (lf 1080950779504255006) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14564270217) (lf 9150296715071022415900) (lf 14564270217) (lf 14564270217)) (node (lf 1126030764565946538) (lf 1062934734143586324) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 9887652997285959254020) (lf 3408183) (lf 7969930296323065118788) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 1144019866924638272) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856315822162) (lf 819749695819005996) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16175194321) (lf 140754334187576) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856606773254) (lf 3178857) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184565) (lf 1135002771930857488) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 9298276004821570879540) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421719) (lf 7674521149379438624776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 123156241842192) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 109962840309806) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 129752774959212) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 9076473702282449567758) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 61026049810471) (lf 1080958479508570156) (lf 61026049810471) (lf 61026049810471)) (node (lf 129757137731780) (lf 1134992876326518812) (lf 129757137731780) (lf 129757137731780)) (node (lf 132507057823917) (lf 140747554906134) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961376916589078724614) (lf 3522881) (lf 8560262142076933308496) (lf 9961376916589078724614)) (node (lf 6936804533563976614036) (lf 1008923970718318659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650839) (lf 9150548925446248644652) (lf 16577650839) (lf 16577650839)) (node (lf 16577880243) (lf 1130522267685158992) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 3195253) (lf 1269787) (lf 1269787)) (node (lf 1548443) (lf 138546787287056) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9372026953419035902006) (lf 1843423) (lf 1843423)) (node (lf 66528440295481) (lf 9002893888271801679880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144907794593103878) (lf 11678277678) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581245) (lf 138550545711156) (lf 1581245) (lf 1581245)) (node (lf 16443547813) (lf 1130522262853320712) (lf 16443547813) (lf 16443547813)) (node (lf 115457101795695841518534718) (lf 1153012773601722382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 1153029267886997542) (lf 10134560903)) (node (lf 16040452239) (lf 864790095440904244) (lf 16040452239) (lf 16040452239)) (node (lf 53331750363153) (lf 8855256897381701435422) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567834670) (lf 1130537657895387172) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1225023080250851340) (lf 3375445) (lf 9076861052532334362712) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 1135039058432458864) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 9371765740242601426990) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104933028021) (lf 1130537661385048152) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (node (lf 4362575901) (lf 131951865233436) (lf 4362575901) (lf 4362575901)) (node (lf 15101321433) (lf 1135017065582329928) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456441) (lf 9076842994153359736840) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416508041) (lf 16107462768) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 138551351017536) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 1062934733606715404) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969585) (lf 8781695092272004923406) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 286739) (lf 9482770504547611443392) (lf 1153011674626949142) (lf 286739)) (node (lf 11745452171) (lf 1144000075715338268) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 131956428636256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 140754333843470) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 3391789) (lf 1153035866164822072) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 105564055699520) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 9372062969021915398174) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 972878680487821339) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 3318163) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023605) (lf 17046683664) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 8855337974269622157364) (lf 1810587) (lf 1810587)) (node (lf 113039213253971786519593046) (lf 1130538762238869612) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 123158188507292) (lf 94562496643088) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 9298167937122211463254) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 8559955861018387841038) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1153049058022850582) (lf 1409359877)) (node (lf 130303739125925) (lf 783720904101576748) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 8855220867485170778140) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930661) (lf 140754333892628) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049477) (lf 3309881) (lf 9076734940747651481668) (lf 95118293049477)) (node (lf 64324987297813) (lf 1117002669690388552) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 864785692092792876) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177937) (lf 972885279906660420) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615985488019) (lf 3309929) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 1116991671687872528) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 8265006136212335362102) (lf 15101304989) (lf 15101304989)) (node (lf 140204310192311) (lf 7674584199774221926408) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148121765) (lf 136347495456784) (lf 12148121765) (lf 12148121765)) (node (lf 12819226783) (lf 131953073193006) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130480481410842632) (lf 7315693605) (lf 7315693605)) (node (lf 139104664527037) (lf 7969732108252646506510) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11074183301) (lf 3490065) (lf 9076734923155465437220) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 819750800632234030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 129757137633420) (lf 9371954881531346681884) (lf 129757137633420) (lf 129757137633420)) (node (lf 16980484325) (lf 747687708499165220) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671480971) (lf 3227973) (lf 1153040265822011472) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 1117010363385823299) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 9298167914032467279916) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415221) (lf 1130533262801600592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302683) (lf 3252619) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1144046255204073488) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 9371846814931498893376) (lf 17114587351) (lf 17114587351)) (node (lf 66528305946681) (lf 8560226073697495678984) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15503581351) (lf 12215148598) (lf 15503581351) (lf 15503581351)) (node (lf 17248559289) (lf 12214501430) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 1130533257969762312) (lf 7449944167) (lf 7449944167)) (node (lf 141304358887647) (lf 9076626824669780443150) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1171591) (lf 3473695) (lf 9076734924254977064998) (lf 1171591)) (node (lf 131403384938639) (lf 963869287243235380) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791027728) (lf 8855337962174994251806) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194347) (lf 828753601303609382) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3490133) (lf 1153056759033544792) (lf 3422724115)) (node (lf 135802102669479) (lf 1144050655733727352) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 9371846805035894243374) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9298276040563618513076) (lf 140751984877656) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551816850382935736334) (lf 3539325) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 94568603549726) (lf 8389107765) (lf 8389107765)) (node (lf 17248821469) (lf 9372026963314640552008) (lf 17248821469) (lf 17248821469)) (node (lf 141303956283577) (lf 1153055654153191432) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1351817) (lf 16912769148) (lf 1351817) (lf 1351817)) (node (lf 1646727) (lf 123158724870216) (lf 1646727) (lf 1646727)) (node (lf 1908841) (lf 140754333827084) (lf 1908841) (lf 1908841)) (node (lf 141304358904001) (lf 1153051256509267982) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7674728322658879438870) (lf 1138821)) (node (lf 24741897609229) (lf 819744752982736926) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 136355548954736) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 747682760227078164) (lf 16712016073) (lf 16712016073))) (node (node (lf 765696608578928779) (lf 3408175) (lf 8707908139066776682552) (lf 765696608578928779)) (node (lf 12282388627) (lf 1008911880586788928) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 9297942734051098345516) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662138960) (lf 1130533261190987832) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966046916740) (lf 3473761) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405189058732695604) (lf 900806791724777488) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056403) (lf 1008905279020630068) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 1130538762373087342) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 100066497314832) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 123156845821996) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 9372026971011221946454) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 6789077437138304417806) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 12684992653) (lf 864785697394393132) (lf 12684992653) (lf 12684992653)) (node (lf 14832771269) (lf 7896017197248293535772) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091627) (lf 828747553654112278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 3506491) (lf 1153040265016705092) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 123151745450051) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577667287) (lf 900814489111822380) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464107210014928) (lf 1130533261996294212) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118208171532423) (lf 3211631) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 105558753935376) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 9371846809433940754486) (lf 1826911) (lf 1826911)) (node (lf 9150697582724241866934) (lf 7231952413996934955016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15369281669) (lf 139646432993296) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1130485978969063432) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513899808129212) (lf 7231871352502177021966) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1153055656032239652) (lf 1105927)) (node (lf 11745452199) (lf 963865983540813870) (lf 11745452199) (lf 11745452199)) (node (lf 1712271) (lf 6715398556030482104350) (lf 1712271) (lf 1712271)) (node (lf 9298240007368016167084) (lf 1130511269615927332) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 3375433) (lf 1153049061915164752) (lf 11745222791)) (node (lf 31339772796951) (lf 1080987066810892384) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882121) (lf 7084360467899201519662) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329300565) (lf 1130538760359821392) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478020865789331144716) (lf 3375481) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 95667980976156) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1116998268757901376) (lf 17114587295) (lf 17114587295)) (node (lf 141303956300021) (lf 1153035862943596552) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 127005875364007) (lf 13423108168) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 1130538755527983112) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099734106302) (lf 7969930266636251168782) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3195173) (lf 9076861025044543668262) (lf 1122313)) (node (lf 16174669997) (lf 1116991674574110772) (lf 16174669997) (lf 16174669997)) (node (lf 1974481) (lf 8265105202209998159902) (lf 1974481) (lf 1974481)) (node (lf 16175194287) (lf 1130517866820010022) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 3424599) (lf 1153056760107286632) (lf 12013723795)) (node (lf 135802505322663) (lf 11543085072) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570696) (lf 8265105211006091182126) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1135043461982748852) (lf 1130534363923857512) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 105563719991326) (lf 12953559221) (lf 12953559221)) (node (lf 9445746397716005191888) (lf 1008923970718318676) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141303956185305) (lf 7674584201973245181964) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1908921) (lf 734173611149213724) (lf 1908921) (lf 1908921)) (node (lf 1761415) (lf 139651399532616) (lf 1761415) (lf 1761415)) (node (lf 108807751488355205487820872) (lf 747682759824424974) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751809) (lf 7674521155976508391444) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 90117) (lf 141303956250817) (lf 7969930269934786052116) (lf 90117)) (node (lf 3154485291) (lf 85767544659996) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 16912449620) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860028488) (lf 1130522263255973902) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1188989885118226438) (lf 3162407) (lf 8560172056890246201400) (lf 1188989885118226438)) (node (lf 1974445) (lf 963870386754863158) (lf 1974445) (lf 1974445)) (node (lf 16174948553) (lf 8855446048566051340318) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 3293529) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 13422362640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 9298167915131978907694) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 140754334580840) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12953313437) (lf 286736) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 131951999451166) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1117015860944044116) (lf 942183) (lf 942183)) (node (lf 9445854497302812360888) (lf 1153040261258608652) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335431) (lf 3318163) (lf 8707800033984021921814) (lf 1335431)) (node (lf 11068532865973856059428) (lf 963857187447791646) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638077641) (lf 139654889193596) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 1130517865612050452) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 3391797) (lf 1153051259327840312) (lf 24740957921293)) (node (lf 31339638579237) (lf 1135012670153392192) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 8264952087519248678956) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 1130538758749208632) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836371475) (lf 3228003) (lf 47830836371475) (lf 47830836371475)) (node (lf 136902151184567) (lf 819750793317302288) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389402717) (lf 9298167918430513791028) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 140754334695542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1368227) (lf 5637693456) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 98967723868206) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 8707538820807587446798) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 963864884029186092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906611397) (lf 9298059818845317169180) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 1062934734277804054) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603750411) (lf 3440961) (lf 1153051260133146692) (lf 25840603750411)) (node (lf 101716973625493) (lf 139648916504660) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1116987273641623596) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 140750642700356) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 3408241) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1144024264971190288) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9298167919530025418806) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393817) (lf 7969876220142187741192) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 30239724199943) (lf 11544059948) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223028280) (lf 123157382692916) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 936833943771676680) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529086) (lf 8781397854696597929998) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 8781478932684030279718) (lf 2617368583)) (node (lf 16040452263) (lf 1144009973803499566) (lf 16040452263) (lf 16040452263)) (node (lf 130856783577230) (lf 7379508364282998194206) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826438324271) (lf 1062939682415673380) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898505) (lf 3211601) (lf 8707908156658962727000) (lf 44531361898505)) (node (lf 65424633258023) (lf 1144037459110920259) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900403601495457864) (lf 7896026214343152943150) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641320629) (lf 1062968269717995608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 10469670940) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 9372081002112122585152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956299993) (lf 1153040260990173192) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1515687) (lf 14362001475) (lf 1515687) (lf 1515687)) (node (lf 11953940565910645915652) (lf 123158187999296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1130504670935449612) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002353) (lf 8560262105793049591822) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155655) (lf 9482770506747171700928) (lf 1153055654958497812) (lf 155655)) (node (lf 11745468587) (lf 1134996726765027356) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 136353804124246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145189) (lf 1107970730014720014) (lf 16175145189) (lf 16175145189))) (node (node (lf 109960357789828) (lf 3309863) (lf 8707800052675719594040) (lf 109960357789828)) (node (lf 1466419) (lf 1116992774085738550) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 9150666011339979096094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 140754334040102) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046450943836164) (lf 3440987) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558581) (lf 16107044880) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 9150404814656219037748) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 1108015258624950299) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12886196380) (lf 89620801110032) (lf 12886196380) (lf 12886196380)) (node (lf 16980091037) (lf 95669054717996) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1144050653250650196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854496202495295672) (lf 6124985643284297842702) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 729663413244969092) (lf 3482023) (lf 1153035863883120662) (lf 729663413244969092)) (node (lf 11611234469) (lf 1134996726899245086) (lf 11611234469) (lf 11611234469)) (node (lf 15638012041) (lf 6420241642551826022428) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1130537656821645332) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 3178809) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 64325255864357) (lf 109956800512067) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996333166656897046) (lf 8264961094718503436332) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419347177) (lf 936856485035114564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777031044682629126) (lf 3211625) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622837) (lf 864790088797028368) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 9372062981116543303732) (lf 8389369885) (lf 8389369885)) (node (lf 140204310421687) (lf 7969669054559328321544) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773132750418740527108) (lf 131952334995472) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 11677630510) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 138004682096667) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 1153003977508569102) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 34637770711055) (lf 1135001675037114412) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960239304844) (lf 9150548916650155622428) (lf 120960239304844) (lf 120960239304844)) (node (lf 16980517101) (lf 140747891458070) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 8707836094666878156880) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 1080981569252753494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 9371909854331165917228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 1044949473161969744) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 3277173) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 139646433132560) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 9298276005921082507318) (lf 17114603743) (lf 17114603743)) (node (lf 66528440164409) (lf 9076680864566774104072) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10847144912192639614982) (lf 11677491246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17248559293) (lf 139650057355316) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 1044920334828765192) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953199) (lf 7674674275065304383502) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1122439) (lf 3359007) (lf 7969930279830390702118) (lf 1122439)) (node (lf 96218744414351) (lf 900818892459933748) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843385361) (lf 9150404802561591132190) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503521126143666995246) (lf 1130538757407031332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225023080250834952) (lf 3391829) (lf 1153051261475323992) (lf 1225023080250834952)) (node (lf 93696104730989123407855654) (lf 1135039055815114819) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930391) (lf 900815588623450158) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641205941) (lf 1130538760896692312) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 103914386137229) (lf 3441021) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 136349911810076) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 9298167929425630068808) (lf 141302345474265) (lf 141302345474265)) (node (lf 136905775325369) (lf 1153049057083326472) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637880999) (lf 16107044931) (lf 15637880999) (lf 15637880999)) (node (lf 125357748953220) (lf 139650862661696) (lf 125357748953220) (lf 125357748953220)) (node (lf 2023655) (lf 1130533258238197772) (lf 2023655) (lf 2023655)) (node (lf 141304358969569) (lf 9076842997451894620174) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 548883) (lf 9482761497348356702400) (lf 7674593214670058078230) (lf 548883)) (node (lf 15772016811) (lf 774708756708950046) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 136354475212896) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803273) (lf 698140415546802196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3457325) (lf 8781623057767711047736) (lf 9597722763)) (node (lf 12282405043) (lf 105558753960000) (lf 12282405043) (lf 12282405043)) (node (lf 133055269986450) (lf 9372080983420424912926) (lf 133055269986450) (lf 133055269986450)) (node (lf 62129722695761) (lf 1130522266074546232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810733704834072708) (lf 3375457) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405158271937331252) (lf 783712100156669968) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 9150485879449511854132) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593014) (lf 140753327317100) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15033958558) (lf 95668450738192) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 109962706092076) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 9371954913417183887446) (lf 1876131) (lf 1876131)) (node (lf 2072827) (lf 1153002877996924942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 9076861016248450646038) (lf 2483101701)) (node (lf 130303739125901) (lf 783720897659125804) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 9297942725255005323292) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 738675561106538518) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246853) (lf 3359035) (lf 1153035866970128452) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 1135017068199903304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 8265006130714777223212) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952553) (lf 1130522266879852612) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171532435) (lf 3342697) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 1144013269854748688) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 7896107283534492270646) (lf 2072797) (lf 2072797)) (node (lf 9372063017957968363734) (lf 1153011673687425032) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15369347237) (lf 138549404860432) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 136351119769646) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131228) (lf 8560027918612425900046) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 1153035864822644772) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 819750794189783086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472298741900) (lf 7379472335485979164702) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 139104127590573) (lf 1130494776941264932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 3260741) (lf 8707908152260916215888) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 1135024764781297750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 9371954890327439704108) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 1130534362313244752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 3277175) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 1144052852273938448) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 963875879145603136) (lf 14967038111) (lf 14967038111)) (node (lf 66527500640313) (lf 8707800026287440527368) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282290311) (lf 12214362166) (lf 12282290311) (lf 12282290311)) (node (lf 2105537) (lf 123157516910646) (lf 2105537) (lf 2105537)) (node (lf 7986815079) (lf 1130534357481406472) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887615) (lf 1153022669206519822) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 1153035864956862502) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 963869282075697204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884049936) (lf 963857187447930910) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194343) (lf 1130504672680280102) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3539285) (lf 9076861061328427384936) (lf 10134659219)) (node (lf 135802102669463) (lf 1144052854756982908) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 963865983540953134) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135043461982863540) (lf 140754334449752) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10551960982613777399830) (lf 3359103) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 15101272273) (lf 9298276015816687157320) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238745) (lf 1153056753664835592) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1908901) (lf 16912449603) (lf 1908901) (lf 1908901)) (node (lf 15503909065) (lf 131954818023496) (lf 15503909065) (lf 15503909065)) (node (lf 66527500755017) (lf 698140415144149006) (lf 66527500755017) (lf 66527500755017)) (node (lf 141304358772929) (lf 9076870019049658892302) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8560172038198548529174) (lf 1204357)) (node (lf 59926403964965) (lf 864780749256523806) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 138554572243056) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 1130494775867523092) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3457327) (lf 8781695115361749106744) (lf 1155085)) (node (lf 16308953267) (lf 1008911876090257472) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 9371729710346070769708) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 1130534360702631992) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 810733704834072708) (lf 3490145) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 1116979577059786768) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1116991671688134708) (lf 1728667) (lf 1728667)) (node (lf 136905775538359) (lf 140754334629998) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 105564055535632) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 131952938975276) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 9150666047623862812768) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 7231799294908138962958) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 15906218125) (lf 864785690951942188) (lf 15906218125) (lf 15906218125)) (node (lf 15906513093) (lf 8855247889082935050268) (lf 15906513093) (lf 15906513093)) (node (lf 16175177963) (lf 1130504671606538262) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3522875) (lf 8707908145663846449220) (lf 1171471)) (node (lf 134702591025331) (lf 131952334995540) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564384919) (lf 8855337969871575646252) (lf 14564384919) (lf 14564384919)) (node (lf 1990771) (lf 1130534361507938372) (lf 1990771) (lf 1990771))) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 1135012667535654928) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1008906378532257846) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957162926262) (lf 7674674271766769500168) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413499013) (lf 10940022812) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 105565196386356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130493675550572552) (lf 16443580645) (lf 16443580645)) (node (lf 9335178535360133824700) (lf 7674593210272011567118) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3293463) (lf 1153056755543883812) (lf 1006706695)) (node (lf 11745452175) (lf 1008901984982138926) (lf 11745452175) (lf 11745452175)) (node (lf 16040730767) (lf 7379481342685233922078) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 936838892849070116) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 3457353) (lf 9076861048134287851600) (lf 11745353871)) (node (lf 31339772698647) (lf 1080987063388209219) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 7379508373079091216430) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329300533) (lf 140751448268880) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606868) (lf 3424633) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 98966515908636) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1144019866924777536) (lf 1843297) (lf 1843297)) (node (lf 136905775554793) (lf 8560262102494514708488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322024707295297670) (lf 13422362691) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 140747891343368) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099733975230) (lf 8560226076996030562318) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40133315338247) (lf 3227941) (lf 1153051258119880742) (lf 40133315338247)) (node (lf 1581231) (lf 1116991671687995444) (lf 1581231) (lf 1581231)) (node (lf 15101206729) (lf 8855401012569777553438) (lf 15101206729) (lf 15101206729)) (node (lf 17114718443) (lf 1130522264866586662) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 3490135) (lf 9076870070726705397868) (lf 14161207443)) (node (lf 135801968320663) (lf 11677319184) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007624) (lf 9298122879135705120814) (lf 136354476007624) (lf 136354476007624)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 3506559) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1080981565829988436) (lf 843877) (lf 843877)) (node (lf 141303956185273) (lf 1153011673955860492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1908873) (lf 774708756574732316) (lf 1908873) (lf 1908873)) (node (lf 1892487) (lf 14362001492) (lf 1892487) (lf 1892487)) (node (lf 13282196226605860044900) (lf 1130494775464869902) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 141304224686305) (lf 1153003977911222292) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155653) (lf 141303956119745) (lf 8560226080294565445652) (lf 155653)) (node (lf 3020251147) (lf 1008895937198424092) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 17046683732) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 1130531059349127182) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1188989885118226436) (lf 3211559) (lf 1153029269094957112) (lf 1188989885118226436)) (node (lf 16174817453) (lf 1008906383028650038) (lf 16174817453) (lf 16174817453)) (node (lf 16175079633) (lf 9150593953745941037086) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509573) (lf 3342681) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 688144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 9371954891426951331886) (lf 1007711) (lf 1007711)) (node (lf 66528440148023) (lf 1071986464089030764) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797085) (lf 1335312) (lf 15100797085) (lf 15100797085)) (node (lf 16980091061) (lf 136350046027806) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 1135030259721961556) (lf 843843) (lf 843843)) (node (lf 9445854497302812229816) (lf 9076861010750892507148) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8781587010278994346006) (lf 1204363)) (node (lf 11068532857727317475340) (lf 1008895937332641822) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399305) (lf 7895918118056491204636) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 1130522263658627092) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887580933094851559428) (lf 3424565) (lf 1153052358839484472) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 1135012667535679552) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 9150395803058917769260) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 140749836845083) (lf 16175194345) (lf 16175194345))) (node (node (lf 47830836371463) (lf 3260771) (lf 47830836371463) (lf 47830836371463)) (node (lf 16711622839) (lf 95663149137936) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 9371954894725486215220) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440055) (lf 1153002877594271752) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1400995) (lf 117658683621392) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 100067235512366) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 137997836312584) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 8781325797102559870990) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 1153029267752779812) (lf 10000343173)) (node (lf 1433647) (lf 1008900885470511148) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 963856087936303132) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 1130537656955863062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750407) (lf 3473729) (lf 1153055658179723332) (lf 25840603750407)) (node (lf 134702591025301) (lf 139646433132611) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577716439) (lf 1135001672419541036) (lf 16577716439) (lf 16577716439)) (node (lf 16443662515) (lf 140754334285892) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851398) (lf 3457393) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 131948912214032) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 9371954895824997842998) (lf 8523603999) (lf 8523603999)) (node (lf 66528440393785) (lf 8560172030501967134728) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10846928735012479320070) (lf 11543273516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 175926223011896) (lf 131953475846196) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 1130517864806744072) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902398014) (lf 9002758783581515202574) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3473693) (lf 1153022670817132582) (lf 2617434119)) (node (lf 12819226767) (lf 819754099167117364) (lf 12819226767) (lf 12819226767)) (node (lf 1712209) (lf 8264952079822667284510) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1130533259848810532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 44531361882121) (lf 3244369) (lf 9076843038133824847960) (lf 44531361882121)) (node (lf 65424633258007) (lf 1117024659922944112) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691900407449987498056) (lf 8264961095818015064110) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664576181) (lf 1130533263338471512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861581) (lf 3375485) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 117658213859356) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 1080973869248577608) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956299961) (lf 8707908112678497615880) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1368201) (lf 15033720928) (lf 1368201) (lf 1368201)) (node (lf 15369576645) (lf 131954281152576) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 936833944040112140) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002337) (lf 9076770939857856561166) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 286727) (lf 9482770506747171569856) (lf 1153056754470141972) (lf 286727)) (node (lf 11611234443) (lf 1134992876326379548) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 138552827412566) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899593) (lf 1130538755930636302) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3326247) (lf 8781587028970692018232) (lf 1138699)) (node (lf 3691421747) (lf 1135007172595253302) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 9298239963929923944478) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 1130511270958104632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645083369476) (lf 3490139) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 16643981328) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 9298023803242437673012) (lf 1810643) (lf 1810643)) (node (lf 69826975162423) (lf 1108015261108060268) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15033680028) (lf 86865915133968) (lf 15033680028) (lf 15033680028)) (node (lf 9298023808193998979228) (lf 98967589650476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 1144052852273938516) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 7674512145478718750734) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1153040261929697302) (lf 1089541)) (node (lf 11611234445) (lf 1144003926154002462) (lf 11611234445) (lf 11611234445)) (node (lf 119311039013061) (lf 7895990175650529263644) (lf 119311039013061) (lf 119311039013061)) (node (lf 68727060930667) (lf 1130538756333289492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537246859) (lf 3211577) (lf 8707800059272789360708) (lf 10537246859)) (node (lf 64325255864341) (lf 1008916278633300040) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 9150404810258172526636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1130517868833275972) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044238822162438) (lf 3228009) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 900818886352863248) (lf 16711688377) (lf 16711688377)) (node (lf 1843421) (lf 7379562420672666271798) (lf 1843421) (lf 1843421)) (node (lf 140204310323415) (lf 8559964864919107715080) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348923200854310916) (lf 131948912074768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 117659421818926) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 138005084799003) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653501) (lf 6125057700878335901710) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 8781587017975575740452) (lf 11074117765)) (node (lf 61027123585063) (lf 1144008874291871788) (lf 61027123585063) (lf 61027123585063)) (node (lf 129756332327052) (lf 9371909845535072895004) (lf 129756332327052) (lf 129756332327052)) (node (lf 139104396091565) (lf 140747555692566) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879698046982) (lf 3178821) (lf 9002983999846767853648) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 1080981565829988419) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 8855446056262632734764) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1130531063778312272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 3309941) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 1117024657037197328) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 9372080996614564446262) (lf 15101321375) (lf 15101321375)) (node (lf 66528306077785) (lf 1153029265873731592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282355879) (lf 12080930868) (lf 12282355879) (lf 12282355879)) (node (lf 1581241) (lf 105565330604086) (lf 1581241) (lf 1581241)) (node (lf 9003074085041038983332) (lf 1130531058946473992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358953183) (lf 7969822180245194080270) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 8560226090190170095654) (lf 10134610055)) (node (lf 131403384971431) (lf 98966985932852) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 900806792530427934) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584176538450182190) (lf 140748495478820) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 3424597) (lf 9076870059731589120088) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1144046257687216240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 8265042160611307880494) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664461493) (lf 140751984590875) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 3473789) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 15101305049) (lf 9150666034429723279432) (lf 15101305049) (lf 15101305049)) (node (lf 141303956283625) (lf 9076861008551869251592) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637733513) (lf 16644333688) (lf 15637733513) (lf 15637733513)) (node (lf 1761481) (lf 13422461000) (lf 1761481) (lf 1761481)) (node (lf 16577781927) (lf 1130538755796418572) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969537) (lf 1153049057485979662) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7674674279463350894614) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 783713201077731358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532535098593321028) (lf 138553498501216) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16712081641) (lf 1130485979774369812) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476770955) (lf 3506477) (lf 9076770962947600744504) (lf 11476770955)) (node (lf 12148170899) (lf 963875884313002048) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 7379481350381815316524) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171752) (lf 1130531062167699512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771907383428) (lf 3408225) (lf 85771907383428) (lf 85771907383428)) (node (lf 1405189058262908980) (lf 900805692213133328) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 2056415) (lf 9298059832039456702516) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 140754334613612) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15033958556) (lf 95662008287248) (lf 15033958556) (lf 15033958556)) (node (lf 4362592287) (lf 11543412780) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 9150666042126304673878) (lf 1925351) (lf 1925351)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 1153051257046138902) (lf 4630585349)) (node (lf 11611185293) (lf 810742501865848876) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443753096) (lf 9371729701549977747484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792429613) (lf 1130493676490096662) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11610988677) (lf 3391803) (lf 8560262135479863541828) (lf 11610988677)) (node (lf 93091568025198314593337380) (lf 117653516222531) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967054551) (lf 9298023798844391161900) (lf 14967054551) (lf 14967054551)) (node (lf 16175145169) (lf 1130531062973005892) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782145171) (lf 3244397) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 1116992771199516688) (lf 499739) (lf 499739)) (node (lf 1810589) (lf 8855337975369133785142) (lf 1810589) (lf 1810589)) (node (lf 9372063017957968363702) (lf 7969741112153366380552) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12148056197) (lf 138546787147792) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 138550143057966) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130481580922486792) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131196) (lf 1153011674090078222) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 1153040262869221412) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 864786796906020910) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1827025) (lf 8264916051025648255006) (lf 1827025) (lf 1827025)) (node (lf 15906676909) (lf 828752501791981604) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911367) (lf 3293509) (lf 9003056057440805912656) (lf 96217938911367)) (node (lf 1499191) (lf 1135024762163740739) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9372062976718496792620) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 1130537660848177232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 3309943) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 86871887822876) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 1008911876090396736) (lf 2089183) (lf 2089183)) (node (lf 13872496543863466033208) (lf 9002947931467330224136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15503646887) (lf 12886237248) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 131953610063926) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1130537656016338952) (lf 7047274535) (lf 7047274535)) (node (lf 140204310388927) (lf 7674728318260832927758) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1237127) (lf 3522847) (lf 1153040263003439142) (lf 1237127)) (node (lf 1433773) (lf 1008905283517022260) (lf 1433773) (lf 1433773)) (node (lf 1712329) (lf 1008893184392724510) (lf 1712329) (lf 1712329)) (node (lf 17114734831) (lf 1130511269750145062) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 3359063) (lf 1153051262549065832) (lf 12013707411)) (node (lf 135801968418983) (lf 10469212176) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 1008901980485746734) (lf 136354476007638) (lf 136354476007638)) (node (lf 1117027414004498612) (lf 1062977065811017832) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10551960982613777399822) (lf 3383707) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 98966650126366) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 9372062992111659581512) (lf 17248821465) (lf 17248821465)) (node (lf 136905641238713) (lf 6789041407241773760524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637717129) (lf 17046986878) (lf 15637717129) (lf 15637717129)) (node (lf 14430052487) (lf 136352864600136) (lf 14430052487) (lf 14430052487)) (node (lf 66527500738633) (lf 1130485979371716622) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304224751857) (lf 1153052356020912142) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1153029266813255702) (lf 1335429)) (node (lf 33538124849165) (lf 864777994370547742) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 139654083887216) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 828747553519894548) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740152582155) (lf 3506479) (lf 1153049060304551992) (lf 24740152582155)) (node (lf 16308920467) (lf 1080969474624847936) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 7084360466799689891884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1098979474550980664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966516703364) (lf 3514795) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416639157) (lf 1134993975837704208) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967398977690) (lf 8265105214304626065460) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 140204444672231) (lf 1130538762775740532) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 352291) (lf 105557613084688) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 136350985551916) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283)) (node (lf 68727329366077) (lf 7674521152677973508110) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 1153012775078117412) (lf 2483200005)) (node (lf 130304812884133) (lf 94568939421740) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027366541) (lf 9150395794262824747036) (lf 14027366541) (lf 14027366541)) (node (lf 132507057873069) (lf 1130511268676403222) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204107) (lf 3350935) (lf 9076843027138708570180) (lf 17043571204107)) (node (lf 134702322573477) (lf 131948912214083) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415255) (lf 9371846803936382615596) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 1130538759554515012) (lf 7986913395) (lf 7986913395))) (node (node (lf 819742003734659206) (lf 3309935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007679) (lf 109956800512016) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 8265105215404137693238) (lf 8523620447) (lf 8523620447)) (node (lf 9372058511608756486326) (lf 8560117987306438590472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229502117) (lf 10469531676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 109963242962996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1130494775062216712) (lf 15638241477) (lf 15638241477)) (node (lf 2089087) (lf 7969741115451901263886) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 7674674288259443916838) (lf 1543577607)) (node (lf 16040452267) (lf 1080959579020197934) (lf 16040452267) (lf 16040452267)) (node (lf 1958111) (lf 7895990176750040891422) (lf 1958111) (lf 1958111)) (node (lf 69826572574827) (lf 1130517866685792292) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 783713206178758790) (lf 3162443) (lf 1153051260938453072) (lf 783713206178758790)) (node (lf 65424767508519) (lf 1117015863829921888) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 8264952088618760306734) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329169461) (lf 140754334384208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 3449251) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 100066027552796) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 8265105220901695832128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554777) (lf 8707836055084459556872) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1368229) (lf 1335380) (lf 1368229) (lf 1368229)) (node (lf 11953868501719538221060) (lf 109964048269376) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040927463) (lf 140754333794312) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099197104318) (lf 8781587005880947834894) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1188959098322862084) (lf 3260709) (lf 1153055656166457382) (lf 1188959098322862084)) (node (lf 1974447) (lf 1144013272338382900) (lf 1974447) (lf 1974447)) (node (lf 16174948553) (lf 9150548917749667250206) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161436819) (lf 3539287) (lf 9076897092324469669996) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 12080021520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 9371909855430677545006) (lf 778333) (lf 778333)) (node (lf 69827109511283) (lf 1108013062084804712) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12819095695) (lf 3539327) (lf 12819095695) (lf 12819095695)) (node (lf 12953559197) (lf 10603888670) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1117010363385823316) (lf 942181) (lf 942181)) (node (lf 141303956054201) (lf 6789149493632830849036) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15637880969) (lf 783715955829489692) (lf 15637880969) (lf 15637880969)) (node (lf 126458200129670) (lf 15033172052) (lf 126458200129670) (lf 126458200129670)) (node (lf 13282160193960349040712) (lf 1130504671069667342) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304224686273) (lf 7674584206371291693076) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 548869) (lf 141303419248833) (lf 9002947938064399990804) (lf 548869)) (node (lf 7181017131) (lf 1080953531236483100) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 123159664394326) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016103) (lf 1062934733740933134) (lf 16712016103) (lf 16712016103))) (node (node (lf 13490004103) (lf 3227943) (lf 7969930289725995352120) (lf 13490004103)) (node (lf 1974465) (lf 1080963977066709046) (lf 1974465) (lf 1974465)) (node (lf 1728595) (lf 9298167906335885885470) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1130538757541249062) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 14362001424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 7379517383576880857140) (lf 778267) (lf 778267)) (node (lf 69826975260759) (lf 1130534364192292972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075615) (lf 548880) (lf 15101075615) (lf 15101075615)) (node (lf 12684992669) (lf 138549069316126) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 1144037459110920276) (lf 843811) (lf 843811)) (node (lf 9187586568371679461560) (lf 1153055654421626892) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3416479) (lf 9002947939163911618582) (lf 1335435)) (node (lf 11068532865973856059404) (lf 1008893184392585246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638143177) (lf 8264852999531353325596) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 1130531059751780372) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652990688889487364) (lf 3359031) (lf 1153055657374416952) (lf 9887652990688889487364)) (node (lf 64324987412517) (lf 1144019869408149568) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 9297969755648862617644) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952559) (lf 140749837656120) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447049751) (lf 3342691) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 1008901980485435408) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 9150666023434607001652) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 7231799291609604079624) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1466531) (lf 117653516083216) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 105564793733166) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 138003205521435) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 9002686725987477143566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 7969930278730879074340) (lf 11074084997)) (node (lf 25841409253391) (lf 1008900880973979692) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 1008892084881096732) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 1130538756467507222) (lf 16175177957) (lf 16175177957))) (node (node (lf 81604190059559036492267526) (lf 3506497) (lf 1153056757691367492) (lf 81604190059559036492267526)) (node (lf 134702322458773) (lf 1008923975214694486) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 8855401020266358947884) (lf 14967038103) (lf 14967038103)) (node (lf 16577880275) (lf 972891879123910736) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 136347495596048) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 9150666024534118629430) (lf 15101321431) (lf 15101321431)) (node (lf 66528440295513) (lf 8707745983091911983112) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10847144912193109418018) (lf 11677319203) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581247) (lf 136351522422836) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 972862740790706184) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544365527102) (lf 9076545759876487626766) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 7674728331454972461094) (lf 9597689991)) (node (lf 16040583343) (lf 819754092724666420) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 8264961087021922041886) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 1130534359360454692) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1224988445433233416) (lf 3342675) (lf 1153049062452035672) (lf 1224988445433233416)) (node (lf 65425170161703) (lf 1117024657037197379) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987481672) (lf 9150404811357684154414) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104933028069) (lf 1130534362850115672) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 3391869) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 123155772080156) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 1117002666804412488) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905775456473) (lf 9003056017858387312648) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1908903) (lf 15033172035) (lf 1908903) (lf 1908903)) (node (lf 13490495621) (lf 136352327729216) (lf 13490495621) (lf 13490495621)) (node (lf 1958119) (lf 1130531059214909452) (lf 1958119) (lf 1958119)) (node (lf 141304359002305) (lf 1153040261392826382) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 7674584207470803320854) (lf 548871)) (node (lf 15772000427) (lf 1144003926019784732) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 139652339056726) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 140747891392526) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3375405) (lf 9076734934150581715000) (lf 1006739467)) (node (lf 7717953587) (lf 1144014371850010678) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 9298275992726942973982) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1130517868027969592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626131) (lf 3539291) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 16912449552) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 900818887158333492) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 1108015258960576620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 123158188507292) (lf 94568939094032) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8855446079352376918102) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 7969660050658608447502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3547567) (lf 9003056025554968707094) (lf 872488965)) (node (lf 15906218155) (lf 1144001175226966046) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 8264925057125391384604) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478765) (lf 140747891441684) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11610988683) (lf 3277113) (lf 9002947964452679057476) (lf 11610988683)) (node (lf 33538661720085) (lf 1080973872671359048) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384979) (lf 9297978762848117375020) (lf 14564384979) (lf 14564384979)) (node (lf 17248952557) (lf 972885277557686299) (lf 17248952557) (lf 17248952557))) (node (node (lf 10256777044239291965446) (lf 3260777) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1116998273120780468) (lf 1080962874132037648) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980386013) (lf 864791189650931766) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323383) (lf 1153003977105915912) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348927598900822020) (lf 136350381572112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 123156980039726) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 698134917183275016) (lf 7315693637) (lf 7315693637)) (node (lf 141304224522429) (lf 7674584203072756809742) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 61026049777679) (lf 1144008871808360492) (lf 61026049777679) (lf 61026049777679)) (node (lf 129757137731724) (lf 8855446047466539712540) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175177901) (lf 140754333909014) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938911371) (lf 3195205) (lf 9076770976141740277840) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 1117010366271782998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 9150593961442522431532) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 1062963871671484496) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 3162487) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1135039055815114768) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 8855337980866691924032) (lf 1827031) (lf 1827031)) (node (lf 66528306077753) (lf 7969930263337716285448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745419399) (lf 12080144436) (lf 11745419399) (lf 11745419399)) (node (lf 17248559289) (lf 109963377180726) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1062934733338279944) (lf 1892455) (lf 1892455)) (node (lf 141304358953151) (lf 8560117990604973473806) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8781587019075087368230) (lf 11208351879)) (node (lf 131403384971407) (lf 98961684193332) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756680) (lf 8265042151815214858270) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735787) (lf 140754334023716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1543675923) (lf 3473749) (lf 1153055659521900632) (lf 1543675923)) (node (lf 101717107859607) (lf 1144046255204073539) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 8855337970971087274030) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982863588) (lf 140751985139800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1302559) (lf 3506557) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 139648446742556) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 9298239987019668127816) (lf 15101305041) (lf 15101305041)) (node (lf 141303956283609) (lf 1153051256106614792) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1515685) (lf 16643981379) (lf 1515685) (lf 1515685)) (node (lf 1892553) (lf 117661166649416) (lf 1892553) (lf 1892553)) (node (lf 1892519) (lf 140747891376140) (lf 1892519) (lf 1892519)) (node (lf 141304358904033) (lf 9076861011850404134926) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 7969822184643240591382) (lf 1106053)) (node (lf 1417261) (lf 810734798842003486) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 139653010145376) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175145161) (lf 1130493676355878932) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 3359023) (lf 1153040264211398712) (lf 11476787339)) (node (lf 16308936883) (lf 963875879145463872) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 8264925065921484406828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171728) (lf 1062950677531951160) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 98966516703378) (lf 3440993) (lf 98966516703378) (lf 98966516703378)) (node (lf 1405189058732695606) (lf 1134992876326060048) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1826971) (lf 9371846808334429126708) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 1130537662861443182) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1335331) (lf 98966985670672) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 9298239994716249522262) (lf 1990887) (lf 1990887)) (node (lf 2056435) (lf 6124994650483552600078) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1153052356557783062) (lf 1409392645)) (node (lf 15906218149) (lf 819749701120606252) (lf 15906218149) (lf 15906218149)) (node (lf 1486246156182241290) (lf 7379508363183486566428) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13429734148749317144620) (lf 1130494776001740822) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611119757) (lf 3473723) (lf 8707836088069808390212) (lf 11611119757)) (node (lf 93091568025198314593337364) (lf 123156241842260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 9371810775139363586092) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952529) (lf 1062957274601717828) (lf 17248952529) (lf 17248952529))) (node (node (lf 100615985488007) (lf 3162479) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 900825483422728208) (lf 1007677) (lf 1007677)) (node (lf 16980353181) (lf 9150485880549023481910) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957968232630) (lf 1153012773199069192) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15369412773) (lf 139648916504592) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588483047582) (lf 139649654702126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1130484879457419272) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345000124) (lf 6789149494732342476814) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 9076861023945032040484) (lf 7231862348606289805445)) (node (lf 11142328850567594852366) (lf 95668451049518) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1958097) (lf 9150359766565317345310) (lf 1958097) (lf 1958097)) (node (lf 16980484269) (lf 1130504672546062372) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671480967) (lf 3342661) (lf 9076843033735778336848) (lf 10671480967)) (node (lf 31339772796967) (lf 1144031961552699459) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 9372080991117006307372) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305913909) (lf 1107999867945271376) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 3342711) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 94568469331996) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 1080969471202066496) (lf 1826975) (lf 1826975)) (node (lf 13872496543862660726840) (lf 9076734907762302648328) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1107970729612066824) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106334) (lf 9076680867865308987406) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1368199) (lf 3178789) (lf 9003056034351061729318) (lf 1368199)) (node (lf 12953444525) (lf 1008905279020490804) (lf 12953444525) (lf 12953444525)) (node (lf 1843409) (lf 1134993975838146590) (lf 1843409) (lf 1843409)) (node (lf 140203907735727) (lf 936839992360697894) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3408215) (lf 1153055660595642472) (lf 14161191059)) (node (lf 135801968418967) (lf 10603446288) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 1135002771931168814) (lf 136354006221000) (lf 136354006221000)) (node (lf 1135041812513980596) (lf 1130533264412213352) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10671546511) (lf 3408255) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 100066161770526) (lf 8389107741) (lf 8389107741)) (node (lf 17248821457) (lf 9372081006510169096264) (lf 17248821457) (lf 17248821457)) (node (lf 136905641107641) (lf 1153003977374351372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1515657) (lf 17046683715) (lf 1515657) (lf 1515657)) (node (lf 1892567) (lf 138551887888456) (lf 1892567) (lf 1892567)) (node (lf 66528037642313) (lf 1130493675953225742) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224751841) (lf 1153055654555844622) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7969930271034297679894) (lf 1138823)) (node (lf 59926403915789) (lf 89620801552414) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 138555109113976) (lf 13490495625) (lf 13490495625)) (node (lf 7449960523) (lf 1130504671472320532) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740957888523) (lf 3277107) (lf 8781713129760258621496) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 1080969471201927232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 7379508371979579588652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1130537659237564472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 94563637493776) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 8855446060660679245876) (lf 1810525) (lf 1810525)) (node (lf 140204444672215) (lf 140753864188020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 109955995164688) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 138550008840236) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 9372026976508780085344) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 7969669057857863204878) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 130303739076749) (lf 94563637682220) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771213) (lf 9297969746852769595420) (lf 14832771213) (lf 14832771213)) (node (lf 16980484331) (lf 1130522263792844822) (lf 16980484331) (lf 16980484331))) (node (node (lf 25839664226311) (lf 3375425) (lf 1153049061109858372) (lf 25839664226311)) (node (lf 134702322573461) (lf 136350381572180) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650899) (lf 1008900880974118956) (lf 16577650899) (lf 16577650899)) (node (lf 7986896947) (lf 140750642249755) (lf 7986896947) (lf 7986896947))) (node (node (lf 963857191810515078) (lf 3342703) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 1080973869248479248) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 8855401025763917086774) (lf 6510338079) (lf 6510338079)) (node (lf 2039929) (lf 1153022668803866632) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 10940039198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 12080283700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1130504670667014152) (lf 15638241445) (lf 15638241445)) (node (lf 69826975227967) (lf 8560036925811680657422) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 7969822193439333613606) (lf 2617319431)) (node (lf 12819226791) (lf 1080959575597277230) (lf 12819226791) (lf 12819226791)) (node (lf 1826959) (lf 8264925058224903012382) (lf 1826959) (lf 1826959)) (node (lf 62129856929839) (lf 1130522264732368932) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9346855575561) (lf 3260747) (lf 1153055658985029712) (lf 9346855575561)) (node (lf 65424767508503) (lf 1135030262339436640) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865737) (lf 9150395804158429397038) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434528969722038816768052) (lf 1044953871208480856) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312397) (lf 3539321) (lf 10537312397) (lf 10537312397)) (node (lf 2056347) (lf 105563585773596) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 9371909865326282195008) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554745) (lf 9002983960264349253640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416508069) (lf 688195) (lf 12416508069) (lf 12416508069)) (node (lf 11953940559313576148996) (lf 12885590080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 698136016963354636) (lf 16577798375) (lf 16577798375)) (node (lf 9408965512754617893054) (lf 9002947934765865107470) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205138888510980100) (lf 3309861) (lf 1153056755678101542) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 864791194952532022) (lf 16174817455) (lf 16174817455)) (node (lf 16175079633) (lf 9298122870339612098590) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 1062940781927301158) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 1153056760375722092) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 12214255632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 8855446057362144362542) (lf 1007709) (lf 1007709)) (node (lf 66528440377399) (lf 1130538761970434152) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14966841503) (lf 1335363) (lf 14966841503) (lf 14966841503)) (node (lf 16980123837) (lf 117658348077086) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 1144031961552699476) (lf 827459) (lf 827459)) (node (lf 136904835801273) (lf 1153012773467504652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1044936279761125512) (lf 819740898585133084) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 1130511268139532302) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 141304224555201) (lf 7674593213570546450452) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p40689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c02d8059129a45fc6ff81791f7537fe16a917f08b23ee46fd8df908aa10e428e84c101f6050a4a6c00b05aa039403d809b00be016c02c8dff1f5a3eec0bb81452316117c8d7827712993eb604d84591f7237ec6fc841913b209f413a843917e62e4c0518b6108763f04319821f17ee3eb41c585cb00aa06fc0b682c70f7537fe00582d501ca01ec02d8059001a00042f78dff04c609840f381dd03c63f747ea8fcb1fb63ebc2e885ab1f62050c1fe80f308363e347ec82a90ea6464a7d8c54f08c537fe16a8059001601ec02d83dd834609d412c8459013611547d8918b01e605440a1809909820fb40158b9300a6028c6ff83dd16c13ec622a85ef04ea09ec22c809b129a05140a183fd02a203e407d847b083206546ff91a102d23ec24a6c09b09820fb45c980a316c2053c29a91a0926f258449b4823904625328cec455098214728c9c5ff035e097e7c8892a80170b5412f800b01ca017402f805b00b245fc7cb90129f17244446a43dd82c61472005c05905aa097c0bc80e500be016c8bf800b1f7505e60bb813d004a0372005c05905aa097c8bf807b00be016c22c8dfb001612ec210814517de0ff40bc817b08ae17ac3ef8fc70e1e2fe2005c05908b2016c02f917f07ba0f347de81f91f7e002c7c580f3028613248c98fc687bb016402d805f22fe01ec1ee918b01e605e40bb817b02863ef46fd84c91f8e464c7df86b508462ea45f984571f861f7c8cac66117f1464e03d91929f2f11647cb4f9192c621e21eec07b00be016c02c917f08b2115c7de8f8b1f6e3f0c24b8f911f7e108c1ee5161894a138a12fc0e500f6017402f805b04f645848cf845908ae11547cb8df31f4a097c0c0819303ce078c2b98fa11f3246547cf516185aa09ec8b08fdf81ca01ec04d805f00b601648d7826304c217bc8ce8fdd0976079c0f18fdb1f9645e439f87490e9e3f847ef86c10e7146be73b91af1f754676072807b00b6098c1308fdd1fb2079c0f18fdb232a3f2a8b0d1610ae612ec21084f2a2c3115422c82d504f6017c02d8059233a3ef46fd8df922c23e2c0798143098214742b781630329458603d805f00b6002c7df81f303f23eb48b08fb6a33b115422c82d504f601ec04d805b00b2068c12c827503c63e3c8c580f302a2050c04c83ed098200ac5ee8b9301462d840b181110a3a2ef41858dfc9f1f016403d81e303ce17bc22c805b233a0ff42648f8ea33b01640f1825904be115404d847b233a0fb40ca8151028603e407d91a10a1e05a41b04fc985420cba005c49700f6017c02d800f001600042d483e111a6207c42a810b02ae06542bb8fc8a35f05dc22f8193031605148c58531098246828d6c4bb08420ff28d5c0f506c146a616381189f4f1d243a787531f523e9c7cf86c1234f12e439c4881926606b4412c82511010f762f083fd094a13247e3874b07b946960aa8098a33b11ec04d8191029e01ec02f805b00b2116422b845507da108c0a380f901f6468428781691f623edc7c58fbd1f7e3f0c24b8f909f63097c12c83609f23003c00085a90ba21d4c2ff915707c13e3e0ee82631f2246947e68f8f22c23ec27c8d19d1f9e45847c851a5a3263fce7f991951fa1468e49d8900a34314741a5816ca2d345a4435519f9f3a0984809519d84c207740f38fb2a33714b423b844aa2c30aa48b05199804a051a8c3d18710d5465e43588311226158a8cac75322f1464e3a391918ba645627cdc2611f35463e3ca81db0bd217b43ef518d8346076a8c5c0f3027946265bc818516bd461e4ba8912a30b061c0c48b54a30745ac2b151818f2a155434387dca2ff068c2f781daa2fb14b4240844aa2f718ac11151798ba245628bbc93b10a924d64a88934a2eb14b422551738f261ee28b8c963119d45be48988f592ea23d28b6c861122922464b48890a2d7445448a516992ea259247dc91d11f5459e41488f8a2cb2e248b1cbeb03062dba8b0c00f001a00042db83df035e457e46a891110fd4576299845087bb003c00083dd09c6233c4b188fea2b722944ae88628fb31e543ec5159801e00042d483df0bfe455e46789631255455636a83710f45454e3118658a2a3250434b514f8bbe186a8a6c5bb0de2165c30d514b8de245262c68734a28f219c4b749738bca1cd24a0c97312ea25024a2d1310c6625b434b882b90562512898c373226145168858964a2770dbc89d51438daa2ef28a0c30706aa09ca89fc1a5034e0d8289ec7930712195c3dd511f8f1e447a89dc78f0a561b543d151218722448289cc82b109e03a289bc8c110c325a44304851a24e0ef2416c82d10a1228e4b488a2a26b02d40dd8242a26718cc11351318a5618cc3d2512f852644b2621c36b06d2310a896c20b07020d82895c14b0a56056a894c78f06221b541de87a1224f4454460512589261472891c3810362090a670c39307223382890c28d05d9447e29587a2a23b171c1f5511b90ee44664b08882905f20bc464489b928e226a44bc975112d445e0da81fe92871a5c3d28943222b25a44b35113829a0e541e08175222322fc887c97510d544364bd8873923a21ca885c97512e544261e0910792e625d445f51058726440e1b4814b0782028c463815d10cf20b4433484d8296028c0ae83c581d221844b4884c87870f1419883c28acf052c292836902b515962b384fd0ac9) (ReplayFast.packedGroup 6 0x44fc1b086c9053d1cee36086f48e6f1cdc2cb873aa35f068c8d0c5ed03b5467e4be88bb8682232c45d51958e0a1c045ed51918bca1f2c39a51798f2a44fa847c499177d25264b18948a10f0694106802aa0e30b740e5506f80461682835c2670fa61a224a5c87d1276252a82ec29306c140a60298114a04f068c2f485a0a04b072c811d1191065407e07d84b3092521e643c901592c620d2809d119125138ae74f82a91c553fce24e8feb92d623b64ae88ec92871e3c4a1443388663fa602483ea9fcb16843cb8fe38d8e14727f0c4310c353f7e02983ea9fbb0d0445f89751165259e1c983bc904f259c41389150ac1256e4b58755105320a44ad4fdb86d61e827ecc3d507bd3f5e288844a9fab06640d647a18f1e1e827e8c06901151e7e3c7879e9f9f2c1c57f812715ed3f363c783710f413f163cb8fc49f970f542d4840307bd3f1e11783609f8b1b0c28e4fc3855216ac01e81ae9f7f16a420385fe9f7b0c54441896111553eee07981149f7315641da87dc9f6f3e942b04fb38f2a154439887da9f5b0ea43ca87170fda1f6a705c3931c151f063c887010f813ea61b585230a763e9e2b18fa587823e8e48d891d118d1ee63ca83a90a961fcc3ed85e506fe14bc3dc8fa18c463e527cfc54b0f2a1fcc437c3a90fb912b6256916710dd3e760a585610932056a7ccc5330f713e5e3cc85550cf61f741a786289f2b1e4c3db87b90d8217042d04117822e006c08e4819802a206440b4f898f2a1c5c3ed85130d9937ce2b187c7103f442c489407b87661f7a006c5ab0359002e1d787d88013002400580e500f6017402f805b00b237cc7ce9013233e45fc0f3902103ba078c8079015103e00342309024903f1cfc3a98749203e40ac8148575097213d2006d0210ba216ac80a800d000245e42ff9019125624bc40c881f10f222bc0d781ad062e0a8415482ab042e087c1dc8ff9204e408c14480530b8e1abc1f5864b08361be437b871b0f1137ce004805d00be016c6f98f969bf31dc44084df39be6002402e805b08b2115c7d24df38bde002402e805b00b2079c0f18df308b23e847c48f989be737cc0f181dd03ce0024005807b00ba016c006800108b23e847ca8f990ba216ac2ff892b125e206440f8879115e06b418b8217043e0ee414486b11f4537ce004805d00b609846f981cd1bf13e263a987491f3e3ea42108e7789720ff26fcc73f0bde079c0f18fa11f4e3e626f9c261039a002403d809b00ba016c6f981e722f23e822b7c7150afa17fa004c00b01ca01ec02f805b00b200242b78e771f7639e47c484bb099237e483590710e961d1c82e81f920d93e260bb8831028a04fc1d5825b01f203ec1b0845f079221ac28e4df982ee39e473b84c7099213046fc83ed08c22f3c5fa851d20de18544358bf3074a09ec3ef9195175137e626084c90976131c0bb83ed179e2fd428e83250f120f4c435c1930a62062a2b7c00900be016c02c84590ade1cfc6fc886b1f7e3e247de8573084213e27c4c73f0e8e1d4c3a68fc71f6e3f142f586c105e61ce26fcc4bb09923ef47e3874b0e8e3edc0fc8fbe8adf116402d800900be115c7e1845500b215bc4358fbf1bf237ec7c48fb908320ff42cb84391f1f14747c6c0fb09253e262e8807b22b115be02d805f001211646fc8dfb001601ec26384c107da14745e7856f027614d40c64dff85360d82435c423103717841fe409985260bfa004c0e500f6016c02c85ef0012026417782fb1bfe079c40d84bb07fa106c4188fcb1fc23f6c7ea8749232120c60bb80a98152037240dc0591bfe07740f3809905f60bbc00480e500f6017402d800d0002206c4188fcb1fc23f6c7d785d30b5617fc495881910f206bc15082a91f1a456407988431fa920c60bb80dd004a04fc1f68b7b17522fd40a6839f0f1205c41e9886b03262f7441887f7117e2fdc705c36b078137fe0e680989087014c08c481b9036421c8448747211d206e40d90c90e96435a40dc7530e92433a1eecf911159026600481a30016039403d809b00b601648bf826104c609640f381dd03c638047e58fdd1fb63ebc5e783dd1faa106c1f38fd901323eb401580f31f190f76004805922fe09ec7ef40a9804a04fa004c5ef00f6016c02c8459001202a48bf82ef05f6079c22a847507fa12ec260813b1bea1e245fa8dff1fae383470584390a3902a60e6800900f6016c02c83dc801311642f7807b00b601647c483fd08ae11ec23e842108463e3c8bf82ef05f607747e68dff001246447f440099bfe45e47d9800907a63fb2004c5b7001a00240008289032a085c0ab81ad10f6206c42180a89f9b3fac7f98fe49f1f07342f780591f120ff4210827b1f1e3e6e07981429f131164005807b00b6016425d84c907da3e248bf82ef0276079c6fa878917ea37fc7f58fe50ea63f427c4c3ed039a01ec5e74dff9bfe3f8c3a48fcc9bff1d2c3a38fce9beb0f4c2bb81928fbf1e543ef494d927622ba005c0e50136002c4a682d500ba017c02d80591bea404c8cf917e9beb0b5403d805d00be016c7cb8df380ba016c02c81a30bde45fc7cd841907fa116422b84551bea37cc7d2825903ce07740f180991f423e547cc84390a3a123c257802b1f3e014c6ff82a91f11464e0d0805500553f0623a83ea9f5b0aa46ffc00d000217443a985ab2325253600582d501ca)) (q (ReplayFast.packedGroup 6 0x40ea93dc083107624444459277207649e60e582dd249549de0f5903f0e962fd293ac5e1083a0ff4264900f00ba079c81d923f249549ce20e83eb009e113c29684faa4e322f44ab48d592c624842c5482390462352937c961129d495692a903ea4db1de482952539ffa487e16286f4a41f1acc82947758096057c04a822d017104be1e981928023412400885b9025e411c90f873f241e40fc3ba904f03d640ec02f8083106a20f44b188bd119e24148b0520fa43e1cfc09790470b72021441a883d1076258c45e8911119e241444581e72076066c02f9161209e1d6c8389050a2c317848b0841d20860f5401a920ea2c30ff49299160a4d71db4829521fa496487c82880851076244444581e72076497e0cd805f20e3176c838408581060004042521f825e411c2f085b924be40ec02f8083106a20ec4b18911119e222c458926b207e487c821841d0d5a186a935d25924d6017c0cd85e10b720c540e582a10bb2199c82690430d3a49a620e861aa4bf04bc823925f00020174042900f106a132417d8963119e493292fc12f208e17842dc8083106a258c467925f0c3610748218035242249a2935c5b90ea249a68299263209d04be2f0842707fa12ec25c900f20a20174041883b106624444b088b110ae49a439f877f207e0b7c09752698b72499e92f861aa4cb079c82452638d8249863d486eea4bf1aac8294011a092412c0f3903b0022492e0fc903ea43f0f5401a83e12422125c333904f058a3ff2008c05f0022411c2f08083106a20ec4b18911119e222c90f925f05b60b7480790510992492a92fc19b039649762ed922b20a1487e008904700be020c41a8963119e20ec488888b243e496e02f873f0e961d448299051209e1b042dd86a324b30b5416d924d24af132480746a3833617840e585d9209a1a8c3e5861b07da1cca92ac77b20a5494e24a849920863f7c7fe525190c221b2927c21306c149362f083fd0e72107436090432492413a80ad015119d492e3ad83fd209e10748219249806a484290fd24920860f5490f5249883a2fd2333c0352422413c2dd873a8023178421383fd097612e4807905100ba020c41a883d107620cc4b188bd12222584490893f111622c442b80112076063e0cd85db05d2072a008c5e1084e0ff425c90510976403c00882df0ccd00462f0842707fa12e482884bb201e12940088667025f178421383fd0976403c02e84af096a129472e8e5b062e04bc09683b902de03bc7fe851d20a615d40b1818e80230044333c1eb207d004639f805d0e8a04b48279053002600442dd861b0d161a8c826861d0bae199c37e858a8863014c2185247a41a4132922c1e72075490e0168035208649062de843188620faa91fc19b05b640968128082a47b057c0258fbaa4571d84829522985420c52912d22500d63cc2912d22b244a0ffc209904700ee01d4038903b201e3ebc06f8f79246a413c90a8ffd247248a439f874120a2414c25c923b8aea13e2914d03f1193411c91488c8a3f747ec44648c9a08e40fc1e68be720a60f0c2ba88c91826232c48f8564a4730b6c3a782ad246f3ef48f65235802e4472912d04b00b201dc03a80712076403c7d785d501be3de490a8ffd0062020441e883b117a2444499888b0bfe17f439f868b0d1a41349129052a457412c03590431e62102c01a8059245601dc03a903b2466403a913d22709e948ce2ea873f0102414c41e883b117a2444499888b0bfa1a2c3469225209908e611c822d06c148c691384f8a45f475c827522d84fa2fca915d04300d63cc420580352096016403b903b0baa47c425b5215802e008490a52298efa414a913c57520a548960cd81cb23fa072416a9051048a17943e591912447166c3445221888e410c90fc03507bd486e2d2921aa43b12dc2ff921ba09616a42239042896f16942ff44b3896e12cc28e521980623ff490bc0f323e600b490ac15f022905ae11c816b2395484e0cd85d50b1548461ea85b3241f12541f0520d8f96414a7f4c41f1fd1482e2e98715062a1aec15086f4a4131b042e385a0a40f125c1f0520589f60fb427a52038b8e10ca900c05d025a001404051ff806a02028fec2e923d947ee45e89330bf547e61ff841b0bfe16a482151f7879a062a8fac7530e9a40fc162904ea3e700cc0178f78a3e324c404091ef922220ea182c5eb00d60ff2181c303069a0c12030c061011e00527e1c1991f8547b60cd91d8a3d7050c00d808aa3d3066c16e81cb202618028f3c88723cb254442451e38b2e478625d83fca3bf005c09f51dd833607248edd023010147662ea80650395475e360875f0e7146060cd80ef05b6072c09682d3911224ec42c42cf85a60d141674d0d8aaa19d43eb4ca787664602217c42f0b7a186a64ec1451a1a0dd464e414586d60d941b38ca682830514010814080171c8400551d5872a14fc7db46f981e6044a379c6f90b221bca229c4810a5a114a8e9c96d1127251c44951d18eb2414a8e7c20304ad47362e581bea397024c05c51c98d821bc28e3c5c70de147161d683b103b5470e2e581bf021e02b401551c187560bf28dfc0f3027d42362c6858f0d11422e844908d0d1a422a8dec8bd126546ee15f8112a373170c8a941ad833200e410f81aca36f03cc08c48818bfe066410f8039110146d604980dca3671e543c9880ca363) (q (ReplayFast.packedGroup 6 0x41c48fc903b257717bc1fe5277802217ac49f927723f217442ea904d257a40ea93bc01125664aec16a82fb209a40ec2e892618336072a2c3c83b1222222c41e88bd12660044807926124aa40ec03b85ef0b0e0ff482885d323f149560cd85d524a9161e2f5900f1e62498441e88bd126620d44b180111cb601dc1fe841b23f2410c2c285870ba200d4826826308c211748bf8faf05f2060493b881717662e14605812301860052930c83b1222222c41e88bd1266004439f874f0e92413c82890530bd61b0495992bb05aa41348f685d1207601dc1fe841b208616a42fe868d20961704930522183c640ea8ccd22102de03048cc52bf870a0d82913c73f244d4af613192b4a57348f495c52bb80221cfc3a7904f20a61b043e58732a5733de48f992b781be01fa95ac07303460bec8d052219e62004490d922124494ace008873f0e9e1ce4360904ea5631f8c144522985aa48a2957c5d50336072c44688bd0adf24cc4ab856ea55b22f441e885d24011a8e02e92a90d464a0a955cfbf0bfe410c2d3904f058a210a954c03101014a9e069802aa433486404052a580ea0ff2951c52d07fa00842a49124a53b004403b9235207648e482748f98952142447c895d12154a4e20d9042a4ef1d8c829526d8d82487e2e3921ea37b20f48de85fc8ad7397472d90530ad61472935d1bd10794996343807aa4af40540405025898a4092907c88d0b1622f4493504980ea49da008d04903f200428c0c45f0a3924fe03a84c907f924e6335858b1272258c490466d80ca4602008d04903f600441ff90491e6219b449f801724da411c204929c927f19b47989265207640fc82485e100220ffc1fe84a524ae24fc827926920a2020c39390470812410c2de8fdf1ffa0b3c1568bb8927f4124935866da4ca40ec81f8f312092483c03a8071201e0b6c94985bb209e19b482883030e8a2f5a336c011209216f48218409208e16e48258591207e403c932903b05b63ebc02f85e109721ccc3de924703361764127861d039624fc3365293a07e3cc49078075201e499481d82db00e23ebc02f819b2092178400883ff0c361a2c35286ad209a412c2ec824f0c3a4a4c0e5520fa4ca40ec81f8f312092178400883ff07fa129492b92a3209e49a48288083208e1024821920f245549a602f85db0e8a49a2951c01107fe41242f085bb241e186a6f9c53d1be54a8626d8c00a53f0e94180529da0864a6e2de83eaa5330ee40c55297855a1d147de52958b66126c36f4fbd85ba3ef4838484592c22112949c66b127f223445e893e886316f4218525d82ee04fa8edc049011522ce4ba88b306811a8e42c893b10710046824801103f201dc81d80711f5e01ac7988075201e016400b801f207e1a8c92e91daa487183c2d051dba3b6411c39f82db033648fc0e580df110622247bc8961127620cc455885901020c5c9008005006a00c41dc84a70252410c7fe905102de11140af8761251606428edd24323b51a8e81d903f201e0b6c94985db0bb2414482686a5252a411c9159043006a020441a883b12c62444467888b2422413c82985bb0d821a8a915c5e124554a562f084270972186c2c8920d0e654a4e16d819b0bc248fc0e580df11063de44b08833010200d401890431ffa16f420e815f0c360a0c05c44338866410a948c25d06c14a3e24c84e2a51b0e04168528b8a9215e2944c0b7022949fe3608732a3b71d9c82891db20e149f613b818aa4f301140455271a3ce032a934d0710d7a499e38a9271111949161568bbe8023412400881fb1e6146668da8fae8ccf010c0454011a09200440fc927d0cce16042bd903f248a3de400480df03ce3ebc81d91dd0102091441d891111164a1c0e5900f05aa495c0bb919901b9491681f92450cce49a49335245a4f2199c944900f24fe414493e8081107624444459071248949fe93e85e10b0215ec26483fd083a410c2d9904f0d821ce416a82fb2076017c93f52898cce49f402e8081107624444459245250f16042bd925585b6072a8b0c2450cd5199e333916124a941c60cd9070a2c3199c39f860f0c32181c0f3903b0336017c1fe925724fa020441a883d1076258c45e8911119e241444581cb0bb641443b3875b208e4584827525785ba0b6c92b9050a50b187431b528381de04b2333c66724f3017c922466783ce40ec333905124fa476c2ed819b24f14a060af818aa4ef178493b527fa3b6072a93ec02d006a410c93dc5bd24b549de21391e0a4d316f4027925b883a0faa92cc05f0101199e0f3903b0cce177c72e8e5b006a47cc821841d07fa12fc262924b888a1472333d24b0106411c02f8081106a20ec4b18911119e222c458925b24b2017c0cd85df03960c542ec82a1209a199c3529043245716f49345025897e147273bc54f0a3915a60bb91b489f315a427c40838bbe109c73b4011a09200442c0857b010648ac82881e72076495402f82dd2049499e82990430eda16cc827522ba456020a2d7c7170b41020e2c0857b0b5e41440f3903b00be020c41d8911111649e2926c2d503b516be2bd85a30b5e499c823858103ce40ec02f8083106a20ec4b18911119e222c0e582d503f2493481f84c9247e403a93ac2f505f20d82933c5e1084e499a939c2a107720c4a2d7c5a30b0215ec82585af20861074939904724ea414493d805f24ee) (ReplayFast.packedGroup 6 0x1aee008856f0d76410a457c0111e620bbc823900f05f241442f58753023a1294494892f1262258449d891110ae220c480883b24aa139404092012076156c00291f305aa076c095815f04f605bc0c84581802217c417ac1a303fd0bce81f82ef208e3cc40088753023a12947fe92a9107a20ec45e8911120a24cc4ab888b251e1394827855b05e61324263807520a2174c83885690bfe12dc300903b05aa15f4825868b034617bc0ed91d104f601ec82987a9101d0bce08e84a505de411c798903f00221d4c7fe92a9107a22f448284e50ab620cc4b0885710762444445900f05f2495435180ef20a240ec16a812b034601dc0b791a104f6064a08ec2ef208e3cc400882f5115e047417990510ba61604079807503c63e6c81d82d50336017c0e5888d117a24cc955458185ea3cc40f1903b00be22bc0088f3105de411c7fe82f320a2174c2b79043255220f445e89330bfe160441d891111160bd408e81e32076072c16a81410aae484a179c11d05ea0bcc8f88ffd00ea3e6a8f8c2f5023a0bcc4578f31002217ac8eb81e3209e40ec2d385d500be17fc93592a8823b22bc17790471e620044807805d243240ec08e9051094e0ba4957411d8022403c17a9219207622bc2ea8f3100ba47c49548ffd010200b48f9921d1252258444191ed05aa397472d811c858344dc1dd411d879a057c3ba818b022a047407a832b05821cdc1da8360a43b487400851f18022175441e883b117a2444499888b0bfe47f42d3905123e2413a90cc1e305e922be17a82ef208e3cc400887470e9a414482788af201e24861798920915f00443a390510e9a413c457903b00be1cfc8f892a901023ff401a926d208547c600888af207620ec488888b23da0b54490c5eb23ad22be2f682f123ad0bd600885f105ea07fa2b7c03523e23efa17ac2f500ea0bbc8238f31207e00443a985f1034617bc1fe84350ade41442e9892100b63ebc22f88af1ffa03cc029802b2426024c4988f791222002441d8084915f0bd42f7807503463cc4490805b1f5e09840ed82d508be00442b790510ba617c417783fd086a411c81f87531cba396c909892f126224ec48888af10760c5404282ad0012413c7bc84451f1d484e0088e5d1cb617fc25b85a72096413c2218f8e92430bd47989219002215bc82885d305de0bd403a85ef208e40fc3a9883d117a24cc4ab85ff096e18042be904b0d1624848e8c1a304c6188c0ed868905aa1ef43894921802241442e989330bfe169c82786010d1612dc825857d12ae397472d905307a61ea4490880f0a9215c47c7cfc51f1d24860d187bd0aaa1c4c03d924c8adf004417782f50bde411c798903f0ea64ad495e8261209a3ebc2e8805b23a2486217ac2ef208e3cc481f80110be2403c17c905105ea07fa17cc4a70add0bd600885f105de01dc2f783fd086a068c798900f00ba411c81f87531cba396c49092a901023ff48f9877524261aec2bd85d10c064134345826323420be417a927504720f2414452139e620bbc823900f00ba24849548ffd207e02048f9815f005a00443a98e5d1cb624bc49d88af00ee068c08a9213004a468413a80b8a453057c913c3d30329484e16a82f905ea0c5411c82a1241b02e4012811a924300442f882ef00ee17bc1fe84350346411c81f87531cba396c41e883b117a244449988b123a215ec2e88603209a1a2c131845d23420b54906831512420a848298759209e0ab47fe8053022e046429a80f70a39474641d8911116220f445e8933002217fc25b85a30b4e412c82786c120a61d643d4873924521bc2490d2230e651aee00885ff096e168c2d3904b209e1b04904863f23a21bba2c3c2e924410bbe0088f3105de129425c90510976403c2b7903f03c640ec8fe82e9110622244b0893b10662164900456f8e920b7c95685698ba615ba177cf310ad20bbc02f922085df15a479880110d76403c2c39227124241442e982ef25523ff2177c07500223e6c16a82ef2076066c0e5888d117a24cc9294921a44e1aec80780750ad23cc400885eb05e6475c0f18f9b209e40ec7fe85a70baa00c42ff9157124147e61c181948b0f1aec80780750ad23cc40088835107a20ec2c38963117a244481d88cf1266222c0cd85d503960b547cd81431ffa006c018892120a2484c2ff91f90b4616a41f59042a42700443a0904f2426410c20d911ca42700441efc3d50b520f7a490c0751f363ff400885eb127e475c20d904f2086169c24d83e187aa0f8235dc5690022248481d85d5242641448fe888d117a24cc35d92538bfe47e42d3904f24371ddc27b46bba426414479885690d76004439f8741209e020490d80310b2e163492952138d7617ac90d49218d7617bc90d46bb8ad2004441a883d1076258c45e8911124224cc44585872076066c2ea91fd039247b482882d50ed617ac8eb87370e72413c35d85a70bfa4834826824f0cbe3ebc909807107aa4a4c1fe458783c615a681f858724ee3cc402f903b00ba403c02c805b1f5e098404280090ad23de293bc011207e17c493b92c18bde07fa93bc58724373cc40088085010200d48f9904308360ff4223921b2449161e7988011107a161c45e805900be017402d89332076403c7d785ef04c20ff495a90510ba61d248fc4587802220f441d88bd122224cc445858700ea49dc82885d30e92)))) (q (q (ReplayFast.packedGroup 6 0x1400885a70b52413c457904282170014214904705f6042c08e42fb825a00443a987470e9a40fc828904f09922482085c3ff000a107c8218011021616a409680691cb639741f682fb008a03cc8df8143075a072c0318faf01a23eec08c802b070644fa0e5c5d50336076c0e542fb87fe0044002841f208617542148711208d042e458903b025a001416a81e9207e0bec21483ff20a601a48bf85ef0346107c82190471cb6004472e83ed0286050407680f301f247147fe803f092e215c17c88cf11a617444b1893b209a23fc42a826d09ce042c1b0855b02ae0f2c0ca48b185aa001420f90430852411c1ff801107da0fbc45887530e8e1d3481f922f20a122c600885d505aa00140968069028603cc388c2f91ff904b60968710915f171c7f44711800a07dc38845f98d1a17e2169c06503364a0c16991d890b30014008802d0092410c179c40705e51c46002900f20760194008871107fe2164823840720860124002885d80d6022a42cd00f2076019438883ff000a1aec181903b207e0b6c00880050d7641443a48bd700d6414c3b79279209e48e47fe47118e22411c8078005002240fc3a9812d2076066c2ea82db23b2223445e89331f7e17fc82185a31fd10906120836090af00fc179483b82be483240bc02501711c4600281f70e211ebe2e981db23f91c4600880050d7641442e98433207e0bbc08e46bb885212e418242fb80221d4c17d90468beb05bc0c945f3811e03322c3c3ab225d160615081188aff05dc06e457d917a223217dc74920a217b425e82fb256515be1d881928ad701147e844f189e240fa219c0050022168c2d484328ad3404c2fe44f183ee0012262c5e50c46168217cc03f1f7e455c17942ef8e9241c40edd0130bfd04b60f28004823b079481d40078a9e132a002cf31002200141ff8413208e001c02c805f00ba40ec80785ef23c1001e7988011000a102c8218413208e0ffc72e8e5b000e047402983eb0b2216342e3904f025a129425c84bb20a2403c2e985870e821af438a81db12a504b695184f2823b001c7988011000a104c82383ff023a12ec829877d247504767988ffd0062001c00880050826411c80780ef023a129425c90510b0e04b442c81db927622248f69220823b3cc40028007023a0c240088f310826232208ec0110816410c209904707fe1cfc2fa85f3023a41443a0904f0b8e48d427883eb07fa152400d8597092615aa08ec0110bd60ff403880771f5e40ec08e888312c220cc03e922501be111c7bc411d83361cfc0e581c905aa093c9238736800f3cc400880050816410c209904707fe047402983eb0b1a001c807812b89764a92003cf310022001420590430826411c08e83ff00a60fac2e3904f207e001c72e8e5b0256129425a84b9095e41442e982df0d7a1c544a7895712c222f4455885d062a04b428e82a101da14d408d412b9e620044002840b208604741ff805307d616342f884c507f9047600283ff1e62004420590430826411c81f80071cba396c7fe8031023a12ec03a83fd23c616342f585ef20a240ec8388fbd252e220c150904f12c220cc1f586f700fa013c2998f791f1e037c22f8fae823b40fc7988ffd000a0ffc008840b2086104c8238007201e03bc08e84a5097241442e982df025a217442d88bd1222255c45887150d7a413c2e390530ede482a08ec00507fe0044798903f1ffa102c821900f253a17c496083fc811b2454030c96911d5001e008874f0e92413c8289235097217ac1fe40059e6215a481d805f002215a481d85d503b6047425282ef208e3cc417c80611ffa001480784c10992131c03a9051255e0b548c5808d2086001c2c0408d80223efc003c931122220ec0bb92b91f5d00160308ffd1e620bbc823811d03b615a481d82f9002217542b79043000a17fc25b85a72096413c22391f3010220ec488888b23fa41443af926c800b0044798811d0ad240ec2ea819b094a24ac494893112c6258448888cf10ae220c41d81c9010202141228007000a47cc8cc812a80c33cc41779047023a076c2b4903b05f200442ea84a5255220f445e89051266255c94784e50bfe1804827855b0afa1a2c030900f0992414438887bd20a60f3c6fc40619e620bbc823811d03b615a481d82f9002217542b79043255220f445e89330bfe129425b904b088e3de40cd883b1222222c0e482450afe20cc4b08857106a258c40b803101de00540958061011a05bc7d7807101b90be625280110e7e1d1c3a69051209e414c26486c1201e0be47fe91f524da410c2d480352466412c2e086a38f521bc22b4c1e303b50be6360801100624aa43518835107a0b544b188bd2322233c499904d0ba20bcc82182f92096169434685fc85f3171c93142f387aa16a490341db823a129417790471e62004481f875305e6016402f805d00b640ec8078faf034617bc264826120a2076c16a813b0ad222f441e8085001246d47bc42f3a07e0bbc8238f3100221d4c08e82f305f2130426484c720a2174c2b790430b0224c4488883b242e02022c0c0111cba396c25b904b0887110c28e42f9802217c417c84c580ee07fa17cc11d00220bbc823903f0ea63cc480782f920a216042f584bf098a0bcc72e8e5b115e1aec2bd85d10baa180c826903b0d16098c0ed87270e621a2431392750a3a414c1e487af1015) (q (ReplayFast.packedGroup 6 0x43a241fc815107e029a8dfc03f055206ba8ddc06505b6498224bc0410b6e0f8415488d7104a06ba1f0c49707c10c661548fc307ba0c628d6c43d21b5464686d913d887a4302898c0670ccd44be8cf87c2a24344f489790e92322448480481fb03ee07c487990a120ae17547e1825f226144be214912ea33306bc82b512f83ee42848c8912f1fde018c890900903f607c487990571f8616ac01e887710fe44647c5919923433f648605199a3b649540349032a323464486d912f1fde018c890900903f643cc2ea81f703e2428482b8fc310ee44640e4824f08ae43ea8c8c3ff03f643cc201896321814486035912121d210a493c518f886243028c6c3d321fd44862668045225e079483c806b01160ffc20f842b224243ca8c4c6a721fd44be0fd90f323124304897840322fd44ce3369032a25f462486081fb21e644cc897917ea313107c024918580ce022a8bfc45921b544ce033808b03f607948799079226617547c2842921d244c449591710076109486d51338086461486d913303ca07c483c90570baa4624860840322fd4626033841f011546160338043084a022a8bfc0410b5645562fe9141925645c47ec513d83ca41e2899c69108c243ea898c1f703e2428482b87530b5617fa897c047008a010c82b90091f0a00ec46b88251f8607dc8505121811243048748fef00c616a42ea81f721421d4c6fc83050bfe0b6c804892b20663e4407981f120ae16060208581035d447e1ff841b0842430486d8691127522a62ea81c885db20d44198f91223206bc7ea81c924c20db415282030732223445482eca0d7017c954427184e217a48c65053805604c406e505189221b2407f504f8542045a826c6e10b4108ce11986250129412e2b088b11229411e14982c8a087084c2d0503f8a26118a273c4e71f1d40ee2ab8180a01f189c04ac09504293ff658284d316193f8660c84d718113ef61d681929f730ebc1b04fb38ab60632008c08f002200ea7d7c52f0e213e7688387c69f37055c0ca4f9980ca4952169c2e9094e0b4a3d7c5a90f5d3de626b8b069e631b1c2494e5d8b4a1a4c2fe4e5b8a5a11226fcc5a90ea6072a686c5a70e9e17fa01dc03b1f9525d62d983e092d3155c1d6818092c7012442e4961852a03fa4aec5df0eb649fa4abc29901fd254e46988d08c07180c2bd860092a3170c227491b8e92246a4a7c06b1035251e39c8733075a25162ac8180927f0eac8a040118022032249dc5a90bf924ce2f383fc924f183c3b387730d9a1682492c24f1247032c8f381c8802b45dc00a49218a4a3e7248ec06d23d5246e2ea91e89223017c8ee490f8342470a486c78f128921361b9884c9077012c41d42ef8baa0bba485c05f1f7905e60368178906301b441849098346463a483c3752265241616e92689207017c94b490180ca4a1a47fc0f5237523c6353906a801b066400647b98f723e7a3e0c5410f8123ae2de8fe091cf46148c4415b8296056a0b8c14d02e105d60a681748f4f1e3c3d341ab833206aa0d7c199035d05760a5815c82b3052c0ac43e387aa0f8a472c30b224105ce0a68172838b066c0e241c9833607220e3c19b038d1f0e3c887c28f931e443e447c58f221f12470c78f2261232e3c791548f471e3c3d147a58f1e1e923e3c7910f8d215e203885690eb232c43a4869919621a2429c8cb10a522d648e88b491bf247448d48bd923a23c2148c8bd052120f645e883c9143244445048219222208246ec9111205216e488885a91b7251c46d484f928e213a452c95d114922c64b488b0911b25a444648b792ea22da453c975114d207649d881c91a72544472484192c62102457c961115d20564b088148b17249c2c548cf924a162a464c9230b15142648785089173242c28448b7920e142245ac90d0a1122c648485088917239c245443791be10da457c8dd086d22864708436868322e41a0489f916e0d02446c8b506810a464508290903b227c1484015903a005240ac8150029208641080149107166c32c486f80ea478a42cc1a1239906b62d881ac90ab1e5468648498f263e623eec79510dd1f6e03a91ac81ff054c07f46cd8f2e1b3210ac1a504291f5e3ca87d68f771e543ed47b78f2a1f720b6c14f02d906fe0d081be8c531e6431447b58f261eda3d9c7930f691c463c987b2853f069c14f418182a20602351c7930f7517ce1bb911e89e3155493244338bd624fa17dc3af1f650be63ca8fb8825b01dc8bf411d8a6644f2085c355069e0bfa008c84511990016096810b000a1cfc17d9047097648c2002c011021604b408e85ef127e41442e9800500d20ff425d9047098e130472d8e5d0866410c20382f91ffa011428e84e782c63eea219c10b025a00141e5c06923b50476085811d025a12ec82380112076175400280690116012402290431ffa0c1620382f8823b13c4002812d023a411c085806907fa179c826858d0b2e0c148288011207617540cd82dd07963ebc21981c7048a20c2219c433000a04b40348011111a220c45e8961126622ac2fd83150d1a0a84829904b24f23ff4156904f0ede1a8a1e5c005025a01a4031824f20e2221c4a888490116006c021813f1ef205bc2f9411d82160014096806907fa1634008903b023a101c7f49042823b042c002812d00d200442ea811d0bfe24ac4b188cf0116011442c8ffc823b) (ReplayFast.packedGroup 6 0x17c47888f0d08ae11742168689075e1eec26380cb126610d402985c7204e1b142738300898f1dbc37987ab0a3a11cc7e2821c885b163c2cd800308ba3c4478680cb0dee14cc28e821d81ee124a065c00308ae436c41a917107da3f2c7ef90c08077166c2c786f48007180483c80031fde131c0f190a0800700ec87d821d21e610b40659057000616ac2e885fd0d22436c8908f6d00b64712001c42d00063e148908f6d126247bc00491211eda000c7c2842d126247bc0ef8fef21f6087487980cb20ae16ac076917e8c0344847b690fb00be10b40018f85049a3fbc01dd0ff22423db487d821d21e6000c7c2842d0196415c2d580ed21b600ec81981771be9131e10e90f30196415c2d5803b206610b40018f8521f617448908f6d00b6077c07691ef21b624c42ff87530bde1f6c87441df805e016c95b40cb906e43ec10e90f301961a4486d842d00063e148908f6d00be131a065c1df21d2032c8f78931085a43ec10e90f30ba224ec2fe90c10b46015488f41df819647bc498842d21f6087487985d103be468430041dfa2423db487d81df20f2017c21680031f0a09347f7821d21e61a448bf41df819647bc498842d043a43cc87d81df21421d4c3018691237a436a065c42d00063e148908f6d019600260048084a31f12ec20d92ba819700ec819842d22423db40018f85005e01fc07280df21b63fbc0bb918e807710b48908f6d00063e14017805d0102032c82b91211eda017421680031f0a43ec10e90f30ba220d48f791711262464486d869101da00ec30085a3218201548f390a10ea643a488fd11f07d5479e06591e383de415a8ded1bd2182474620c9176a37b47bc49890fb043a43cc2e88fbf23431d4c0f790a0a323032c82b91211eda017421680031f0a43ec22c8fef049a20de0ee9078819744847b6805d085a000c7c290fb043a43cc2d580ed0196436a076c02f0ba2039434891bd00fd032e8908f6d00063e14076821d21e616ac8908f6d00ba10b40018f85005e43ec2e8807f106a20cc8f78f91108a24c400685fd042e1a2c87f84591fde023c065824507a60a22216c42d106e40ca8bbc5cb00aa0faa216c0031f0a087487991211eda104486d841321d210b487d87db0bde116483c8fef00be093c047927123c120de0018f85043a43cc8908f6d0822436c216802f00ba01f48908f6d043a43cc20590c1082643a420890db1e223c344199119106e45dc21c8472906f087487990fb00ee01c441b5177a2423db410e90f30822436c1ff90fb2576116441bd07923c23fba239c4b5095e1472216d1211eda03b606f91c48007087487991211eda000c208840b2321000e8908f6d0006017c83c81e3214244847b6800300b63fbc049805f20f2068c02e903300b2087487980ed20ae16ac87d85d104c204b48298459009e012c86d90c120121a4449d825f237d000e10e90f301da415c2d5800321f617448908f6d010220d441991ef22e23e4488c8931001a06bc2fe85ff042e1a2c34890db21fe11cc83c81e321420aa42bf8753201243f4874804b085a4682239d0fb043a43cc2e888a924c209141868289079e4282084c3cd032903b600191211eda03b47f7805b010203b48f18fee81db01340d08071012600ac07684732012000c8908f6d1e223c3422c82352396055c29a84492302216407d82a120660174040810922ee20e2239d1211eda01340d091e71fde01c4049802b01e640cc02e800323a201fc41b88d3043a43cc87d845921b61a4423951d1809a47448bf51e7a2423db402d80030102478e8908f6d00b6087487990fb106644640ee907923c3093c4544003843a43cc87d91211eda3c447868001005a000c01980350062415c8609009087a436c8e891e11fde077483c824f0196479c45451e1812601c48c980f7088a4602487c90f017147468908f6d01c647447f7442d885a44728e8c15f046a472a8c7cdf521fd44ce2b984f29fbf014c88e4925a2423db42078405231e43a22bfc2ab23c510fe2dd876d0c35087687d91211eda15fc21f8f8503f2079c85090790bb208747ef8fef011e037c4924fdf87fe44847b680711036116425290db080a103c86090e9086241248999008843b43ec0f3907922423db421f8f850afe087486d84c7a38a09362ec802f01be474210ed0fb03ce41e42ec81f9214207cc82b91211eda10fc7c2802f0afe3c2c7888f0d1e1e03948f091d900fe48fc7f78835106640cc03891711f22446440d913d0392498426384c12182092412682d70a3a16f428f8fdf20120aa40d581af043a16d445d89710f4e14cc5a051e38b6a06ba8f0c3ff22423db421f8f85005e15fc072807f106a45c489e841d218144f62db8fd892230a4c18043dd87ba0c522bfd1211eda017c0f39078887f43ec0f390790bb244847b6805f03e6415c0fc90a10afe10fc0e4824f238910fe8908f6d006622144458f9123de02041ff843f21d2102489e443fa2423db40198f111e1a115421f843d0a3a430425785b710363f548df801f002e085c804815f017115fe8908f6d21b6478487d81e720f217648908f6d00be07cc82b803303f2428486d91d91fde024c4888081106644648dd903300da15fa488d1211eda091448851e187fe101486091dd809e4a6a8ecc5d900be038c8e8c24f00fe473681181c8a38b11647f751c3a092))) (q (ReplayFast.packedGroup 6 0x1f1a787c4d70ac93c2e1d187c5166f44340ba4b2b9f8a1bd24bac5270da61e8a4acc6d30be5253e8a287a2924b22d44bd48ff91da127247dc70f0f89227e1ce88418e061f123bac28d1165189e47d897a8937047c37d8300885710ac4a743dd8afe0aac1ee442d808215fc8af921087c314347c740a58dea1bbc14992be80070294230800284e301bc138400980120202179c5d500be22a4930828d07320bb612b889b113d0b0e2a587ba855f00d492b9210819700c4954901505e5029e24d8974814b029417691211eda3fbc02d82af218200d41f0807f23de24c44199119019641e4216926105aa189c87985a90bfe1cfc05383cd065d029e05282ed22423db47f7805b055e430401a83e100fe20d47c880a705420b0c8cc462783f202922bdc2a1035d10b605280cb20f217540fc90f2814b0bb48908f6d1fde016c15790c1006a0f8403f8833223220d47c880cb20f2000c052842d05aa49840e2857b0baa189a216c2ed22423db47f7805b055e430401a83e100fe20cc42280a70eea10b40b7923d1f0a023c06447ab8baa1d4c7df4775814a428417691211eda3fbc02d82af218200d41f0807f1066446441a8f91019641e4001903305b6495448081c50c4f43cc12286a51f9110b605380f300ea04f2052c3b9214210b417691211eda3fbc02d82af218200d41f0807f106a2104053815702be3e1404780a4885b0bb48908f6d1fde016c15790c1006a0f8403f88351f22029c216805120ae16dc222d04f035d10b617691211eda3fbc02d82af218200d41f0807f1072253405380cb20f210b415084451f7640ca222c2db062510b608b80a687c33fbc8908f6d01c6436c1f0857721fd0f861f090e922423db47f780df1f0a029c3ba815f00960bb415790c1006a016c7888f0d010220d48b8921121fa06541e483c711fe0d821f0cfef22423db406f8f85014e1dd40af804b01c6436c7888f0d0ae606340ca83a707920d8407a811485db0abc860800322423db4202842c855f029c065907922423db47f7805b1e163c3c1768f85055e43a421890f3088a415c019824b07c201fc20891ac87c344841f08f6c849716ac01985d500b620d44198f91223200340d788a924c20a341b6824704961176459888f044d11160538053055e43a42e587da855f0bb47c280a71fde44847b6844521e610f486d80e3124a0aba222c2ed1f0a44847b68fef08260abc1f0c0e323590abe3d580cb20f244847b68fef00b620cc8f7911912620abc87985d508261114930895907c24282222d1ef126220cc88c82ed1f0a029c065907922423db47f7805b00063c342ea8413115249842ff85fd048a0f8439f874d0d16428487e90ff243e165c2cd84450d121f447e242ed855e43cc053805305da447487e85a722423db47f780df011e00bc02d800307d6172c82b8627106a117403f4627a2423db401788411f2202940d78157209d0bb6176841b21d10bb6065907922423db415790f30baa3fbc1ff81df1066446402d926123de24c41f082ed21410f8606590790baa029c02982db0ea640cc2ff80f30b56169c82b91a921f90bb6065907922423db47f7805b055e43cc2ea81df1066446493082d523de24c40538959079a17fc39f874d065e0b1487e42af814e16f4029925a835700c420483e0814f463480491211eda0abc85080cb20f200c47f7805b0c4e15ec17690db01c601f441a88331f2244640e4824516560a2410b80a70356415a595d1890005029e8908f6d201200c47f7805b01c601f441a8841042e08d47c2808f014d06ae15481aa8c4f189c80491211eda032c83c80311fde016c00180e300fa47bc4988b2b0d161a9487985d5082217f2595cb2b21e644847b690090062032c83c82af21423fbc02d80e300fa20cc88c88351f223f2412281c505b640cc59b840f23852cde15790a1019641e48908f6d201200c47f7805b01c601f44199119106a3e4459590f31f9209140e282db206645c482490e907c2430420e8b3703e60c2c8cc4fc9851207cc10b8fd520ad2cae8908f6d201200c40659079055e42847f7805b01c601f48f789311066446441a8f910baa3f0c20888a924c2415c2ff824505120c3418781b116550abe80481f921e6256487f83cf03f243cc06590791fde44847b6805b055e43a4209906b006247bc49885d50bfe1cfc8f185d51066446493082d5106a3e447e481ae855f44847b68fef055e038c313d0db05db115c00142af83f243cc06590790baa44847b680311fde016c313807f106a20cc8f791711f22446449888a924c2091c12582ed05c20f7c860841b055e25662d591e2855f0c242ff82af12b20ac48f14959a2423db401881af22ee415a157c4cd22423db40188f0b1e1e43f43aa85c712b20fac459805520ae0abc0d742ed9fde07e487991211eda00c402d80cb20f2189c03f83090baa000c7858f0f206601d425d8933083643042d482ed23c516062db85808d8b1b1414f4df5929a0c5241bc8f709511f6e20d83ea8f5744840428f6c8c4f000c890845d1ed9180610a836089cf189c10a40cb8196079c87940cb80063fbc8908f6d019611748908f6d00b6077482b84c780660202065c0cb03ba415a22ec411085b115c86d40cb80064624001826322423db42f485ab006620d47c881af0542078c850857f21fa3f0c804812d00ee) (q (ReplayFast.packedGroup 6 0x3bd2086c0c702923b3c0868121884a373a086c11b1d6e068406383ff02923b3c0a9814f02aa00d4210802b1dc601640658e29010220d48b892490219046e0a48ecf0832031a086c11b1e11031e0868923021a209408680c702423adc00b81491d9e10f46f48037259e38a2063c1211d6e04340a48ecf018e10f46f480df0d69031e086806b02923b3c0908eb7087a37a404789fd1cfe043402c8dcf162a20cc40a80c6962b043402c807c902b093c40a49fd80ee0432491c0711c0d209603a8e42902b115c7824121821a048435ac06b1b9d04860a8814f23ee043401a812107b6016400b814f0a22055404088351f22114405c8923046a398a090c10d002e0524767835106ae04846e7840b006a102477a8ee30bc24ba403a8e7f1c8607cc73186b503f24b0c74b82fd1e120b6c1ee873f0e8a186c7868591234d0486035810d821a048428884508497052422c8ece83bf27f40518a308243077c6e781210115077e0a48ecf258e05540a981210056068c73f810d1bd20524767835b06a202ec06f84571e0a09cc1278992824304346f4815502a6464c73181211dea0524767814f0092014c6e78e2908b2381c0ef84130495077e02d80df011e00e40cc81df133e2c5459e883502062062086c1211dea0524767843d1d6e16a440a802d008601346e78e6308163f640a48ecf087a3adc46b882512463a5c1e6810d1e2520560908ef502923b3c22b8f050ba210f475b85a902a6053c0aa80b925d200ac22c82171cfe06847038e6300c6093c02092d48357446c7ea4121902a04840a48ecf087a3adc01a814f02a2079c0f981f91cfe398c74b805f124621dc43f91191f1641c478681ab050211dc0c841ab82923b3c21e8eb70b6e053c0aa80b9009638a40d580831dc5248e2db814f02aa3f548df82171c52012c05c412182923b3c6f4845908ae381c782808f03f6373c06f805b03ce048473f424b84963b8a40ac1fb1b9d092e9628149a5ce20546f4804f0292107c42e4149902a37a4973804f25ca381c4918e631b5205246e7803301c6016c9748e7f25d63a5c920807f23b220d4419824b1e0a3e4488c8ef50d4a15fc838922b1e121d6c7865241a5ce20546f4804f1b9e10442078ef524823b8a975cdcf25da104497552eda5ce20546f4804f25d239fc6e792e51c0e016c07189231cc600cc6d4814900fe092c975c1f91de94ba60a98155034601dc01552e788ca144422452d5a5aa3f528fbd1f71d2d4b9640a8de908ca4b8c0aa815100e209d406e52e3829e14440aa80b9009e1122491c8151bd201340a78155046a02e2422c3cd25b920562328511038b026c2274121849e176449140c78336211488c81c9038a031c2c2812110294b862a281749c0316942fe4de58a560ddc3d24ddfa2220efa076c4110b5603b26d9c893118936be6d98daf01be03846e14daf9b5e038c6f24db39b66377c0728e00a5bf053c0a88190a5bb053c0a8818a821b053c0a885770321005600a810ca5b7053c0a8818ca5b31f843da52d78dc21b32222c8351f221112785c5451e154b5688d81c8a55701449554009805e0022969c153029e014408a411b858e046a968c623204d4b3e0a9814f02294b362e987470bfd4b2e0a98151097604fa964c8250b154afe95f81aca58f116470352c59d9e053c0a8857303194b0e2dd87730c354b062058fd8a57f21fc8f78008a57b14fc19952b9872a0efa95bc63b0c8e1682959c52310a21e928ccc7f523314abe3cc851ca55b04cc09c802aa5570b1c92a46458c8a18e42d052a38dca1bb42d0529d8a7a210440f85609abf14ec29e8d5ea52f165c2c686f4a52714949364841873a2102947d27508914a1e292926d22da1582941c52524da45b42b148538aca03a4429891ea4ef05b47ef844ca4eb171c7ef83eb230f02cc0b6433382ea08a68c38560844b08a41998224a4e311e4231526d86e6028c0ae526b874e0ed44085269880a100c7b550b3a1663d3420890bea4cb0e2c3da52638a6e466292dc3672351495e2e086590b361bda92ac5c9037d494e1d9924d8e3e15443dd52478fd21c7c42a523f8e3e13c291dc07107f948e60e68302a4673f1424946778fde19dc91952358df60bfa7f7c3111fdd48ce1d987b6a463441c3e2522f83c609ca912c6d50dae35a2906c52f2419488e29188caa443123c07f521f86fe45ca90ec43325760bfa90cc661242f0e8c2a287c6a427026c1104fc982023f22906c7ff22e5482e2cb9222a40f03dc798520188e613da8fac95b0be547ce8f58256a3e315543ee51ed8e421eea8f5c873113947a68a28974a3cf13f43d251e38cc21f0a8e2c89704ad470e29084dd0ab946f62e485c50d4546b608084a0908314f442051a98406089a8d0c07903fd46661c59172a3231fa433b800aa31b1fdc8c4c6e90f6945fe32d87c683af075c8e046498de643ba31ec6490c7a1682819c5412065457e1cb87c4a2a325c44ac512186e21b743d14f6d87123db288fc6610f8d43fe14982cca1fb449c3d150fb8b860faa45ac8b512dd43ce42887a2a1d3074c17e50db8a8a227a860d1270f4942861c487f720f314bc3da4f6d8a5e3db282bd10b0f8d413e43488f292bf20bc4af4f6d8ff63db2819c7010f8940260d882ca9fdf1b5c3aa4fc98d9e0b327c2c101059d3c463308f109edb19348b94f11a2a2) (ReplayFast.packedGroup 6 0x1f543ca828905264b7c1b5838106c208e411790090f961b3c3d1851f260d1f2e4b8882f1c162eba306c0c1190513b64099314818f1f349958bc3182e031c98e828926a61d641c092df201206c41aa8295059e1f3c3ca913f09da311c12145cd81a200aa037d2b5121201bc4a244ed8caa190c2d740c78f9a2f0c2e68c1717864cac3e6860d018e0a22138c271121201cc0c04443859a0b2c9698360818f1f443e987cb0f2a031c30c836b0cb61e5460893410782230488a8923118a20ac1c0878709da06c48049371059e0d5c14b82950926311c121862b08861e9434b851f08ca112a623c04b2511248e3678c470f421e8c315851f2611031e1c0829306020bfc03981b120120b2437185e90346248c2d0820f06c2090c02580c6a6cb1b3c3d185271b0118369b285cd8c1a1bac14481bd0caa17329b2c28926ca064a9bbc3af26eb15543dd536587021e540a883b5223644fc9ae85e51c851f369b28c1709e21f340c9435b86aa0d1c1ad9042839f073c04381fea6e7301c0938b80a6e30d541a382caa6df033c01547cd994e1f3406d847508c54da63679368a6db149c3d2536b852e1b329b4c7a10f4618cc9b3c527197d4d963438c168197032c0535363905623129b0ca450b414d7e56c85a0a6bb0a5c3718f88988f1b3c3d185f30a4e311a9adc29500554d663758782a25b0e04896913f052e16829abc39f23e547168e2885e85c3094417081709d6f0dd42958eb725f94d5629391150f4d4d4e9928192a6a314d40b6534f870614d489f8fe39fc616829a6c6cf05a14c6e397931aa6970844015532ba6562f0a9a4c79500f614742f586c7097e1ce2971c21104e5144628892e3089d410e89f904306c14d1e02691caa6830e4c9a0534586d6333c6558cbf072221447845343a26e0f0a9a0c39119c94cfe14b8360a67b03040ba533b9a02030464253398b22163439c52f9a5f20b4299bc93510f54cd61b0913f041e1682999c02502854cc62aa87d6a65f019c4a2532b97c60cac995532d812e0852995c36b06120f0c994c8c1222a304c993c97517f9071623a81c4a64b15641da87dea647149c31987a4a643149c5fe531f8d06168298ec2f903254c6e39585a0a6333c340c95317994e0a2298ad11b03254c4e1078628a62311d4226530f8e4213c2986c39110a14c2e2a18174a61302dc983c475089d4c1641783c0a6070eb41b05301824e4bfe2a18172a5fb14ac93645cd87ca173297dc8e10a56451c93641d98b424bdc0ec82fea5f30d5412152f78e361c942d052f5844622340d4828b05954bce33886730b4149de29a92769e230e84788490f80aa243a008c0e1002137ce3c88df282431abc0904e018baa3802959c36b25654afe01c92be849b018c1264df9880e37e288fc3a1223d17e62e885f8904b169c41248238b6a208a804c381201141ae209906aa4bb01b492e51e180be4782245c3d909150a460cf8290903b067c40e48a187ae2282457c3d7115d10de1eb8436a5d3151497448fb873a23ea968c54925a146fe2a491be9e270e147894f0586ee3c1277ac5551de93b8e2968ee2a27b010489e4423809a108a125c5e50495466629b9198a243149c890524988124922053c03f014d1f6e02987daa31f01d48c7416b809605aa894c36b22514b162ab92c4847f171411f520d86fe4832932c53724c94aee03b92ba90b3015442c52f18f26053c1c586a30ca218fc28e848d0b4113161d487dd098a1eea977c3a3221e442c2a292e902e61bec08f84caa5db05b47ef8450a5d720bc70552e987461f127e4c3770a56218488a815b1f9217ca973c1cd238123ee2a088faa5cb1c6c39292b6a5ab152c1d787baa5a311dc2314e978a5a3a5a967c367077549d629a9274a59714a493652c78a8a443c885817305be1f12962c3b101b60602961c51d252b17ac25f83fca48b14f42b0495192a2112a91fd23f2483204c65351f78a7614942b04969827625a28dfc52d08ee15e2256c4ad02e5023e88587c70f86141c17188b2802b023c01b8014a34f15848c1c81f0f89446e2ac83b50f753c4e37487b29e1b19d417c4f0986d625d2782c52b02b93bd6340871d0fad3b8e23b844e9d9f057475bc86912e21e9274bc47f0af1373e6e784629cff014c87d4e638cae2122721c67b0b4138a62ad81929c0f465c0ba4de988f2113a6e7c071236916be38e85ae928b0ed44a24da98722080c1dd8341162b0b5c128423f809a08fc0df44398a3a10e423149fd80ee106c25c92ba9247170496848a980be22a22c0cf910b0117e62d285f890af16f47f448258ba61d042ff4823856206ba1efd17107bd20560f782cc8d6b01d496545698ad207220edc1db0391111616d81ca828f01b40a34425860204b2211c14f02aa08fc05c44218b6e46fa20ccafd020e2bd2125c6230f961a7c3444149a3061e92090c7a902370f3c405410d89324912065c8232529031e0a981550b3a00aa023c0c702923b3c090811b1d6e011c7318041018e0ffc0868081019638a40238e6302363adc2db8041029e1112086c149021a3b3a065c1491d9e031c2118ef508423b8c08d8eb707fe032c086c05b258d011e08d8eb7018e0ffc0a48ecf021a011c0288dcf1c5210842118ee31dea215c12588d7107a0212125c10d008e373c0268de901be092c703410d818e0524767810d0846))))) (q (q (q (ReplayFast.packedGroup 6 0x4bca91ac6cf188d35162ab927099a7154c09d81809913313c3678c471829317e2f58734989f01bc5cc4c2787ee4ada376c39907423512372c39f221e225c0ba82570a724fa2138c6e50dda080c374806f22460a1c62f8293074a09c46138c89277a320c42f86612216225c12987c3038248d2138cc4f0182080c1b980a304e2367c6c385292596213442f8865112e224c12b868f044d09c699e886d10c24fd41384c5fa246317c6138c8519124ef46418c6710be442ca124c5f989e080c1b98c5f10be4b2c13893f51b0d317e88793ab267a3512376c6e50dd2296c67a86ed185f1f9ca0f91f08ddb30bc965885f2216443c6808c5f1a0a15141d18173023e4ba437d870319ca0a4c94f46e58dda1b941bc806f148a315464b8287199a4fd466985550fce1314424540b87524d72628c1c104a1313e62893f5189d501e31987a0a7c7368c9f18c86a713334c62a93f51999311e62392fca65f1cac1104b1590da21c4446889b162949ae434940aa2470e7c1d08c88814b0ea405247cb88f2118c33985a1256e0afe2e38448814b1fc49ae406f8f96047413a87cb0dda1b94374942d029e0a043c983811cc6195c05b937903260a0c89182c5057e0444087881124d606942ac80a500de4cba052c3ad21d2421c052532f8ab20ed40a781b107020b249f783612712043c2d09087265e07fc2ee9406a85b0a040ca542b8e0a50a624484ad8a8612b2a0fc67b283d4e7e1b4939ea84f04dc09890869f2b446c17c85e51f294ffe9ff8baea84b0e648f15423858a05b22f4c5e90d1150862aa87b70f7619ec98d541f8d024a8aa0ec54507460a4c17f940d27331bec08f9398a83702ac8d254198cb6485aa0bc7011e1550561bb912aa827123438c86e326d518f631e86290b4150462f18788a81f1a1c1395397874615149cb9216a81b0a4c17e532f80d24cba767c3770a563b3aa05c9710f4d3fae2e6903a8f3f3fac3cf5409a7ea3042a03c5df0fbd44be145888c85af0b5c8975405822a0b229dbd3b71f01500e1d0910d170150062ef8734a2a30ddc895886922a14fde9fb8ce4a7ff30445c0910d182d4ff632d91f0a7f7155477a8e430f6d4fe62a183a311f6049c9cb53f79a82319c6a293f5873e44329f9c3a120654fc62e6829506c144be1cc82dd048e44ba9f7c3810376044416453ed85261c8417f53eb821e04442e653e98cb61eda9f0c0b127c14f9e03481428f971f2c1408be2a7cb0bfc37d87c8a7c744346ce53e18702057c055935b05914f7e2f88698a21b198499e910d242d43a609b90e88f970ee43e58c14a7b31c8488d53d3a60a25c23e5c27506d61f2c1cb83c1118244549e993d8a7bb150488f53d9832a0dac3e583970782230488a81b127b14f6e6cd8f091b011f2e0ca83810542031c9ed8293063a40241b587cb0d9e1e8c3d0851f0c5602dc97653db83620dac0ca934127b60c241e088c1222a4f629edd34106d60eec460911527b64f4e19593d2a7b74d041b583bb118244540d8819527b302dc5fe85270f4a1e8c31586cf26e2448a9ebc72727ab04ec18053d398264f467848bfca79f02dc29a844ea79b0ed49e5c7e926b94ee614981bd0b0e1e5c9dc534d82024d329e4c94b0dbd4f1e2ac83b500dd4f161b587a2a7871cc43ef53c18dd21fd493251f38cc247ca9dfc5070f894ef662a92cb18e94e7632d939ca777026c0ac51e38e06478a175c2eb0f854ee6149858707561e640ec5315a62a08829dbc0df1e7d01ee341807aa76b1bac0db82cea76711449839176a4b7496c1b3889127210fee1fd802aa763084c31453afa61e0b229d6c67b0c514eae88780c105c214140ba53a9836a0b22138cccd25963602037c06f04e24c929aec67526b94e9e2949104a74b155493853a38c9621229d0c09b273f14a40ae539d817649c2676c5550cea373a637cced018231ba9cdc1cd05fd4e0e9c18caaa7334ba49cbd10d02e5126e974849b02e524262ab867912114e562868450a72706a4167539191820f029c7c1a726b54e36285844ea71702ec81d53898f32083c1b041bd870206f437582ca85c30534887889705c222ca9c3c65b01764e162a79270a707333c86d8c54a67b151499e408f811e094a9c0c5cd24e14dfe3909374a6fb320c4838c54a6f718cc10182228c1b183467f5379816e4d429b7c2970dc60b329aec5550f6d4d66367900880171fa40055139a27221c22e6c0d70b994b0e93880d725854c3e14588b285d70cfc12482eaa4834c3c9205353873e05d29a7d1150f494a9e06c92a6a69314ac1bb8c4702b54cae06a936ea6531cc4180531d818e2f8a828c383052a043c16690510ddd461e0889186a62b06a4164530981820e7c9854c47a28e17ca397c0a325fa496c395c89310c9031e0c98c1717864cac063872b032a3c343f48675264a0ed42ac81510f2a17ac1f687390b22166c9a7472b8cea064c62383af05261e542ac93250e5e1cac0ca847d02a20e0c89f92710a6a4adc22480d701a214741f283e700561bbc07b82cca5a71bbc16652b5912e217a944c10f022200aa623c3af0526184c3f4935d00161c849ac866f204e0bfa491c14f0aaa14d49a4490981b649c23e9c6ef059d1f46609830f17a51f3e89b83c08f9b44441e044eda22205d2063d32b1786305c3e680c710264c74276836b26824ca41e044ed89da) (q (ReplayFast.packedGroup 6 0x14d42a088bf11821e9488588910c561f1c8bd8de90cb60a540599380a53f080c1ba814f253e14d45f18e0b118222448bd8359052e0a542499180a53f155c1ba82030f1e06049be888f22f60a546594c2f8d9e4c843d14c278022080c1ba8271185e0dd4101929f1c162304448917b034e309a94fca99184d30be367929f1a6234ec6178e0aa53f1dbc3ac85530706053c94f81770996143428c848f227e461c7f5529f8aa61e3c9b38e0b26fa22fa28fc01125ea2ebc62790e9101a147c1384d5d92e2357441794391a61147e94f817d02fe0d341ba82030a3e34c45428e0b277a36cc8bd451f869a0dd4101878f1aba147c9be888f22f54df6047865b24e1147e36786e30a3e1e8a6aec96512e2442c41788fb2872357228fc51f0a4e2adc3e5529f84060dd40be878f26ce382c45f937d0cb6023c542929f184d4df60be817f24e14d9e54c93bd184d43a60c18270984f504c6138535070637a40af90e8a65f448c9f15319829a030499e8f0b10da21c4446889b262b0b8c128530392ca4db297ac19324270f4c008449b8a8a0e8c887910b093547b61d791ec98a30b242e482cc802301bc008828900224c6462851f38aaa19d423c8dce98a301bc008828918a209c41c193a2a25f05ec7c74c89875a0bfa628cc51182d09561d6825498a301bc008828904e231445d78c8900de2e648f9912f06ce080c1d08791287222fc460889124260a2c14988b30fa23a92909c36722f544be8978270a2f714d41c182cb21fa06a48bd8de8a25f279489751f380222f8a897c4790a6a0e0c30a878b21d204440af8de90896106c87d50e98aae0b3c16693b5036a0a5c14a92f3270132ce03a81429913305c60a806f04e200446288baf1966322414486cf04060dd41d0879121d250e445f88c1112244543d187a10a6a140431588b3051637a487ec3830136057c98a50e9829e2a6429a855708f23f143e590e912a21bba874c535029e155c7e2838302be02cc2e68295059235562e486ee8f9711e423186710f9532260378271002231445d78cb305121b3c1ba8d55191250e446091150f461e8428f862b1bd132261c18a990a6a05b4088810f191135561ba83a10f22080c36783830136059c0af8d55287222fc4608891222a08843d181a90a024eba6aac6cf04062a646aa852719a218ac9974cd186ea089c8e987a699671b3c6598cd106d6382c460911526ce1e8a7fac3ad21d131d6149930298a300440c94c2f8a4e43f2008c2710706053c008879324ca30bc138818317022ebc1439409182d004660a8baf189e314413892130022060c5c08c1101821554897425585960d840d48201044502fe06091f28023305413883830306314490983a9189e053c3ca913f0d9e01bc1ba8baf04064bd464193fd0c6614d400880bf1132095c12a83990382319c17d940d10623fc47fa85c122a502fe88a87a70a4e31d2008d3fd19060ea436780bf0aaa1f743dd8fc50f42179433d896d0b424824449882b0b82430c9be869500221a5a97ac20307520304372896506ea1b3ca038c10a3e747cc99e521398a209c40c18baf22464ffa64bd389192d3146a058c50868321cc1a04c5184e2060c5c092130c56313c1388c51030605341388383182a2ebc60b878f06ea080c891933d10da224497a5213989e09c4628818324254d561ba8974a42709c41c18c15175e305c5c0878f06ea080c891933d029a21b4448888d05160b2c29a81a9242637a2628d40b18a218ac1388baf03064d54627539389fa1e9a9aad1230d9e305460b8b8106ea4cf4436935517f93146a05939304e22ebc0c1912300de2e6460b8b81288e080c99e80c1074a21c4a0e889b18a14e4e13885352725511e60b8c1317a62e0438180c11e154e4e4f2932f87064a7c23c86b90c264a3a138c27116cd4c3e299930e84e309c40ca530f8c961a8a138c14b261e0e141388baf288e1f9c62783730146080c9c9932f05160a4c37688b309fe49b443288932352512e31594498a661a8aa23d30f070a09c4a22c5330f69510e88592e88ffb1ff49d154418e56089aa1fc1c105fd50f62e29152811f0e8444b808ea25f0e7c0a683a906f21e3c1ba82030dca1f74447865b26f6095c0d48899225e0b2a987d30f16cd50e61cb83c0a61f065460a8baf28720de41388c4f0146080c9878293265d50e6a1c8c14a7270dcc42f888f02b24e4c110532f86e60b2c16681a902024cbaa1ccbaf06f2052c138878f06ee313c051820325fa217c4328893044206a4165828b069a0a4c45986ed0fe250e2175c3992216229c17588b2a8771fb49ec530f8406028c1b9814b0f1e4bf442f88651126088448381a91a820b2c1cc930ea65f4cbc0ac543982961e3c1bb8c4f0146080c97e885f10ca224c11081a905960a2c459935d0dd94e4e0809392a86f113ca1ac449009e472aa19c721060150c67e98ff70e9e3fb2a17c6130f1509c613881948017196c005542da36a005c8e553e9a24e17ca9eac6150d7132262e693bc84e309c464492db0f260de4617c3a9227e30ba138c27116cd471614993d484e3322413886e900de2ebc9f48b99050e4712a0fc3a10cc2095a8e2c20317fa305c60892cb074219848e253e980de02ec5cc828717fa305c6098c112596217c885942527ba2f4c4b48c06991332245b353bd8aae49c494fc6eb0dc6) (ReplayFast.packedGroup 6 0xada8a4c0111a4a4fd468f41118a560ddc9358f0480df510c45f401180224d040c99149029e01bc1c287930a6e4b0c0b6810f02224b82971c36704454b861d8913f258a01d499052c3a5864a44008934103264b849634815902a0b42970c06f070a4524970815f06564ed4008934103260ec416683550f26053c89f829504aa4cac9be82cea5c34b0c948806f00224d040c986e9258f4e04408467d8cfa4c7a961c27d00214a46008806f268245240c9907b829e1e4c932853720f548be1b38226a3f348c41e15149a682065287ac2cd00a20b2a861cfbb258941ee96285570a3a13047c74ff18a8a0e8c0b94ad987464b1a491c3a325c11f461ff913c8e4b304c5fe84df17e11a7e89b92ce83b31a1c49140c78cf249c2037cc15018e0c7456c91f90022031c149869f03ae01bc56c8151075606540e692e704fa110c17f8177027604c440987d103b2167c2cc873283b30764399934b09cd07662f292e3005501be56c91f9018e0c7c56c869f02a200441d5829300de0734973827d02ee07649f6880e83b30c7c1d58293039a0bfc38d8725230e076416581a1036e1682627c6331e29076618f83ab05260bfc38d8725230e0b5498186eb0eba1d6c0ec93610c663c5485190f520f643ac7f8913f00c637e490490c295b3452434f47d182a21e5494882f88d3f064c00880c706360f4c13f8ca7052600441d592c3189d07661d58ad903b1031e0638c1484bb080432d922e818f4d040c9819525b6004406393671026097434f8bd284bb334c1d883830f2a446c17c913f25ea0974341894526d2139c95687388d3f4d040ca8193018e2f8c00887d1078622fc8859329182d031e5e980112682064c13e938926820654195801104fa4b6c0c9838317c60dac1c883c111824454037869f07620a849d48c17018e1e54926911b05f244fc33e85af09e6183c3c553a9832a0dac1c883c1117e442c008932903254e269c0880ea5eb0ec41c1825b25e94e062ac80db258a1a1c278846308ea10ca9bec29703ba45ec139532991f64ca297ad2f506c14ca666989e5180e4ca40bb92ad26d3084405691a4a6cf2424008536584361e827c2c6cf1f094d0613d8010a293060c008827f22914cfe6088b9925f62d9a994c3b10aa6060406a80cf19a64bd4015810f24414c9e2cd85950e714c86015932b25b1075e09b81d6a607170432c52f5852a069c669932aa5b308448d252c386ea2e0460b8c1117fa126c3199302a56315443ef4b37a42e0e8c2a28b36a49f171c22852138b8a19628d0c2930dd61b8c0ec51878f32493a8bdc67f0d0a16828a4cc4f16ce4bec60850fd8b2a1962874c137026200aa172c39d0a8a4ba4172817289cf1e5c99f4255809601341674109870a1ba496c4097812e139a008c06f04aa1e4c1c290fd0212053c0c98011076a44fc9588c2e8023004418e8baf189e452437690fd04aa0e14008830917c6304c5e98c17259e1c0c87488bf1186442c41488fb180e4c3c367875517fa137c1f68bf0a2932ebc12a810900de43f437492650fea2e6437690e9182d30be29b8c2f24c543f61e680109b6714cc4248c2f8c7e3e5212ac011063a0952138c18317c5095660a810904aa060c1388c2e99a714d41c19186985f00441848be318260dac9a083bb118244549e8451fa64a15643ca92c284e30cac008425580220f340c9410982120042125c6c122921bba008d21300de147c00892b124264bd4138851f0a6e1e4c1c1814f175e313c1258c2f0d4618ac5f1839306ce409c6d98254985f09c40a783830a3e1e4c97a824b05262ebc29b9213189e080c5f1839306ce409c460889121fa05b4088810f075a44fc2ab8c2f1f1e3faa313c627095130be2ab83ad227e334c2e687a9891e1472221c38302224ea2125c2710706004428f9213049620449878c1717a60044909824b102209c428f853725ea2ebc62782030dda2f8c1b3902711821e4435386b30d6e1ea4462884f112222fc44b910b08861c0c3e28507111a0a2c87e844e8887080c1c18add0aae118c05d82510382110c9f5816c8887026c87e80e7057a4682125c51f04e20e0c29b86e90d4600443fa806f25ea1e4c0a7917b05260eb41658443227e06dc31f8215012e4bdc125830105fe05ec0ea8c2ea63b441c813517b975e313c376917b182d4a7e88f8c10a2f7147c00887f5242643a63c8820317c630445e98367204e198404788be84ab0a4c12a502786ce0f02125c6252416092c813810a82e3443c44b817104a2047c0e082fc985f14dc23192f108ea4aea28fcc15185e2ebc28f8c4f182218cc1ba90e926421e92874c971105e382c5f1451f8a3e30526aecfc50ddd147e13881830a3e0ea400887ed175e313c1ba82030f1e2e046098d5d12ca4c9a6aec39f0182053488793ab11664c240b88bd30516301c08f9328985f3054008851f0fe21ef413882a1263a30bc698c5590f2a053c33a93250a6a4b0a617c0110fe2064a28fc01104e24bd428f8183101d1a7e9b493648a3f305460b801125ea43a440682710a3e0a4c1c18c2f059a0b2c087816302be1a7c06b80d1232611e4225469f8aae49c434f93b2985f0eb4149875906020bfc0bb81a32779309e1d693d68a3f004497a8baf189e43a4406851f06ea09c46138d5d185e155c1ba8d5d0742080c94f8d31150a34ec69e8e0b0a4e))) (q (ReplayFast.packedGroup 6 0x42c0bb8272812309148858d81038e221c8f28ea50f2218c43168633148e036c6b58fd3051e018c066809111651b6e0e6906505aa0e5c3c880111a3e36741b283bf117e23048858d81048a071c442911511462b6c0cd8ea504ea33346a086d19f9a1b6c36882a7040e35aa6a0c6350c5e350446a4d818bb2176c3e14d6b8336483c0e34d41851e1b449c488b299eb08ec14442b98e760ae41dc8e63051110c69d58d1e85731cec1dc839702b20a241c382b90612304460a836b287222fc460910b222a14d49bc80b7175e198488f87c309fa1bec3d287a30c561b3c228878508621e0a15cc73b00220f0c46091151b021cec1e188c1222a004415c8cdd1a06448467a42b98e760ee41e188bf2216230488a815905120e1c6a087910022198488f84fd0572348c684836b0f4a023c31582010a6a02dc9d9824285731cec1e188bf2216198488f84fd118a20ac460911506ca0ae431587a50d2e4f9423583ed1ad50ae639d836507720e5c1e188bf221619843e188c51056230445181590512350415c81ef1182445445f83870f2202dc1218201011e34ea15cc38726f202dc9e7810108ca4f7c15c4d819a3e36748908d8085d7442c3c893bf05d5350639d81591a820ee400892650dc21b9c1c592630a6e1e4c192814f051208dc117823b0c82064c0b683ad227e0d8414c8119008a1684303929e9a831cec7f2862b0022304460a836b2872350445f88c119ba442c88a91e7223d3f9639d83b9064a056414483870022304460a836b287222fc8858d4114ea33748a493dd075a14d49bc80b71a3a114409d8c2700a64fb26a0c36b2872230488a932091030dac3d242b99f0214d485186fb0e7e42743c185a50ba61b3c97682b907fe220244fd10b27c6141c44f4cff891a147264bc48f01fe0d6428e4c838bd63f92438c70121e11cee043828717c509c6101836d1119021e64b8271010e064a190c32525cd021e0ac828104f6021a05fc101056d021e05f808724c649941d2832104f6305c39d9403175d1cee3c885c10022333467f860d1a3e320c1b682032246248c0a6873b10e1021e13d8087017f305c6a08baf017e2e02997c019004a04626a0c0111a3e3504146932e810f0e2c1d2814f24ca0cb49318537010d02fe05f820317314cbe3c88011199a33fc3068d1f19060db41019123124605341a040878b82004431f8793227e4bdc432860703aa1e24181945901f212cc09f84f3002e021c92a81fe84e309c40ac4c9782b209c464b81929b3f0eac0e683a30a8a4b9c9cc82fe992f0a0464b932f04f6340a64bc27b192e1e3c1ba8d9f175e500c60b5149802231948a48cdc854f224444682a7044522663198375222a226498cc5010f49367e6cf8cff0c1a320c1d1933d1e16080c0a686fb26324fdc1d2832110e1226610183750f1e224444682a326f50bb6319820306ea1e3c0a682ed04ae226444e8891222a21cc9bd8175054e4e4a438c86d10e2223444d828b287e0942a2fcfc50ded398e1c48e62a8bb0e2437087b4a8b74444981445b88b6113aa2cc32505fd515e2e386f4a2b70dbc8ad931ea4a349449845455804e008c06e4f95876a1e540a8913f1f2a45caa29c7210fbd3e563208f94a8a31b5c6c2544f87321dd2a26c5550b424c6c34087dea88f1b2c247829ea8870c2c981543785360bfa15ac28d0569507624886cc9a77350c8908d3aa8170d949eb540986d20f02a03cdcf1bd14f8e14693e2a7ff1c043aa53fda63e451c89053ed85323faa9f5c45b207505660ca828102b1456e083915aa7d3175493053e59b3a4f746c853e38f221c0c1754da39b46340c6a194251b394ca699488bea7af0e5c9e8c311077d4f0e3258710a77b22fc88590329a4b0044632893f1a49467e887910b1246485c05d919ea75f16bc6d9c5331b654eae1858d40a6c34d845f1493f872e151488983c1017622fc887910b02e64ba490b811f0df6196c49f519f8cb609ca0acc1590329413610d919e82b309ec0ac4db38ca21b9c3884d0588f21ae244ac3af2785219629988490f6a18fc328904c817f0e7c05f46ed8bc216820acc15903190a96299864b1bd109be299864b286d07063f18f0c82b30654137837f02b21f9c0a88793074e44fc6d9415997320a1c5b381c1175e0a940088bc3182e080c05183730f2230440ac866112ee1f1c27e926d10be023c5e942a58dda33941ce8d04838309bc0e08c1707422eba0e0c3d30642028c1b9814b06fe0e9c00888651a3e349466e86610f22080c152822708ba223c44a828b2216225c433825324da070427e93e490cb305c4328baea53f07540ff48658f22028c1b9820302b225dc432926d09fa4a7a432c37f10ca224c11382a58c5621220acc37302962184448888d02b20a94110534f9c16444c46084fd269d4ea61d787210fda1eea9bfc3af26fd4e2610d82b4a6fb0ebc39087ed26e94d9e3f493d8a6c30c44609533f84063392970c37725c109be99f819484d309a4144409784de025a99fcc15050e4cfa9a5c7ed194d4d0645d89710f4109663678782821709640855329a21e248a990d12117f905c61cf8170a25744ac82082b10be54c7e1b78529020e056a981c391077d4c061cd9300a5eb1b4c62348a5877e1b3c9f442b390c6229415952e190c2445489582ad0be54b0e2dd86f0a4d74fa41dd515ba2b6) (q (ReplayFast.packedGroup 6 0x20348d985370a39349608f822885eb068417a4d23872a0f0268fc019002e037268ecf79161934661c093349a13133c8ea4c498a4614942908c48845314fc11481729a070e542764d0189ba2d8a65fccbf09ae13745fd4ce58f2a0a4c7dc4cdd8a761582667c065088906ee0a88381227e08ac0dd93f0999b171c3774cbf9816133c6004cab83420774829940c99470e4c5234c8786aa0d1c1684c8587fa165c24947f1897e4602318c6310fe231be2ad819498cf0d9c1b58a4a98cb148c9e24c558706053c89f935b06c130be89383c29643193c23c93ce95b72e1426e8b7c948f0dac9e993c4944f3c241b58850927f0e0c0a7859b265a139a472c39f257918c631887f11c51229e5ef84dd17cd0cce29f83950665184616686c10c211ece46f85648c630a0c9c087e30fd218c433a9325076a053c3f485550f2a334c29a92710f660fb428f47b38706053c89f9327265a4fc236dc36706d62c82318c14f07061e541da829306c219d4992913f0aaa334c9388177265a17342c7831d20a1184662892d28c1b14ec25444c5803e4cca259cef50aaa12cc31f8f96896721949d783430f750ace08382b3263d110636b915a82b3021c58440f98b72454a043c63101f2021c1d49375010e05640a7926324ca17043ca838b075244fc3608555098903e607c863085db0dac88940f981f2021c1d4937481f303e46538086853f17243784205840a514469142058daa081207cc0f903260f3414087b3053e03e494884410966196c17686db0c1a239430891c90972229a472c6f32861183614f80f90cb60bb436d860d0c22472427a88a68db703e436d488788ea1122306c0f90cb60bb427a88868883021c94882810f660a7c07c84b30cb60bb427d88e5229a229c3068c6f08d6110486890df0ea24242472c0f9110e183463785f70e4a439a453cfe71fa61d447fb48879fce3fb43a98fd285db4cec17647b381f21ecc0c947c3a8aa168239dc73b08991ece043855508c21f72176cd9b1a42333c6428d011b420e7c176473b82ce1122368c859037e171422441478c5a051a14fc29f0c6303e40c9429f81f205640a7808706fa0ea4140827b249a4a4414f86310aaa1f7432d86db02823eac9b986d1267e32aa36dcb8101822eba368cc671a7a33949ab93088c630ea43ca862d0aaa1f743dd8097236110c619593b485ef0ed40a78795071644fc617422f876a4f64926814281f3021c31882f901f211844a240f9810e0ed494881590f2a053c1c3911b01f20d841178535086103e617b80f88c63021c31893168d934edc7e9463183060562316c02500420372259d1f1010d11062aa84570fb90cfe32986e70f650a7e9bf808681f303e4364829e8573170437b42a386d60c2c890912712cd0a3e1c3937884bb0e8499e42058da63462066c36d04320aac1519340817f0114010811881231c9c09f4087982e021c066809100220ee49b08bc281230244731873b0c5a1cec1dc828902b241ec048409d840a027411340918e7603340ac8091072e004413a83c3117e442c14780bf04ba0cfc15c862c867f368c6d042b98786230488a88bf221609d415c862b0881097666e8d2123c6342205fc3c311824454008825d072e0f0c45f910b051e231441588c1222a228c44b8275070e00441b2862d057218ac2208d031b4219849f286950f8625a43a080bb04ae4de419f80be88830d941cb87a5225213f488f8d0085730e1c0a78535016e4de422081ef04860d7415c44419d520ae2218c387029e02dc9bc82b98aae147422880f710850a3e1e188c1222a4f6c6ce40918e7603341e188c1222a0044048825d9a4634847848d1881231cec1dc80cd051230441e188c1222a22fc8858397012209749c1828f224218cc15c428f9a86368486d8c8684bb0e5c1e188bf11824454453825d22420a3c15cd1291b050a3e1e188bf114e0974319934484bb350c6d08703258a047c47240918e760ee40668289182211041e188bf221623040088145072e024449f825d190a321c62a8633225109761d58397222a1e4412e8da120660a3a066cc1702b2033415c86310e75033606682b90e7600442598275072e05141e088c1222a10c4368830b17a512ce39d83b903261cec00882b904ea051460883c31182445425986d19a46328c31987a50a4e3462259c73b00220ae413a8145019a30441e188c1117e442c1cb84b3182a0ec488a879104bb448465f863301b61e943d084fd0a020a9c12e87c68967056429a801104ea0f0c4609115117e442c0a78d3b11f630547549121197e35e431992c50aae12cc851851d24ae130c3c2444184c609840f181e703ca42947e9909d1e7e1a4406f868d21223e0422090a2819b0ae439d8159019a18c683d862d8772064a066c2b9039a0c9439d80110c5a348c1b594391a4a22fc962910b027634742a080cc8c5b1cec15c8c11039a0d9449f8c1506ca0c945c08275072e0f044609115117e442c3168b988123073400886db078609d445f88c1028a442c88a893f0122348c6518c650c5b18cc8f380cc81230e5c0e69065078622fc8858d811182445413a8ea505aa09143c88091190e289c62a86330da102461e188c1222a22fc8858275039a419416a8397019a13f42a08091051f3644085c13b2589024604887a4819b0eac0e6839722be1f1c37d865b2472) (ReplayFast.packedGroup 6 0x78415586c903f63cba0f0c76103f63cca0b5c3ff217243bc0fd8f63006a10cc81682db07ba22aa086c41d0ed21d6c3b38761021a10e40b581e720e905ae41e840f08aa05ac0fa81e11e6d05ae42b840f1e6649ec155816b00a6423c792483d83ce41ca21cc7610ece1d6c0868455087220f4455c1f320a920f63b087670eb6043422a8439107a103c0f98004907b215c3b087670eb6043422a843903e63cca364c2db062a22ac36491191201115687790df081e215c7b84439883a1d843b3810d07fe10cc22a82db0c1e1cfc21c83ea8d9322b44558949223246ea22ad02b205a103c42b8f2e887300b41ee410d8c1e177c3b0843d08b220f4086835306961e5c1ae87991c22115c2d08f1b0342068c21d82431cde3a2c1398f15043e093c518410d883a1da43ad87670ec210e493d8eef1e3e05ac029810d1c5d10e61ff845508b2177c364801708ae0ff425f8438907b10f43b0883d03ce3dfa41ec43d0ec210741ff84331eee1d6c7c3873f05b61b24016805507ba3dea0a3c177028d1b2630783ea883b107441e87690ec21d9c84b81fb1e7e103c848843d087611647c086c921463f4c017805b00fa20d47c881ad210910763b08769107a183c3ad841d241e0faa364c0791f021b2407284592121483e853805300aa0b3c800904105622ef2842c1f32081235e019807e907b1d843b490850ece425c3ad90a703f63cfc92488d7107a00d490781e724b24192907c7690ec242143b39097081207ec79f51bb8dbe160c8dd494b929606ba2b3c7cf0acd481626791f6a3cf0e5c2a0923101a147964309414a3c72ffc60884db17e535e629e8d78a3634ff45f651a78fee49928c9c7ff0f6914c6298816ca3070e040d892f8a2df4ca41e1515b86d649146c88915123e445441793c50e8a0efa4adc95b278945361b586332182409a8a4c7f9243d44963748d7ea2471a5c4158918a1e3192c3f1871089671f8425947fd86fe1ff23ecc3b30fb1434640f8564a14b149457a509d8c7e18a26a0cd411e1d42561d19032a0f70d949e8505f8a76135c2b0505387423642090c77102410cfe1c4833e904700f441140d381a64b6214ec29d283936a633f93b0913b22746d450518a6e4bc2036c06d20a5249e30389268293148c0a4501780ea48727fbc38325124e3c1684f5b97ba136c5ef42c186d20b026b5c53d1ad615827a1cf4308063d6a7f6c4e125413f9e1658fdf05913f961ba87a29f9b0dcc0ae42c1858205727dcc53d0a7e14ec64040a98ab602a40974da39b460faa472c0c111c93e5e0609352803f007c00b80b89ef317bc2d04ea59f620ff223ec47d160518f62d0820f0c79368e2c683fc9aff0e143514d79a306158a6b5d0571225358e2b0916f0955357e29e915e9ab714f41cb83671f4d356629e83971f4d02a62ab80a91aa71a9c9384d4d8aca35067d183c29a7703dc08a4ca38a6e1a8a63ac40b215124fe0a88c7485770cac40641bba2ee08d422640a98376200c054855b08f2193c9e78194837702a414281ba852b013c1f541bb8ab6064c054855b0c62203432691b30702054406b817d037644fc0ca8295045a0aec9f048bd81361d8e1b4815c88bf10cc3c340d186d650e2054c45f0152156c068447d89b62c12068c479100606540c9838319a614d406880d7271e11f4227928f2452205223ec0d719a603449c7817702fa036c29a838308f218ec87d932d089631540af851901fe17340d08d7905910aee1c28793029e14dc1b082bb0d45117e05486310ab61abc35b8287101a0e14299826f251e4c3a14ac385032a064c29b80d1251205b2054c283015105ae0da8053059d02a613e86af050e185c23e863100e20fb414a832b0fea117c20d876f015204b488b855b1ad502a63b7876306560a4c05481dd05960b3c0b5844c81530bfc18183ad0151117e21a83ed07de0f6c19580710ab620c40ca819301a205f449f845f025a1cf488b81ff0f0e4e3c8c986cf058e03fc2438ca3198634bc2918ce9117934be5ef84cf17c133a61cb8a469987300c2678c0c917b22f41c88a469947328c65bc523195714846014ca3994614f42b08913122a247c8858061222a20bc24e8d2f072e4f148138cc49947328c6af8d63196e15841ba916b0f45328e45e8391148e308a45ecd4d194633a222fc19302fa065419582930602110c3ac8d6a852b156c902847d0c2e10d41ed82870c620fb41f7807108be09f4357855b101a0e1465f8831032a064c6a08d3b0a6e03440be801b052a043c24384910d461ccc36788bd059232ac0ee8d530a4230145e8839d1ab625f44178d7f19860c3c5ef4cc39ab2409c6614d7fa02e4254174905e9aa732fc6a9853d0ac2244c48a910b00c212746ad8bd09aa732fc602849d00c224542b0853b181d22f665f8309063a22f42908c0517a2356c4bc897d105220bc1e18d5927fe354a6adc84111f635f245ec8bd0a7a15844898915123e442c030882f093a0f0c697cd5311f634ba45ecd5b0ac214ec6af8d7f0786127445e88c69ab7245448f8061105e12741e18d5a9ad735ac0ca4d9d8aae064a6cdc38525461a8a6c8c53d234d36062998448852f0a5414b4d5d9aba0b426bcc77105a10a5e1ac8297224935ae6a180d10325350e1c1938f059a0b2c0d092889a83053c4068d3b0a6e48cc3514d3d87460e6c5ed4d3b829e)))) (q (q (ReplayFast.packedGroup 6 0x3a1c78c8eeb00be104c78f84b70ad224c412791ef1c1a41ac0048e2d1bda08d4049890e8b7f1d248fd925e86271a2c81e89010b961e641af85150a1e068464185e706263c643468002862724042f383131e0e3a0c2d2805f20d20bba189c68d0d22474476840df806207c41a98359034236fc739805f06263a3448080df0bc2179c17f8e951d36378c48085e71d36178474a85cf00be1ebc2df4973883645da2dfc9010bc23a5483485be927700bc072807e8b7f380474c903d0d5e3aa2189c7990f2e06841898e950b7e1bb2189ce73034200c40f88dbf00be037c75185db06b20d4c17f840b0626179c74d89731276378e345868d207a3a624b9c05f0f5f24a488c81c923c209140bc8dfc862716a42ed81f11b7e00d41ea805f03361e643cb8795034216842e285c9036e3a6474f87af0d7a24ac49488d522e2446430e8fcb03923a6c74782450d521a2206fc7990f2e0d7c28a850f0f2a10cc26485eb19060ffc39e87330b46183c16a873f03963a52018c1f106a60d6417e81f3006236fc7398e9500be175406f8ea31bd6378c7468e090b521e5c3ca893b0bfe1a2c39f903d12e60c4c74c4e09926247bc82a4deb88163a346f1c5eb1201037e0f880311b7e39cc02f8e3b03e63a548fe888b223247bc49480df1bc60ffc20591771d19378e4128e9f25564aa470f40df83e600c474a8e731c7647f488c89290baa07c46df823701be3a642088e5c8f5f1e5c3c985a9081617fc412873f053e3a7a06fc1f300623a547398e3b23fa22148b881f11b7e08dc11a8e991bc6037c74690690b4a39cc71d91fd223224a42ea85fd1e4a0c4e3468e9a81bf00bc2d292c0806307cc01887af1bd639f402f925f110a222c8f790731d6a0f5401a808100fa101476683130542037c70485db033649540df8efb0b46171435e8ef711aa187422b8ef881bf01346f380df08b23812189d25f1112253416e87930f2a242c189873f07723c0c35b880aa0e707cc73e925f111647bc3cb87930b96382442c82a112161cfc7bdc7450dde3bea704c1f31cfa017c11a8de7005e01f406f80e51c0a11647664deb80620d641a982fd1ef641cc81e8deb1c6e3a0416f868d17a937ae839903d0e92174c3d7805f24be222c88c91ef12523cfc48582a11bd6415475c4deba07a216411a8deb005e002403e841101be3b4422c8e08a0e71d242e987af0d160a0c83986030bf6104420585a520ea421475686b71d8942168428858a0eb39e473a843b1d0141ce3a48929125e24c488c894d23de497c71b805d05be0c5482a82a110b239d27bdc0310f5e0d641a982fd1ef60a0c8398e830d4e3a2a839d0750e92174c02f925f1236446420589290bf6168c83990858542242a839c7990f2e068442c85a10bce3aea7bdd075207a41cc2d28f7b1d0141ce3a485d30bf624a488c90850822497c8398e82a10b421402f82eea10b38dc16f8bd4a0eb1d242e9868b207a3dec7408e371d061694349805d20e617fc49891ef20aa3c92839c40b1e4940f63cc879320793dee02f9071223224a444591ef0e92174c48582a11ef60bbc0408009096e168c01681bf046e08d46f54f7b80be41c444591ef20aa0ffc2088f2522ee3aea792c5e712023c923d7c1f303e237346de8db90e921ebc7bd90450bce374a7bdd1fd223224a403287490baa07c448d85fb07fe16a47bd50458f321e4c345868d1ba240f611b92128f5f47f488c89290baa07c43cc8797034224046e085a90f5e17ec2018dc50b4217146e8868d08ae374a018c1f306b20d4c17e81f10f2e1e540188dcd1b7a36e46ec85d51f3217ac88c89010e7a1cd44948dc109721cfc7df8dc880631e643cb835f0a2a143c3ca81a1006239f471b8e8700ba17ac64189010e7a172473a84b91d0a415473d9045106900c602f903d0b9e17ac77f8e471f32222c88c91ef1252415475e803120d30ffc8bb5055881647fa81ec05f0f321e5c3ca81a1120216842d185c9207a4154839873d097241a2839ce471e3a1d3c22250698baa017c3cb85150f2a146426587350e7e11142ff8e3d1c8a38fc822892aa0ab40f43cb87951dfe3ad477d873d006a020425c88351dc241168b89248a07b1e5c3ca903d1dfe3ad439e840909723b8281ec7970f2a104c2058ebd1d663dfe25c873c806300240408d0d1bda00c478e8235255638b27bdd1771b813cfe2d2868d0bf53cde79b8eb308063b2279bc407081a3ab2799cea90e923c8a792c4571d593c7e3a387531d453bbe2f584c90e79252617f817892431d243a38e92923b10a425d891c92031e643cb81a10b96168236fc37f232516ce24a85b30dbd22b62ea85fe81970ab406548ab8d1e187410f86368ad317542b4483d872e148c8ad476989ba148492246c98cc237ca1f1c46d01820f8a22ac3950a7e3e9a21cc3750c6605221f1c53f0a46381a0fac3850a5e46320f6c8c1118e0786430911511be24842f9416b861e4c0a086c41d0eb61d9c3b0810d02d607840fa81ed20d241f483a903d0b661254020857f10fe3e2c1f141e18ec21d9c086816b03c2079c83a84091e6d07860f3906882d71cfc3b0875b083a04341ff816b218a07ec0f98f4d208a00cc21983dd05b640720b5c3ff086605ac0f981e082d71cfc3b087670eb61074086816b081207ec7b841e18e7e1d843b3875b083a04340b584950812) (q (ReplayFast.packedGroup 6 0xd649148e3105923f0c43b8f91223224ac7cc8d0d115a393c790873f1e6612f48e492318b1a1cca914c06b24f148960f28e8aa43b143c2285213a44a450c68a520f872a0da429287cf8f9e057228fc6750a3d4446705911104b947fe2368fa6a3f70ea495851e186aa0d1c16451df8b86112a8e8c7930f2a1de440545c58f261e542e251bb888e515c35151939a5e2f8a8c6c01b23bd4626731876f023945b61b4816aa2c31c048af515b8a4633a26a6c46d1a99455e2908fb6a28b0e5c29e903d8a4640f289bc6e9023944ce2368564a247152c3eb490386d2240a879c7f91cc543161d290c4a1df14f488f50df88da0e84364455d8aba21023eec7e70fb93c4e3fc8f12a18b0c6c48850979006184c3c450918a7a4a1a847c8270f4942161ca9026a0eb14fc2af507387260f02834d1230ac9415693490b2a09f0e148c45045872a502281ec36b1f6d4056185836528b64c027d1c32524713dfe3f681929ef714941b484549ef30e6c09394289e4b1f847314f1f9f460efa783c63126b93bbe1dc8c6e9cbb0ed49264e0d8c96498a704d10f1f2d37f637487f924c937d632691989bdb192c8cc4deb86864d726f1d31f209e12826a4c3971a9136de1c5816c859b0de41664d5585260ebca194d4b839a48e43b381fe9a930d949de93d69a8f20440434d3f86d643ca428c37110a24482673d13702b50b36149831b059932b61d282fc98bf0cac0d882ce966b45b42b24973874235aa4a5d1712279207e48a91152241157640f855c924314bc2a587e50af1246e8a28f088f671ecc4b7488d811a127a0cfc5510a3906760ce819f11190f8e1cf83e2921f0404a0a4903872e0efa480c6cf02024d222d9c4110b5200d47ec901500b501fe2da8041129616ca02dc05b01c6104403f47af80ba131a3a6c5ab0bf91d261ba86330a461e9239ac74b06291c563a783dc8dbf14bc36f46ed9d521d4c78146b18e9e172477445ed92423c7c77545cf86ee21446f2402f8aea00ba2e5c6930d1e3be2189c6b7062517263a687531d3d00c69089157006117163be880a8b170e842918d908b070f4c405457d85de3a6a264c6a905dd00be3be802e85e31e5c3ca85ed05e21cd225bc70911a90c4e3c9879507a215dc40742ef8f321e5413185e8858f0f4c407429f8c3a1a3431b41f1897644ca0eec7970f2a17ac7bf400983ba00220dac05d20a906ce3cc87971ef100260f7800880ab1e5c3ca876b00a9037e3cb879518bd029e6e2840d1b9101562f584b90e6500c63a68fbe805f0f448d9400986a60d6401880df001207c40f98e7d03661cfc05382ff1dfe06d402a802f058e0a7c713402f9dfe497c44591ef046a379c017917707fe49620dac0a70a1e06d411b823508a106d677f873f0f2e1e4c1638e2712060a7c77d81b503721bda163c0f325561e1c25d8cb2853f240c4858efb05424952053c515014e0684287879906be320a065d23d1bcd029e2c685c90372172c0db8eb51df61cfc02f87970f2a10cc26483ff0e7a0b5405392610b06032c14f40a7910a45c4053829fa36e389a0d9c1f303e2002406f80310f321e5c3ca81a1053e240475a83d50b42168c2e285c903663bdc77d82c709921cca163ce7d03360d4c3c9835905fe3bfc2ed82dd24be1d1435e857d1a9632b4317858a853f16342f5800903e639f40f880df006214541a9835905fe3bfc16e925f1112253414f827d1e061adc3538ecd1df20b1c6738b35049e03947028de702ee373a163c7970f263dea14fc7970f261e5481e8ef7058e1d147818efb101649cc14f42c78f261e546a38d4b0c6632b47818281101507c600481f103e637320a3c4bd0e6502163cc87970dd9002606f803103e20d4c1ac8009010a36f46e085d50b520bbc0318db506260bfc6ec874905ba051c2fd904508c2374a0a3c1f11bb217543cb87931252446493781c7048a051c25284bb0e2a372435e83051baa36dc2e482c686271e5c3ca84c90bd610cc39983ff0e7e4562177c1f10baa1e5c3ca82ef1252446483892611bb20b5477742ef83e201d42d485d50f56372425d83131bb21d2417785fb07fe41144998dd286271e5c3ca85eb08661ccc1ff873f0bfd0216042800901be00c40d085cf1cea017c2ea831324be446449484b708223ab422b8ebb1e7e3ae4358903c896f175448d84b70d1640f475c43138f2e1e5475e8313099217ac21985a30e7a0ffc16a81ca8b9f02142d4840b0b9e45c449586030bfe22b434585d1207a3a0c74084570d2639e22e7c5a9006a4b022dfd1410bfd0b1e16386f6810b037c01887970f261cfc3a987490e9e355404243138f320d7c28a850f19063af2042c7970f2a3ba478e84bd0bd61cca004c9010b9e172c0f880df0f320d7c28a83530a1e1e541ac81a1001236f40cd8c830bce0bfc6ec8dd30e920b748228ddd010a40f46a48a891ba2169430e8f3f1256235438383f71a7d021648085cf03e20a0c35788591ba20a8479f8df5125d002600480df0626172c3cc835f0a2a143c0d08c8312e6021411b903d10b21abc1508f331d16242c79140859d02000c772805f0826246a004c0df062600c44b989010bce14542e581a10a1e1e641af8c8300ea16942e787af0e9216fc2fd8e831cf624a4498861d082624dc8f78009010a378421e8e7901c637ec0bb916123691ebe2d289010b9e) (ReplayFast.packedGroup 6 0x393c0f585a11d160c1c17489d083a701fc0ee81f11dba10440e941f180fe020c779810d001239bc2d5824d1c6207c443d893508ae3c6c21e8df1001239bc2d5843b1e2a087c14f424d801239bc2d5810d01063bcc28787db0b863c541268df1089e087c0d6887b126a0a7c22b8f1a849b04340ee843d1dba10446ee81e980d6199a0eec0091cde16ac08680831de60154791807f0a1e07740f48e4f049a07c471887db0b86113c90a866702be377408b80330af5093643b8f91223224ac8fe88251d163c840d1824b8b8e06ca0f8c0091cde00f43cb8793035e208c1508f210eee471a0f4c0831de6043402a8f2300fe0024737812b0976163490d87db1e4238c4412825f1045077623280551e46174c0418ef3001239bc0f48ddd03ba393c02e857300661e4c3ca808117ee2fe45f8883523de14f47c88931001a10e43a641dd821a020c779918f08ae3a2c22c8f1b087a38441268df0821b020c77980551e4601fc762810d03d237740ee81f91e06092c0f88e4e849706d42e980091cde16dc0208793106a47bc7c88931035e20942ff82a11e4207f639f86f283bb3b740f48ddd021a00247378ec50b6e010402a8f2300fe078c0fc8e8b1e06176c2d991551c221a442308f1a821b3b1403f810d1e06102c0e9408380aa3c8c28a835306b2146426680831d8a077472784cb094e4aec745830705d234cc20384091e0610ac6ee41dd81063b1402a8f2300fe0774781824b081207f46ee424b80aa3c8c04181dd1e0617843cc879704963b142dd8f210e8612543078d6683bb00247378ec5008201fc3cb87930ba61d1c2038031060a3efc7908e3112560b14079858100960ae490e4083899a015479180091cde145428c810d1e0616ac0ee92cd125244640418e4f099647f495d8e8a8107015408681dd00fe01d40f48ddd010600247378f231e0616ac966892b1f2200cc0d782a1126247bc49491190ba6133403f805f20d6498471882d51fbe014c37c918b0f02060c19741e983ee01fa0eec0551e46043478187470ba601fc209840d1bba3b7422b843b08b23c6c78a8e111e7e07a44948e8b2232093c03181c8821b07e403f405580fe0c240868f03083a343402a81dc849727642d041dd80fe1e5c3c9831d25863c845fb914317e9015603f8309021a3c0c20e80551de617ac0ee8ddd0812103c7628edd08f210ba0eec07f021a07f4781410d80fe04340e9c1f71bb904362198e4f00fe015477980091cde00cc02e8413010220cc88c810d0e7e0bc406f8e8b05aa4fa2086c07f00aa3bcc2198e4f001239bc019841300ba02048f789310b5622b4041c1e31d1501fe0048e6f1d5212f46ee81d30106092c03f8f030b5604340ee84331de6393c209805d0f5e11148f78e8b126246bc2ff85d104c63c6a086c10d00fe002425e81fe821b01fc791810d0f12020c2f792bb025a04ac275827b258a064a086c07f1e06020c12584bd1bba04342ef81a309ca06cc0968ef30b82098c13e84131e2a3c6c3468d6c8bbf00240ff44e58346043403f8f030106092c25e8ddd1d5217bc0d9812b0b8e393c76282df081634da086c07f1e06020c1258ea9001239bc25e8ddd06960d6479082cb0556344c685841305be07fc77986bb1c9d01fe041824b1d52002473784bd1bba0d2c1ac84e51de6043479185df1e420b2c3c282ab0d7a29e4485807f1d163b142de81b28bbf16ec042810d1e4612f46ee8ea909ca3bcc041824b001239bc0d18e8b05ba242c54082a9081238c47ef8ec4821b020c75480091cde1e643cb834b06b2177c686860f0eb604342d08f2105960aac53544e58106139479187671a19139675480091cde12f46ee80330f320d6428c84e50ee63c842bf88772232497c74581a3124d139675492390106092c004834b06b248cc1658d0b05ba0b7c7458e4f0bc604aa125cea90e7e092c6868f230e8a48cc790424b8e7e3aa43c987951e061d3c799824b1e41020e41092bb01063c0c27286ed1e6612e477944e5897a37740418f031042068c0d980091cde3aa401982d50e2a3c842e38ec508164aec25285ef06a61e4c3ca83591116393c18087af09721c9c41c8ef31aea35cc4a691a3062e456c272488b886604ac3c48bf4810720840d181b30bde074c75480091cde12f46ee803306a60d642dd85bd1e423b142bf887f1f164924779808302560c02410c35306b20bfc21982fc83a70d4c1ac882103a601d417e41d383a6208603b805900463aa43cc835f0a2a143c74588211e4601d40ee80df1906393c779860f0f16171c16d8f031bf23b12410c0751d52002473784bd1bba00cc745805920e2222c8f782dd00fa0fe47278e8b00b20024737803303320d7428a835300e238440c080e31dba115c78d8273049e294c62c8ce3024602f441041478f2e0d4c3ca835905fe0bf42ef8146a4671e5c3c99232a473002473787970f260a841558f210ee64b0a919c5bb0ddd48963a291c985ba342a686c7970f2a500235dc5ef025512f625e81fb1e0601ac35d8ef3080e476c76246bb80d607ec78181e51d163aa40048e6f06a60d6493c8e311f8621dc88c8f991c9e3f4400d86bb09760bfc0a144bda44a12f40fd8f02897b3aa40048e6f0b56175425e8ef30ea617fc49589291f2244647e18f991c6215ac72744bd8baa002473785ab1d521e5c1a587930f2a))) (q (ReplayFast.packedGroup 6 0xd2c359843f05961e4c3ca840f01961e4c3ca80ed001a3b52076c2ab1399037e7748eeb120a39ea065c00d1d1d02fe00480bf1cae39a41568e16817f38ac15582b11c3d01b62dc806c80ff0b7c743406d8d56196202dc607248501663b08d0c807300240008055007207fc0048e611b9a00cc74a81a300b6390402c87af106a45c47c8857f1df606cc0048e610b8e44f475a40599b9a016c3c9879500da3ad4202805880db068c0d98e951c8201740048e6100660d4c1ac85c71df615fc43f91ef00fa00bc766840f01c63b8470289fd04c2109202dc1a3001239846e680331d2a06641a5835908664aec0d984bb1dfe168c770874b00b610242078eb51d9a171c2e184c905963bec3c38ef71df20aac2bf86bd14f6175c30e92c880b73bfc74a8ee10e960024730834b06b2016c75a85c705963bec3c382ab1a25016e0048e61092e10b47138efb0b823bdc95f80ca80b300347664039800200e40f280091cc23a5473e8fd1008a01247138eb50552108443b887d2232253402c84331dfe41c416e80630e6a381448e8ee080b30d4c1ac843305fd00e60048e6100023a5402a834b06a60d64720803905420b2c1648fdf1d6a07942db804105fa39f403281af10ee44648388eff0eb2037a01cc0091cc2000474a80390552389c02280bf011500e600081e51c823a541a9835905fa39f416d8bb8805f1e4c3ca800d8d6e15dc163400180aa0c4c02a80090f2a00bc00085ab0b4a076c0908e648003000402a81e303f201fc0e9802f00b201b402f82d50012003401c893123de07742638e6a807317543c9879500710036017805503c607e403f81d30002016403685d50f261e54006892b007317f401c88ac801b03b402d802f00aa078c0fc807f03a6000402c806d0baa066c7c8800d11a903b60e989da80b701540f181f900fe074c017800100b201b417182e70baa0c243c687930f2a1af437f87090bfe35d46bb89290ee20cb488c8dad1e2e3544454824906d63f741de400d80aa078c0fc807f03a600bc000805900da0b8c17383090f1a1e4c3ca800d1aee0f3c6a8836b077a22fc460911500b632f413a828319e235c4104865f1b5622ca02dc2070c5e4c64459400d8baa00243c687030bfe24a4498911923de22a433182091da6399c6d58033035e003402d836d05e501b616a80090f261e547298e791d0606642d5869101da17441e7874d001e24ac49688d303ba3a1c03688d50c3a3a04357880f0ab611ba036c7950d7a1bfc3848e850ee235d202cc001005e074c02a81f903c601fc00487930f2a01647338e83079e16ac2ea805f0396498439f9119101624a4345874c80b3000401781d300aa00243c987950ba2016402f811b24c201b488c80051cd624a41e786910eca380440586af1cc9016601785d10002074c0f1805500121e6428787931ca639e401986910e9a24ac4988f9123de003402d821701da016402e8e3702f237840d681c91d0105e60f18dfb03a605dc91691b481db002472980330ba21a443a6892b1f22003410b85ab035e0a8449891ef01da378441d92a91c35046e2e880090f2a017c93091191252209403680051cd21a440908e011cc901b62e89261223224a43c987950b561d340e580398d161cfc08d400183ee00bc0e9805503f2078c03f830900121e346e28dbd1ba636ec6d283cf0336175434885ab0e9a24ac49491711f22446449b81791b6a01c401c809b01260934007800100ca06bc0068db906da10cc6ec81c3038e09241388245236a04ec1fe8599227a01b40278dc084e31e343ca8d391a5a1efc33183bd11aa22fc35f88b283870db4007819b03860b9c1468271096e19a2138c6210c3a1172126c0091b7617543a6892b1f2200e40388929223216ac2b49261048a0b540ee91b51bb247f40bb8db883bb1d9406f4039801236ec3cc850f0f2636c401c81ad001a374410b81c98d5e477c32c4179849e018c2b4402f83f207740fc805503a63b340f18e7d00fe3be40048e6100664764702807103a61e540178bf903f21e540e98ecd00aa078c03f8ef9001239840cc8e7d0bb2017c01991d91c0a0f3c3c9880b0ee23bec2da87651dfe1af40bc8de706120c940e48d351a9e0ba48b78e4102ee31c20e4c05f0012398477c85d90332172c32e86611dee072422388851d6a0f5446a417981ca24ec59f8b43133e20d432e88d4805f07e4766805503c601fc77c80091cc239f40e9803323b238141e7850f0d5e00bc8d9828304fa113c28791b5030a50d2017c1f900aa078c03f8ef9001239847668e7d03a600cc8ec8e05005e1d9477f8ee10a2a1464192827d02f2390426584a717dd074e02a81f9005e074a0f8c7970f2633320f5c271118101fe3c98795079e1a9c40585c50e7e1dc43b281f708c201fa0edc0090b56169c734407f80121e643ca85e70d1209140e9807f03d637646dd8db51b7a174c2d5806303b507ae0f585ab0066093449481f1223222a473c424d915a17fc2e98e8683e324a4498911923de22a402d8dfa83d700247298e691cd622a4809882480ff00247308ecd1cfa3bfc70285db00c63734071807e83a7074c7668ee1081e07760fb8dcc83a707dc053c0a70822104c764410d8a560b02041ce79081a39ea03fd1cd11ad015602a8f2300fe1e643cb835306b2020c779810d03a63c0c2f090490b7a) (q (ReplayFast.packedGroup 6 0x4ba2018c05b000600e400080090062397c7598041106a24ac03f84331c7e1ebc036407f8012397c2d585ed1dd6174c2ff40418012252c72f403180b6000c01c80010012010472c80091cae1d4c0d181b30b4607946dd803500624504301403180121a2c1778e670ba21a340188e650b8239a2020c003034606cc02d8039000201543c9879500fe020434582ef00823aec348800d1d5901063a98041085a168c04185c11e2e17442df40838a1e020c22c8448810714543c98795001a118a040cbf30a1e1abc35b844880ff168c746804100fe020c35380808107010403f85a305de020674d85d122a901fe34582ef1d36174434680311d32170474f405b800600e402d807f0826101c0f28dc080ff3acc205806d83ca372202dc0010072000c02d806d0d9e00bc0d1807f0366170c77281e50012397c0538dc908ae00cc773857f0ba2097c79f407f882601fc04081e5014d020603b845723b6374a03fc1a30366170c03b841300fe476c6e8407f8ba2104c03686cf005e00240f280a71b763cfc4958f91035a10f46d8405b9d26016c203806b23b63a32036c07f03ca01b203fc1a30826102c774824b1d6501b60d18dc91baa101c1258dc0800700e42f880010012000c0ff405b9d26104c6df402f8d621724749400380aa143c00186af0d6e00bc898844e805f015400185151aa5000e01c800100aa00241a587930f2a0d64017805b0b5601b42b582c901be17b40018e871ce6386c2e98fc31f220c6449583b90bfe203c23b8082800701b42b5805b00fe175400183cb0101000e1ac806d0ad600241a582c900b601fc00180cb07961d4c2ea8e21080e45646fc40df8eb21bca065c7970f261e5416a82dd019638b2001c7530baa16ac3c987951f860aa4182887d1f220c644a6892b07720c54456880b05ba10343ac8ed91d7a10ec22b80031e7e3c6203fc00906b20d2c3ca87930ad60b243cb8e931cf638947e18877223201fc16a82dd1dd6032e3ac914a80ff39ec2ea835306b249840e38063048a10cc4a48e0280db016c3c9879500da3a4c73d8e3f1f3222148b88f911f8638947ef8eb300823f2c0068ec880db0d4c1ac82fd00b61e4c3ca806d1ce638dc3a980cb1c363f7c73a840707a6202c03f8bce81971e4c3ca8fc305520c6443e83b9129a202c18a807f8eb201fa036c35900b600243cb834b0f2617540368e3b24520b2470f80810b8e1bc43ac82d31d45020670f800906b20d2c16487931d1a07f4182406d80da020470a8fdf1c7a1eac203804107be24aa040c7530f261e547e182a9063221f41dc894d10160c543ac82dd1c8d01b63a985ab0f261e5416d80651f3211144428889081a3e444a68fc3062e0ee4407806d1fbe11dc711406d8f261e540068f3680b700241a583591cae397c729875300b60b247ef856b1cb238d42d48407199d016e0048e530baa395c72f875300b638d42b58e17060a0f2c72c405b8baa00243cb879305b601946fc8e591fbe171c70b86f10cda1d642538e6a805f00e4000800903b600bc72b8e5f1ca61ac42ea805b017e15ac71a82db00ca3e646fc8445223239642068929000a17ec22b843b1cce1a34732405b8012395c72986b100b638d416d923680b7002472b86b11cd2397c1ac834b059617c42b58e17093201b2017c00906b20d2c00082cb007217c4017805b0b9215ac05f808108be344a040c00106b21e543c98055005e15ac05f803900b61724004834b059617c420684330f0e202c4048d2b1a52349c13d82810312337c6528c3d0cc22432036c45f1a35016e2f88e9300b21ac42198e7b1d2600241ac834b05960d4c17f878723923baa017c0010072076c02a805b005e3a4c73d8e3f0d62333a017c05b00d6076c2e4802f1d3e39cc456892b1f22208c93c8e1e805f1724017851500b601ac0ed800906b20d2c16585f10f320d7c28787930f2a0f4c405878700da3a1473c82ab085a29ac6888e7519061a4c2e18e8080db22b449589291f2244647e18f9924f2385202dc7930f2a00344b18f3680b33a4c1558ee8807300e40fd803900aa000403680590d66079c02d8dd50bc210fa02dcdbd1b9200246dd8dbf0f321e5c1a5835306b21b3c3a882ab0596016c08d8dd880b71bec16e82ff14ca016c6854059801236ec6df834b06b21de491981e7059637546de8147055601649128dd880db00e402a86b300da0f4c8e8406d8072015400081e7001201b472f80cb01be020473440cb8012394c72b835d06a60d642078409000a396422c84570b7a046c0428df704e6399c17f8e6b049e0b7452840818012394c02f82af1cb216f40048e531cae0d4c1ac811b010a0bfc73582dd150101b601c80550002079c01980cb01be046c090806d1d4603b4743406d8066046c090835906a60bfc004834b059601b47498e7b05560b74683406d8bc200241ac834b059601b43a580810556242a090ce9f1d0a3c7492c902324bd046e1a9835908660bf402c40819d0a0aac2168a6b1cea16f4042406d80661acc74f8e7300be01b441a808080db16d43cc87970f2645c47c892111faa3a3410b85bd00da168474c8aaf0c662aca076c57f10f2496206fc03900aa1acc3c987950eda160a065c03900aa000435987930f2a160c35985e1087e079c3cc87970ec2183c837881b094a032c06f8e92819702142f0800906b2) (ReplayFast.packedGroup 6 0x290406f89a48bdb0e5c11845cf93760da40d381a10b9e2bcc5478af10bf20e448b6926b11821b3c36a886114fa505408082d10702293497e89b68b9f0e5c2ff8903117e230488588610bda40cc56985cf00ce3c122ffc9ed061e2a34541870123cd17e6547830f15e117b656788fb1515178e4f6870313a116fe2a585be8bbf1fbc78645d98a9619da2e8c8011d2d172e18585c986d64c343d145c58a4e1b4c269895a8b7f1fbc74b45b7a2d6417a22fc45f146d0b6616c89c28b67068c0d383af28b1160e2c9859f063a0c9437844c782a2131a15cc1270571160602c88be8aff047c255457d8a6643c22bdc4dd00fd15ae1ca8391143114c629185608a171f9493244e58eaa257c1e144e3870614c2264c523148d131e3ca83b5227d091e12389dc897b05941b044bb917e443c4df89f504ba272225bc3931f6d126629b8db68227044c4e8414986ea18cc2338148884b047c21244978f8e1a3c2b1445f951a18cc543445d88ba29b43698a7888bb1b5436e8abe88770e9c1bf913e848f273408389ba8287068c0118029034e04fc644814281230244184845d08be0dac24b843b2572166401188bf048e13ac27783fc848f091c21d449788be11740488309092b10f41e1445f879e27c222ec091079a2752216c30b07850246048801d00520462123d1bf00b21fac4fa4091848e27341e785930b3e0f241e38091227e1bdc05f4247879e27c44e689d5048e05bc21d842d08ae27d2216c37103421fac041842d08ba2742123c9d506e20684123843b08ae28b43f58083085a286422ec8c12885115e068843d918210be430911500d1091e4ea8371072a091c21783c1117e443c49189f4885f06843f58ca728aa10f2123c39506e202ec21787eb0106329c1e088bf072a05341b8878f03462744146830b1166419412389c8885f0e541b883c1117e27d4885910f03463fc4974811f0df60c0c21781a3221e3fc408f910b25d21bec18192170cb615242ba8577207e4bbc4e893f913c111160ab818a885b44544308371085910f67e98f9305523ed221dc9bf030a26ea217c9d106160ba4832442da5c244aa215c16f031510960d181a71959108618491c0883b0e541cb8a2c87bf0c9430c8786879f0f3c27780230b3213ac1fe43cf8fee46fa1e5c4810af10d7e00e80271cc602e219fcea9227d0c6651583b114c1044e4e6830b13a9024600e8029029e0c5c0898319139a00a40118151012204f40d181a1067e39c472a8e391c3a0ba41588ea11d3a1d64753433f8346068419f82a91c660b6c728433f9c320b6c709431993a202461a881510346008c01481a701210c5e00e8029034e0684a024315829e1e4c1c5913e862716640d1859f034e0bf418183af0e650c16408917285e7151414f42f193da273436a89f085df1abc9ae42e79a060f0a16ec73109e1024617e809105fd0b664f4863313e10b4e05189c2858f18e416387b70a1645cc1a38628858f0d3c31442c5839a026215cc4d328550abe6ef8172855b1e3c29388b0853f0e543e68f968427084c84e4271814e1eea126c53b00fd092e36b84a08493123c09984ca847b00940108d42846340cc883890283fb14fc7cb41fb8146510494941e786d643041e041e5871614dc32b811d016e4c1c93a915c83bb14f429088272241070e38f86e10242070a0edc4cf0912157c04684a083a7152c3f983a90f7507261b48ce71205071e08091e4838715443eb41b388f64a2a0d5c47b124106663f28179870a1ed20a3c54b0a5e1eec05387b6825714a40838de282431a0472140338066017c0d59260823708c411e836081db021c4d440dfa68649b2065c38928ba0cfc8b986410b41029e2f28fa122e5020e39092d48103188c2f385a080ff14842b0401582ea505400a8f0480b3151402c407790be2594034406d87ce02cc22540699e0a3794033c09b0c563b8a02cc3a3221e442c49187c70176015632d92d08083122429d84aa80730d643c9834b00120b2437b402f8aaa19ec23140038e7233943994001805e000c01c85f100020154004834b0a2a0d4c287805903fe15d41e98193030201a42b5804080b3000401c802f0be2002402c81fe80b7148c29e908e80b3019c00180550696143c93c80418082199c0b6402f80aa00040178002808315d4913402f86b24aec25c83530bde04ac180812d0f261e5401787930f2a13ac018c27b04fa203a017c27b04fa202a001c0310002000c0d181b30b8e016c01c802f00120d641a582cb0be201043c38d13017e014c28c92bb0a2a46dc2654041807200040188003034606cc2e3802f00120d641a582cb2576010402d85150f261e5428c86fb0866016468a8d131a2e1c9c09692c504ea318c64f92ef1e160dd44b280bb018e343c9918d1080b310cc95d84a5034606cc2e385c300ee02fc029806d00fe24bc49891a323de016472282ab1c75016627187af00b20aac0458dd480b31e4c02c8e9e80ff068c0d985a30bfe180c2e8868b00fe0aac2be407f8d160bbc78b406d801212943c98e651cd2016427188dd126217e43018e670d160bba02cc6dd17ed010601c80091cbe00047498da70062016c00181a30be20d2c3c687930f2a0d640d992bb0b86171c77282cb005e3ba402c8d171a2a344c3ce87870e4e1bec219812d1a0e38fc9628275073a0b646318c9f209a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8240c28197076e0ee4104838b062a0f3c29794550b4a1f941d792630cee27244df80c11fa60cbc67a94228b4b082418a838f13d227d44e4910d137d065e1db83b904120c541c5852f003a00a428586a3051208ec0c2816d0b4a065c08c45a5803a00a40d381a105960462179c36505e50ede104818913a908261db8e63076e0d7c104865f0cda280434b85a5079e2a843c982890d560e143d88a691f0e1b5c54846ab9bde44fc133869f84ca4b422d2c3cf0a5e164c2cf87110b4a45ca34bc0a31cc628e2346c39f143519b632f83cd0cda0f3c2cc8593003a008c240861b01160bd2336c3b7034a1e4c1bf81a706be0f1c1b085170dbe061c297857904f6112ca2a92031b5d0826104865f876e0f3c29785930b3e192c9d187110b4b0e1437a443b872e0e4c53142098772062c1db83b90a5e1e4c2cf81510a9a08241c48289258a46fc80f851c841306943c98151034e0d841db83b90a5e08221dbc7ff03160edc0a887930b3a166400e81a5034e009c05c838906c223c40be92d0876f1ffc0c581510fca1fec3c9859d0b3206940d38ee30f5a0d841d8817d0d124b4215bc1510f2610ea104c343076245cc32b8288832f0c741db40eb8ff64e8a047c59d0b32091434485930346065c0d2859f03421fdc54c898126be2a1457080110cc21e4453a8365051a0c2c1e088bf1182231488582eb011e228c427882b27ba1c24386820904062b1c522865f0d2e1a6431585a50d46090c46a86cf0ede1dc404d8835056e424c831906b01d5197e23583ed155918e618a83a7071e197c336863913d119b654e8aa70cd311b4364465f8a420c541d38a91157618e629b839308da18e427e8521158643bc788897d0c5620bc89283c106ca29b231cc46d07261b244fa462187622722301ca5513362a7450d910d154d173e232846288bb07f40609138862f0304173431383460dec1e983c71d163a2489f424784fa3e9c4c7846d1491071e1c0831f062d04564dd89f1022a27320a1c461264904569fe89dc802b00740148015028604540e3824709d60bc42c9859f0dde15d480541c7937627c42958015028613ac33483090b26167c3778029003a045430184cd038e27b451386d3072a0e5c4ad86fb0cbd071e2958a3d01be26820a1c0151376050c18989f10c7211740d181a7034219b42e785ff038e0d0c17f873113e9071e0d085cf038e28dc54786210b7e2a1a0e3c36907224c0c0e3926a8cdb19b433bc9ed061e2742336c1a3034e06842ff8343281a0bfc398866d055d19a62c9801d0052167c0d081150fa511764f8831308ba26ea31cc9f1062626ec22e89f10286048c4dd45ed8136466a189c09102860c5c1c08015137627c44e185470ba20c4a0a1c015137617b4048831f13e227441c8830906d20074014926b022a1b3c0a145ed937617b422e89f08bdb0c242f689f1137e27b41ca8a2713b917b64dd830913e214ac4c280df13860e042f684c713e9050e04881a703420b441a1814301220c7c31c88010cd119b61c88397083a04ec547465f9376164c00e80290b3e069c0d081150dde26fc168865f13ea1fbc88d46698a8e3a5c31cc3090a5627444fa83910c7217b232fc309070227a431089c2839314a40e442af8a560da41e081c7148d08be294910282871fac9264123870217fa00ac22f137627c42958143002a131c4f68123062227341c089c3055e0c4e4f492fb13090abe2ec89c9220a2612091c9f1045e26ec0a18015098e14ac09182f10702270c06f8984824730bc2f940158052008c09f8369032e27b44bf89e1137e0e542a183130cbe4ae451382af054222fc4608123024a443c4308014862727b4184830f0626274232fc52b06d2197c4b882f10f45197e1b4882f257226fa31cc3810c71188661788e088bb117412393488c07069c0d0928c845f27c40a1854b1376166400e8029034e068404887eb23da08bc30186210f7619a48eb81150cbe0b42334c9bb02861fac2a591ed045e27c43018091062e197e1c0852b0ad618e64e1914d13d118861a180910fd6152c8f6856b062e0c241b4801d0052069c0d08115114a0b42301c1430fd637ac3f58091003a00a40d381a1062e0454168875f10a908be0a193cd02860ed42cf83b901221e542c98599034e054468c87eb05f2008c014822f04d22512162c489025508c618e82c4828727c44fa82310122050c18489bb034214ac67480d1038f1b3c46081c7059d17fe0d381a10bf30b2c48082c8828708c404889bb0b32068c2cf81a702861bec39e831f062e0d0c1c082fd0bf22bcc526852b01be26da2fcc029004604fc0488317070226ec0d085cf15a6150452581a1137602442e78397062e0e041a181a3003a069401385f901723df49678177117e3dd488587c90cb6093c1398a608bf3028c4d945cf872e0da429585ce828708c404889bb02860e044f8809113ea17b61cb85ec828708c40488143137627842fc89f1072e0da429583bf117e442c47d8a37220626622fccaf3151e29344db83910d3e4bf22f6c369034e0684295926b269a07222e7d26b1f0a072210cc14b117e2304459886104323f320a1c1a3063e050a118c9bb0b9e27b42cf85990e66068c11883090287050c181423193ea0e5c2f6823115a517b64fa839706d2069c0d0852b0bda49ac0e486cf0daa040453882d10702) (q (ReplayFast.packedGroup 6 0x2fc4ea40dd8ab600740138157017203744c2855b02a2045600e802702ae02e40ca83c7079244fc1698df0817f023c1dc812f022a02fc0ca411582ce04541dc8289011e319c5308f0d0876298c1e0853d02d222fc32d9056817f059c08a83b90512023c6338393078222fc88580bf14963c34526853d22fe05a205fc08f18ce059c08a83b9051202fc1288f0d13e909461c983c1117e442c29e87c70cb6351205fc203011e319c1c983c1117e225c8858167022a0ee414481a3034e02ec0be817704a2095c32d80bf0f22357c37d830702d22a3417182e91c9222ca0b4c3c1117e442c6af88c1222a148c632914503ce35643a1862b08ca1ae430a8617135e11a455840bf87720a249ae8393011e26dc57980bf0a4607e40f3862b1a09059e04789e5025f061400a41158ab6023c1e982890d661adc35786a725be068c00e81a1004e03742ab80b902ce1d349388165089210ec0be913f0002107c0ff80a9061227344f8885113b9037609782cb135203741e982890d6e1abc0478169022a26ca0b4c08f07a60a2435386af0d6e05a43f4843b05960abc4d042cb811e0f4c14486af0d6e04562c9844f089a14d47f4866d022905a62ab92df0b26266c938844f089a05f428785351fd244fc336838c81bb023c1e98289101a18c4263838d02d20ed406e41719462444450940bf8f1e023c63381a7017e099c5318a2d1c16080c06088bf02e20b8454742678b3e164c2ce85990f86091e33a93a4843714fc14f40bf830a02fc263816502d203720bfc6d5148d03761778de8817f053c00e8023004e10ec57085350a46291c0f386cf0c56350c53e8de902ca057c05f913e806300c406e817f02fa0ec412340dd871e0d0c047821b01ba26cc4c7899b1316264c4db878f06d6080c1e082cb029a0ebc45f89970eea266210dc3b313e903761c7808f0512037417a8c67078222fc44b826714c6293451682030182095c32d821a84cf037413342f5954e099e33a821a806300c44ea42658a92367210dd2710aae086a018c26502fe00c406e8247851214d493885930d421aa435282470891099601880dd0512164c23c821b0d421a9439d82479fd20bd210dd2d1032500c60478c67071e0f0445f910b221e1e442ce85930346068413e83b1075619640188a4b14562a340a6854515b205cc97482e505d222cc81c821b20c100c61338265075609f41c783430062263c16589ab0c661cd2018c08f0f7a091c968827d0062021a123c27d011e319c1e088c1222a148c29e8881048e10e43a7845e867f0f4c1e383c9067d10e623684388eb716742cc85930b3e11e465386750aaa1f0c2314755899e3eda3a9c38119c91d3e29183c1117e442c47d8d59159611a41f68aae8597069c0d082cb0bfe1b3c4c4814f1342149c1578ce9071e45e44db42af86d60f044609115034e068429391211e12291c4cb89af0d9e0cac15782ca8e9b11e4224855702a200a42cf87950a3e492c1f684928e8f06940d0838704851cd64cb9129135e02444d487278a46079a38dc7f906fe219238ac7f71f5d1c3614c92208dff1c6c14d83008df30e2c65141ad8b6206b499b88aa8def0dd461787a48ddf0da47db46a3863e1a8a28fc1510a3d00e63cb80388083133c020411b8012046a036c53500d90ae61cd82b88ddb14f48b043e18a260f822d9c7210b650b1e3f182c681f31a7407c42498aa6092211ec01b04791b2618f8d5486b70d3c1ad40838fd6020a35fc64326251aee0048e6e854f0db415340cd843e033216bc24f05ad1ac61cc8b1485c30e6417046ab918e2272351c3ab23411a5e1c9925a8c7b4bcc31e429786ae0a5a0ddc23703751a361d7944c87f716641fd467786ea4dea31cc31f27710f8628d83e08c070e247ca435d875e50821adc35d06b5178e2a885cf86fe0ea4138c7e704e21f72276c7e327450ede1d487ed24990d7e78f8560828f1f940a34315834a069c3ca83a906c1023e0478984855f06841c182af13750bae1958090856f0da41ca853f1ef60f0407084ec832f180c3468a54811f065c3c982b70712023c89f828125bd023e1e3838f062a0adc1c4859d0b3206940d083b707620eb40bf817d011e0d7c34485cf05d6090c31585e28c4314f478845e3862a27244fa853d1e2227a22b3c3690acd0bae0cb8195076e0ec41d6838f06be0c54175808f0c721882175c197102233d4175435f85060ada175d26306bd023e0cb8a99002229d41b28a5b150a0c2c1dd88bf051a0c5457082b7071206940d082eb0e062b740478df50c9a1fd41af8242811f065c542831515c2004453a828d15320d9452d830b077622fc175870315ba0adc1c480870a66023a179ca7515322b841798a24879f0d948ff4315856e0e242638197062a0ea42f14315856e0e2426383b6856f007401382b701720c541e38677079d0376011802701b919de00e8027056e02e40b281670ced03760be80dc8cef192c23c844927461fd40cb85930b3e3fa48dd866d815200421e7c01d004e0adc05c8315032e15bc14442b7832e1e4c15b92df0cda0a941e781a5034e0d841d882888cdb0adc1db465f86ce14846ac42b7832e0adc1e385e3862a06321e7c38b03290ede0cb819284131494882419784120e2c07583b704120c541e7819707620eac1d986770786169645f910b13ea26fc2f192e8832f) (ReplayFast.packedGroup 6 0x3d62013c54709d6174200ac02904fa00a40478015004e26cc574803304ea2a8c1228c67012228ac18c80cd15e6036c02a40cd8346069429e8397078222fc06d910b22fe09ca048cc6708da11542908ac080ab068c0d283b3281d009e00a8029034606940138055019a0374048899b136e262c1e38277233e263c4b2874881230054013805501220376013802904f62a72066c015004e156c0148151130a033454e83d304ee060c08a8a06819b005402a8027012300a413a827b14722a9c02fc53d0871015601380150ab600a40478055098e0f2454e899b04ea28e421c853b247e2a5202ac0270052015413d899a80ab009c02a8015005209d413d8a39143614fc21c405580522a74018c3d3194d009e00a855b0772064c00a8029004e09d4018836b0a46230488a888100aa18cc4c78a4d08da356202ac8bf22160dac2918aed0a7a0e5c6ac87c708ca196c06d855708c500c606889f4804f4e04014402386d6148c236801d8c66250a00ac03107a60054047880f1352004453a8adf1532204c2d98a8506160e444288ab6802b00c404789f1011e0074011812f083a00540b885271586023c0b8852709fa0dac1e088bf221604bc01487c70cb61a7c0d181a5233e287a00ac023011e00741e9880b012200541c185710aee16742c981a70342196419582c902be113a011c3d313a900761e98029011e16742cc85930f2a0ecc00e8169002a28045518023225a2114091402387a6023c0b48015154628044e693fd1521007604789f1011e0f4c02a8795034e166401483b30b26167c0a7904306c61fac0d280270046007462a8185138627a404783d313aa26fc31990851182445417887a0806300c46538028806327d4076802904ea023c0198029048a16742c981a30cb200c40fb81f905d6033400086bb1d163c546ee8f0307fe16c402f85690d2611ec76e40cd80aa061406689d507560e3c63385a50781033602a814f0b26167432c85990b3e069c82181651dc500c6047803300aa06140a785930b3a19640148599003a0694011859f034e06840138031019a410c62a816102ca024437880dd2002429c8208f8121460ac410f8a3481bb069c0898d9f137d03362c9859d0cb20b6478a4055802a280451c8a9d13364bec551403384f600a602a8281005200cc0668055011e037453f8a8f151a29445438e0b03be22fc542910b21dd037604780cd0052015406e880f01da071c09e89f10876069c291836b0e4e291c1e086cf117e402488581670a7a45146af88411ab21f1c26686fb0d1e1e14572416794c629f41518ac2827b00a406680dd011e203c07681c70876015418483c3117e442c09e92b30c56059c0ca41c7819a00a4553824f153a266c52a81978742148c334413d94c22bcc8778ae881bb023c0668029006601540ef81c7032d00a606e803300aa023c0ef8029006601541408a7e8053023c02a803301ba077c4ea802300520f341e983c9030e0c54189813d1d4e0b6c725424f80aa023c1408aa283bf27c4097856b06d605c427e8527143e268414f8a5682e300540f3862b02cf02dc3a340dd80aa03740b384c7070e06520b3c19301bb0a0402a403380aa0a0406e80330329037602a828100aa03740b4859d0b3203340a7838703be1a2401982d5042e023c0d181a7101e3a2c78d819302ce05dc17e81f903ee160c128416782ce093c4e440dd80660f1c7de403385aa033402a8217011e068c0d0817101ba0f340fb8583063a07e40e3818b029e0e1c0ef880b05e241f47b890f720b216ac01942519bba3a2c35d8f031e42169c019c5d50065077e3ca83af227d037604780dd030e071e09789d481bb068c0118029034e03741d782fd05fe1cc409f40dd8b3a166406686890b3e164c06e4171819a0154048859d0b32020c34485930b3e071c0c280dc82d3053c1c3913e819b0a0c02a40bfa21e01da02ac08f0b3a16642c981a30b3e02fc3e18055079a0f4c1e383c902ce05a44d9898f1316264c3c78375029a0e7c0668315067e44fc4db8e8b05ae093c4cc8425272d03363c7898f003a0684013814f1cda3a9c05c89891bde17fc066899682d301541e483c707a6023c00e802702d205c489f814f0172077c6f74171946229842ce8593050e19646278a5c82d302fc2cf85930b3a16643e1805507a60f1c1e48167018205a418a913f0a2a000423a8463050e1a220b4ca13003a009c0a780b913f2028c6f741679c1e384489f4055817e38a4144859f0b2616742cc80bf0f86023c02a89b31336262c4c989a91c1622fc1238059136d015605f808f00aa28e4525817104a2293202ac167051202fc0b482af04ce286c52a80c1073e167c2c9859d0b321f0c553892323d60152157c08f017e319c128841d09760f0202ac20300aa095a128c289017e099a0b4ca5b00221d6c17941678512167c2c9859d0b3202fc3e186a702ce296c008824705e5059e2cf85930b3a166406ec7c325a102fe00e8027017e05a406e81670512266c51c8a99030a280405c852d090a3adc315844e82cf054400e802707a60f1c1e48183030e44fc05c8a051352059c52240dd817e03740b4c151011e007401389b31546292c1e983c70792060c89f80b91416059e0518df081bb02fc06e81671336060c4c4416781ba05440b383c903060c5450789fb0a7a10e41438a0682cf))) (q (ReplayFast.packedGroup 6 0xf542c18449217e16e42f0861a8b0715d42b68199000248ac7809200882f0da41ca842f27210ab62a184ac80d30ab4034841713de261c2cf89f30f1e0614275815107b20f5c4ef89e3137a149c0a585a513ee0e5c2a093fd2206160c45b89cf138a274c45f81a30b9d16964008f0c8b3f06641904417855a1afc03483b913de167c20b89f28b3f192c8cc818a882f105c4f741e78a4e079a2c7c801048e3bd491d44178f1e0f641eb89df1382278c293814d072a150c45b859f117e049c06889d3010627da190c4850a5a192c3fd82a51b021c44027911c855b01a44f78801237d06e625392e880d301a40dc89ef138214b423b91bf0ad61fdc4fb856913e506e6034898713d60f641eb89ef138213ac0a689e313be150c2c788bf037221b415689f30fee398c84289c483730f54266819913b611ac27589e30b1e236420b80790a860e5423b852d26024c240b9817513a6272c08f80bb064a0eac19092d10dfe352c1498275054606e4368458f8a860e54887910b260205d44e980bb01064b44a0c89f680d3261c1ec83d70a5a11dc2c78069237e06144de89ef13c6052c2b587f713ee27cc3c885410b4901a60cc871b030a066427b89bd1396277c1b483930a520f0488188c1138a218488a918900d227ca2c7c9870772163a35fc4eb13dd163e0a8852d0a920664000851d091e163c0d3848d0e3611dc1fb8461030a1cd477189510c5603b4312909d0d7e26f44e28eb713e51cd605a82888b1f054429685490a3a1c6c23b92d107ee13044a286890b1e188c771829508911c6e29681510a924b1406d92d10d0a4a94260870580021472378c7f71cc51b5e32b93ce8d471a8c50146bb93be13444f146b789b227ba354c3d507b2448436e8ff28d47137c504469f87260e5450a468d892e20da33ec9b1134616844da45878b0e27ca334c5c70e21178e5738abd0b422baa2c1c79107b20f5c2a0892511f511ee1a88349028d0716864922b215106ae89d8311185d066623d81ab130e06642c189210a5e178c1b489f713be0e5c29483c1220623044e288610cae07140ae45838b0627ca0ccc5830bc6133427784e9035627bc0cc83970b32278a0ccc19907b227cc4fb89df13820ed40a38385139e189e36b812a8b330f642a087010c4e40ca2c1c58309de13342f189df0b0f16844f74583835616642c3852d0b0519161498c268b0f161c0d5c6450355161e2f189870cd206644e089ef13ee05443ca89df1e121b4c9fe8971188e273c4e2882f1c1645b42c34669833216644e08645830a26f22ccc6450bc616cc0a5878f07b20f5c2a085988c8b0664295852714060614510463d8a560f541ec849d0da627ba2f1c9d7030e06aa2cec9ef0a560f541ec89590da63fca0d5c9c1033316740cc81ab0bc518e61c581468bc727dc2f189868c2f20bc84245879396161c4e945e38b3a178c3fd89eb0bc616743ff89d70bff4fd402c88bf210a271413a89ca8bc716742978199036517369d1838b0315167e0a683d907ae142443a81728b3b27cc2cf89df072a1e3c0a683d907ae149c2e682ad116e21b44b281731e1227bc2f1859d13ed178e04183ed13a6049c4f145cf9c16272a2cfc9df13ae06244c389bd0b3e17362a185b387da278a2cfc5270f1e05341ec83d7055a22dc436885f1f2e49b42cf43cb8a5a0f2a2d8c7f313ed16be2a2878f029a0f641eb8189137a169629588b700ed16861ea83d90da6149c7f98f088b3f272c13b89c48b3b1e3c1ec83d70b3314242c9c82f01a1160e4fb856b8a961fac2bc45698b020342256c127095623f443a930087371c141cd81270959145634392d08333053426684ef09d2278c4f789df0a860ae44e9819913e6149c28a41998a8605341ec8569095223dc8b3819912f214a44de838b0a2e42544fb45698df61c044fb87e525a9145e1d781468a2b0f541ec83d70f1e1b4c47f88b883330f5c1ec82ad13e614bc03083d5092e12743c886cf0dae27dc0cc89ce8a1f0de482e44c792d2251a25dc1a5030112ce0ab9164892f0f5c1ec88b088bf18fc07644558d32250490b443b861e0c345dd4425978e0c2c5f3441d80e2206a102c2051a42360c36e8da087c30e5c1b5883d0a460efc3a58751129e357a1e4c14f0aae14d43c9851d07164e0448492c5102245cc93286510c7e3f1407683f707c10d761d4837f0a6609c219fc8c711be22fc88583970a7a148c24b8726863311b49414315977a2d840838bec86270ac49e481ae802b005438d4271802a09c217ac0150b9d0bce00a85e2810300540404121802a0482053c015014d032e00a80ca838700540e14147802a051a042c01501090bc600a8ff685df005431e42eb802a366a171c0151fc50b8600a928885b7005425942d9802a320a16bc01521d10b4e00a868c8597005443242af802a1a8a151c01522f509ce00a867c84cf00543e54251802a4bca127c01527f5087e00a8fea83bf00541ae41c7802a4a9a0d3c0150b99069600a932a8347005431c41a1802a4c6a0c7c0150b5d05c600a92e482d300548284167802a4bda0b0c015255904f600a8644825f005495b4123802a4a8a08ac0152411044e00a87b881db00542d0402b802a00aa032c065031d037629993c2819b0d946ac40918e3e4c92047c6311e190156101941e80670d4428b87b6805342cc82a90d90816) (q (ReplayFast.packedGroup 6 0x273a1c7c13b13810cee2d085230f36353419d88c11186231c88a882911be22042b2862b08ca29bc2f1838f0cea18c437d86b90be21d5a1c7c67510aa4c943188a1686770dac1dc85510f3605ac1df838f06761cc45448f0714cd0cee03481c38f761f7c33a88128253148c1888c2f1195008e4de800f00d2070c4fb802302520cec56483b715350cee3c7852306762a5c19e859c86770edc19d9247153d0cee1db85230f1e0f641eb84ad06762872256c71f264a196c1da83b70aa21e544ce846d20d218ac31984ad147504a656a83b71549008e4f980230252127e03489e6825306644d3898d0e3e4c9488d87e9076a15442918795135a04a44c8828f0202127c440862b095b02dc14783870a6a053c9e793b30a3a11449f58243091e014c09c9086893f0f541ec896b11da127c4d141298a4645341c984f11329008e09481990046288c1b193cd15990d8e8998915123e445441787491c16290c13a8a588047148c1dc871f06c6446c99287e909e2008c46088c7222a237c44085650c561194255d3cf0511008e32d852306d6382c52f853508da008c4a183c1146618ac1c880b714a6116c4b44363877201a40c9412980d2004453b812915710cf61ec83d70677053429f904a8267123c099810f12c1070e03483d507b2070c3f087f5067a2b8c5778ac50a420d8c367849d00c2245419d436380d22b8c29083d507b21be408e862b149e0d8c48a891f11220184417849f0202126404d9027067248ba0e1c06907aa0f6493192650d9e070c5718ac50a42192c24e8aef00c224541b1c06915c60cee89989b883874994367806907aa0f6417b81c306762b2455a8a230a42127473188f30c2e290a0e1c0690b0a161c0e18521159212b454d41c3a4ca498c2e081c324ca1b3c1ec83d50b0a1274030891505ee01a456484ab06c5161e19d8e0d15990cee932833b24c5161655a8a93095b15441ae44aba4ca498c2e0846d0386269a1b1d07514450cf63fc87e115510cee2e081c2833314fc0cc42d58a461e3c1ec83d720960cec7db4199829a0f5c1ec878f0a4622c448a85308253149c354400f80d2279c4de800f008314844ef40138306275a007c06913ce0f6400786fb0025003e03489e707b2003c009c60d22ce245c66e400f80d2279c29d84a5001e27cc02089f7002601a44f3819913bd010603489e70a7612941ec83d70f22161c4f780410ff21fd44eb89eb072e261c8ff833520950106034836313cd004e03489e70a760f6417b89c126ea0ebc25689d2801f003c4e9806913ce14ec1ec85cf0956049c16f89c103061adc4eb400f80821e3c03489e70a760f641eb82d5067a1aec3c7806913ce1624009800f07b216141eb816f0252060c42d85612096275c4aa8915066a1adc38991150e8a1e8a2e7c0690b9e279a19ec0690bfe279a020c78f00d2279c29d83d507b2161c38789ef13a6277c35489cf07060c7c19e811f008223dc030849f093a040436790fe867b0a4c03489e706020eb44e083d907ae0cf235dc9c1067b0534825433787b20f5c2b0833d12260cdc19a88b68d6f148c1b5833c8b6f148c2db88ca8d470f541ec83d71d863afc825433d87b20f5c1af833b067a412a346d027147d17fe1ec853b1ac5173e8b389170ac116c62ac835c8b5f15541ae42f58aaa0bd22ccc80f010d14263bb877d0f69012602490fa892f060c4c6436380d20f541ec83d720963afc776841b09e50666290838b0a6e01a41ea83d907ae1f8403f84f512262454030849f093a0404367816d0df2111c7588eaf116d01a603481890332125c4de419986c6066435d89da892f125c4ef852902961664034836307aa0f641eb87910a1222dc43488e9263e127c24e81010d9e278c4e782cd0b5d125e24b89f68b33125c1b185990a8a150c56b4599892e01a40c3836314461504517449780d2062424b45878b0e0cec2cc45af8f22052c2d7870f13a5125e0c38497138116be1ec868c892f044c4f9836313c61e3c0a681d30df6152c0cc83d907ae150c4ed89bd0a56142424b887511ee4c0425489d327521ada2cec1831445161e3c883d907ae150438088f886c70d8c4c344158ffe398a1b1c9df06c613ac26685870b3a0d8c27589ef0b0e16bc4f988ef11b601a41b184cd03321ff41ea89db13d611ac20a45af8a5201a41b184cd07aa0f6424e86cf0dbe27ca2c3c9bd031201a220ac5f708290d8e1b1806980d2275a2c1c3cd03fd0d8e8df85b1030e1ffc4f985af13810716642851c80d306644ed8363038a15b40a880690e7e06640009200838b46fc4c3857700d21cfc2c181c50ff6161a0e2c5830e7e0f544f585f708d607121b1c3631381167e1498d9e8b0f161c4ef436386c6173c3f7839502de0ee40c58b21138a409c2cf88be8b9f0d8c0b783b90b9e062c0a785491d2e14b40cc800108e5173e0cc83630a923a5c034873f09ed169623b852d194e091c6768d1f233625441f5436386c627aa2cfc05913ed105e02c807686c7261c23b80690bee0e541ea846b06c6105c46288db082a160e26f89de882f409c1e0836b13e61b5c4e24363882e01a41ca8583118a0f0c1e0830f06c60dac4ff8a0d0a2e17fc508458388d601a42fb873f07aa236c3518414882f160c23b841706d20e541e088bf00b227dc49089f28b0701a439f868b0bee15d42b9856d0332) (ReplayFast.packedGroup 6 0x149c0ba8c728e270e5c1ca8c808dff13f42d046378c6e003e49a800e8b7716ec1f546f79c16230488a847706d64f3c315888109fa149c14f8c728c9b10f4705400f801e232231ec00f119d185e007881886f70dac060934e86af05fc5838be106ae09fc60481890c2e2d921abcbe102fe2c1c5d6818916ca0d5c0c38b7f0182029460780bf12450d5e583817f17c22eb40c48b65181214b43268c0b030e2dfc060863d25f6303c5cb83a90a963e7c3f981d306f6196c37d85e50dee2fbc240857917f613344ac86d322a24ff44b291f502022f043728309040218441ab80028def03041bb852b08d6250c03383c48c9b30245838bad03122d94295818716fe030431e8c0f0d622fbc235884d0c991b5e40b813e8d7f3b8c87d919a8d473b8c351919a8d7700048c046b78dc61bac12846b18a5a1204277856a878b0f1478246a9999235f41ba93228d47347c87d45a58fde169234fc5490f2a1fbc42a82470a3a1b1c31684928cdb0ebc317c7ef26b917fe3f58ca689cf13bc0d9417f82fe301a153d1150f1e22047ed8501054d05fe27385ff160e18bc6068be10d3e30240bf8909175905fe34f8c0906d6148c1c98e0b148e1c9c45f88c10c56442c88a817f181e14f46ac91450f8e1f1423284690cb61d0c5f7853518162fec22486132242107c35c866d178105fe29183b5279a3c1c605817f17811a7e19b8c0f0d3e4e045d6469f8a460e4c7058727229a231c3158b9711be02dc8998535260e2fbc26d8bfa8cdf0eb4337903a8d1b0e4c67e467d9fd202a20ebccd307060a4c18f90ff03ae08f417081a526d119be16b9427283518be0ca84e7980e139c60685ff160e2424604862f0c2f4bec13b8b9689cf30342ff866f0c2d000e27380028cdf2c1c0c18b65014a302497d864d85022e5a30bcc0d0bfe185c6078c0d0bfe18bc29e8c0b06ee127c5fd46178a462c1c5d68c0f0c2e437c60446178c2e18be0c18b648c2f14f430b8bc127fa2fea30bc80306520a145cb9283188e4a1c23486cf099a50bc5f745ff8bfe064a2c9c593123d175e00783750746148c2b18df312262454885911525d23f943d286bd0bae16b4317893884370dac10d42b7856e483a306c2931f910f5e18d83d68bff301c2ff860d0062303a306c60d160e30345bf8bad07c63022306c5ff0c1917e61ba85f88c1b029460745ff980e1834583861704ee17fa318c46d181117fe2ff85230c6218f65d693f5181118c662e90df18f5185e142860d980e0a1c29e8b07181a2e5c21c8c088bff31fc67d93f51b2d17e610186b08bc70e240a3424f8aaa093a2e7c533023a195c28e86c3272a113c2e38fc10b77006c249424f8f761c5c12745b3870206c414985f88b430e5c884911e8a731f8c17b449f92ea45ac2bd43d987263e9a177c64d0aae054408e8533054a11e46c08fc50b8e02d417783ef07d5030e309881a806f030c4308036877f22fc4898965077e14c43a88c6481df1fcc6534037801e0ddc295941502ba03bc01b883e85cb0e8c3c8814d221e442c17288b287af0de41498fc900810f56149831d1b3d0cfe2ad85f4866f0cfc0684335816e3b8a034c34f09350106436897725d23fc437d811f2189003e020800f02ae01a40ca408d875e1cc40e14041866a0cdc24f800f0a4a0f641eb853913e61e3c0a5904b0a760f544c389df0082278c23683b70aca023431e4539866e14e419b87e7066a003c24f8525029601a41ec83d720961a8c778841b09f60edc27945398a720d7219bc3d513ed0cd61ea849f066a0cda1eac3d907ae127c007853d0a4a1e440a583d5209516761b494388423084416b4589872e4c7488f4441851a0c3422042c78cde0b1a2c3c7430f4516164098086838715540e144e58fc20bda256c55302c20602007c069001e279a0a1c1431289003e00783d593be136c26785b313b5008e1c583d524ea008c24c4497815a02cc015433d8b7616e437c433b876a087a19bc9df09ba27ba19ac9f713be0edc26789e285ab18cc37b404193ee02944f5401387de04ba007c9bd0026127c007852307b20f5c3c8853d20960cd419e89c103060b544eb400f801e01044f141998ffa064a020c013093e26f40cc818313821e44020833c833327cc009849f0a7a26f419d810113ae06644d181e5066d0f560298fdf21f61be21b1d2630ede1be219dc9d7137a127c009828f072e126429b87930a7a1e440a783d507b20f5c19d85612096245448f8061105e0d8c37c86cf093a1a321b1c3d5088e11cc757433b8a42268c1478337947e0d9c1cb83c1118e237c2b2846907da2aaa0ccc3d507b21484446807e8047111c37c401380d2279c01189ef0082003c4de8023002627cc0cc89bd0a6e0cdc17989f6866f275c0cc89bd067627dc1b183370a7e261c6a684ad092e28a2256c2f70fc627aa1b1c309061e274c39883af071e08c448889c10d3e349219dc33b13ee0cdc29f89bd06c6125c5148d4d1319125e3f1885524ca1bec36784e486c726f417b87e313d635344c3433b8622273a0ccc00f13c504a629b82f4802701a40098ac915a204a454b81990b3904a64d38ad700d22b240cc8a23076a0d8c0948acd1e0e29ca009c9f7093e06643cd8013092e19f44ce40138676004c4e0433b867627ba1c7c3b50e62471219dc49f02520cec184830f13a61cc41d7838f1222)))) (q (q (ReplayFast.packedGroup 6 0x1a220cfc795033d205e2a7846111291c365b992e9176d04d609a870c90131bfc3e747e38a361f5a3efc153235504e614081388fbb2eac26d8ba88fb318b468f81188faf1464a238360815700ac05591a48fa70f4c09c44078826101c7a041e186ee25dc0f0897a8f9f0e0489a41c78f52071a25cc4b910a9140e281857a8f970e445d247c988da18823e2c6d3148d1f0e46090728f7f256426e87b28f731fd473147b78fd239723d8c7e11cb91ebe887910b12464e7490b47ad834e17323d4c1530f511eae24686fe827304e463745cd8b9a02bc015441988322c12121d17721f6090a3d0c36507b11e761ca907a8eb31d64147476fa64a1a9c88d47678a7e381a3acc535016e19f2318c12d03fd1096318842517ae0c445dc474b8a6a14723a1c3870ecd18c62128bcc819714dc391863101951ce613a8afa8e2711f48a24645863e1912300c65b1ad510ee3008b04884b10ec21246ff8caa190c07645cd8b9a00aa362d19d0cf91a3629a814f08e5180626e8b0c869f148c2908b488273156c0c985530c0204cc05b828f19a604e43468181069e46941fc82e08d1b1804669855b032604cc0d3467d889639fc22744a18da61282339cbdb06162f2a338c1a7091e4602318c7190eb202c225dc3b10975132e24684ca8c03156c0c9814f0a6a02dc300828e8c070fb400046018aa60fb4000851d091a123c42184510caa190c1fb80ec82c3006408c4139827205dc0b085cda10e4692263c045093102c632086f8815702ac058445d9842137460243c986d635621e3c6d50dba3002199c281005109c62ad80e1031908be29e8c0e8323008400b811881c300a4143817500520f4c0708b070312021c117827b032214dc90f862b0932026c31884c708ba2eb20c8c029025205d207ac3d300510386014827b00520f1c0af8029031208bc0ba8b070ede03d429b8271031217340af84f503220f4c90f862b1f0603842e684c703220f242b240e188da038463d8d991af60e8c29092bc81eb14dc0a7837f0f261fe46fe9149002a36cc932863f01ea04644218019231a112c10a847506c213cc3628323066503d601280f50c0117366c98d8f19f24fd463c44c79f7231ec62e8f1119010f26489910f03fa2eb2199c16728220c0a138c37f0aaa09c2117c1830051064665f8c06805305d40c8852f00523db43fd864b1c1a08bc38842eb8ff61732117c4850a2215246f49435038100a66048029045e062a15bc6ff24d908be5f08b0702ea064401482b7181e0e5c199822f0e86196c3d088bf22161f1c27e8b6522062e5a117cb0717c200a4175817503220adc1998c0f072e08bc2a4852f0f26054428e8b97204e22fc460910b112e21841e4926d259613f488f8cf2845f312c664822f1af90f262a48c2d04065094a0f8c4101760eb4968818124163e32199c5490a5e1e4c0a8811d0b9e026c7c792c50d1a2d945fd83690a521f3a175c175032214bc3fb84e71cc61c6c14442b78a9214bc3c981510a3a11dc3f282db22360be449086030d8e1a04090901f09261ce426389510036472a045c38b1cc6047405b86570aee49da014cbe102ea06440f28029030a022c38982b70f4216045bf42b7832205d40148c0f011711dc2a4814f0a5e1f94285892124c63f14328863f01da0fbc27b4029829e15240ba852f0f26147423b87f7234e139c8df86e10ee6008c249801b0042022c0148bee84cf00841fe41918322301a0e0cfc504cd0646199819106660adc1e48be1038214f41cb81750c9614cc23c8de90aae112402791cb24e2196c33986710f8e0bac4be879d2609070619982b717c20f240ba8b071212070467e8c4d0412332a199c1750792064c173c64b0df237b4706838b029e14cc23c8de90aae11247e285c70cfa46ea15bc3c902ea2f845838279056e0e24276868d03ca398c3fa864b0a6637a4177809b05ce14942908c4485cf0ccc17383690f9d0b9e29e8c2d05ce309215bc38909da079462682b705de3202199cc4b056e31f2173c0c11e160ccc3a582e6831f063c3ec47a1a04e2e5a069c0d3005502c6058802a8f3b0da41b28c3887930f246034781872e194e292910287932c1c318865317c20f246078b971ab614845fd43c9832a064c3c0817509ca0f223c6c94526d20b5a3c0c17509ca2f84583865318122eb45cb8393204e231c46f8cbf22651dd63638f8c8ca71dbc0ca46418ca6190407642f785ee064a106c31d03620a4c106893e8edf07940ba476d816a173a3b3c151063a06c41498ce5041b47847fa93ef041a043c015406f80de45b222ac5f708a91d7e2c888828eb7147436584928ea316041e0474f861e259a346c3970d19003e00792848e9b23848e989068def1e5427885551e62147202bc3e700ad1aa629f919703f905d60ba8c0c8d3f02e435f458f8c5611221abc6b10b1d05d60bf835702ea303c34f856916fd1a7e0c2845716c905d61b5869f27022dfc1ca83c1117e230488791150d0e10bc5b281750d522e5a34fcb070a5a0dac5d683931c1623043a68b7f053e13f42178b65029e1bdc34f8b97229a30223a6c1850c9a2d92354c5d90a960dac23b86870bfe118c05d86a91b2a25d46bd46a986d618cc354888112ea13f48898c728e8f149c440474587ca11223a1c0db25a11cd63cb8dfe82eb061423b93cf25a218ac05d888109fa) (q (ReplayFast.packedGroup 6 0xf0c0808c03052e0c249ac81da85770e4c236855b057605fc29d8fa9173e0d9c65591fe85770aec5cf8e0b118e2e5446f913309b60fb45c942bb904e2304463911511be1d2489983ed17ee136c601410986ce2e7a055c53d21be16842908367194101ce15d8073178a2ec460d83b90a6644dc0848b9b183a209c29e88c711be2ffc126807f005202661f6885a80e701cc04c82f115f9026604c8ba307261ee46f68b8d0ca62d6a04cc3b90ab64f040ca407397922ed41c993cd184614f432f83ad063e0a4c3228c031986148430e8d911f6e2db437d836701320c045cf813100e64fbc0d380aa8cbf2f6432f88fb12fa20bc41386ef85062e7a32fcb0f077200a419983ed173e2fdc234865f1805187629286ee8aff14ec88588f51abe1bec2bf891085ef1f8417b4593834e232c938864701010bc63fa8533209d0aee178879b0ab60aec5e28bb10c8a382c0bf88c711be1aca15dc79b0ab64d9c15d8ba3176e19140bf85930b9309345d542bb85762bf42e492eb123d17262ad879b0c8a05fc264c24d16090aee1c9936706d6148c3cd855b1c1622fc463910b11be0aec5e58d5908d22ef41f6817f049a2efa15dc7270c56132436793670a461e6c1dc855b0c8a05fc29d824d1f52158423284cd180a1f1c6af865b0df60aea007c61d001d0bc61788bb11c16231c46f85c90d6709345ff45c987720ccc14442f1a79a0bc41b585230f36156c57f8bdb1ab245142348bcf07da05fc2678bd085e34f34291879b0ab60bc457d8bb70a7a1724922856308d22ea45d583ed099e05fa2e4c39106d63e92178c3910fa6172418482f10992451436784cd1c1622fc8858d5f0df61e1c359878485e3148c5888e0b09921c9c46086cf0c5621844488283174249b41788b6e8b930e441b585230f360ee42ad92b32606172431588bf1182231c367910b10c2224446f89070a7a1f1c6af92450ac6196c37d84cd08ca0aee30a86b905761e1a483d2b30c562c441788b6f25262e84199920518090bc61788b2117410bc6588836b0f36156c1018cd30a6a37a404d80ad044206a41788021119605fc1f88fa908d22fe2465c5351bd222661fc84968fa72ee444c8bc507220dac291879b0ab6241c18486731746185429e8e0b1f6e22fc26484cd22161b3c3c588fb11961f4c0bf490786d64c0c45f910b120e0ccc465490791f62f2a465c5230f36156c5e58afd171a23ec6ad817f08d2228e1f68bbc91334f345e242b5851a0db4460889911460ad244cc78f117e2304459911526c91eee44c88c0854f0a9c46046178c2e101e3dd840711591eee200840d081e3d1230bcf431e9d032603a813e80c7018c30b80c88f5f122426984a8889b153c3d74115a71a113408a87ba8d07232c0764305870a449418246698c564b8a139d1eb239d084e3348448831f0ecc3f08db3031e0b2c1a2868304e6084c07646838fc21b847c4418f8b2a1a0c0c741a18c7e19440d0426d86c209b4183404d871614dc8de804c86ab0dac2d0406986aa01a2107c20f275924161d7945292070c444b34901a2d24c0247fc48909a6189a428c3a310a123f63878bd691f30ddc1ba8b5691ef198446b48f386e20ddc5ad44a18912128245ac489116a25d2478c397123640ca477c6d3091246b20a3c385028d23a620e846291c32e943878bac91bb2d743878b6491b72f643878c0c91b3061c5b948d797661c045d648d596d61c045b248cf983e1c0460648cb875607341928167286d222e2a2814d0f22222c977412b8dba04aa464c18516dd22e62959102916f3c245ca41eb87260c2c14681eb0ab922c637d8fee80df1c0c03748ada15643242048f508ea72f7c0838bba8c7b2d649fa8af48b6b4c7c60143138fd6494a169c5b5062506f618f829302a218f43a9820f037a1b8c16944438f220e8482988bb0e0e1c2c221460d863e1832455c2e102d922a60b387828c7b05443a9831f0c7922961c0893e913b000c262c097042a13144a2412982520632115c22b23c122561da81510702446c17c93272672179407680030d8218f611593708423084449f4443903a18f216bc293063a110c16b92e6908f2f548778b228c2f185c423458791f631649f98c6a87c31c0482943bf86d60e5c29e883d07c20efc460910b222a161c6af483588ce15920b5c83502d522363fc904e9117121c45b4889891a4b5a442cdfd0319220e1db819290ff0e5c813487d872e324243dc36719ad1c8e3d4802a827b1ba4a098f13065204f435687230f0521e66b4931f1a290bce29b82f28f6711b43d9874890ef04ec86248758646425a432cb9d09ba2e5209ac13b026a087a42ecbf909b6301242dc55b23c521461d08b72906f3fb441b8bf4908b2eac26e8bb28157421c055420d870e083241fc153192d076e29d81da8faf482c3eb424d899e0932287c3a50a1d0cce09c83329077107c4b14231875608c210cc37304311aae1b386aa83b714840ed41ed86ee07b20fdc37303f520e61c9839518c120de26e8bec906b441c420435f8a460dac1af47b5870a048c3da45678726159a413c393204d20961878841220e15761b38966898f14f42ae43c98a460f2217bc2f7032906fe263885c809b06fc028804d0931131e02184c69047153c59547d7a11a02020cfc7d7033d2086330897290372d3c58e921916a5206631185dd0d3a) (ReplayFast.packedGroup 6 0x156c21b817f0a660a42078c525074203c41528533052235ac829866105de1c045cd913718310bbe1998cc6854b0e8429e852502ea0a946b590530ac21984380870f122a2f941bc8c1b183218345ea40f1874214f429280f10a66122c148c55b197e22348c940f18a4a05d414880f1054b133c58290df17fd078609c81e1054a2e8429982ef183a2c4421dc46d166a4a4a177cb1108ba06f43159124854b14cc09c852507420a941778d6b0cc22e6a177c865209e1fe45c842a5874214f4292848b0a660bbc21d904f0ff22c020f0c13903c22e840f08c23183a4bec58841e18272149429e82a5088615fc0f090ef173515fe66090df163d110e1d0853d0a4a110c245d2871ad61984585444385de0f861f6847c85df149486f8098854b2c3c29290df183501ce0ab82a5000601cc1f0844317420a145f542a58aae054417782a488870e843c8868b0a4a052c0ba844306ee122c8fb8d6b20a6016c48a86630cca1c1c2d6448b8ab6133c5ca82852325110e5f48285173d0f862ab815702a2085c15281750a760f843228437899e30121f0c15102ae155c10b82a502ea0a4407883e1197d03c61d0879104060dcc292814b23ee35ac829805b1226245448f86630e1e18d44598861033a110c078815a87c3156c2669193099e15fc1948803160a184c91a878a852305d429d8cc307c101ce2ab81570006054409c82a50c3a1cfc03988651742149429e9053253a1bec1488377093e32a443b8cb0852332d443b8cae80e7000c30e81510aae055c09c82a500e6308c588809fa5ea3012039c20306e61cfc252852502961e4429e83a10c6e35ac829929d0ac24a1c33186fd12262454459886102ba056c04f8073103a0a4421b904b0916127c587461d8c3a04e45d083ed10ba2c445fc929308d22cd2322d2871621187609c861d173a14f431b9287161918de1f688368c3b05440ab855702720a9432283ed0c3a2e7c5c78377074214f43c8868b0a4a052c2bf8d6b20a6158402d86630cca1c2448a85ada22a06743d185ad0c6d18761f686450a7a18742bf928715fd18762ab853d07da080c1b983a10f2214940a5857f1ad6414c2b0865b122649c444b88b301764c522bfc2871eb50f869438b0e877f135c1f0438f89ae2eb212bc8fb174908365d584cf1759082626b8b6480c7027c03141ed89b620d20cdc3090ab9039618e838e8157133c5b1406384a6095c0cd806280e7052c07888b30f221e3c611400381562e8c0558afb015601cc00180e506662ecc26b879303da023c7778bb11a9a0c3c10641ed8772156c299865705de0c12072c3b90b122e2c5d98bb7072e409c46388df0ed22eaa001c0ab00e607b40728209066614ec777800306d608b624f8baa841b08345d240038f7a000a104c0e507721622072c0e506662edc26b83970e0220f46c8852119ed0396104822d077e03945db42099932148c10440e5872e0d9c07285318a462ed21dfcc330afe30d2116c52504121e045db420999320efc64d41ed80e62ecc055c1ed01562bf20f6c073015607b410481e500e602ac0f683b9045a08265e3839304120ccc29d84d70c3a2d6a0f6c0ab072601cc329833303da197c298891f105e382c5e4465f9a521c9c7d4862b08ca4f3a0f6c53b072607b426b861d207a30fa0f6c53b1a5230f470581ed1a35194e03980ab1dde2f1c1dc8c9d20e6231c46f86530a6200a432f82888a6314ec26b85311791197e1f68d308ca72f245e5857f8a460efa104cb5b04122e321ecc7930ed90d7e3808d9081570d7c05581e51ddd0a96299838527460a9498780a90382010c8e5435f81563bbc1dc822d85ce0a22055ceef00e602ac1c9822d066604e429d8d1d161a2c3c29183bf06be2c44187874315fd08b605586db1dde01cc1c98b0d161e148c072c3b90ab60f0417b88c702fe237c82f40ab80e63bbc055857f07260ccc29d81390ca6000e199813907060ee40a8855b09ea32fc60f8c23076a023c0e1881305f21a040018743045a22547c1830903ee35040728f62815715fc1c983d90ab605fc29d80ab0ca7148c1b591ff1f6e3f8426b808f184102ae2ad817f0a760ee465f80ab0b13023c14440ab8156455c6c6457f8afe0ccc09c83b90ab61ef4406828f19a6043c27a8cbf034e4514337873710e2307a2bfc5570ab60f640bf83b90f7a20340a8853509ea32fc77991450a3a162424383ad063a15fc45f8913104e09346624589983e2e7c4128bd887b30ee417bc13319a6069c14493850d42232a0dec20303f502ae1b5887a80e701cc0de80ab174644dc57d846d0772156c5c582f706ce2edc6ac82f18a422eaa055c1bd01560bc489b8afc85e302ac0de8f25037a02ac03991371796437c15dc521177d02ae0de80730772156c17b80ab16222be429e858881570aec0558bca85770ee437482bb05e214ec01442f1870a512c1c987c917420d9c8ff852118090aee37483850f62512431587c91742209c46388df07da217489941bd80e606f457d8b0f0726148c705914d118e2be446f84c9066506f6039846d05762ed45d18337176e0bc45c58333037a1f2c7d442f187720cdc5db8523229a10e416a83910a760c245d2838f00510aee236839305762f24291914d1f520ccc5c642bb85760ccc09c839308da3ea42ab853b19560f642b18369123e2db44178535051e))) (q (ReplayFast.packedGroup 6 0x11e41f68dcf0cfa05b212bc3b7171103c608283b70352095c09c8b8917062dc40788af684af323458e90df1925016e00c80690006016c15240a98ffa2e1a02dc1390ffa01a400180a503522b6c0548b1b18ae324464783750a7a25cc02d92870cb618ac12b8c288153000c3fe80a502722dc45c38b7d01522e22152cfb302722dc41528b8705df2e0c56d87b315ed0a965be852115b61e4c29a814f0a9e147415283a11042364464586fb0e0631a426090c4854b0bcc5c44093812600aa145cb7b09b62df212bc4790a9e14d4a03422d870a13b2106c3db22b907862908820836f148c2908d888353148c2908c7682ff0f9c225413d88da1aa208ec4db0239023e1b585231a1101a65d1801900d2000c0478b73014a2edc194813d175a4fe45d283a50526126c48985c8827b02945db8803027a2ed429f89c70d162bec09c8b8b0bae0fb42348ba8811f04145b9853f0502023a088cd6b270e4af2034c0030032156c0c6806917662dcc0888b21171504463fe8bb50a7e0dd411640699f6601a45d9811102720ccc147838f0a7614c40808561122a01845da84a1175504465b981038a7e023e57d8bb1171610e45da40699766156c0c6814f16e614fc2998793108a2eac03f891322160bd43868bb70e062e9418d80690a1d011681290c4803338a4001c0191746040c0018019008a023c1bc8105176a2bec5db8bb10a4614f4236818316b24bec2b18b8b12262454199910b0c1a095a02fcc35186230ac02f8c32820b14cc44640458032000c0818281008a023e047837902a22bec5db8bb1176614f4236818316b2149494185631716244c48a81390666442c43080ab10820cc45d2815b02ba155c149831b0202026c7e49047176a00242e7408f97622ecc57d846d0ab20d740c18bb516b21efc5d54003820a029408280190006023c66c41058032041408140a986ea02a2082c55b0ffa04140bf853b03060a141068afb16b24a1c5c5410583060a141f687dd16b22bec5db90911715040e00c8003174d018e292806280330064001810305022eea081c019036e040c2ac8003177602941ae810482070064001810303c206a41998111166642941df8b30822306a4199811117960e8414590df0a4a2d6a145cd27054a30ea088c33305160442152c5250155078600c81e1036e2f2c57e853d178a2e3418c8b5a83c3040c00c8003036e0784145c7fd1775078657e855b17962e345ad81110a7a05fc31b9286836f006400181a983062eea088cbc717962f2426b87010b15040e00c80031776040c08890f315fa2f2c5e281971791044600180191776040c0db8183002a06a41f781108353006408181a900062eec0db87f906fe21243158bcb0c422f12088c1110a4a30da0dbc01900062eec0818183020906a62338469165d044668b8b2d21be3442082cafd178a2e345e492fb16b5040e00c8003050e2eea039c9150499018e236884c8033006414081e0803301cc04781e106f2060c00c87e707a2018c5858b0f15ea2be43a4878f11f2052c101896d12de25c444988670cee50540d48101208e0b2457f828b073222ea031c1e100e600643f3808f008a060c2ad8063173e2db460f8c1b252611b44309283122a14ec2b2817f09c2025e1f68bf680c7025c0db886509ba0bbc680401983c20c9c03982f90cb607840478045030615640b7801906ba0a945868b0b161e2bd457c8aff160a1d2431982030732454436989650222040c082889700c50a9603981e1011e01141bc911b05f219ec0c18019054a18dc2ac835d036f06dc5cf8b6d0876306a0dbc097036e0bdc36987bf188e11b45cd42f7972a0bbe97d8bfe836f2d5c3d98b68812f30645ce92fb16d5006617c867b06f21e540a882930a1e077c6288097042a251400c8fba808b0de42ac83b50f2a0edc9d487ed278e0be4127867b098a183c21881b70b061f7c9f3804506750a962f283b502a222720f0c0730ab606541da858902721d0c669828f021e32cc10f40ff817612b2055c4d706bd02a629e849e80e701cc001816f22ca02ac054818315ea14f429987fd111a2da45b590ef08da25ec46f91c316c5030e29084c6815702a42ad8b5f16022fac29b82e717ca0c1431587c8815302ac5af8b0117d22fac291819717ca02a45f380c3077e05d2061c13905ed02a65f48523018634bc1d080a88187504c0998cd303c102a66b5865b0a6a334c1c181510aae11e41528d45052e008408780c302da05f40bb80ff0a320d8411984490d7220ec05442a5834e35120f0c5530b2502ae0f09163030602aa148c74915f102ae57a8b6d015604e45ab80f1050e2da2078c6330f9102ae5b683a1065205d41488b69100602ac07842918a46437c57a42098a42437a078c55b189235ac6c8865b0df6351406b80c30f121e0c07884f283c3458c29e81e10272060c5ab8b6b16da0dd424f8b6283c3060c5b58b6d11aa08242c5411d88d2157a078c61308f21b8c35b80130d7101ce001807303c203c414882a5070a04741998b0701ea332c42481fb840618ac0fd411d83c20a448fb891510c204749498b10823b07841488b11183a14cc3c9855702a211b45f58ba1074e173c08e809b1f1e4e2c42942a582ea14948fb891510c244541528c2317420ddc78294150f461e9404d81010d9e18ac8c142a598464a4c3a48b508523) (q (ReplayFast.packedGroup 6 0x3160a091f10cb603145c38b7f024f0a945be40c5814a049c0628b9b07c62be2062c3710f1e0e7c29f814d014a0ea4101819f0c661d240a4896512da225c372944f1056094c06281cb0d290c165d88b73176a2e945d68b8b03af24043a4419f9812075c5ea4127873e2e7c6068bd904060db40938e4d03ad05868f8865b014a0ea47d9837d02c200dc182835c82c3053c33d8555006e1e5417d85350f52067c807821502c205b2182c0e1060a10c421b85b718320f8c5c2443b96da307c0d28c0286bb01a45c68afd06ba2dd221bcb9f06ba2e1a218cb0f0b6e2c32203c4790cea215477a93d50e2e04ba1e8c03715f90efe19288a886af047c1ab422f8a7608ba1d3c90903250e6610681c0871f007c333435f8406513a1aec1fd01820e7c13941d7829a075a1adcc1911fe2ffa1abc30106060d140ea82ca825712240954341854a16dc600433b96d230640d28bfe86630cc460d4337978a0cdc5e44331854a2ffa193c3650b410c7e5ef82a517d10c165d68bb50b6e2eca0dcd1d50372034208ec52102390ace1b782b284b70c9412d42f7899a101a17ac365120504d61d6813485e7491c1ab42e5906e1c92169c7191111006615080188557054433842a98a4e1f1201ec03d05a5076e15582a903b50b5e16b8d5685c322fc84241b9837222fa16bc2a51ac10b3630f866b114224f215ec38b09d90abe8c89240854b207c12642919e622152138c6dd19d1034e24b80d284df1ea424b425b87661c849cd42578d9e0aac33486f8841b11e413741d7851a0d0498041cf8fae40fa0dcd10f221606e47f841c7806e051425b41a5a63e218448a84dd0a06189a0ccc8fb220e10b20cbc5c1104505ee315809b041900761ba801c82e70e8c05540d58ab6066202dc37328823f3201bc0370ab6016c0c940cf8a9e071a01bc2a10032242401b40458a1a113a01bc2a10032069465382a10032011401b817305260ec40a8838303ae461c1574037808a0cac1508019032e033c11e803702f5033e02282a10032065c01b853507060ec40a886eb0dc6033c30c86070002410c2ab8296819f011437581a5054200640cb8cd30762073c06780d504b60b8401c8c54839f1b8c01b81cf0f1217ac39e41cfa6d21b8c3758cd3006e156c279825707060ec40a8835b01da1e648c38c55057a073a12bc55b07de13ca0d2c045054200642ad81a504ae50ec364819502ee334c3c6425784ae060c0eb86e9101d095e18f829302a20ec40ca8379230e0abc16690f5218506961508019270201141e9832b054200642ad8195006e203c374823d02f732cc9624125899e13545f6410fa32a23f46104045808a0a8413e8018808b0a8400c80db024a0a8400c8045032e12942ad84f5197e4b14779936905ae14d41c1810f02be05ec14b81331029043e1c1816d021e32ca0cbc2a1003205ce2ad827b032904ce0a8912e824b0a8400c855b07a64b1a02dc2a104f60062022c2a1003209ec15080190ab600a40ca8037876204cc66981a526d212b200cc019050e000c0348045003200dc0b983290ab622140cb805b074a0a4c092405b832e09c48878913049a016a0cbcb8315ee2e1c0cb8b8882e702942ad937d0a761294442817304e2443c489824d054a330c5ff83e3160905ce2ad88850a762e0c57b8b8708720a045b8403780320114034800305e600dc143831b074a05ca10bc59b0e6505ce14982f5024b0494489824d17fe2c149fa8c04824b443c24d9309162100de00c80a50006011400c82f30b5e01a418d829306f214ec1728913122a443c12b82f7073e0a4498481732616085c4c18b0f15ea049401b42f7970e3f245aa42e58a76129415282f705c90a962b085650a460c12148c913122a443c88a930916160a44587425786360a4c1bc853b094a32fc1528913122a443c0308257073e4c240b98b0d161e0d3c582811f09424314080861085e7000c034804500320bcc193833112260cea02dc05b16f90cee3fe82a48663443c88582710b0e2e22193c2f504e2443c489824d00b50c1660d846d161d0bde7f0846d1a390bd65c18b8515ee2e2423684d721a24f72179c019014a0bca094c55b02510bce00c804500d2000c2ad818d0b5e095c138910f12260a92172c53b1e1e158c2918c1e854b093429d84a5197e15842918c0284e34c040fe8afe84af14ec5c18b8515ee2e1c23684d70a4610e42b28b71122a0a3c03088ef16f908a63ca85550a3906de2908b7c80b72f449fc8c04808b000c138804500b506a64ac8c20808b00640348003050e0112082c4790a9e373c1fb8099825e37a2022c105035201141f080990a4614840db93f51b19026609e8098808b04140228521069e0fb415240458352156c0c681050a6a4b6c09c839f0a7e23942b082291226047c1f6910b0002206c0228af91622080c1ba82e5108d041608281a90c6e095c29083ed054a2d145a58b47167a19842338454854b14fc7cb910f12261594234846d1ac9095e08287930ab6063429a92db03520e7c29f88e50452158408f8913008a442c588921920a6211c3818b4c835315441ae83b7027214fc0d4852307da20dc4728561122a445457c87491fca2d143698b4c83530fb441b8cab11ca2c3a078c62901d9016e00c80690006016c078855b031a06a41f6828a835314d412b810503520de44b9865b0a9e) (ReplayFast.packedGroup 6 0x156c5f4919305ce0062054c0a9017a01a458080c501c20fb438940c5801a000c06280bc820b352458640bd801a060c00680bd05ce2c3a05ec0690a7a00340018b01064e2c2a054c183001901a60068003003a02a405e806916dd02f600e80a916de308c0068003180a06940838c21017a159c5f540bd8a6600748799149174218ac0de8b1080e701cc98f40a9801a000c0548371003a30148908971030620bc8398bea81530034001801d01522c446118c0507260d94173852120e63074463846d079e237c2b28111045d02a60ab816f003a4592034d3fd180900665f281e117bd00360348b731f66053c05e83a1015214d400c80e10a4601a400683ed020a0a2c30040d596ea2df41f6828b03b9006605480690032040a054c00d00d202a471440bd80d204e204bc20d270901a67d980bd001a035409e8097175601a4345805f01c22ed4890844d12c9025e00680bd01aa04f41d18535029e14fc0fe887312f61f1c32d8019012e052407081058a9e180c67f810482db0fb45f6414981823c2c37d81fd10e625ec25288fb1806148c10d88e517be133465f812510ea2f4204bc1fd221e244c43691150a7e093408e80e1012e4484451413d803a2edc00e81fd221e244c602853f003a093403f80e102230fb442e40d5817a003404880d5160e0e8c1a783e10221035601b8b0515fa0a9458740bd81aa00360068b83001a02f409c8b73036e437a09cc01d171102f657b800d806e04f40068bb080bf0e8c3c8853f029a148426784891b224af46b5904b0e1602f4166400d829204f409c817b066606340ba853f003a067c02f853f00d20e8c29883cf174e0df429a814f08da158c489910f1fe224644158df30cba196c3b380bd017600742a783ed1f620fe400087dd08e61ea428e888b092e22bc0b68833108649e49ca862b001a1a6c85c81b51ec506360bd855b032e06320cfc3191715065e2ad80e1032600560a785330f26153c1f683f707f214743d4802302d2005424b8197272905ee0a48139027a01a40bd8bab054a2ed20bdc2f1094a11b41d180690a7e158c6bc83cf12261bec47088d7174e443c1d283230ff20d5c7f84149811a04f609c813d27ea05242908bfe829304e409e88e503fa4fd4887891310b61acc1f68c08827b04f400e8c1c827b04e409e8521003a301209ccafb012204e4585853f223e25ec46f81490a422c1c1f6847d106a2cf20a4c82107c22c1a09cc139012104ee1b88523037104e6585853f223e25ec46f84c881230074588408d976e007600e81c32702000a00ec149038602349e6801c80c74e045d8401d838604e40bd81c7033e148c046806304a600a4048865b04ae00745ff86dd0b96291c5ea839302764b145d8401d8a4611b400e42578a462e5436e85cb148e2e3c1c9813b258a2e2a129c53b054a2e5421c8bfe838f067c09c81c3011a13940bd852300c6156c57c8b0b05aa4534185839315fe490457d419f84a6070c04684e51836070c04684e502f60d940318c03038e00a40cf9073118e237c1f681ed17ed071e0e1808d09ca32dc601817b027214d4236855906ca053c3ca84a50a76133c0e38fa7176a0e445ec825b0a3a075e14d8299092504e60e181390542075a129c08d0386139458742218fd2101a0bdc17b0a6a02340e180910f6e0ed42ac814f0542018c3ca83ed04523d6c3d4848d02422c045f285350cb611b42b29069123218ac42780ff272a116c42183e902da12b41a391a483b710e45c8417b80c6070c014808d09ca05ec29d82a1279a0b5c0eb81db054a10e465841db80c602342728be883af14d40a78229076a1e541c3828f016e03dc24988430d963f1c9ca417b96760a9459c407390c201ca030c52108da0d9429d84cf049a12248ff8d4d122a0ce40ed889100c2095c971822102f61272046c0630ab606540e1808d00c614e49c0816183ca0a2207fc09b016602b407f80e8825314845b1408d811a05841a08332811b05840e1808d02524e045d9412980c62f9c2918393078e291a046c161244625c4417808d06220f0a046c161244605242db80e112ca070c1b8878f0542018c2ad8b9127020fb40468129114e13ec19784251d21070e0318e28833f4e045da416182c205240318be9183e0c441e188c310520ed42ad819f01c20fb40e18c03106e22c20cfc06317d2307c18883c3118e237c65b905e82c32e1c60f806317d21e7429f88c711be15ec601414980c631ba094cba706be2f32093c2dd03b1018e13d80630b6204a4031c28100c5040e0938b74818b0a945824063818a060c052806302062ec45ac8b8b25f62bea081c0c50006018c0a480c50006018c081803711e61e3c62486330e92080c4b281611d6e11b421c801d0a0e14ec32d944f16ca47ec3988b5c82c32bd49fe8b04820700dc47980a517362da4585814b04061e3c0528c4725261b5442f8c19289e1fb49ec8bd480c7031400180a518362e7c5da8b6d161e052c101836d00c60c6494980bb0a0a14ec42f8945181a513c09d8bd8818b03143f680a5033e0584081419f970e0bbc5b84161806e05840cf8bc507c62bf20cfc53f06e2067c1f18b0d0397127c582419f98322c2c911916903f9058660d8b0f196e04f20a4cb5727fa2e52062c1610752093c2d1937f076e1cfc01b80a5060a03145c68bc916ea2f145e081d71771))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e1410d8006301a085c00317a504160018c168207000c60840ff80062d9a06ac003182903360018c12818b000c5f840c3800611ba05ec003161102ae27591be81530e5c086407b8e5a01ea048c52f0fee15e2047c7970f3203b2046c61705ee02344568405216902362088c7480ff000c2c240738a4e453202fc39100bd01a62a4851c80c3150c0a6878f0a4e22d202fc371077a34fc28082b4806f0e5c81940118006004200ec30d113d00661c98ddf261100562a1829e801b1fec706400380e631bc001800d006e018400a8019003a2f24291805f177609e45c68d5b08d22ef448483ed177e2dd404780e080bf006413f8002803b006400a8061000601fc034805f003a05d40468909006e0352046c3b9067d007600c8003011a242400a801c811b018403f80690276017e030839700321a2c00a800d000609145cf9027118e237c046846917ee24241f68b8701c2017c601408d802a018429e8cb70ac501a600c800304fe003400a806902ea023423483ed17b90236046852300c214f42b18915222a44845ef40698032000c13f8068811b006400a800304fe2fa203fc00304f2006600a8061006e01fc1cb80a9012200644609115011a306c8908bfe815300dc19b4091801a0ccc00a809108da0cc2048c07f002a018404683c9183502360308397002a14f40068cb7079d01fe00680610a7a005403f807317d2076c5f2407f800609dc1998069802a01a200ec03702062e1a00ac0610a7a00dc0068003003a023413a8015012237b405588bf2216457c08780e1006e02ac46388df015211a403f40a98a7a158c054852106ce2f440b58c008123018429e808d072e00dc001800d04ea006446388df0122158c23680c50d6602661f680e0812300dc0468061072e000c13a8019117e00541dc838b0a6e1e4c3c8814f0ab614042908bbf17a20d940cc828d01c222cc2a782010a3a15bc3f14015801a00dc030808d000609d404c8ded0156024423488c711be22fc88583b900fe03843768015178d01fe29e863700fe05b200ac24d002902ae1cb9027173a502c5c64091800609d40468061006e024404c8ded006e000c13a8061011a0e5c1dc8019019a231c29088df002a159431b80e08033409c00c83c081232e3415d8d5a811b023413e8002811b000c0488003001a14dc3c980610a7a053c2368099011a0ec40c180ab01c22f7c29085631232213c07f92c507da1b1424c40ab979a0e743878d790a422f7a054cb9d171e21940618b94813301cc0018e29015212947148099000614dc3c9814f039a0c941d58265258a14740988f31286e124a04cc003003a156c408926503260264054c10b01c102662ad8193000614dc3c9814f094a09947c792c4812309ec5f24061800600740488b8900c2242460e4061813200740308c230a4602445c48037000602a4199817517420b5408586728153003400e80611846000c29d84390151018600e809117120b9c00e800d013200dc60e806101c202ac33981111a9902ae03080e1003a000c048810b17110186006801d183a000c13a8ba1013200dc5e58061180902a613a8ba081330074259809182de02362ad819300e709ec0014069806e0c7c5dd401986ca2e32006c00304f600745888b01072e0034587852300d20ccc57c914d00322c2a006c01d001a2c44580839700d20ccc5838af91bda2c2c81388c711be2c140f683ed160501a65808b05003a2c441e8839706ca0262006c00d003a2c4458683d1161e14f41b881ca801b00341e8401597be3524600400d802a00643fe800c8033000c33c814f160e153c9c280d900d100360068090802b0a840488019030601cc00a8b0680e72c145868af70a4205ca00cc091054214dc0a7801d0ab6204493292630b8200344118b06801b04145804003817a023400c800d000601cc0548b5917564ff43fe8bb4815302f400c801d01520ccc0558bb680e701cc05ec019175600340c185210032003400e8bb7011a000c5d382e704e22ed204cc5210a7a1d52046c08d0a7a006404c80a9024a02f4199412597162ec418c8b58817b0264039c019001a000c5ac8073175502ae5c58b590f022e9a054c01915f502660468019001a2ec40c18019001a2bec2368003174e0bc4066408d8032023204bc55702a20fe4034c5350c061ea41fb851d092e123404c401980320a1c0544019812e02f4054801900d2003400180ab0a4a437c5ff93fd00e6306c1998533229207ec5cd40ab96d208245b14097817a02a400c8069074200340018125012e02ac19987fd08760f1c9fe8c47172902ae29280ab00e6300204bcb6316d6148468080ab03ba35ac1998b650876196c04b4125817a0064034800d00060cec86f8525025104762da8b6c817b02a400c8069001a000c57a836f214a0a8420c8b0502b64ff442f8b0f221643bc3fe8b0a815331bc00cc00d030602a4034853d001a000c00c8523017a038408e87a119d211a436e816c823b2f7c0ee83ed1eb502f60068003003216dc15280690a4630045ef819917a2479c8a28ce90df6133409286cf07bd006600680a900d214f4001801901c202f41b285a120e6231c46f83ed018a0b9c601811d17ed03165ff811d17e502f65f48bdf05ce148486f8be48033129400680690a7a000c00c83650b4241cc46388df049a2ffc1738c028033) (q (ReplayFast.packedGroup 6 0x152c03d820b0a5a1a1c27892d10e52202406742ef818a0c4c5fa90451182218488a92130be621e215bc4770eb102c613a80b0853301545fc40b180aa32f4037d2c5086613c202ac0b116f60adc581806f05320e5c062852b220601543268c9480ab02c414c806f16060e5c295910318a601544848cba81630a6405842b785e22d8214cc29900df01bc5fb4299818a0adc5b080b70532334c35f4299818a0adc5b0818506d60a6458180551a22318c13c8545053e336a15bc283056e2f3c1778bf5053201541cb824b17890bbe06282e5887a45b215bc283053201545e282b3863a16ca14cc29906ca2c0c02a8bf316f609e42a2829f17510a660378bf7018a46c4172406f80de0da41598b6080df0a6406282b316c20adc5fa806f01bb3db4242864b0a221fec06e852f0a920e62037c055018a2cfc638854500de0a7c5e78cef00b222fca0583d517890ade02a80f117e50ace02a80c5001a2fca14cc0c5030a2d84062852f00aa11dc38d820106422cfc6778cbb274e3592129c4770396113c0e392d08403195c1c4844f089202d4129408b96c2310c1e082991181015602a8b6101161674460886104020acc58c8c53259631b2159c0c50e360acc29487631726028c58142b386d22cf465c82b719d508065b0859d118203141008299885e2fda100c0c50cae080405a8ee28403031473185770cae0e2429682530891022e1b483970ea2031202ac0c505de022c02a80b185ee2e4a02ac2f1018a022c6298397204e230444888bf112e442c1b3868b018a053c29680010f7a0ee42a4847700d202c462d80550176008c15940b18716053c00080230e76112c315809b016602b4113820105322f3c47d80b100510a661d583610e6a0a641fd82b485ef0e5c17580c485df2fdc06888bf018a0bbc178c18501890bbe02c8b7a85d7160481342e7a4a24b2a172c18516c1020e04180c485bb062418a42d78a5222f2128c7fd05d503c632587f5233209443fe80f10d7212140ca40f18c0a182412887f501ba4e8c370834701e10b5607f8111020e04f2128c7f501ba1b84373825085a71fac8df42cd88920b268bb8fe6857b0c2480442bb872a0dac1dc80290a862c0c8898015078202ec5d488bf0a9211dc02c84630d0e2fe2137c78f0bf106c636781010361092e29583690782291c46086cf10c2243c62f401d820602f406a80110ffa049408883650216092c07f82bd1bda0414066842d117e00741d3815a84971ff47cd4191837e07fa0c6c591246101a6296806882c7025c01440cba426402a04bc051012e092a028c17b0496060c05e805100061e5438f855302a2050c260874a80a3014412584990a6e1e4c2a980b18f522262028c17b0496060c05e8163069a0ed41fb80510162021c001877105a60ad437c40b187da058c1a981bd0322092c2a9853508f209bc33e40518162058c1d883ad025a02f40de819107da49e40ff824b02f60d341da83f700a2046404b818300060a2416980cb0c820d8c12440b182c60ec41fb80bd07da0ed41a6817b0496060c0c68087000610fc16980b10511063630a817a82c70fb4062824b07fe00040c680530576012c0b1844a8577054422c903b02c646720c6c1bd265e092c256816307da0004155417b87da092c0c181bd059a0cbc29a81a5017a054427d82e51d2639dc246817b0a3e4e040b0807e82f705ec0c6847905920aea166c24b030602f40de896909f60b9440b817b08f2063432582bb804636020c6c80d031a1922125c24b057604f49fe80fe85930fdc09742bb837a0442125c0ff032a092c05e8285036d092e0b682bb01aa1a2c0a887930a6639dc24381bd017a021c088813d0a524b2c083886311da06543fc80cd04960fb417242bb81aa040c3fe8194856b194422f42b3839e3602153c36919ce41ca152c39304060a9c2ae428d82224ff409e428ba1160a2c84f869321350a2e845828b0d224262145c68f211509ce32a83e508a509c63f5824e84cb2fa45dd86dd17bd096e1fc83f109ed095e2398c8484a743ec88e9448849b0e5c819897922ce134c2a084890e0212a20d8c7950362321c452421986160a341598529043210b2117c48f0231086e3f982fa82f314bc0bc420d82de1112104c7eb05f1020e5fc808317e908162778481012107f61ca87cd261507ee187870323f107b61ba936c83c306dc05e41bd802202f20b5c27b050e06f40db816a837b09ec46c827b037a2ed490681130ffe05bc140828704f646fc0c481db1a3e50b48cd841b0d7d076e23b854903b5077602c885e83b71f5c23141bd850209ec0de8b8a839711dc29694351dc506f60c381890a920f4c0de863305020a1c13d852d237e11dc0e580471dc63c542248dcf003e11cc20d8932839746fc3cd81cb233646e4968841b0d45072e04d8ecf16b1071e00f89328387163487e41bd850e09ec5d841b9873e03041399308836f0f4c04341b586b2002416441a5824a033405e8311002204420cfc793070a24fc1d6854d02a2145c0fa852f0526166c2ca86250e6635fc7c7831d0601065e060839f24da4ad48e74003800616620c6c003040905ee0018d4682b3000c0ac40878006021a0b9c003170105b60018b9882d7000c593415b80062eba0a4c00308e104f60018bfc8277000c6c1413980063612094c0031b0d04960018be28223) (ReplayFast.packedGroup 6 0xaec4b88c05026606a2041cb11020a06245b7837301460b2c611920d030e18ac5c491a90e56020a165c2030e99041e58881050a9206245b7852d25f6308c190920d0dbe1ffc31f8c2105960ad40918fc51796045c0838e2e859711dc1f785e1057608b486c40bf981e07445c48543020a06245b7841504ee308c5888b89020a2edc05f8f9683a3061c082404d86421fdc37881f5064646fc0c591a7071601343b982cb03a206468d384ef0eee0642191c3210de203c41444321a41a061c089818904f60c82083cc05020e2dba190c6f10fee14cc07884e7060a076a03ec07d2046019218fc8d30291030e7e5895301850ba603282e924cd0c6687c90e10d22440218ac52d0836221a189c52d08fe1ab435281cb1f62094a186cd1f1f610c2e8c6801f0dad025604a844e860b50b435143018ffa035217dc2bb045a1a6a148c62d09720a4411442598fca398a0b8c62b0d5a05c412c8cd085ef1a848dc42f1845a4322177cfc505690b8e1ff85fc82930ffc0a442dd87fe3f62061c3ff01850106204804085a7102c02042c789be010215dc46b00810ade20280408547100c020429b881e010214cc4d900810a16268804084db104c020426b88220102121c40d008108b62fb8040833f067c0de40dd801a0372065c0cb0f6908ae2618774816302c40de41b5869606d20bcc1790379051e0a381bc83eb07d40de4221875609b210fc5df0b49086e04782e284171004020407b80f6025c441419981e21f84043405f807604440b6813d02161b7402f417b8e32132a0b0c15300d10576293879f094504ce402854709d60f2a097c56d08e5049e2f0811588e60ff2046c08d086a0102075c0d900d6124401540d9839e0a8c81f40cb8a5e06f2062c647025e023c67f40b1870a03aa01dc10b0616044200ec79b0d1600741d6803b0042005c09b821e8077192c1c5930f01e214dc0a881bd0f2600ec2a987a91f8a125c92786f4807703c40de838b261e00ec94b879b0d16007429c927f07164c3c1d6853702a21e4c09980b1030214747e2849301ee03f424c828f06c20c1c13580948163144c058849702be255a058c64b0a6e4e34228848300450146058815b12120494058815b04ea05b40de81110a6e05443c980c5020a0e5c43f88bf00a2155c06d92c52216038428e8541033203ec3e3810b0926196c09b859708c611d41fe40c581624e040ad40b1816209140b040b1824a06f4088853901e204140668d4902f60382055c3831155022e26980558a560ddc3698975091225ac4b788ed10ce12740ae83db0bd9010602a8bdd018a061c020408386e6028c93691a909fa3824447404181062ef40458b6100824c7c5f640838082031404187ff01162d845f68b031cc64b2c5c9408396f6020c0458b6100822fb458192cb172609dc5d493f5050a2fca041cb7b01060ca4062808b16c201045fb8f0501365054080837917f22fb4581852d0a96074c7d6871d25962e4c11586ff0f9e090c228408381162d840208bf7282a04041bc80c501062f3c149831b07ae18440e98bf881072fd40458b6117ee0ddc04190db23d22fb2041cbf501162d840208bf71e0a026c0628bf917da2c0c0e98f9f25960ae42f28b9317de1ca437f8ee28083031406c80ab177a0314041852f0226217c8858861111a2fd45fc92e900821c0c5e7408381062fdc0458b6106ee2fd4434897112ea2fb2041c85f221e0314402818716f646fc27580828157217c88780ab0162032c08a8083818a1cfc0458b6117de2fdc9808bcf082e020a08ac0c501b3061c5bd40cb8162217c88780c5030e2dec062811317f2248c05d80c506fe201416585e725a102c606280ab17ea02c45fb811317f2217c885818716f642545f740b190d225c4045913b16c102ae4348971018a022c5b080ab100a1ffc5fa913b17ed02ae0458b6101622f3c0558bf508822fb2055c0ab018902c606280ab018a061c5bd80c50542086c42f8bf90116045c06282dd17ea02c437980ca81630e9490686df0b821bd414d83cd0935022e062818900aa2f72037c4770a921a1c278846301b24a5202ac05517f20314058839300de022c062818500de02c408a8b0317ee2dec1bd862b0c6611dc9e78b9280df03143f28e63022a01bc34583b905110456062811505322fcc0c285a4822b02c414c80c5022a177c14c80c50b4a045608a8b61018a19346b7411596c20a640938bf5018a0ee43f28e63022a00a41108393045a2cfc65d820b10da230498492cf18e20c441da8147178908b60628299024e13dc2df42218532049c5fa806f19de08b466d88ff19d504560938bf5018a0a643f282fb179e0c3c0378ce116c20da41dd88c110c2045459f820b818a0a643f28e63197621849658d64822b031414c87e516c20da4093848509da08b4325857d058e0d0c18a929727760452093c29904422fca058c06f175101ee27582d280df01bc1ca807b04162c0c05888b916c102c610580b1018a0a64189812684170a641d9806f02de03141dc820b019e2d02105c29907660314105863917ed082e062829900f601bc1ca836716c21a1c9689103017613f488940cf8c72062a058c0c5057601be02a8bf900de2dea03dcb9300f62d8415b80c480f702c45bd80c505320ee41ca807b0052411445f910f261602ec28a407b818a0ecc2f182ef0002))) (q (ReplayFast.packedGroup 6 0x17fc00c408397aa2e0c6048f7917fd0066358801900f711dc3ac803b8502062a00cc019075206247cf87eb0d6214b403d8083049d006617982888017017c026807b02e60434043816d012a056c05e819901aa0dd4044809f024a06f400c81b9001600ea04fc17302b602f40cc80d506ea02940444095a696063c03d810d02e604940de8111202a0abc0854087809a017c04a8279017a3dfc04340959e4a035403d810d02e6056c04a83a9075e04940859301221e22fc705409582b63c9406a8173017a06f408883712796022603d810d0a86021c14f87ed0249017e026805f00233c949e68275011203540ad80bd010e1fb40928e0b002223040889115224204f2044c05f076a054403d87950a5a1fac138847700d20b0c4a88f3101fa08e202fc05f011205b202fc05f01130ed410486b10a5a01ec0c28271010711dc0e3895080bf4f3405e819901aa06f40888103010e18cc3f6812500be1a1c0ad8e0b054a0e4c3dd405f817a021c3f68125033203540de8559120a017a026c095011202ec5888105009a2e242a680831846061410286f116de02fc5d080a11099020e0268b89020a2324588809f183a4bec5d0808302622302041c08302662faa04fc09f17960254082804d1712153401385d1030a303c2668c0502562dba04fc08317d60414058804d171206145b78369012a07d46118151013e2e840d18381176e18343e1409f812a07d46118105009a2e240c28b6f0a560224588808317d6441406e4095962201345c481051842025461180df1742061404f8b6e81bf30840418095184602c40268b8917d604140c28b6f03560acc5e540dd81b62eda04ac08317d601345c48105030a2dbc1b4808901b602545db9073118221840508762817f2c4408282bb017d02c6044804d1712036c5ed808901762c440418beb176e02c406e8c1d0576037c5b78369020e2e8408f88c1118a213c0748131012a308a098c42f0209047e0418beb020a382c3a78c230de23082083c14b0146213407484ff105a1aaa06fc04d1712061408240dd809a2e2408288c901ba308c3c78bb717b6022405d8b1101062fac0a5828317424bf443386aa81bb037408240b1976e01345c4808317d604140588c2306d60614839843d16dd02c6082808317d60e440268b890a9a08146108185061e2dbc04a80a10581025658881050136028c77186571741022608f80b1183a02246118105020e1204588804d1712153429683ad0302061409b813116de4bec5d085cd016a05fa044c105020e037c184804d171215340a8808317d61e4c1028c21061e0c445ed8bcb075a25a414983851fea06040988089012a0f642e64089852608c40e6821121ea02244ae9116812b01345c4808317d6037c08381050a9a0814610830f17b60eb43c9831117960a4c0a8838506c225a424080b10a5a067c0ed8094820f01345c48105023e25a40c28b6f0162307406f8b1101062fac0838bcb062230840b48c2325f64b840a68ba082d314b4378871b03b6094a083c04d171204142a68107023e25a40c080df06120a4c80b411f809a2e24082818516de020c5f58b110162307406f8bdb0ce60e441878c2103ea308c97d824b1741041e0418beb0162037c184804d171204141a68343075a0ec4339852d08ee076c16640b181be0c245888105009a2e242a6808317d614b424280b11846041c08f80270ba2061460784cd180a2dbc0958bcb02d206041a6834307620b245db82831742163c3974169820a01345c4854d023e1744400810701be0c240a8852d209210cc0e08782823f041c06f8105061201345c4854d01062fac610830f06222f6c5e583ad12d20a4c80b8180820f037c0588c23020a2c440268b890a9a0a0c5d0811f030a2dbc97e9147020d047e27785d0820f020c5f58c23023e308206fc08317d604140268b8901be2e840c28b6f0786230443081691846195c0838ee282d3020c5f58105009a2e240c2849516dd053646081339c1609d45db411f9e12301206fc08317d62c440268b89020a06145b780df014314a4602404d82de020c0c580a1184601340f28ba08143020c5f5804d174204141b58d231182445423b842f16de4f3c31588810a4e3012026c04d1846020c5f58395014230740398c048143028413e8bb68143020c082804d18462fac5888c05072a0aa46108027005218544008527090a0d9c0a68203018206e400c930904de196c184886d17b61ae444891150c5605c411187a701420f72083c2d7180902c60418beb01e202c4610831117950136082804d017f037460e404d9622020c5f5810508ee152405f8bb70f260d9c1ca816f009a308481388bf118a443c47a884f1056041c01481fd0a864bfc98080bb023e2f6c231813316de053c1c58069180a121c26984a90df6075c110413381061112083c105009a308404184770a9214b403386850cfe062c0a7816902463f1441182b5057d019e23b854908c60fb405d82bb05f6019c07440bf81062fac1b3839502de04141228b110182152423b9027053e005445f84fd0052225c88291cf16de196c6e783ed0046466a041c08304ee020c13f8c1d020e2e82041c083050e3072041cbb71622041423b852d0d16020c5d08415017e07445c480c10266026c77189512336076c68f83ed07d504ce082818916de308c78283c510d2) (q (ReplayFast.packedGroup 6 0x2f7a04fcbb30c9a2daa041c08307262d640458baa81131e540a880970a5a01a404484c1128902263ca815102ee1fc40a1408386d60aa41e0843d16c5019e3de800b01aa307c0338bc9030a4e040c38bb517d20bd446088610239019e587808307da022404180e517b21ef400580d5030e2fa460f830f030a2db41b49303118a20ac42787ef00c60aec11686990cb6019a044c7bd0016307c04180e517b203540c38be9061e06145b6855922360be40448b0f0df6196c031916d118a230c4158829013e0f2c15d822d0d31027e26684e9045a1d5a044c5df01a9020e02a8be90f7a002c60f8b0f01aa15641da81510c5e06149c0806316da2ed4041836920e62304430808900aa2fa45b6836920e6230443080d50a5a300c08e852925962f241538b9f07020a5c080865502363572044c0d5090214b422793a11805020e06a818516da0da40a88795045a0aec0349381176a41cc462882b0d32196c99292d101ae4a5200cc055003205cc0418089170e2de45b983930f7a002c5c282a916f9022612c8288810713c437d817300aa0ecc0678b8716f214b43de800b170a00a43ca818b25ba076403486f716fa073411580fd0842171200cc1730bb21fbc2df8019048d015602a80bd00f70a1c0db40558a5a062402a880509ce027c0c3827b060a4b444998017003e1afa02dc02500361a7a02ac083013e46fc2668187031213dc04483150142016c57c8b57172e2dc45ca8b8b00aa03045cf94170226013202dc62b030e0624051807b16aa2bdc5be805b16e5028e5b28b07175a2fec02dc0a3040614a402d407b8c5646fc26681870a92062429680a715ea2c1402a88ff05722c3c57e8aff0dbe094431f8123052e0c6c1d2807b03aa0bf2053c189014e2d645d58eb725962ed442f811300b20132053c0c10372505c32d8f9f009902866058b8516d62c345d98c0105ce2e7204fc187031200ea044c24502d5020e3f9804d01ea201c0c380630ffe0624041808925d225dc04f842f15ea4fd413d8b58813f2c3c9fa827b176902260c3880700c61ffc0c48b5515ee2e145c3807725f6442c5b8903304ee2142041c8cf11aa1c0420b8b8480f707840c4818700f60c843ff8415061646fc8cd841b09ed01ee0f08187031214b423b807b1062497413b80fb03960c2c0b091df0f32196203dc1e108ee15240c381890a5a4b4406485e702a603ec0348229255e023c344895104ee0c2a031c0630106306c03d8be5020602c4031807b0106306c5f28103030a027a041c08300f62f940318397020611dc29687930fee30640448b6901422e6c32b84491dc6026c02780a717fe14a4160824d061e30245ea82ab12d1029e044807b03150286585808916d201ec5f28063072e440c2948bfe8113040c03d8be500c60e5c0f2818517360bac5c14083820611dc29691bf0142022405f80a701064992053c103014202242968477237e029c05fc84908921c441c2875d0d82515a053cb69014202247318b9b020601ec5f2862b014e02545d8869701462c2a053c6510c7e152429692d105b20d2405340a1814201ec0318c1b02062f940c280b18ad22e0a050c07b00c6306c0818be5013f115c5b44089820646fc23b852d0112112477187110b8e013c18a83ea8113398c5cd8793020646fc031879108ee152403d8be50a5a18fc328808324ca41e40bc8b6906922f140a5808908c60254038812f176230240f58d4917aa30642738127077d0226041926516d2052c0bc8bc5020641e41a48343068a18fc7318b9b237e01ec5f28063072e1ef43c8865b011202ec04a8bb10bd207ac8e78bd511360bfc462819a812b036c0c540898ca218fc3c9807b17ca018c1cb87bd0f22040c29681db08e6179c5ff8c0904320d6c3418bd481071e4c08191bf0a9201ec29692dd00d23f1409782b507de17842f78c09020611dc73191bf0a5a124c27b801b03ea0224368819116d1018e081854900f614b402680630fca11ec04182c322460d0c340917305de5112041c103009a01ec03180950f2a11ec0348477124213343f286fb096208ac0418087128902563f284770a5a4b540d0821303bd02260fa8bc50d9e2ffc14282c480f72ffc03d810303122da42948b0b01122e0c01d8b9b03ba49b2044c187020501ee081818916d214a4026818702063e7c32d8b0b03122da45c1803b1736065c0778bb080c7306c5f2807b00c62e0a03dcc1b17ca0e543de800b18320aa45ff40638f7a002c60c8103030a2da40d58bc516160dac03d8bd5011223048398062811314ac430911525fa50549e281b1173501ee3de800b1832040c0c282e516d100663ca852d0032169403d822908e6022203dc4610065006600c84770a961e5429684e900f60254044851d029e11ec019942d23723f5a04ac52d0c5e0d44148407b8c9e01ea00ccee323e600640e58189051102263de800b010e02240e9818b0a3611dc316854b0a5a13dc2498fc50a1612ac03d875e811318b436384b10925021e23082f880f7017c01d80b70a960f2c20d917c80bf01ec02f91bf04ee062c14780b704e61f6c8be407b80be11dc3ac927c80bf398c8df807b099a013427784e902ea017c05d80871706505c60c4087810e2e145c38b7d11e201544734087966e23dc785405f88ee14b40ed841b0891006614083350315002e026805f0016) (ReplayFast.packedGroup 6 0x411140a1800202840c5814f00d2088c3af81c3042102860b980a0803f002c3de813303260154004877d0eee06243c98509033206dc93283490316016c03481bd092607542cb80708013041406780a30312064c00487730ef2021400f80a705b6499440c81bd0315029e00480cf010a064c0c4801f020608ec07c401f831e23a2004c1890326088495d801f0d6a21bc80f81ff001201a200fc1890326033c11092bb026607fc00481bb014e063c081808500b6007c21181c4814f06240c980cf04424aec0ff8103010a029c0fa823e814f053c0c48193019e088495d81ff0012011c00587bd014e028c081808500d205cc11f862b0462048c18182df11b62ddc5e88bcd1a7a079a118c1930eba08f4798411f80d624cc08f81a2844301ac0c48667019e0772102c667020504be1518f6a822b40ac1519030819f033c0c98189022a005c87d8001042504560c9818902660ff449985970b1a068c2dd86ba819f4b74051c19300a902260ca8191028d011e08a80a305a609ac80c40418112010409e8f6e8083010409e80888083011c0448041020a43aa044c0470112041c7b7804701120adc08390dc81130f6c067820500823d4a042c13302c21122023c0470112088404281610336076c0278223253604ba111c16103b604cc2398212810b3bdc75c85bd010904be09790d2844302247a38f650b7a0a540cd4089811208847ae824302c23d4a110c1071edd08663a080e481130224135826d04320584865421984d6011c0828ed10432087e25780688433011c0828ed10427066c034804f07d616442c6821184ce124a044c26b0be2022408290ac81cb1af4072420980f6076a102d0b7019e432a101c5dd017905760c78146807b1af401e41159e523c9c1518f2c813f3d9c04f8f4880e301c408a403d8e8200f20aac13302aa1472096c6d302b903c60ff827d0259000e078800281bb037400140cf819e000a0fec3130005016e02d800283d70c14001405f80be000a037c06f0005022e045800283c3094c0014027804e000a0eed1750005076e72d800283b30f2c001406980d2000a0e5c1cb0005075e102800283ab076c00140918122000a0e9c66d00050036006800283a3105c00141cd8d62000a0e4c6bf0005071e21780028383087c00141bd8e36000a0dcc56b000506de38a80028367174400141b189c6000a0d5c5bf000506a60d9800280ef01dc001405980b2000a0d2c9210005068e968800283433a5c001419fa37e000a0cdcee3000506668508002832f239c00141958a8e000a0c9c4eb000506462748002831f1524001418989de000a0c3c7fb000506163f780028307152c00141818fca000a0bfc801000505e62a6800282e706140014171900e000a0b6c7ff000505ae3f9800282d3061c00141638902000a0b0c4770005056e3fb800282b31fac001414d900a000a0a3c579000504f62bb8002827715c400141398ada000a09bc52f000504ce2968002826317bc3d592ba825f0a6c871412b86d204a638080a4824f12440904125800611dc038811f023a048e09181251eae0a8c7b4412585a60adc86b411d800611dc2968125023a04a477e90d71dfe0a6c09390e48253000c23b852d04da09ac76b90cf1db2049e2398da2823b000c09284771eae3da4121811d1ec213ac6d14125800611dc296801b024a3d5c7b48dd71bb2090c03482571ec1049600184770a5a049477e90d71dfe01a414d825721c9049600184770a5a09b41358ed7219e3b6412b8068824742f47a5826b2161047e0019185008620ec8cd411d800614b46eb8dd924023d82089c00308ee14b432887448143000c29680a104a6007c0e183fc82231964086c5b90b821e1a085c0031016017a083c575000504162b980028207466c00140ff8312000a066c31f11a102f6066861a80f7153c0624003817a01ec001817280f701ec2fa40f19dc608a423b919b0d7e1d7c8ef806f23720c342dd40d59ebe3d9c1218f54816305540a9802a812f03348a7405180a2025c765826d1b85025e14d82431b9501460588dc6803b0ed40a340038006019c04b805101a9000e00e800301ab025c0ca40a58a820e5c884915e812f025c02a401d837a007407f828d014900760c1801c814b0c0400ec1bd022204940de8193003a040c05280d5020a03c402881a501fe0b540e440a58206064c00e813901e202940b14103827a007408286dd01df149c67440a58252352409d401d814a064c0528067003a0652074c7950ab21472001c0bd0306014400140dd8a5a113a066c0cd01ba182c23b8158819b037430580cd02b1037606e85770b7216f472d80dd8c16183c1e980dc81cb176c17440df896a13e206ec813067a0652067c20b056e3dbc2ba8f5c819b16f42dc8e5a817f0c940a040b19d8e09ac76f40a78162029c15b82a31e7902c68408f3b05a64222053cf3904d6420a051d021056e406a050cee30d7e070c00b83fc813f0a8c1698f548113022485b826d21750226169804121c5020e18e82ce80ff0da41b38b5680cf019c3de800b076a01fc03180a50c5e1dbc0d28125019a025c37d810d0b8a04f203fc7bd00161a2c0448055010601fc05e408380ce1ef40058185011201549c08083013e2f9a041d381011201540c280290142020c5af40a1a702022402a81850052022c041808900aa)))) (q (q (ReplayFast.packedGroup 6 0x40c0c78013050e4b740cf81390f2e14743658fc508f2076c31d86470b2e086c14e864b04fa08cc350805b00520a0c0068033014603bc0298dcf08c6069c214849702fa4d1c1b0838d04aa020c0878034802711e40ed8013001901960c783590eb5016e1f6800d850e016c006818a80b7063c14392dd0506028c23c8173004e04cc0fe807b07ee0fe4062805b010a072c81491771d4a25a407886a7065e067c032822280f705cc1418133050e4b740f086af031e06840c283f700f5045604681151d9a3b2c2394115822a11cc6e182d31d5504566e282d31d59043609986f680f704cc03d401787ce005a06cc15301b103be004825a81d300241ef4021897e0082072c0090219037e0a880e881af04cc114406d82c601b206ac161279d03460b0844e818f054c06f40b58d860872040c0090f0d00360c780ff025e00340e0804d01022c145868b01161e1b4c07740818382013400680ff02e6020405a8b79170e0e5c8138e0b16e209e45b940b5801a03fc0e0804d01020e8c05a886d01a2445406340d188f21d62063c18f025e031c5f38be917224d545ef40c7831e04bc8138b9f116e2e7205ac18f0746003409780ff1246097405d80c7174e2ecc055cbb505522eaa040c18f001a04bc07f8173117e230488a805916f22df45c38f09170901f60a680a0801f44541b585270e8e4f140ce86d9001d01760c7801e80a7057c02540419806034402c88be806b3dcc863803503f2078c0f7832f21f241fc82d82a108c2175418c807c807b0f4c0cf402d8a6a02aa00dc3ed000b05840028009026604540138051011a063c38280170a3243ec10940178036005c6424027907602f2002c161000a20ec035866703b900160b0832b032a0454004808d00a20014029822f0e0a14d408b4005800a00240b0811500a206541968133051e051c0c587650492000428e848d02660fdc1fc87ad0dfe02d42274005801204540b0808d032a04cc00080050c56113c02780510a3a13043d48027065a0a2425d889903150016099800902c204540288195028e000428e84c1091a0cac04687650ee21ea44218027003e129402090fb0102005c231811d0176002408a808d008243ec016832b10b20cb4184873f03c60a249628005007a090c1358f5f1e6a0394795403d8012018c01e82bb01aa40bc02e9076807b018c0058265057645bc57b400580121cfc00280d7007a435483680e5204100f609082b104ca00f40bf8bc8824343341368f5481af3fe48029003200e035c7ff411f97d218cc5c84093809e024a08ac77b0141038e09981a881bf1e5c248806881b304cc0938228819b08cc12040c3809601a2048c10700e101f62d5809080e301f403880bd80d6081203ec83b00e3067c082819f00e201f46ed80bc80fb0024000826b1db601f205ec009000201f610f84f680e301f46ed8f6b033e002400085e1017a01c406f80e280fb067c00080c31db643640668071826600242f080d901be01c4231405d80ba01f2066c19f001202fc06f8edb01c5030e0cf80c3019a002406f80bf056e3b04071c5e10266076c34e807b11d103360cf8009017e04cc35680cc81b3002405f81330d3a03368ee844e8187067c00484f71e02000410f403f807e0584815403f819a030c01f901d1c96393c2f088571e5e0a6c816800911d6036434e822281b303342f0803f203a030c42b8f2f053640b400488eb206e1ab40f9804123ba40440d68f76819b030c01f901d206209ac4b18f2e818700fc80e841b033d00fe0618133007e0f6c2328e4b04160adc8168f2f0bc2002408f82090179030e01f8427033d00fe01f8465022a40c40618691206e067c23084291f56038c797403f819a00fc06140cd87b6040a01fd0310b52119408a8e4b1c9e033403481490096238c7fd9171007d03368188693206a1a2c34890370476119408a80d9287a404406687d081b311948188693206a1a2c34890370476392c72792650ca204cc0c7806901fe3f14134812101b1030e23281152062064c79780350185064e0cf8465085204520c4c19503220762053c0a703b1061600484f6830723343e8417f8786449c3a3403f807e0b72047c19507e60fd404787228103170c04041798206106c0e44155811e0f94000412f801206ca092c0090371048e0e3897681af129c10c4021a52a008479840cf8926055204bc09704064cc205fc5e10179012e07b8d3b2052012c0814089a40e01a2032c35900120d2c0f882d0808f21ac0444033835606440c28183014619d402381d30066019499380a982660b62053c1790315028e0bf80a18012067a04fc39510f902460d7825f05c501960c681d32671011e0c28854803f0244004c10500121df43bb876b0efe06240c9873f003e1a2c06792bb03ee048c051809f014e011c050826b05a6019483340a181423d62053c075014d027e2d485a7013e09ac85740658ba617ec80980648147033c004877f0efa028c85f40a78326062400f8933014e05dc6a240a380121dfc0c4877d03ee028c004877f020a1df486c40a185460282053c009032602fa051c2b7025d02867a6826b217d007e08280090efa1dac3bf81890326002c00f80010f7a015401483090142017c3ac8151037a01a405181d5106205f409280d70e1e4aec642801b01fa0724183809b11b623740548bcc8147) (q (ReplayFast.packedGroup 6 0xe40cf813d003600fc0ad8159029e14d41dc808d00d6040c94080b3016e02b424b80a3019e027401480eb00d203f4021873d25ce46d40574043813601e4004819f02b60564072805b01be014c05d8fa300860114425401b86120f0c45f83b90012067c00d80290eca1dc40748045a216002c47d805916ed00fe004819f027a033403d8009033e056401f828b0ee21d9414e80dd008a4c449b586cd07ce04641a2935081bb0fc424b403f8b36165c01f80dd07e2031c05980d2819b002401c819f02b605640a7853507720c2403d85910b36036401480d503360594940936f028a0334076c0510101033637d8167014a19ca03dc009033e04f49e7807b077203261f780ed1b5200c203ac009033e056c14781b1028a029400540078c32003c00980a9007200240cf813d02b61d840008075000e17c4005848f002e14d43ac83f9092e011433e81b10c56051434d9363287101d60a7841d03461d6407c8213010900e601c8001029e01d406484c100d101d600080fb00d100e600481630c3201d407980fb019a02341f283ed0071033603a80f3051e03ec0a7883b07da03340e68163077200a40a0832500d203ae0048799036a076c0a280eb0df60294026403982820c9407887990072059c04040f1829e01a203ac07507da04fa054d299001d012613082630091025e0c780a8801b003404b40bf801a02fa075c00d0221039e006810a80bf003402f40df801a03aa00bc2bb002d03660c7817a819f00340e140cd831e075a062c00d03a9005600a801681830c5c00b40b9831e517a057c00d039d028e006875e813b063c41f409386f6005a041c18f05b101f604e801680ef4fd400b40639d6e005a02dc00d22a5015e965801680a7063c6e74051831e3f12025c0c1002d01260c784628087039c00b403f801a1a22018c00d05110086006880a80270034031400f801a018c00980ff16f2004c010800f0016005c07f93f5174d003e00980ff004200c413a800f00b2259401acbe9023e2e440f68bde8063002c010400f8012003a010c01301fe2f9a009c00d0316008400985af02da017a009c18b00fa2e140c5807d16d6010c0e88013006a00c4026403580fa2eca009c01700ee443c0e8930902ea004c0b5804c8043062c0108035007e010e03e8c1e807f005c03e92fb173900d603e8b6a804305b40098054803f003404b90e6803b041486c4017803e007401a83b90006005c04283e507ce008406a820f0316063c0a8803f01b202a4992403f87e21eb2010c01d003e05840d28af90042019c0294017806a0ee400e801f002e2be4010818b02c200ae0d28066802f005c01a83b9003a007c001879502660fb41f883ef0dfe031c015803f02a20ed49c080df0f5a0194066811b0096015a01fc0350772007400f800307da0fc41f786ff018e062c015cb07006a0ee400e801f000605840998125029e05cc03680b7051e0e1c06b8ffd210e040c421848719ca2bdc1568afe802f00340c780350772007400f800302c206943ca83ed07e20fbc20f81030086005c57c875f004202e401280ce8043003400e801f02c2069401a8b0b02e62bdc1ca8b0500e62c3a00bc0af0dfe031c0154003807e000c02480bc800700340b081a50266049405f808d00a2111c87d80d7002e1304010848d07ee050c37f8002807f00340b08795010a066c8ee804f007e014406b821300de123c1fc80930b9a0a2201fc1e90335007e006801f00b6013401f8053051e035413a87d903a900fe01f8034803f016c01a804d003e020c01fc03f15ed020e01a83b9031602dc66983ed0391016e006801f00b6007401a83b9026605840cf83ed037a202c100828880b70074007803502e62bd458781c71182016c1f681bc80b7382c57d4053a53200d200fc04d001a063c0b08b07006a2c2c1cb854100b605cc00f807f0b422bec06d84630cb61f1c4be882f204e2be200fc00d00b605cc5838541006a2c2c00f8053162e09d41b585a11625014e0068b070a8200d458583690b421ce200fc18f02c2016c0b98b07006a007c029405b80b62bda03dc3e50109016e01a83b90316003401a8b0b072e016445f902712ca016c57c81e501aa18ac0ea80bb166e198459287471651016e01a839700b222fc813827515f1014e586804d02562bd200ec01d160900be10f8184803b024400e802f001a041c01a805f15ee013401fc05905c22be2017c01d031e1e540c88161006a0ee408392dd0316329c06b806d007e3cc4012862d01fa03dc0178463051e08543ea84bd02f100fe0c88107006a0ee496e80d700a64ddc7e7803e80a705041159376803b06445838173001200d457a8b0d06d223fc57e808b161e0074094804c806f048c9ee4035960200ce02a83d300270624038400f82b6067a006c00d0066004c02d80f5006a00dc1b5804d0252028c5868035001a00cc02683970026016c07a8541006e0dac3c7868b014a50e43858707117e230488587c700a62e140b988d5029614ac881800f1801014e0068033009a004c01a803706d6028c02d80f5014a444413e88d6806f00d4009805b01ea061c00680330146013460f8397006e25f441790270ddd00d6009817101462f9c01a801300b603d40c38171001a00cc0268b0117d24fcc4bb897b10e6071c9848196806b09f40098171174d004e0cf800d0836) (ReplayFast.packedGroup 5 0x77c1cd8ba5179a024c5ec401781fe05bc23a804701c2005c6538030802f001407f804d004a01644b28035049a0102000c005000e053c0098001045a005c07f81610eb201a4004803100de436400880230041002600880be800f004c004800702de09ec0c540078c7a001a00ac1fb0009001e0b7804d085601540b583ed0502001c0cf4009802a055c0b7802f0316055c0b78055007a001e008801d00020584099801f0346001c05f82f70011007e13d81ea803b05b4038400d8022003400e801e805f08341f68054805b001400b82f0804f00145f4808b17bd00560ab816f0075004639f8004801f081c45781830449002e88d8151033e021c06b89450d8e407a004c1330322040c346838f022a005c0094007810a0344239804f01de02c2002c00504ea001c0b48005037a0fb401480db0346196c007816100ba05cc005800900fe00b2004c01316be2fa45c8811f00c5001600381690062003c0038151002a000400880a1027601a4013802f018a05dc3218655000a00240988083060600dc2f0841d01b21bfa01bc2370c6100be0b98001014204ec0178027000a0214068804f23ba08d431881ff026a4aea017c151018500561f6800f000e05a40b78015032e00a4005801308ea01745f48037174d005600381690052003c23a805d002a0da4009800b0a8250e42d088c1038e2ed200ac00f0016001c0b48029001e11d402e81730a82004c5ac835516d9003e003817316d6003c003816906d200545d980db270206f40d1804d07da196c0168028802b003c1b49073118230040e38c1f10c2003c9cf8057013600545ce402d872e50e42a08f9c801f001c0b48be6800f003c1dc80070315005632b819a800f001c00a8025005a008e0838161004606fc05f808c805b005400783b9029e07940998113005a1be402880c8805b005400783b903ca00b4063803100da0fc4069402d87de0ad2012c14f026649949318051056a0fbc0384015804a001c00783b9002a039c0038c1f001e001c04f801306d6348c45f805919aa01cc6c54025800e003c00a809f0026323c0128c5700e62df200ac015000e2e12012c007001e035413a862b16fa20e40f34015801e0ee400380030052307c2a18007001e0dac17680150176068c3438bb280071e540a783ed005e000a00dc7950f260082003c0a90012004c007819f027a001c00d8025017a0232012c01b000a00240cf813d07721d6441d8031009245dc0ff401b807e006c01c83f1029e14d4016802507da0fbc0aa806909263cc4076402d888e0f941f38009033e056c0a785350772023c01680290172020437d85eb02aa022403a40398012))) (q (ReplayFast.packedGroup 4 0x2426987010026068c87680950cc209345d3400f806600440018161000e0084089801b00d20fb436387330b2a025a006c00100260034033400382a200060008033001e00540018018802b00045aa8033088900360028137030206940d48465045a0a64006400f800200cc5bc8001000a01340b0800707da2dfc1268b7c80130014019870116c62f7c1b480a4800f00240028001000e0244009802d058e2df2003c01100660244007813302ba001c010400f812200aa003c1bd040200c2000c001000e026400280070026000400e80170a86003c0c0804d212a1c044bc9167002a001407f87af17bd0056002909512fa20bc1d185431a9200541e1887f00ee2e3c1848b8b0b3e2e32007c011000a150c00380ff0026000400e80170042003c1ca801f0176012c0d186870155007e17681092225003e0088005000e03fc0098001003a2e445f48375023e053c00b801b00d2121c5ef803509a6149c03086d312d625b44768893093a01f41ed81030136003c113401d802200140a780ff002e006c034848700da14d40b781e501ce0a3c06a80b70006040407b80b50c56040c070810d00ca04641ed8543003a2f7c0968be8803b00141ca80ab057a030200bc00501fe11d40a7816f008e038c07084cd002e079402f80d5194e035c3158655090e) (q (ReplayFast.packedGroup 2 0x160008003000a00cc0b0800707da00a40068107001601340b980090e02004c79180c3201a0fbc213841b049a0c640428b5f0ea6188c0658026801b0014000803302c2001c1f6802902e6003402687010a820024007865b0f8225e48b387ae801f0004002803302c2001c0b980a707da00a4006800f009a) (ReplayFast.packedGroup 0 0x8161000e04cc006810700160014001801107da06341f782170105)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40689 : (runProg 6 (evenMask 217) (s40689,get4 s40689 0) p40689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h99 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3307,(R Z7247 u64 64),(R u1 Z3 1)⟩,⟨Z1042,Z4146,Z1042,Z1042⟩,⟨Z1829,(R (R (R Z5039 u12 12) u76 76) u106 106),Z1829,Z1829⟩,⟨(R Z2653 u20 20),Z6138,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3496,Z7689,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4474,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u102 Z2067 102),Z5302,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u103 Z2830 103),Z6432,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z3729,(R Z7851 u64 64),Z459⟩,⟨Z1409,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z5578,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3005,(R Z6670 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z776,Z3955,Z776,Z776⟩,⟨(R u93 Z1531 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z5843 u106 106),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3099,(R Z6991 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3325,Z7371,(R u65 Z25 65)⟩,⟨(R Z1116 u24 24),(R Z4227 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u99 Z1849 99),(R (R Z5055 u12 12) u76 76),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2694 49),Z6196,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z259,Z3561,Z7725,Z259⟩,⟨Z1307,Z4542,Z1307,Z1307⟩,⟨Z2159,(R Z5436 u106 106),Z2159,Z2159⟩,⟨(R u88 Z2870 88),Z6526,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z524,Z3767,Z524,Z524⟩,⟨(R u84 Z1444 84),(R Z4811 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),Z5644,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3032,(R Z6708 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4022 u72 72) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5866,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R Z3180 u64 64),Z7062,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R Z7521 u64 64),(R u1 Z45 1)⟩,⟨Z1141,Z4346,Z1141,Z1141⟩,⟨(R u102 Z1966 102),Z5132,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨Z308,Z3615,Z7761,Z308⟩,⟨Z1345,(R Z4666 u106 106),Z1345,Z1345⟩,⟨(R u99 Z2230 99),(R Z5490 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u113 Z2921 113),(R Z6566 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3826,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),(R Z4866 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z5698,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,Z6840,Z3054,Z3054⟩⟩,⟨⟨Z936,(R (R Z4055 u12 12) u76 76),Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4985 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3232 u64 64),Z7102,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7583,(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),Z4414,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5232,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2796,Z6380,Z2796,Z2796⟩⟩,⟨⟨Z357,Z3668,(R Z7817 u64 64),Z357⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨Z2259,Z5522,Z2259,Z2259⟩,⟨Z2973,Z6632,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z709 80),Z3866,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5748,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3083,Z6867,Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4098 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1736,(R (R Z5006 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6052,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3291,Z7150,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3311,Z7285,(R u1 Z8 1)⟩,⟨(R u29 Z1057 29),Z4179,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R (R Z5043 u12 12) u76 76),Z1833,Z1833⟩,⟨Z2665,Z6152,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z183 84),Z3503,Z7706,(R u84 Z183 84)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4499,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z2084 45),Z5306,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,(R Z6446 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z480 u12 12),Z3735,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1413,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z5593,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3012,Z6678,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z819 80),(R Z3978 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1535 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),(R Z5848 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3103,Z7037,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3333,Z7375,(R u65 Z31 65)⟩,⟨(R Z1121 u24 24),Z4239,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u99 Z1853 99),Z5070,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2731 u101 101),Z6214,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3574,Z7741,(R Z272 u38 38)⟩,⟨Z1321,Z4551,Z1321,Z1321⟩,⟨(R Z2210 u35 35),(R Z5447 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u88 Z2876 88),(R Z6532 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z533 u12 12),Z3793,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1452,(R Z4824 u72 72),Z1452,Z1452⟩,⟨(R u45 Z2336 45),Z5650,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3037,Z6771,Z3037,Z3037⟩⟩,⟨⟨Z883,(R Z4030 u72 72),Z883,Z883⟩,⟨(R u93 Z1583 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5935,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,Z7066,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7540,(R u65 Z65 65)⟩,⟨Z1161,Z4354,Z1161,Z1161⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5176 u106 106),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2773,(R Z6289 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R Z322 u39 39),Z3619,Z7797,(R Z322 u39 39)⟩,⟨Z1354,Z4675,Z1354,Z1354⟩,⟨(R u99 Z2235 99),Z5496,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2934 113),Z6604,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z3843,Z618,Z618⟩,⟨(R u93 Z1487 93),(R (R Z4887 u72 72) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5704,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3061,Z6845,Z3061,Z3061⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4066 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z4989 u12 12) u76 76),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2557 113),Z6004,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3237,(R Z7106 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,(R Z7596 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1184 88),Z4426,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2048,Z5254,Z2048,Z2048⟩,⟨Z2809,Z6392,Z2809,Z2809⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3707,Z7825,(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,Z4714,Z1380,Z1380⟩,⟨Z2273,Z5531,Z2273,Z2273⟩,⟨Z2985,Z6644,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z713 80),Z3875,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1503 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2468 80),(R Z5772 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3087,Z6872,Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4106 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1757 102),(R (R Z5010 u12 12) u76 76),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3295,Z7159,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3315,(R Z7319 u64 64),(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),Z4187,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z5047 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R Z6168 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3528,(R Z7711 u64 64),(R u1 Z206 1)⟩,⟨Z1278,(R Z4526 u106 106),Z1278,Z1278⟩,⟨(R u109 Z2128 109),Z5311,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6505,Z2846,Z2846⟩⟩,⟨⟨Z502,Z3756,Z502,Z502⟩,⟨Z1426,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1426,Z1426⟩,⟨(R u109 Z2317 109),Z5613,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3020,Z6684,Z3020,Z3020⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z3991 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5855,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7047,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R Z7387 u64 64),(R u1 Z37 1)⟩,⟨Z1128,Z4314,Z1128,Z1128⟩,⟨Z1858,Z5111,Z1858,Z1858⟩,⟨Z2745,(R Z6232 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z290,Z3586,Z7746,Z290⟩,⟨Z1327,Z4578,Z1327,Z1327⟩,⟨Z2218,(R Z5457 u106 106),Z2218,Z2218⟩,⟨(R u88 Z2882 88),Z6543,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z550,Z3799,Z550,Z550⟩,⟨(R u29 Z1468 29),(R Z4835 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z5658,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3044,Z6798,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z920 84),(R Z4039 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z5956,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3202,Z7088,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3397,Z7544,(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),Z4374,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5186,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2777 102),Z6350,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u103 Z341 103),Z3635,(R Z7802 u64 64),(R u103 Z341 103)⟩,⟨Z1358,Z4683,Z1358,Z1358⟩,⟨Z2244,Z5501,Z2244,Z2244⟩,⟨Z2953,Z6612,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3854,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z4900 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z5716,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3068,Z6857,Z3068,Z3068⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4074 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1651 80),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2576 49),Z6012,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3245,Z7126,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3464,Z7610,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1193,Z4446,Z1193,Z1193⟩,⟨(R (R Z2052 u38 38) u39 39),Z5273,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2816 103),Z6406,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z414 1),Z3713,(R Z7832 u64 64),(R u1 Z414 1)⟩,⟨Z1395,Z4726,Z1395,Z1395⟩,⟨(R Z2289 u106 106),Z5550,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2994,(R Z6651 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z745 u16 16),Z3879,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2477 80),Z5785,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3091,(R Z6882 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4114 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5016 u12 12) u76 76),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2628,(R Z6100 u64 64),Z2628,Z2628⟩,⟨Z3299,(R Z7166 u64 64),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7354,(R u65 Z20 65)⟩,⟨Z1101,Z4206,Z1101,Z1101⟩,⟨(R u99 Z1845 99),(R (R Z5051 u12 12) u76 76),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u84 Z2674 84),Z6182,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z244 u101 101),Z3538,Z7718,(R Z244 u101 101)⟩,⟨(R u93 Z1292 93),Z4534,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5429,Z2152,Z2152⟩,⟨(R (R Z2865 u24 24) u64 64),Z6516,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3761,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z4774 u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R Z5633 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,Z6696,Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4002 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z5859,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7057,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7490,(R u1 Z41 1)⟩,⟨(R u88 Z1135 88),Z4326,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u102 Z1961 102),Z5121,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2762,Z6250,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u72 72),Z3595,(R Z7753 u64 64),(R Z294 u72 72)⟩,⟨Z1333,(R Z4655 u106 106),Z1333,Z1333⟩,⟨(R u99 Z2223 99),(R Z5466 u106 106),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2887,Z6552,Z2887,Z2887⟩⟩,⟨⟨Z556,Z3820,Z556,Z556⟩,⟨(R u29 Z1474 29),(R (R Z4852 u72 72) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z5671,Z2382,Z2382⟩,⟨Z3049,Z6829,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z925 84),(R Z4047 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R (R Z4979 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z5968,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3208,Z7097,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R Z7565 u64 64),Z88⟩,⟨(R u88 Z1175 88),Z4399,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5223,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2782,Z6364,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z345 103),Z3652,(R Z7807 u64 64),(R u103 Z345 103)⟩,⟨Z1363,Z4694,Z1363,Z1363⟩,⟨Z2250,Z5510,Z2250,Z2250⟩,⟨Z2963,Z6624,Z2963,Z2963⟩⟩,⟨⟨(R Z692 u16 16),Z3858,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z5735 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3079,(R Z6862 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z980,(R (R Z4082 u12 12) u76 76),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5000 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6024,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3259,Z7145,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7625,Z141⟩,⟨(R u88 Z1231 88),Z4458,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5298,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u103 Z2823 103),Z6420,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R Z7842 u64 64),(R u65 Z446 65)⟩,⟨Z1404,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1404,Z1404⟩,⟨(R Z2293 u76 76),Z5572,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z2998 u106 106),Z6660,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 Z756 80),Z3883,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2482,(R Z5838 u106 106),Z2482,Z2482⟩,⟨Z3095,Z6951,Z3095,Z3095⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4122,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5020 u12 12) u76 76),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2649,Z6118,Z2649,Z2649⟩,⟨Z3303,Z7180,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3308,Z7265,(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),(R Z4163 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1830,Z1830⟩,⟨(R Z2654 u20 20),Z6144,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3498,Z7691,(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4490,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u102 Z2068 102),Z5303,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2831,Z6436,Z2831,Z2831⟩⟩,⟨⟨Z466,Z3730,Z466,Z466⟩,⟨Z1410,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z5579,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,(R Z6672 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),(R Z5844 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3100,(R Z7021 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,Z7372,(R u65 Z26 65)⟩,⟨(R Z1117 u24 24),Z4231,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u99 Z1850 99),(R (R Z5056 u12 12) u76 76),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2708 113),Z6204,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z261,Z3564,(R Z7726 u64 64),Z261⟩,⟨Z1309,Z4546,Z1309,Z1309⟩,⟨Z2161,Z5438,Z2161,Z2161⟩,⟨Z2871,Z6528,Z2871,Z2871⟩⟩,⟨⟨Z525,Z3769,Z525,Z525⟩,⟨Z1446,(R Z4814 u72 72),Z1446,Z1446⟩,⟨(R u45 Z2332 45),Z5645,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z6712 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4023 u72 72) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z5868,Z2522,Z2522⟩,⟨(R Z3181 u64 64),Z7063,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7523,(R u65 Z62 65)⟩,⟨Z1146,Z4347,Z1146,Z1146⟩,⟨(R u102 Z1967 102),Z5155,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2770 102),Z6274,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z314,Z3616,(R Z7762 u64 64),Z314⟩,⟨Z1347,(R Z4670 u106 106),Z1347,Z1347⟩,⟨Z2231,(R Z5491 u106 106),Z2231,Z2231⟩,⟨(R u113 Z2927 113),(R Z6567 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3827,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4867 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z5700,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3055,Z6841,Z3055,Z3055⟩⟩,⟨⟨Z953,(R (R Z4062 u12 12) u76 76),Z953,Z953⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4986 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z5998,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3233 u64 64),Z7103,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7584,(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),Z4418,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5237,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2802,Z6382,Z2802,Z2802⟩⟩,⟨⟨Z360,Z3690,Z7818,Z360⟩,⟨Z1375,Z4707,Z1375,Z1375⟩,⟨(R Z2266 u12 12),Z5526,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2976,Z6634,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z710 80),Z3868,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1500,(R (R (R Z4914 u12 12) u76 76) u106 106),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z5752,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3084,(R Z6868 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4099 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1737 u38 38),(R (R Z5007 u12 12) u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2605 113),Z6060,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3292,Z7152,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3312,(R Z7291 u64 64),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),Z4182,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5044 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u84 Z2667 84),Z6162,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3505,Z7707,(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,Z4502,Z1254,Z1254⟩,⟨Z2107,Z5307,Z2107,Z2107⟩,⟨Z2840,(R Z6448 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z481 u12 12),Z3737,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1414,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z5595,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,Z6681,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z3982 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z5851 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3104,Z7040,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3335,(R Z7376 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 Z1122 88),Z4246,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u99 Z1854 99),Z5088,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2734,Z6224,Z2734,Z2734⟩⟩,⟨⟨Z281,Z3581,Z7742,Z281⟩,⟨Z1322,(R Z4563 u106 106),Z1322,Z1322⟩,⟨(R Z2211 u35 35),Z5449,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2877,Z6538,Z2877,Z2877⟩⟩,⟨⟨(R Z534 u12 12),Z3794,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 Z1454 84),(R Z4827 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2339 45),Z5651,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3038,Z6772,Z3038,Z3038⟩⟩,⟨⟨(R Z904 u20 20),(R Z4034 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5938,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3196,(R Z7067 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7541,(R u65 Z66 65)⟩,⟨Z1165,Z4362,Z1165,Z1165⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5180,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u102 Z2774 102),(R Z6290 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z323 u39 39),Z3620,Z7798,(R Z323 u39 39)⟩,⟨Z1355,Z4678,Z1355,Z1355⟩,⟨Z2238,Z5498,Z2238,Z2238⟩,⟨(R u113 Z2939 113),Z6606,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3847,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z4888 u72 72) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z5705,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3062,Z6846,Z3062,Z3062⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4067 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1648 80),(R (R Z4990 u12 12) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2558 113),Z6006,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3242,Z7120,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3460,Z7605,(R u99 (R u65 Z118 65) 99)⟩,⟨Z1186,Z4430,Z1186,Z1186⟩,⟨Z2049,Z5255,Z2049,Z2049⟩,⟨(R Z2810 u39 39),Z6396,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3708,(R Z7826 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1382,Z4715,Z1382,Z1382⟩,⟨Z2274,(R Z5544 u106 106),Z2274,Z2274⟩,⟨Z2987,Z6648,Z2987,Z2987⟩⟩,⟨⟨Z714,Z3876,Z714,Z714⟩,⟨(R u29 Z1504 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z5781,Z2473,Z2473⟩,⟨Z3088,(R Z6873 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4107 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z5011 u12 12) u76 76),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6084,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3296,Z7161,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3316,Z7324,(R u1 Z16 1)⟩,⟨(R u93 Z1083 93),Z4194,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R (R Z5048 u12 12) u76 76),Z1838,Z1838⟩,⟨Z2671,Z6170,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3531,Z7714,(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R Z4527 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5312,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2852,Z6508,Z2852,Z2852⟩⟩,⟨⟨(R Z506 u76 76),Z3758,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4754 u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),Z5614,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3021,(R Z6686 u64 64),Z3021,Z3021⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z3994 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z5856,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7052 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7390,(R u1 Z38 1)⟩,⟨Z1131,Z4315,Z1131,Z1131⟩,⟨Z1859,Z5113,Z1859,Z1859⟩,⟨Z2749,Z6238,Z2749,Z2749⟩⟩,⟨⟨(R u102 Z291 102),Z3589,(R Z7747 u64 64),(R u102 Z291 102)⟩,⟨Z1328,Z4582,Z1328,Z1328⟩,⟨Z2219,Z5459,Z2219,Z2219⟩,⟨(R u88 Z2884 88),Z6544,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z551,Z3800,Z551,Z551⟩,⟨(R u29 Z1470 29),(R Z4837 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5666,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3046,(R Z6805 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z922 84),(R Z4042 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3205,Z7089,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,(R Z7545 u64 64),(R u65 Z70 65)⟩,⟨(R Z1170 u24 24),Z4375,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1976 102),Z5212,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2778,Z6352,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z342 103),Z3637,Z7803,(R u103 Z342 103)⟩,⟨Z1359,Z4686,Z1359,Z1359⟩,⟨Z2245,Z5502,Z2245,Z2245⟩,⟨Z2958,Z6616,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3855,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z4903 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),(R Z5732 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3072,Z6858,Z3072,Z3072⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4075 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z4997 u12 12) u76 76),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2577 49),Z6016,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3246,(R Z7127 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R Z7611 u64 64),(R u65 Z128 65)⟩,⟨Z1200,Z4447,Z1200,Z1200⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5292 u106 106),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6408,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3715,Z7835,(R u65 Z434 65)⟩,⟨Z1396,Z4730,Z1396,Z1396⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5566 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z2995 u106 106),(R Z6652 u64 64),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z747 u16 16),Z3880,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2479 80),Z5786,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3092,(R Z6883 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4115 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u99 Z1799 99),(R (R Z5017 u12 12) u76 76),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2636,Z6106,Z2636,Z2636⟩,⟨Z3300,Z7168,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7356,(R u65 Z21 65)⟩,⟨Z1102,Z4210,Z1102,Z1102⟩,⟨(R u99 Z1846 99),(R (R Z5052 u12 12) u76 76),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2675,Z6184,Z2675,Z2675⟩⟩,⟨⟨Z247,Z3540,Z7719,Z247⟩,⟨(R u93 Z1293 93),Z4535,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5430,Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),Z6520,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z3762,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1440,(R Z4781 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R Z5635 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3029,(R Z6700 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4006 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z5863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7493,(R u1 Z42 1)⟩,⟨(R u88 Z1137 88),Z4327,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u102 Z1962 102),Z5123,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2763 102),Z6252,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z300,Z3596,Z7754,Z300⟩,⟨Z1337,(R Z4658 u106 106),Z1337,Z1337⟩,⟨(R u99 Z2224 99),Z5469,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2893,Z6556,Z2893,Z2893⟩⟩,⟨⟨Z557,Z3823,Z557,Z557⟩,⟨(R u29 Z1475 29),(R Z4857 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z5688 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3050,Z6831,Z3050,Z3050⟩⟩,⟨⟨Z926,(R (R Z4050 u12 12) u76 76),Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4980 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),Z5976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3209,Z7099,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3428,(R Z7566 u64 64),(R u1 Z89 1)⟩,⟨(R u88 Z1177 88),Z4402,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2013 103),Z5225,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,Z6370,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z3656,Z7810,(R u103 Z346 103)⟩,⟨Z1368,Z4695,Z1368,Z1368⟩,⟨Z2253,Z5511,Z2253,Z2253⟩,⟨Z2964,(R Z6626 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z694 u16 16),Z3860,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z5737 u106 106),Z2435,Z2435⟩,⟨Z3080,Z6863,Z3080,Z3080⟩⟩,⟨⟨Z988,(R (R Z4083 u12 12) u76 76),Z988,Z988⟩,⟨Z1712,(R (R Z5001 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z6026 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3260,Z7146,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z148,Z3491,(R Z7626 u64 64),Z148⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4459,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u103 Z2061 103),Z5299,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2827 103),Z6424,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3722,Z7844,(R u65 Z447 65)⟩,⟨Z1406,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1406,Z1406⟩,⟨(R (R Z2294 u76 76) u106 106),Z5575,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z3885,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z5839 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3096,(R Z6958 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4130,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2650 u20 20),Z6120,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3304,(R Z7187 u64 64),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3309,Z7266,(R u1 Z5 1)⟩,⟨(R u29 Z1050 29),Z4170,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1831,Z1831⟩,⟨Z2659,Z6148,Z2659,Z2659⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3500,(R Z7696 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 Z1242 88),Z4494,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u102 Z2070 102),Z5304,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u103 Z2832 103),Z6440,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z477,Z3732,Z477,Z477⟩,⟨Z1411,(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),Z1411,Z1411⟩,⟨(R u45 Z2304 45),Z5580,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3009,Z6674,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),(R Z5845 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3101,Z7029,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,Z7373,(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),Z4234,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u99 Z1851 99),Z5067,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2714 113),Z6208,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3566,(R Z7729 u64 64),(R Z269 u38 38)⟩,⟨Z1315,Z4547,Z1315,Z1315⟩,⟨Z2189,Z5440,Z2189,Z2189⟩,⟨(R u88 Z2873 88),(R Z6529 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z530,Z3771,Z530,Z530⟩,⟨(R u84 Z1448 84),(R (R Z4819 u72 72) u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2333 45),Z5646,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3034,(R Z6763 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4026 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z5874,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),Z7064,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R Z7530 u64 64),(R u65 Z63 65)⟩,⟨Z1148,Z4350,Z1148,Z1148⟩,⟨(R u102 Z1968 102),(R Z5172 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2771,Z6284,Z2771,Z2771⟩⟩,⟨⟨Z317,Z3617,(R Z7767 u64 64),Z317⟩,⟨Z1349,(R Z4671 u106 106),Z1349,Z1349⟩,⟨(R u99 Z2232 99),(R Z5492 u106 106),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2928 113),(R Z6568 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3829,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4885 u72 72) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z5701,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3056,Z6842,Z3056,Z3056⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4063 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4987 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6000,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3234 u64 64),Z7104,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3455,(R Z7587 u64 64),(R u1 Z102 1)⟩,⟨(R u88 Z1182 88),Z4422,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2030,Z5242,Z2030,Z2030⟩,⟨Z2805,Z6384,Z2805,Z2805⟩⟩,⟨⟨Z366,Z3691,Z7821,Z366⟩,⟨Z1376,Z4710,Z1376,Z1376⟩,⟨(R Z2267 u12 12),Z5527,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2979,Z6636,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z711 80),Z3873,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5770 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3085,Z6869,Z3085,Z3085⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4102 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u102 Z1750 102),(R (R Z5008 u12 12) u76 76),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2612 113),Z6070,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3293,Z7156,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3313,(R Z7292 u64 64),(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),Z4183,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R (R Z5045 u12 12) u76 76),Z1835,Z1835⟩,⟨Z2668,Z6164,Z2668,Z2668⟩⟩,⟨⟨Z194,Z3506,Z7708,Z194⟩,⟨(R u29 Z1255 29),Z4506,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5308,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z6496,Z2841,Z2841⟩⟩,⟨⟨(R Z483 u12 12),Z3739,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1417,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1417,Z1417⟩,⟨(R u109 Z2314 109),Z5606,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3017,Z6682,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z3983 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1552,(R (R Z4953 u12 12) u76 76),Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R Z5852 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,Z7045,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3337,(R Z7382 u64 64),Z35⟩,⟨(R u88 Z1124 88),Z4250,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1855,Z5109,Z1855,Z1855⟩,⟨Z2736,Z6228,Z2736,Z2736⟩⟩,⟨⟨(R u102 Z282 102),Z3582,Z7743,(R u102 Z282 102)⟩,⟨Z1323,Z4570,Z1323,Z1323⟩,⟨Z2212,Z5451,Z2212,Z2212⟩,⟨(R u88 Z2879 88),Z6540,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z536 u12 12),Z3795,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u84 Z1457 84),(R Z4828 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5653,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3042,Z6773,Z3042,Z3042⟩⟩,⟨⟨(R Z906 u20 20),(R Z4035 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2527 49),Z5942,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3199,Z7082,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z7542,(R u65 Z67 65)⟩,⟨Z1166,Z4366,Z1166,Z1166⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5182,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2775,(R Z6291 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R Z326 u39 39),Z3632,Z7800,(R Z326 u39 39)⟩,⟨Z1356,Z4679,Z1356,Z1356⟩,⟨Z2242,Z5499,Z2242,Z2242⟩,⟨Z2942,Z6608,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3848,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z4898 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z5707,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3066,(R Z6847 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4070 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z4991 u12 12) u76 76),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2574,Z6008,Z2574,Z2574⟩,⟨Z3243,Z7121,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7606,(R u65 Z125 65)⟩,⟨Z1187,(R Z4442 u106 106),Z1187,Z1187⟩,⟨Z2050,(R Z5270 u106 106),Z2050,Z2050⟩,⟨(R Z2813 u39 39),(R Z6398 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z406,Z3710,Z7828,Z406⟩,⟨Z1383,Z4718,Z1383,Z1383⟩,⟨Z2276,Z5546,Z2276,Z2276⟩,⟨Z2990,(R Z6649 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z722,Z3877,Z722,Z722⟩,⟨(R u29 Z1505 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2474 80),Z5783,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3089,Z6876,Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4110 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2616 113),Z6096,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3297,(R Z7162 u64 64),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7345,(R u1 Z18 1)⟩,⟨Z1091,Z4199,Z1091,Z1091⟩,⟨(R Z1839 u35 35),(R (R Z5049 u12 12) u76 76),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u84 Z2672 84),Z6172,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,Z7716,(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z4530,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5421,Z2150,Z2150⟩,⟨(R (R Z2862 u24 24) u64 64),Z6512,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3759,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z4758 u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),Z5615,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R Z6688 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z3995 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z5857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7054,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7391 u64 64),(R u1 Z39 1)⟩,⟨(R u88 Z1133 88),Z4318,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1870,Z5114,Z1870,Z1870⟩,⟨Z2752,Z6240,Z2752,Z2752⟩⟩,⟨⟨(R u102 Z292 102),Z3591,Z7748,(R u102 Z292 102)⟩,⟨Z1329,(R Z4651 u106 106),Z1329,Z1329⟩,⟨(R u99 Z2220 99),Z5462,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u88 Z2885 88),Z6548,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z554,Z3813,Z554,Z554⟩,⟨(R u29 Z1471 29),(R Z4846 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5668,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3047,Z6811,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z923 84),(R Z4043 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z5960,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3206,(R Z7094 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7551 u64 64),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),Z4378,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5217,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u102 Z2779 102),Z6358,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z343,Z3639,Z7805,Z343⟩,⟨Z1360,Z4687,Z1360,Z1360⟩,⟨Z2247,Z5507,Z2247,Z2247⟩,⟨Z2959,Z6620,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3856,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5733 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3075 u64 64),Z6860,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4078 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4998 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z6020,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3255,Z7129,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3467,(R Z7617 u64 64),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4450,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5293 u106 106),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2821 103),Z6412,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3716,(R Z7836 u64 64),(R u65 Z440 65)⟩,⟨Z1401,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1401,Z1401⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5567 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2996 u106 106),Z6654,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z748 u16 16),Z3881,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2480 80),Z5787,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3093,Z6890,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4118 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u99 Z1800 99),(R (R Z5018 u12 12) u76 76),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2642,Z6108,Z2642,Z2642⟩,⟨Z3301,(R Z7169 u64 64),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R Z7361 u64 64),(R u65 Z22 65)⟩,⟨Z1112,Z4211,Z1112,Z1112⟩,⟨(R u99 Z1847 99),(R (R Z5053 u12 12) u76 76),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2682 49),Z6190,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z250,Z3542,(R Z7722 u64 64),Z250⟩,⟨(R u93 Z1299 93),Z4538,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5432,Z2157,Z2157⟩,⟨Z2867,Z6522,Z2867,Z2867⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3763,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u84 Z1441 84),(R Z4782 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z5638,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3030,Z6704,Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4007 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z5864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3176,Z7060,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R Z7500 u64 64),(R u1 Z43 1)⟩,⟨Z1139,(R Z4342 u106 106),Z1139,Z1139⟩,⟨(R u102 Z1963 102),Z5124,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2764,Z6256,Z2764,Z2764⟩⟩,⟨⟨Z302,Z3613,Z7757,Z302⟩,⟨Z1342,(R Z4659 u106 106),Z1342,Z1342⟩,⟨Z2225,Z5472,Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z6564,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3824,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4861 u72 72) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z5693,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3051,Z6833,Z3051,Z3051⟩⟩,⟨⟨Z927,(R (R Z4051 u12 12) u76 76),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4981 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3211,Z7100,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z7580,(R u1 Z90 1)⟩,⟨(R u88 Z1178 88),Z4406,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5229,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2789,Z6372,Z2789,Z2789⟩⟩,⟨⟨(R Z347 u72 72),Z3661,(R Z7811 u64 64),(R Z347 u72 72)⟩,⟨Z1369,Z4698,Z1369,Z1369⟩,⟨Z2254,Z5516,Z2254,Z2254⟩,⟨Z2965,(R Z6628 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),Z3861,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),Z5738,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3081,Z6864,Z3081,Z3081⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1734 u38 38),(R (R Z5002 u12 12) u76 76),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2602 113),(R Z6028 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3261,Z7148,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3493,(R Z7631 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4466,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u103 Z2062 103),Z5300,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2828,Z6428,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z452 65),Z3724,Z7846,(R u65 Z452 65)⟩,⟨Z1407,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5576,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3000,Z6666,Z3000,Z3000⟩⟩,⟨⟨(R u80 Z758 80),Z3886,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z4930 u12 12) u76 76) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),(R Z5840 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3097,Z6960,Z3097,Z3097⟩⟩,⟨⟨(R u84 Z1035 84),Z4134,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2651 u20 20),Z6128,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3305,Z7207,Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3310,Z7269,(R u1 Z7 1)⟩,⟨(R u29 Z1051 29),Z4174,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R (R Z5042 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u84 Z2663 84),Z6150,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3501,Z7705,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4498,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2083,Z5305,Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6444,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z478,Z3733,Z478,Z478⟩,⟨Z1412,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z5588,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3011,Z6676,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1534 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),(R Z5846 u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3102,(R Z7035 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,Z7374,(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),Z4235,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u99 Z1852 99),Z5068,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2720 113),Z6212,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3572,(R Z7731 u64 64),(R Z270 u38 38)⟩,⟨Z1316,Z4550,Z1316,Z1316⟩,⟨Z2199,Z5441,Z2199,Z2199⟩,⟨(R u88 Z2875 88),(R Z6530 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z531,Z3774,Z531,Z531⟩,⟨(R u84 Z1450 84),(R Z4821 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2335 45),Z5647,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,Z6769,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4027 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z5926,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3183,Z7065,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,Z7539,(R u65 Z64 65)⟩,⟨Z1160,Z4351,Z1160,Z1160⟩,⟨(R u102 Z1969 102),(R Z5173 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2772 102),Z6288,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z321,Z3618,(R Z7768 u64 64),Z321⟩,⟨Z1353,Z4674,Z1353,Z1353⟩,⟨(R u99 Z2233 99),Z5495,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2933 113),Z6602,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z3830,Z564,Z564⟩,⟨(R u93 Z1486 93),(R (R Z4886 u72 72) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z5702,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3060,Z6843,Z3060,Z3060⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4065 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z4988 u12 12) u76 76),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2556 113),Z6002,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3235 u64 64),Z7105,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7589,(R u65 Z115 65)⟩,⟨(R u88 Z1183 88),Z4423,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2047,Z5253,Z2047,Z2047⟩,⟨(R Z2808 u39 39),Z6388,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3706,(R Z7822 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1378,Z4711,Z1378,Z1378⟩,⟨(R Z2268 u12 12),Z5529,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2983,Z6640,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z712 80),Z3874,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5771 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3086,Z6871,Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4103 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u102 Z1751 102),(R (R Z5009 u12 12) u76 76),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6080,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3294,(R Z7157 u64 64),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,Z7312,(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z4186,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5046 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u84 Z2669 84),(R Z6166 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z7710,(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),Z4510,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),Z5310,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z6504,Z2843,Z2843⟩⟩,⟨⟨Z491,Z3741,Z491,Z491⟩,⟨Z1420,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1420,Z1420⟩,⟨(R u109 Z2316 109),(R Z5610 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,Z6683,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z3990 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1553,(R (R Z4954 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5853,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7046,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7385,(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),Z4251,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1856,Z5110,Z1856,Z1856⟩,⟨Z2743,(R Z6230 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u102 Z283 102),Z3585,Z7745,(R u102 Z283 102)⟩,⟨Z1324,Z4574,Z1324,Z1324⟩,⟨(R u99 Z2217 99),Z5452,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u88 Z2881 88),Z6541,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z537 u12 12),Z3797,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1462 u76 76),(R Z4834 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2358 109),(R Z5656 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3043,(R Z6778 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z907 u20 20),(R Z4038 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z5954,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3200,Z7087,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,Z7543,(R u65 Z68 65)⟩,⟨Z1167,Z4367,Z1167,Z1167⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5183,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u102 Z2776 102),(R Z6292 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z340,Z3633,Z7801,Z340⟩,⟨Z1357,Z4682,Z1357,Z1357⟩,⟨Z2243,Z5500,Z2243,Z2243⟩,⟨Z2946,Z6610,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3850,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z4899 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5713,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3067,Z6856,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4071 u12 12) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u88 Z1650 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2575,Z6010,Z2575,Z2575⟩,⟨Z3244,Z7122,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7608,(R u65 Z126 65)⟩,⟨Z1190,(R Z4443 u106 106),Z1190,Z1190⟩,⟨(R (R Z2051 u38 38) u39 39),Z5272,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2815,(R Z6400 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z408 1),Z3712,(R Z7831 u64 64),(R u1 Z408 1)⟩,⟨Z1394,Z4719,Z1394,Z1394⟩,⟨Z2285,Z5547,Z2285,Z2285⟩,⟨(R Z2993 u106 106),(R Z6650 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z724,Z3878,Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z5784,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3090,(R Z6877 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4111 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5015 u12 12) u76 76),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6098 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3298,Z7165,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7346,(R u65 Z19 65)⟩,⟨Z1095,Z4203,Z1095,Z1095⟩,⟨(R Z1840 u35 35),(R (R Z5050 u12 12) u76 76),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u84 Z2673 84),Z6180,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R Z7717 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),Z4531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5426,Z2151,Z2151⟩,⟨(R (R Z2864 u24 24) u64 64),Z6514,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3760,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4766 u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),Z5616,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,Z6692,Z3026,Z3026⟩⟩,⟨⟨Z830,(R Z3998 u72 72),Z830,Z830⟩,⟨(R u29 Z1557 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z5858,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7055,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R Z7394 u64 64),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),Z4322,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5117,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2757 u38 38),Z6244,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3594,Z7749,(R u102 Z293 102)⟩,⟨Z1330,(R Z4654 u106 106),Z1330,Z1330⟩,⟨Z2222,Z5463,Z2222,Z2222⟩,⟨(R u88 Z2886 88),Z6550,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z555,Z3818,Z555,Z555⟩,⟨(R u29 Z1472 29),(R Z4849 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2365 109),Z5669,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3048,(R Z6817 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z924 84),(R Z4046 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1604,(R (R Z4978 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z5964,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3207,Z7096,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z87,Z3422,Z7559,Z87⟩,⟨(R Z1172 u24 24),(R Z4394 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5219,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u102 Z2780 102),Z6360,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u103 Z344 103),Z3641,Z7806,(R u103 Z344 103)⟩,⟨Z1362,Z4691,Z1362,Z1362⟩,⟨Z2248,Z5508,Z2248,Z2248⟩,⟨Z2962,Z6622,Z2962,Z2962⟩⟩,⟨⟨Z671,Z3857,Z671,Z671⟩,⟨(R u93 Z1494 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5734 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3077 u64 64),Z6861,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z979,(R (R Z4079 u12 12) u76 76),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4999 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z6022,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3258,Z7135,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3488,Z7620,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1229 88),Z4451,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5296 u106 106),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2822,Z6418,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z3718,(R Z7841 u64 64),(R u65 Z441 65)⟩,⟨Z1402,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1402,Z1402⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5570 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2997 u106 106),Z6656,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z755 80),Z3882,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2481 80),Z5788,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3094,(R Z6931 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4119 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5019 u12 12) u76 76),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2645,Z6116,Z2645,Z2645⟩,⟨Z3302,(R Z7171 u64 64),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z7370,(R u65 Z24 65)⟩,⟨Z1114,(R Z4226 u106 106),Z1114,Z1114⟩,⟨(R u99 Z1848 99),(R (R Z5054 u12 12) u76 76),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2693 49),Z6192,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z255,Z3559,Z7723,Z255⟩,⟨Z1304,Z4539,Z1304,Z1304⟩,⟨Z2158,Z5433,Z2158,Z2158⟩,⟨Z2868,Z6524,Z2868,Z2868⟩⟩,⟨⟨Z512,Z3764,Z512,Z512⟩,⟨Z1443,(R (R Z4806 u72 72) u106 106),Z1443,Z1443⟩,⟨Z2329,Z5643,Z2329,Z2329⟩,⟨Z3031,(R Z6706 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4011 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z5865,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3179 u64 64),Z7061,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7514,(R u1 Z44 1)⟩,⟨Z1140,(R Z4343 u106 106),Z1140,Z1140⟩,⟨(R u102 Z1965 102),Z5125,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2768 102),Z6268,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z306,Z3614,(R Z7758 u64 64),Z306⟩,⟨Z1343,(R Z4662 u106 106),Z1343,Z1343⟩,⟨(R u99 Z2229 99),(R Z5489 u106 106),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u49 Z2908 49),(R Z6565 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3825,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R Z4864 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z5694,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3052,(R Z6838 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z934,(R (R Z4054 u12 12) u76 76),Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4984 u12 12) u76 76) u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z5988,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3229,Z7101,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7581,(R u1 Z91 1)⟩,⟨(R u88 Z1179 88),Z4407,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5230,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2791,Z6376,Z2791,Z2791⟩⟩,⟨⟨Z354,Z3666,(R Z7816 u64 64),Z354⟩,⟨Z1370,Z4702,Z1370,Z1370⟩,⟨Z2256,Z5518,Z2256,Z2256⟩,⟨Z2970,Z6630,Z2970,Z2970⟩⟩,⟨⟨(R u80 Z708 80),Z3864,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),Z5742,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3082,Z6866,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1735 u38 38),(R (R (R Z5005 u12 12) u76 76) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2603 113),Z6030,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3263,Z7149,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3495,(R Z7632 u64 64),(R Z164 u20 20)⟩,⟨(R u88 Z1236 88),Z4470,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2064 103),Z5301,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2829 103),Z6430,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z3726,(R Z7848 u64 64),Z455⟩,⟨Z1408,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z5577,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3003,Z6668,Z3003,Z3003⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z3899 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1530 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),(R Z5842 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3098,(R Z6970 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u84 Z1039 84),Z4143,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1818,Z1818⟩,⟨(R Z2652 u20 20),Z6132,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3306,Z7219,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40689 ok40689)
