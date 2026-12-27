import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 7822230214356251344912) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 15972810760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3020005387) (lf 954852740864573456) (lf 3020005387) (lf 3020005387)) (node (lf 12148170917) (lf 7527091324072197799966) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158293) (lf 9372081032898448162936) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827109511255) (lf 140750776483862) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182981059645083369476) (lf 1144008874291871788) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 112161460944936) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1130512369127571492) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 114362497499206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368103) (lf 1117004870861127756) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8265096203806836424750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 109960827043856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 136352327729216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139654017663206) (lf 1062946278478807052) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918813498284261508) (lf 756694358199435294) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16577388723) (lf 7822338308443889827870) (lf 16577388723) (lf 16577388723)) (node (lf 12618104422856248672278) (lf 1269768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 114360215797796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156136825651220) (lf 1135006073083625524) (lf 156136825651220) (lf 156136825651220)) (node (lf 1135012671898681516) (lf 98967589650476) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114603743) (lf 11141341222) (lf 17114603743) (lf 17114603743)) (lf 141304359002361)) (node (node (lf 8486322024707295297670) (lf 15033172003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7896071253637961613364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 2097403) (lf 6912794663) (lf 6912794663)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 6641584558137745408030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879004368910) (lf 117661435084876) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157))) (node (node (lf 6420178585566483398790) (lf 10603749406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711688373) (lf 138549069316126) (lf 16711688373) (lf 16711688373)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 206716307161192) (lf 8560226090190170095654) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15100797073) (lf 954868679756480547) (lf 15100797073) (lf 15100797073)) (node (lf 12819292319) (lf 9371846803936382615596) (lf 12819292319) (lf 12819292319)) (node (lf 17248821469) (lf 138004279984232) (lf 17248821469) (lf 17248821469)) (lf 3162371)) (node (node (lf 1044931881915957412) (lf 1144050655733727352) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 1044912086343319560) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 89620801413150) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 139652204838996) (lf 114912656949392) (lf 114912656949392)) (node (lf 139104933028053) (lf 114361021104148) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97316511015053) (lf 13087604776) (lf 97316511015053) (lf 97316511015053)) (node (lf 11585104751533025017898) (lf 9297969753449839362088) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 15570698344) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 1135012670153392192) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (lf 3260681)) (node (node (lf 59926403964941) (lf 9150341744470226436112) (lf 59926403964941) (lf 59926403964941)) (node (lf 127557309112518) (lf 8265105215404137693238) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 936839987327189000) (lf 16040960235) (lf 16040960235)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 9371756716550672252944) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 8265096213702441074752) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 1099005860212703240) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 16443154597) (lf 9150404802561591132190) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 16844488712) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 2097174) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47830836371463) (lf 11678277678) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389140541) (lf 9150539916047970631720) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 14093884496544365527102) (lf 127557308317776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724199943) (lf 1008922875703066708) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 117659421818926) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 140754334384208) (lf 16443547845) (lf 16443547845)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 97318524477583) (lf 116557896908816) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747527) (lf 9372062987713613070400) (lf 7449747527) (lf 7449747527)) (node (lf 139654017630382) (lf 114358605185036) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 900809546275553310) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 9371864810638310735902) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 138004279394312) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 17181212708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1288063580368977934) (lf 954863187500105782) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 7896026213243641315372) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 1130533259983028262) (lf 17114587295) (lf 17114587295)) (lf 141304358969537)) (node (node (lf 57727112241161) (lf 1117015863829921888) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 9298023803242437673012) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 97318524493969) (lf 9150341752166807830558) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510223433) (lf 9371954907919625748556) (lf 6510223433) (lf 6510223433)) (node (lf 68727597867093) (lf 1098975075632054286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206245908614) (lf 1134993975838007326) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1581225) (lf 9372080983420424912926) (lf 1581225) (lf 1581225)) (node (lf 1827037) (lf 16845471756) (lf 1827037) (lf 1827037)) (node (lf 16712130805) (lf 135251071254566) (lf 16712130805) (lf 16712130805))) (node (node (lf 1843393) (lf 963875879145463872) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 138005219508342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)) (node (node (lf 7181017131) (lf 6346391609265000529936) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 7822284278442500816950) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1044913185854963720) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))) (node (node (node (lf 9740205152083120300036) (lf 774708755769425936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 16375513108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940557) (lf 864785697394393132) (lf 14026940557) (lf 14026940557)) (node (lf 1548443) (lf 7822284270745919422504) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 140747891392526) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 1099005864239333480) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1144019866924638272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559281) (lf 7084369475098456277038) (lf 17248559281) (lf 17248559281)) (node (lf 7315726437) (lf 13288824902) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 11068532865973856059404) (lf 7527046280379342618640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 876619) (lf 136351656640566) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 114361021104136) (lf 16040943787) (lf 16040943787)) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 9371765723749927010320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 9371900858127027437632) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 9002650696090946486284) (lf 8523735147) (lf 8523735147))) (node (node (lf 95117487743115) (lf 13087408144) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 7822284265248361283614) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184283858) (lf 91269867290632) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204444672243) (lf 9002758795676143108132) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256777044239291965458) (lf 918833290969448500) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 499757) (lf 136350717116456) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 140748495478820) (lf 6510338079) (lf 6510338079)) (node (lf 141304358887647) (lf 17181573200) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 100617059377319) (lf 1135023665269669972) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 9371954891426951331886) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 16846258284) (lf 7449944167) (lf 7449944167)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 117657408552976) (lf 131403384971407) (lf 131403384971407)) (node (lf 5033746447) (lf 136352864600136) (lf 5033746447) (lf 5033746447)) (node (lf 7986896947) (lf 96766552883214) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080497675) (lf 918821190502998046) (lf 2080497675) (lf 2080497675)) (node (lf 16711606453) (lf 9298113863140357341214) (lf 16711606453) (lf 16711606453)) (node (lf 135254830145746) (lf 138005219033096) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957968232630) (lf 936845490657034278) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551960982613777367054) (lf 1116992774085738550) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341879) (lf 7379562415175108132908) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 140748629696550) (lf 193520556818524) (lf 193520556818524)) (lf 141304224555201)) (node (node (lf 11342766245) (lf 16644333688) (lf 11342766245) (lf 11342766245)) (node (lf 963880284776317062) (lf 9371864822732938641460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781959) (lf 1130537662727225452) (lf 16577781959) (lf 16577781959)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 106114751766673) (lf 6715389548831227346974) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 9372062994310682837068) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 114358739402766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 878297596123529256) (lf 44531361898509) (lf 44531361898509)) (node (lf 1116998272919437480) (lf 8264916056523206393896) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1810587) (lf 1130538755796418572) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 1153052357631524902) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 123156845821996) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 936856485035114564) (lf 1876163) (lf 1876163)) (lf 3416479)) (node (node (lf 11611234443) (lf 86871082516496) (lf 11611234443) (lf 11611234443)) (node (lf 12101424440460528091144) (lf 9298023804341949300790) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1117020816129425608) (lf 11811340296) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473729))) (node (node (node (lf 11476770955) (lf 878300893047848976) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 7527082316872943042590) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 138553498501216) (lf 14295916691) (lf 14295916691)) (node (lf 9298276040563618513108) (lf 891803990382395414) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1543675923) (lf 963864889196724268) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 9371810772940340330536) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1269780) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 140753998577782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 1135017065582231619) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1130534361642156102) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 95119232770189) (lf 9371720687753653223440) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 9372080996614564446262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 135251742343176) (lf 68726792233005) (lf 68726792233005)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 123158187999296) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 792723703766220812) (lf 8523735087) (lf 8523735087))) (node (node (lf 112709673787525) (lf 1134986279256612880) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437260579116744491030) (lf 9298023791147809767454) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 138001863180296) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1098975077108449316) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 7379481350381815316524) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 891803996086911014) (lf 1040479) (lf 1040479)) (node (lf 9445881521099734106302) (lf 17181802604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 14362632278) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 7084369478396991160372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 16846323828) (lf 7986864231) (lf 7986864231)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 139647641436176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322848423588385046542) (lf 9372081006510169096264) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577880275) (lf 792723703900438542) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387271) (lf 963857187447791646) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499305) (lf 123155906297886) (lf 1499305) (lf 1499305)) (node (lf 778333) (lf 1130494775330652172) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 140749300875302) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 900825483422752832) (lf 1302673) (lf 1302673)) (node (lf 12953575599) (lf 9150449846254446313516) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 138002669371472) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171569856)) (node (node (lf 11879653541) (lf 16913031292) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 140754334695542) (lf 57731139051561) (lf 57731139051561)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912544912) (lf 94568603549726) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 9298167936022699835476) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 17181032462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023080250851340) (lf 918826693899681832) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 516147) (lf 7084360464600666636328) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1130512367651176462) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 13960085584) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351843) (lf 13087801408) (lf 1351843) (lf 1351843)) (node (lf 21475369020) (lf 139649520484396) (lf 21475369020) (lf 21475369020)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 8633859947400709554314) (lf 7084306408210998558736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035271) (lf 9371864823832450269238) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 1098968476816801800) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178821))) (node (node (node (lf 13624500363) (lf 900799095143686160) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 9372081019704308629600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 114361021104150) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704425491) (lf 1116987276527599660) (lf 5704425491) (lf 5704425491)) (node (lf 1400987) (lf 9298059825442386935848) (lf 1400987) (lf 1400987)) (node (lf 1024093) (lf 747687708499165220) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345131228) (lf 127556503011396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855906) (lf 13691543628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 140754334302278) (lf 7852564517) (lf 7852564517)) (lf 3293463)) (node (node (lf 97318390243469) (lf 9297942718657935556624) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 9298059838636526469184) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 13959299080) (lf 130307900154029) (lf 130307900154029)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 98965710602256) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 9150503900445091135552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 16375513096) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5167489035) (lf 954870333050617872) (lf 5167489035) (lf 5167489035)) (node (lf 16443154611) (lf 7822239229252087496734) (lf 16443154611) (lf 16443154611)) (node (lf 64327672045637) (lf 85221546491912) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511223) (lf 13959299094) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30238650327059) (lf 1144021519279570988) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 9371864816135868874792) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 11007123492) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 127556637229126) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 1135019267223158860) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 116559910174766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1130533262801600592) (lf 16443613413) (lf 16443613413)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842320922066958) (lf 112159850332176) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132620) (lf 138551351017536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 1098975075497836556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046280383705464964) (lf 810737553727979550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577454263) (lf 112160789856286) (lf 16577454263) (lf 16577454263)) (node (lf 12618104419007622332438) (lf 1007624) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135805995245751) (lf 127554355527716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651212) (lf 1144013272338382900) (lf 156136825651212) (lf 156136825651212)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 16845684774) (lf 15101321375) (lf 15101321375)) (lf 141304359002337)) (node (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1062977063663534184) (lf 16040927463) (lf 16040927463)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 97318524526761) (lf 7084306415907579953182) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 936845489046421518) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 711647915559436422) (lf 13087522846) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482921) (lf 139648580960286) (lf 1482921) (lf 1482921)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315)) (node (lf 206716307144808) (lf 1153035864956862502) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 15101075615) (lf 954868685058244672) (lf 15101075615) (lf 15101075615)) (node (lf 17114325175) (lf 8265060173910305767468) (lf 17114325175) (lf 17114325175)) (node (lf 17248821457) (lf 138004548419692) (lf 17248821457) (lf 17248821457)) (lf 3187075)) (node (node (lf 1400875) (lf 1144052854756982908) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9298276004821570879540) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 738668406630367240) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 116559171977283) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 8264925058224903012382) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159329734800) (lf 9372081013107238862932) (lf 123159329734800) (lf 123159329734800)) (node (lf 139104933028021) (lf 135251742343188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879456911) (lf 810742494416699427) (lf 11879456911) (lf 11879456911)) (node (lf 1564861) (lf 7084369471799921393704) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 16376004724) (lf 2089211) (lf 2089211))) (node (node (lf 29140078370853) (lf 1135012667535679552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581233) (lf 98967723868206) (lf 1581233) (lf 1581233)) (node (lf 1990851) (lf 140750642962500) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 59926403915789) (lf 9371702673355143708688) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112516) (lf 117659958689846) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726091) (lf 11140382728) (lf 15906726091) (lf 15906726091)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 7084369458605781860368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 140753058463752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167489029) (lf 9663963152) (lf 5167489029) (lf 5167489029)) (node (lf 1098981675319574692) (lf 9297978755151535980574) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206597) (lf 16844505096) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 792724804888477732) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 9298113868637915480104) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 129756331606096) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 56628540203047) (lf 14228414548) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 123156980039726) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 15570526312) (lf 16443547813) (lf 16443547813)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 9150539902853831098384) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436399631) (lf 9372081002112122585152) (lf 5436399631) (lf 5436399631)) (node (lf 1144045712696983726) (lf 9002947933666353479692) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 900806791725080606) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 138004547862536) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 9003056033251550101540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1288081172555022350) (lf 1008906383028650038) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523358271) (lf 8264961094718503436332) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297)) (lf 141304358772929)) (node (node (lf 57727112224777) (lf 1117015860944044099) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 9371810779537410097204) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527)) (lf 3309867))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783057) (lf 9297915704756752678942) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436416017) (lf 136353133035596) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 1107982274886811662) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 783713206178758790) (lf 1144001175226966046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711688361) (lf 7084324435803647606824) (lf 16711688361) (lf 16711688361)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 17181229094) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15101075601) (lf 1008911876090232867) (lf 15101075601) (lf 15101075601)) (node (lf 9371810785588483047582) (lf 116559775957036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 17181311131) (lf 1892581) (lf 1892581)) (lf 3260675)) (node (node (lf 7181033515) (lf 6641539514444890226704) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 1098956382188716040) (lf 136904835899561) (lf 136904835899561)) (lf 3375425))) (node (node (node (lf 1006739467) (lf 774698305241579536) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 9371729702649489375262) (lf 12282388627) (lf 12282388627)) (node (lf 102158438002440724053245970) (lf 138552827412566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 2097172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14027202705) (lf 954857689941966892) (lf 14027202705) (lf 14027202705)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 137999849668628) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 140753059053672) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 13422362659) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 16845946950) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 97318390292645) (lf 94567664025616) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 138550679928886) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1441800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 7379562399781945344016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 8265105220901695832128) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324271) (lf 96766418649100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112709673787531) (lf 1116982327450206224) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258007) (lf 8265006123018195828766) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154714497220) (lf 137999849668616) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775538391) (lf 1153012775078117412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044238822162438) (lf 954862087988478004) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107757) (lf 138549740404776) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 96768164585510) (lf 778327) (lf 778327)) (node (lf 141304358887615) (lf 1153055658985029712) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 96218610196615) (lf 1144030864524427348) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377247941) (lf 136351119769646) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 15973179502) (lf 7986815079) (lf 7986815079)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 123154966773776) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449698319) (lf 138551887888456) (lf 7449698319) (lf 7449698319)) (node (lf 16577896691) (lf 891790796242731022) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080497671) (lf 918841536971112478) (lf 2080497671) (lf 2080497671)) (node (lf 12953510057) (lf 8265105202209998159902) (lf 12953510057) (lf 12953510057)) (node (lf 135254360342726) (lf 17181138952) (lf 135254360342726) (lf 135254360342726)) (node (lf 9150697582724241866934) (lf 11812519974) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 7527136367765052981292) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 140754334040102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956119745)) (node (node (lf 128104447402149) (lf 16644595832) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 8265096207105371308084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781927) (lf 1130537662861443182) (lf 16577781927) (lf 16577781927)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 106114751733905) (lf 7379472335485979164702) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395921) (lf 8265105231896812109908) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434528969722038816768052) (lf 9002947934765865107470) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898505) (lf 864783498371137576) (lf 44531361898505) (lf 44531361898505)) (node (lf 516157) (lf 7379481348182792060968) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 140747891376140) (lf 1827027) (lf 1827027)) (node (lf 17249018101) (lf 1153056755678101542) (lf 17249018101) (lf 17249018101))) (node (node (lf 319523) (lf 12885426211) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 9371954890327439704108) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 1130517868833275972) (lf 1876131) (lf 1876131)) (lf 3449251)) (node (node (lf 15772000427) (lf 9150296708473952649232) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023240) (lf 109963377180726) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425576) (lf 108856348950536) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3506497))) (node (node (node (lf 13624254603) (lf 819744752043212816) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 139653010145376) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513076) (lf 11140382742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161436819) (lf 1008900885470511148) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 7527172394363048755240) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 138004547862548) (lf 761941) (lf 761941)) (node (lf 141304224719037) (lf 108864805060676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229502117) (lf 1144024264971190339) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (lf 3162391)) (node (node (lf 130303739125925) (lf 7527055287578597376016) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 17181310984) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 9150449830861283524624) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182190) (lf 792724803277864972) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112711552868493) (lf 1144003925214478352) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 9371810767442782191646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426781003799) (lf 138001997414408) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440087) (lf 1107982276363206692) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269899) (lf 12080930868) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 1130512369261789222) (lf 778271) (lf 778271)) (node (lf 9445881521099733975230) (lf 17181868148) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322024707362447522) (lf 14362894422) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 9297978767246163886132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 16846340214) (lf 7449927719) (lf 7449927719)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3342711) (lf 13221601413) (lf 13221601413)) (node (lf 8781442908838841073806) (lf 9298275985030361579536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182422974478) (lf 8265096220299510841420) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938927759) (lf 1008895937332641822) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711606441) (lf 9150593953745941037086) (lf 16711606441) (lf 16711606441)) (node (lf 761939) (lf 96766419492876) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 107763280150566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1581215) (lf 900827140743299136) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 1441947) (lf 15101321425) (lf 15101321425)) (lf 1157564759124213952)) (node (node (lf 128104984289445) (lf 17046986878) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 9150593965840568942644) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 738667307118723080) (lf 66527500509225) (lf 66527500509225)) (lf 3424565))) (node (node (node (lf 108862792384647) (lf 3473791) (lf 108862792384647) (lf 108862792384647)) (node (lf 864788446912512144) (lf 9150359766565317345310) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 123709085524113) (lf 9371954912317672259668) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664576181) (lf 1153055654555844622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250851336) (lf 954855490918711336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516139) (lf 7527082322370501181480) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 936833944174329870) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 1098992670099800144) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1116998268757737507) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 9372062976718496792620) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (lf 3383707)) (node (node (lf 1417261) (lf 7379454313390888255504) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 8265096208204882935862) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1117020815994978472) (lf 140748494503944) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195205))) (node (node (node (lf 7453250302387237781643) (lf 918823943845543952) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363464594523139899412) (lf 9150395795362336374814) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1744981) (lf 138555109113976) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 1441814) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3556941829) (lf 1116999921515298860) (lf 3556941829) (lf 3556941829)) (node (lf 2056363) (lf 9371846801737359360040) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131196) (lf 130855037943876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412490009117514285188) (lf 13690830915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 13959913552) (lf 15906709733) (lf 15906709733)) (lf 3326231)) (node (node (lf 130304007577765) (lf 9371729694952907980816) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1044949469739221000) (lf 139104127590605) (lf 139104127590605)) (lf 3424599))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 9150395787665754980368) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 9298077853035035983936) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598572) (lf 16509747208) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140957189) (lf 963859940119330832) (lf 1140957189) (lf 1140957189)) (node (lf 134702322573477) (lf 8264961087021922041886) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 85221680726024) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440279127) (lf 140751447654422) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 47832446984211) (lf 1008901980485435427) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 8265096200508301541416) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1044925283906158628) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529118) (lf 135253218738246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30239321546759) (lf 1144026468625399884) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 9371900848231422787630) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 9298077826646756917264) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 139650862661696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1107982274752593932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891648401546) (lf 819744752982736926) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577388711) (lf 9150503881753393463326) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856248573974) (lf 2056200) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310323415) (lf 134151425392676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279072875734794252) (lf 1144021519816441908) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592311) (lf 9371756731943835041836) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1044926383417786406) (lf 17114587351) (lf 17114587351)) (lf 141304359002305)) (node (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839069255) (lf 105565196386356) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783085) (lf 7822176178857304195102) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 9150593979034708475980) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415221) (lf 11812323342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 783705509597364358) (lf 1116982328389730334) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711590057) (lf 9298275992726942973982) (lf 16711590057) (lf 16711590057)) (node (lf 680011) (lf 1130517865075179532) (lf 680011) (lf 680011)) (node (lf 141303956300021) (lf 127554489745446) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1581201) (lf 954868679756505152) (lf 1581201) (lf 1581201)) (node (lf 12819226783) (lf 112161729380396) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 138004682637422) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195139)) (node (node (lf 3154485291) (lf 1144052856904466556) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 9372080995515052818484) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 747675606019325960) (lf 136904835915977) (lf 136904835915977)) (lf 3391803))) (node (node (node (lf 9740205152082650513412) (lf 734173610343907344) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 95668115193886) (lf 12282405043) (lf 12282405043)) (node (lf 123159329702032) (lf 123159664394326) (lf 123159329702032) (lf 123159329702032)) (node (lf 136905641205973) (lf 13959299092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14026940559) (lf 810742501865848876) (lf 14026940559) (lf 14026940559)) (node (lf 1548467) (lf 7379562412976084877352) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130537656418992142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 16510222454) (lf 2056435) (lf 2056435))) (node (node (lf 55528894308389) (lf 1144019866924613667) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559281) (lf 9297969756748374245422) (lf 17248559281) (lf 17248559281)) (node (lf 1990819) (lf 140754334285892) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 11068316684945203691532) (lf 7084324422609508073488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1098969576328445960) (lf 15906726059) (lf 15906726059)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 100065222246416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 9150539929242110165056) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 140753461166088) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5167751181) (lf 10939924496) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 90170355646472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632915856606773254) (lf 819754099167117364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499765) (lf 123156577386536) (lf 499765) (lf 499765)) (node (lf 794719) (lf 1130537657895387172) (lf 794719) (lf 794719)) (node (lf 141304358953183) (lf 134154378182736) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 9150593962542034059310) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 16846225512) (lf 15369543845) (lf 15369543845)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155279) (lf 9298113855443775946768) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747471) (lf 112163608428616) (lf 7449747471) (lf 7449747471)) (node (lf 7986913395) (lf 17181016076) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080514063) (lf 900827138461597726) (lf 2080514063) (lf 2080514063)) (node (lf 12953510069) (lf 116558836432926) (lf 12953510069) (lf 12953510069)) (node (lf 1108007568553951430) (lf 138004682096648) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 1153049058962374692) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1288081174635470870) (lf 12215148598) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309039) (lf 100067101294636) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1130537658029604902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224751841)) (node (node (lf 1333088032240467976) (lf 1135030262339436640) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 127007083520135) (lf 109963242962996) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 140754334580840) (lf 16040911047) (lf 16040911047)) (lf 3391789))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 106114751766697) (lf 9371702681051725103134) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223377) (lf 138552156323916) (lf 6510223377) (lf 6510223377)) (node (lf 66528305913909) (lf 140749300678670) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 774711505823563816) (lf 1187857) (lf 1187857)) (node (lf 2040001) (lf 7379472340983537303592) (lf 2040001) (lf 2040001)) (node (lf 1810635) (lf 1130534357749841932) (lf 1810635) (lf 1810635)) (node (lf 17249018103) (lf 9003056034351061729318) (lf 17249018103) (lf 17249018103))) (node (node (lf 123158188507280) (lf 1008911880586788928) (lf 123158188507280) (lf 123158188507280)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 17181925552) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 90068884478223274941366282) (lf 6715326490739862650896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 11811323912) (lf 128108474212521) (lf 128108474212521)) (lf 3408193))) (node (node (node (lf 2885787659) (lf 783705504496336912) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 6715425577628246376478) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 139652339056726) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 96768029392918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 936845489248256140) (lf 954857684640227372) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1564851) (lf 105564391079976) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 138001997414420) (lf 794717) (lf 794717)) (node (lf 14020088513050675216444) (lf 1108016362028974190) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 13423108168) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 97318390292621) (lf 9150359758868735950864) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 139650191573046) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 127555160834056) (lf 1941613) (lf 1941613)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7527136352371890192400) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 117660629778496) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 936825693675880460) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 1116999919636250640) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170161703) (lf 105563719991326) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269653364932) (lf 11812429832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672231) (lf 11812503588) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10256777044239291965446) (lf 963869287243235380) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1024061) (lf 139649252048936) (lf 1024061) (lf 1024061)) (node (lf 8523604055) (lf 138000521805862) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388959) (lf 1153056758496673872) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 127005338443943) (lf 1144030866671910996) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289221) (lf 138550143057966) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 16846274670) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 136349106503696) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449665551) (lf 139651399532616) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 9529638926) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154370575) (lf 954852741804097566) (lf 3154370575) (lf 3154370575)) (node (lf 1581239) (lf 117658348077086) (lf 1581239) (lf 1581239)) (node (lf 135254830145734) (lf 698136016963354636) (lf 135254830145734) (lf 135254830145734)) (node (lf 9372063017957162926262) (lf 1044931881714122790) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14966579343) (lf 1144014371850010678) (lf 14966579343) (lf 14966579343)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818512) (lf 138001864065092) (lf 193520556818512) (lf 193520556818512)) (lf 1157564759124410592)) (node (node (lf 11879653543) (lf 16912769148) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 140754334629998) (lf 15503777959) (lf 15503777959)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 864788446912544936) (lf 7527046288075924013086) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750363153) (lf 123159530176596) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 1153035863346249742) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361882121) (lf 900812289283219496) (lf 44531361882121) (lf 44531361882121)) (node (lf 499763) (lf 8264925063722461151272) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 16712114409) (lf 936857585956028486) (lf 16712114409) (lf 16712114409))) (node (node (lf 352291) (lf 12886237248) (lf 352291) (lf 352291)) (node (lf 175926223028284) (lf 136350985551916) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 13154607172) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 11745452171) (lf 9297870661063897497616) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 96768029392904) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522881))) (node (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 7896017198347805163550) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 9298276029010826690656) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618382004) (lf 140748628738070) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 115460667555987) (lf 11544059948) (lf 115460667555987) (lf 115460667555987)) (node (lf 1466539) (lf 7822320299542938452008) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 137999849668630) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653533) (lf 114362363281476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229436549) (lf 954875284275494988) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (lf 3211543)) (node (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 109964048269376) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 13153894408) (lf 139104127639757) (lf 139104127639757)) (lf 3342675)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9298167925027583557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485231) (lf 936845488912203788) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 1143993478645571600) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503578646) (lf 109961766567966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 114359611817992) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 140749300858916) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156134677839884) (lf 13087703092) (lf 156134677839884) (lf 156134677839884)) (node (lf 16980091061) (lf 7379508371979579588652) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 936839992360697894) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 17181884534) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486285992611741450374) (lf 1135024764781297750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 7527136372163099492404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 2097307) (lf 7986798663) (lf 7986798663)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 9372062961325334003728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879407054862) (lf 9371900864724097204300) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16309182643) (lf 792724803412082702) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 96217938911371) (lf 96217938911371)) (node (lf 2039991) (lf 9371954882630858309662) (lf 2039991) (lf 2039991)) (node (lf 761931) (lf 138000521592844) (lf 761931) (lf 761931)) (node (lf 1693419988264583272) (lf 1153030367398641702) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1843359) (lf 918839888039215168) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 9150485875051465343020) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 2056368) (lf 17248821471) (lf 17248821471)) (lf 1157564758855778496)) (node (node (lf 15637749925) (lf 17046683715) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004680) (lf 747674506507681800) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 864788446778294416) (lf 9297933719155262193694) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123159329734856) (lf 136353669906516) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 11811340308) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250834952) (lf 11275624488) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1007679) (lf 7822230227550390878248) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 1130517865209397262) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1107999869354557520) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1116998271643877440) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 9372080991117006307372) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 24741897609229) (lf 8264898028930557345808) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699792580) (lf 116560447045686) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449976939) (lf 96768163627016) (lf 7449976939) (lf 7449976939)) (lf 3342661))) (node (node (node (lf 1155085) (lf 918813493921603600) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785700) (lf 9297969747952281223198) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135158341) (lf 139654620758136) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 130853695766550) (lf 2023543) (lf 2023543))) (node (node (lf 5704425477) (lf 1135001675037114412) (lf 5704425477) (lf 5704425477)) (node (lf 2056347) (lf 7822338313941447966760) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138000521789476) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345000124) (lf 135253084520516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526037914533249156) (lf 13691805772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 8265060175009817395246) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 16846028880) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 103915728511117) (lf 7084360451406527102992) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 140751447654408) (lf 139104127590573) (lf 139104127590573)) (lf 3359067))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 9297969740255699828752) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 9371864829330008408128) (lf 114912724082829) (lf 114912724082829)) (node (lf 1067481769849749676) (lf 2097160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3020038157) (lf 1008895936393117712) (lf 3020038157) (lf 3020038157)) (node (lf 12685058213) (lf 100066161770526) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262509879316) (lf 137998238859272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440148023) (lf 16509747222) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650327047) (lf 1008913530592428078) (lf 30238650327047) (lf 30238650327047)) (node (lf 532541) (lf 116559507521576) (lf 532541) (lf 532541)) (node (lf 1135030266232471756) (lf 1130531060825522212) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14093884496544902398014) (lf 17181491270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628540153895) (lf 963886879429279828) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747322053) (lf 8265105211006091182126) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1130537660848177232) (lf 15906676901) (lf 15906676901)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 9371864802941729341456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898083468) (lf 9298276011418640646208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663150) (lf 140749300662284) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828891648401540) (lf 864780749256523806) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968418983) (lf 9298077834343338311710) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 127553751547912) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323383) (lf 135250937036836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 864791194952532022) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7379517379178834346028) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130531060959739942) (lf 14967038111) (lf 14967038111)) (lf 141304358969569)) (node (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 9150449850652492824628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863)) (lf 3457321))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 97318524526737) (lf 92369580261406) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448785) (lf 9298167931624653324364) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867109) (lf 1044931880103510030) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 783713206245908618) (lf 1134996726899245086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 2039989) (lf 9372062969021915398174) (lf 2039989) (lf 2039989)) (node (lf 12765696389844770111562) (lf 10403020812) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775554793) (lf 134151559610406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843345) (lf 963875884313002048) (lf 1843345) (lf 1843345)) (node (lf 17114325167) (lf 9371864818334892130348) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 138005085290612) (lf 843843) (lf 843843)) (lf 3219847)) (node (node (lf 3020251147) (lf 6198817656675055681552) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 96766552817672) (lf 128108608430249) (lf 128108608430249)) (lf 3506491))) (node (node (node (lf 9740205152083120300038) (lf 711647910458277904) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12148170899) (lf 9150368773764572102686) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 140751447654420) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114910844559503) (lf 819749701120606252) (lf 114910844559503) (lf 114910844559503)) (node (lf 1548459) (lf 7527136365566029725736) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 1130538755930636302) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 2097328) (lf 2056427) (lf 2056427))) (node (node (lf 88255274378863047984037892) (lf 1144019869408149568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2105537) (lf 9371756733043346669614) (lf 2105537) (lf 2105537)) (node (lf 8929278100447367282850) (lf 1130517868967493702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178765)) (node (node (lf 11068532865973856059428) (lf 7379472327789397770256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 630859) (lf 9150593966940080570422) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 140748628738056) (lf 16040943819) (lf 16040943819)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 9150404794865009737744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 9298113881832055013440) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 792711609138135052) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 7527136360068471586846) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963908) (lf 137999715434504) (lf 120960574963908) (lf 120960574963908)) (node (lf 113038991888536552793096246) (lf 8560036937906308562980) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777031044682629126) (lf 864790095440904244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389107765) (lf 9371954888128416448552) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1130538757407031332) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953151) (lf 135253889826896) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811120682653817520134) (lf 1117009266760155220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 9298167915131978907694) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 15838961772) (lf 1892455) (lf 1892455)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221903) (lf 9371900831738748370960) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449698375) (lf 123158724870216) (lf 7449698375) (lf 7449698375)) (node (lf 7986896979) (lf 96766552866830) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 918823944785068062) (lf 3154255887) (lf 3154255887)) (node (lf 1499317) (lf 9150539910550412492830) (lf 1499317) (lf 1499317)) (node (lf 122060220809414) (lf 138005084798984) (lf 122060220809414) (lf 122060220809414)) (node (lf 9372063017957968363702) (lf 1153052357497307172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1288081174635470862) (lf 13087719478) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4228309023) (lf 9297978762848117375020) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 1130538757541249062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224751809)) (node (node (lf 1333122667058085924) (lf 1135030264486920288) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911015) (lf 1130534364192292972) (lf 16040911015) (lf 16040911015)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 97318390276241) (lf 6641602572536254922782) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 139651667968076) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329300533) (lf 107761669537806) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039977) (lf 7527046293573482151976) (lf 2039977) (lf 2039977)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 16712130793) (lf 1153049059096592422) (lf 16712130793) (lf 16712130793))) (node (node (lf 1335331) (lf 1008911876090257472) (lf 1335331) (lf 1335331)) (node (lf 175926223028284) (lf 9371909854331165917228) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 11745468587) (lf 7822131135164449013776) (lf 11745468587) (lf 11745468587)) (node (lf 12101532530700077023300) (lf 9150449851752004452406) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835670185) (lf 91262015422472) (lf 136904835670185) (lf 136904835670185)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 810737552788455440) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 136354475212896) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 11006148630) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 963864884028997667) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 138002668584980) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 140753461706862) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 1130533262130511942) (lf 7047258149) (lf 7047258149)) (lf 3522833)) (node (node (lf 130304007577771) (lf 9297933711458680799248) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 9298276005921082507318) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 134152230699016) (lf 68726792478765) (lf 68726792478765)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9150548936441364922432) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 96766418665484) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 1134996725959720976) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633159703) (lf 9150449838557864919070) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184283844) (lf 16845766664) (lf 134155184283844) (lf 134155184283844)) (node (lf 140204444672215) (lf 1044931881579905060) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 9298275998224501112872) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106334) (lf 17181769832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 1008923975214694486) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377182341) (lf 139649654702126) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 16375832692) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 138548129792016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054918) (lf 9372062992111659581512) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662515) (lf 6125057700878335901710) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 963859941058854942) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711688375) (lf 9298122870339612098590) (lf 16711688375) (lf 16711688375)) (node (lf 1108007568553951430) (lf 137998104690700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 1098975077242667046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581552459918) (lf 900825489529700416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 105564659515436) (lf 8523341855) (lf 8523341855)) (node (lf 193520556802128) (lf 138001998282822) (lf 193520556802128) (lf 193520556802128)) (lf 1157564759124410560)) (node (node (lf 15637749927) (lf 16912449603) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 140753864188020) (lf 1908841) (lf 1908841)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 797232803100295312) (lf 7895981169550786134046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556937) (lf 9150593983432754987092) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320661) (lf 127552879132686) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1224988445433233416) (lf 900827139132686376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1007677) (lf 95668786282536) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1130511268139532302) (lf 2056415) (lf 2056415)) (node (lf 17249018089) (lf 13288996934) (lf 17249018089) (lf 17249018089))) (node (node (lf 417827) (lf 12885450816) (lf 417827) (lf 417827)) (node (lf 21475369022) (lf 138550008840236) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 16845930564) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 15772016811) (lf 9371657637358869921808) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 112162400469046) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150634525732254580904) (lf 11006148616) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 864770297789153296) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 8264952079822667284510) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 9372063005305799114848) (lf 16309182611) (lf 16309182611)) (node (lf 9150688575524852891828) (lf 108863462883350) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3556941843) (lf 13087637548) (lf 3556941843) (lf 3556941843)) (node (lf 1466523) (lf 109962437656616) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 17181925398) (lf 761933) (lf 761933)) (node (lf 141304224653501) (lf 1153035866970128452) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6641602578041397330052) (lf 1008918479804039244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 9371810776238875213870) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 140750777180230) (lf 7852564549) (lf 7852564549)) (lf 3277079)) (node (node (lf 103915728511141) (lf 9150368766067990708240) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 9150485886046581620800) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 13288128520) (lf 139104127639725) (lf 139104127639725)) (lf 3539285)))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 11142112669538808283150) (lf 9371810759746200797200) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 9371954901322555981888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773452463) (lf 11812306956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774698310208405636) (lf 1144021517400522768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 9150485867354883948574) (lf 12282388647) (lf 12282388647)) (node (lf 12618104422856248672326) (lf 138002668584968) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310421719) (lf 108862657576996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 156136825323532) (lf 1116991674574110772) (lf 156136825323532) (lf 156136825323532)) (node (lf 16980091053) (lf 7896017206044386557996) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1130517866820010022) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 1153052362060709992) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 1144031966183538774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 7822284277342989189172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 2097275) (lf 7986798631) (lf 7986798631)) (lf 3211559))) (node (node (node (lf 107763146522757) (lf 3449251) (lf 107763146522757) (lf 107763146522757)) (node (lf 8781505959783715618958) (lf 9372080975723843518480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879407022094) (lf 8265105227498765598796) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9224480056519836713138) (lf 8560036925811680657422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581237) (lf 136350046027806) (lf 1581237) (lf 1581237)) (node (lf 1007709) (lf 1130511268005314572) (lf 1007709) (lf 1007709)) (node (lf 206716307161204) (lf 114360350015526) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12953313425) (lf 918839882200670272) (lf 12953313425) (lf 12953313425)) (node (lf 12819292335) (lf 9298059827641410191404) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 127555161251944) (lf 15101305041) (lf 15101305041)) (lf 1157563659344150720)) (node (node (lf 15637815465) (lf 1135043456478969976) (lf 15637815465) (lf 15637815465)) (node (lf 40136939708425) (lf 136351522422836) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004648) (lf 96766418583560) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359031))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 138552693194836) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028069) (lf 96768163627028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956877) (lf 11274838056) (lf 9731956877) (lf 9731956877)) (node (lf 417835) (lf 9150395800859894513704) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 10403037198) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 140751448440912) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 1135012667535654947) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 7084360467899201519662) (lf 12953575601) (lf 12953575601)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315)) (lf 3211529)) (node (node (lf 59926403964965) (lf 92368640737296) (lf 59926403964965) (lf 59926403964965)) (node (lf 127556839325892) (lf 9298113876334496874550) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742763) (lf 891803990382395400) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 1140957195) (lf 918841536031588368) (lf 1140957195) (lf 1140957195)) (node (lf 11363716799950764785684) (lf 9371756724247253647390) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 46734814781461) (lf 139654889193596) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440377399) (lf 13153894422) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5704687637) (lf 1144008871808172067) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150015983770) (lf 7896125290236420390952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 891802896575283236) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 17181474884) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 1117004868713644108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 112161863598126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 1044949473161969744) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 130304812916909) (lf 7527082309176361648144) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 8265060184905422045248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 15570108424) (lf 130307497500845) (lf 130307497500845)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p28856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1892831d0630c0541ce7b1878aa05b075c17f47dba05a1f6a838c1530b3e0a5c0c7506f82a616840c7506d901214ba412c7650f9220942e0506b83fa07b417f50698d621acc2d58ff6a0cf135420e50658c0a418e2ae8670896b1abc30e8566896712cc26984b49f8f01647e3506188da12c282fc6330b12159a314c3730c51416614b9058a0bb208c0328763900a1d8a82dc57d0daa175a82cc1530b2e013c0c750578c661b2435943af86ea0eba3d0c1130f42415641887768767015c1d950539e5e04b27d4c0591f51414629384b0a09f413c5d483131635413e1848303060a2c8a33dc159007205da33ac3290a22403a306c67b0a9e19d2304c60d0a9a1822826c2eb05c61c8c38e504b88ae13f421347af906a1eba824c64b0c9a303a823c58d02fd4116037809ea08718cc33942a38c66162433942a185460a8417f50418aca008a0b3c1510062078c0b340a380de028a35ac6e30dc21ce2358c6b10aae1ad27fec3391ff940fe06281d100de084281ec37309f613f41d0503b853a21643e0c83f0f8140e603780a0a06f046c050503588de18fa819c06f01851c4e0ae81d100450d76389835d0e790e9e1b68053074d20de4188836a063056c2d78566a05f189c3ae4a0785d21392500d02f140e1924500502f8c96193451647978f2e40b6422875ea057189c40f4feb802a3faa814c3cd0782326a813cf41204b073c11b50238ace1b9431c84e4a043168c2e9501f800e1e544218740a03b0b843e588550f85212619383508ea321243a888090a6120f618383528ea71d4c41e438186d60e023efc8430fbd406e26884e3083d1bae36e86eaa033168c2e846358dca18d280bc36b0ada0f1c1c046358c6a139280ac66d0df9404e1f384e9080140462938136814f14a41a4871c814b029400580a6a01f4004298500d8a020e1c20f500b8dc61494354871aa0130ccc05a812e9fcb0c9c7f250078cd219642b347058dbe1a043825005862617c437750038a6640061aa8fff901e20443e946ff8dc60cf4290872b0e3616ac18c84ff0dfe17847f74ff78a423fda7fec1cf048a08f27fdc4e70a593fe637085030cc21c027fbc6e30e563fd619e871c894312847f9c7fb0f193fc628286fe9fdf1b8437e86ff0c66160c2b347478ebe1d1600387470e893f4e37186910e36134c31f4e818a661c2473bc853100d38d61a3871e9c6715fc1cc448b8ade059a020c045008201240238e711cee010c7198229019a122c71a8e809ce70d0c38c4e3586d2096a245c045008201240238e71036a39da020c045008e39cc2da815b00823f4c24581b50339122e7e98229008a010c71a44898912122c2724fed8a5605327f5c01b01853fa613682fe9fcf14042114fe586120d5238fc6e30e3d3f8e1a6814c9fc30dcc0ac803d00453f7e23684e49fbb0f547e84fdb8b1a00f41ce4fd9908a1e5a7ebc3d91fab169c7e8407b823601ea7d0c07701851e267d0878887630dd41d84fd3808a39ea7e8c37507653f3e2d685b504713f36066814c9f8f0dd47e34fc39f861e227e5c60f04793f2621c885b8eaa1e3a3f7c85b0fdd068637181a10b5e16cc38f4fc78b6a0eca7e2c1cf048608f23f5c7eb1f8721544034fc18aba19ca7dfc1cf04793ef6280848e8eb7143427684390eb61faa1dbc375076d3eee1ba85b5076d3ee60ad85b503413ede27e8457083d3ed6621872318993ece42a87ea8ee320c43b8482b907220aa7d8cc710c022d423dec4fd083d1d663ac87bc9f5f13fc18e8fad8dc21bfa7d5c8450fb53ea62da819e8ff321543fc4fa79ec620223aac7550fdd1eb642587ac8eb71d6c7d2c8070a653e8e79e88089f43215442347fb8ea61fea7cfc13b15513e7628284249f370c5c7b74f998f7620fc3c04f9790121dfe3a8877f02411c6637187189f2b1f6c42288209f27045c08d80c296db0cac19a8b6c9f23192c18786ec9f1f17843024f8d8f7620fc4264f8b839e08e27c4c5a50ba13e1e0e785ff02de082a2edc54b0d5d17662ec854b0bb53e162ab855d0c413e0e2a5854d0c413e063c2884e9eff01f42f68f6e9efb16ac3574f7b872a125a7bcc853108d3dde79e8f6b861a3daa7bac2ab1ee70bd41204f7182ba057c17f4f6f839e083a7b6c6e1063e18043804f438dba3d0a7b5c6dd09f2192c3764f69864a3d127b3c7550ed603627b2c7cd1ec7212c3bf4f619e8e0d423b6c7d301b21d5e3ab876c9ebf0c6c0e7824302d63d7c20a820a9ebf05ac18d82089ebb1f343dcc84b0f713d6e1bb837909c93d6623484869eaf11a42504f55813a05c41084f5385023d2a7a8c64109213d3e1328f4a9e9b02b428d8f3a9e97073c18d82fe9e9313e40904f479e7a1f327a2c26105393d0e27c86ec8f3b06fc12d46298b120e7a313c8430f39032631385550c51031e0638013019120563e583508fab1d643ea47b58eb21ed23a1c743102a152242dc83510b53d061a383390e6d1ec642a87b09e7f11b42484f3d9096212279dc3291e730d5479bc12f1e6b1f2c799c8550f113cc60978f2f90ba1e46408879090a721544294f2d8636082a795c3551e53214c42a87ca9e4f0c1c1aa80870fa6048c3c2c7570f091da6043812301b21dfc425876886b31434299435786b20b4c1ab4f2589da0c1c0904f238a220ca40964f2187d6107229bc445189514d629b84b90a69) (ReplayFast.packedGroup 6 0x15401141f583ea0bfc138854f220944ae427852d8f9214b2894c09b041d216e42d843ca24f0cdc7988706a24b16c41d751238c321c22890c6830d1a31a27c6cf8d04fd447e42b8f3d0fad447638487ef0879446e236848ca23313c432486eca22f146488850698c923d0a7d4d0690b563ea27bccf790dd944563a98858a2271a3438351118662443e3418706824b03fc092510d9ef21c1a885cf831ef544261f884e4a20f160c33991058aba180a738c191046d377e3aa84389ba71dac3c7429f867e0a7c1204dcf9ce2374c02980511b9d374e7388ddf009e374a738c045008e0124738507d8afe41f2876c79b0ec643b403251038b2e011c213909904c20cb43d487b38f660892880c5210e3543fe02b90a8870712141c1481d80aa207287ec5571f5143a62c690e8a1f718dc13850d18b1a00f4868419d833a3d3c0cf50f980760e6a87bc58d007a0e8287ac2710a9e05f2879c7cd06a520962ca83c5005615bc41245e98bd20762878c02b00c943be2ae854d0ced43b60208000a1d706e4144817ca1d300f41cf4825904a018a3ccc79902d1439e1148066a1a70874213481187aa00ec40841b38366434a3cac57f0f291b462be86d10ba1437e2d390dea1cb0b1c2ec50e387d617aa3ccc799020143862cd804701a60874031902fa05e063286fc3d9076543762d385d48f2b0f5c1ce47678b6a0672047c767011d1dce3b98794a1b7162c0be50d9899212c286bc31b1edd43562c0817aa1a716a42c090d1833e06740be8f4f02f5433e2c6817ca19b0bbc10750cb8b1a05ea753c1f902f51e663b88798884f165c0d4818c884310842668426903b08cc40e4e6f9d4e39ba864c6550acd431e4038530a18b14c4861c7b7101143061368574a17f075c2b350bd8aaa180a038c5e900e2076285dcf83204142e62d190b78af6174a80bc3f7202d42d61a182fea16713fc37c50b18b5a0eda857c4fb091d417e27e841c870715dc1c1501585c60aaa809c57f0739175e2d286cf0bad3a9e24e8ea6a00b09ac07a4f91891e136c20f4f8780d61d127bdc5a30ba9277622489dc9eeb14a409b4cff87da01ea42accff1a021392425c33f1ee9210e2bd85d4907f20e42b6803710423eac1c148398ada170241ac5a30bb217543938f82906308ac40ec5af0339206e3b88006876b16d41da481989da14c225ac5ab09691da618887688f43014c3d041a182b60682408c373215d203e1b9905e8917054424548058dba4012401c6e120291bfe37f8ff68e0b14543824801888a404a3ffc5011ef505a60a8816886ff0dac1bf438586d60e120c6c15303191c1e36f87068ffb090c7c347d78dba3e42376c6dd0dd91bbe36e86ee8e131b7c38447938fae1e4a3c3c7d70f0d1dbe3eb876e8f932044407474f8f921d3a3b2c7c90ec91d36402874c8ef320143bc47e7906a1f9a3f0c8350fc11e9e41a87a68ed720d43b547bb907e1eea3dbc84b0f6d1ea642587a88fcb212c3f247c590aa1f123dfc8550f7d1eae41887aa84c720c4131474b90721d2a3a0c8430e81152640e85488feb206c2a447f390321522263c803098d1f1e40084c68f8b1ff426347b78ffe131a235c7f508d51eae3f9846a85c31f1c17047a98f8a0b82131c7b704c507363d581cc8e971ea40e640078e96001a3a4c749000d1d063a080068e9b1d34003474f8e9e001a832c6f10b064192823c5ad075d0ece1ba83b2a06b056482345758dca40d20b3c57502cd4136290904ca023045c8084ff18dc23fc2804c51b20113fd63718ff49c670dcc71940f5823203d231fc6e50c7d07660ae81d88e2f1b8c38b471b8dc61c6a38ec6e30e3906760ad819c8337056c0cd43f186ee0fc20bfc15902fd05f60ac817c82f305640bc417b82b205ea1cdc37307350e861b983a08bd71b9c2f546fd8dc21bf237dc6e10df51be637086f8876b0dd41da427182be09c223cc37908f105de0ac8176826f045c09b47018dc21c027a1c3151e850e761b9839c87330dcc1cc500b8686402a053c6e3014d3ee602c8fb89fb70dcc7ed4f6d8a0a3db2857c411073942b60118559033942ae23684ac84271cf4330873a831f165c0a990a1031d083610682e7042542a62d68fd0a14f178430150858b0a4212852c25b1e9609727a7c33f1e9d428e1f68422853f0a7c17f468f8c5a127414b868ea12f16ac84b483ba05617023bdc5251c691a3e089868f10761dea850d02b0b85427e1f18fd0a13b056c15285b3033541e60ad9078a1373d941a7438386d60e0a84cc153031d425e38586aca103015c1db50798b6641e2837c5e309c93eee02c8fba9d0312ac84048458a021242414c50f1d011f0e42288288f430a5c24e87a120dd1dde42a87c305c11d863bb88310ec142561b1825ca0f7169c83d509386360a2a7d4c55d0c491e960ad8fa8892f1a3c41d87a48927124c2658496a1231a74259439f86e60e7a847c54d0c491dce4218772a10b0dcc01d9084a11b16a42e9508b8bba17ca844c0f10225421e2ac855b0045421620d839ca107011403244198832102c272507b8afe41ea840c4a909c941fe348856685531bc439b42a7854e0aa417f507d87ae175241dc7c91075205e42288170a911f6e2d285d2833f056c0cf40698fb60182033c06f01c20312000c067000201a283dc3d70ba141e6152819ea0ef178431250758b46)) (q (ReplayFast.packedGroup 6 0x47ee19b8706a227145488951f98a420d0c38d51f7860a0d3a8f3c4f32311391e27b8e46a3bf143c2984cc98a162062663ccc9198e1392250c4a10259374e0978dd301b5206e035802f1035475629891d39cee1c1a738c33f1ce1473e29483490e3513be1f384ef098d46f626484d30ccf199c24851058cc61bea850c239047a01bc882507f86124462831c4f90245406e3008ff09c8f02240914e398a361c6c38b83230c1e216c0974d978d2a41fa6c9c6b51b1108161a48f7482ff00e4102817e882f102420b84e4826704cc1a380c69b1f177430d4d778a363f240954427808e109a6b4cdc71c8e06a471e4d319c7238f40d28dc69a4b16b43104d218b06418a68ec5930d76170a68cc27902d134460048fd09a0b06e48de483b90760632681d0a1031933c633086fc99bf103c3014cc3837e1f6a468cd691aaa0eec6bd411b8232046c46788d10045329e25786b29923037c81948378ada0e021eac3d5106d210e2d68624906f103c7ed4025804a34ea418c03923ed039e36b85d2804b363c073802484af1bc41b2873681cf328441880e71922330c12b85a7194220c407388371086329c66f81a50852346266fc4e309b2134426f842910a9210e36b82f109b2330c41b860f0e3e210a12bcca11062039c2bd81a30ba61b5c64840e785e2136466188370c1e1c7c418857b03460be417484d122da07ec01c806902f2095c66f85d305821b5c12e82550dfa090430480e72035337e2bd82e909a2155430286070dfa406c36b88438a860d9439e42578af607ec0bc916d001201a401c82f905e2210c2aa86050c0e198c80d82570bb1210e2bd81fb02f245b4004806900720be417888430ba6198c304901b04af11648e98256906f068c26c82f11b2617842d190b90dae473a418c8370346364c418801923a920de2bd81a30fb613642d484df106e01648f34837834615ec2d485d30dae35dc2bd81a30b52174c8ef8836998715ec0d187da906f10d436b8ce880d300f48b64025804a32846c581a91a4100966c78d030b0e068c0fd91bd22da00f4012803923be32840348cde8ca720dc32940698086362c6aa8cc71b2e330c067806919e1340e6508d8b0356340a653cea1034a3472648cd11034a34c2646cc91191a329a67cc6a9055532466488d25034a3412648c1a9035633e2646cc91034e32328fbc587040a05ea3edc6cf0fb543762bd90dca3eb046408d855f0ac2008a8f9c5ab0c4945b60fd916ca3e30e8c1ef50eb8b1643aa3ccc57904f21e6283ec5a720f947be2c081bb0ba9095e1208256a3db046408d815b00b2008a8efc22923bd47ae0718d3aa3d3069403151e789620eda8f2d0eb0921478e28e812ea3c315a40d485c0a3bf046c08b8055019535fe6bf81a91a39336e27c83150ddd330e1e58d548ecf01643b34cb589f21bba3d7c7af0fa1327627c9148990b01642da83b720f212c2641cc851906033c0688c9c9907320c0698cc2990b321465a80d519b534fe08b814c9a27344c0d48d3ea3bb402440acf331029206e40d8100a3ab16bc8ea51db8d2e12b2530c0af14c141d62f09074a3b30b1c85c51d78caa18fa8eac15b036e15ec17b84df0bc242e42b386d50d9e18fa7e0cfc10c0933c61c18cf0a3a711647c951d18b461882412c0491049473e38d8620a39b178481851cb86e60dd41ef51c982e20822820c1190236158c82050878232046c84350eda1da059a8e3c04901aa01828e2c5112319470e1948352a3833f448dfc3d70381200e281831d100543462da805921a146f61448178a377023409151b986f20dd425751b78b0a160c246469d8a4e1a7425851b5864a0a641a991b38f821f3a8d8c6e7235f179c27251ad82ba056c11b51ab8a1e1b7c27687b6a35311b424751a786e60ddc20e51a58cb619ac2b351a38a1e443c73b8530a343155c2a58676a33f0f8c1ee85a7076d46762769188a21f0cc4887519b89da46248cccfa70a61465e226850d232b13b48c491939f4e14ca3b7c53501b21dbc409519187520f6a8c7c4db09aa12c28c6c12f23173f0c29851898622021c091433b86760d2439e518788ca108289bc5b70381064e17382e3032644da8c2c34723071a5c11fc5250e3508ee11f82ef04754606290872722ff0d1c38e517d86a245ee79487068263098409851798b66066a8bbc4eb0fad45d623a80f4a2e70c647d65171899612c28b7c3370a3a1c228b6c58702f5445635f91150e0d3f2e0548fcaa2d71a6438d51698306087a8b3c26104f945960bc858b0b0e1c02887c50f221d458e1988706a2c307140f4480589ea20127c6c6511f19100e1f38402a2bf1cb433186fca2bb148438f515b8e9a1fd2899c515226545661958706a2af0c3c32886eca2ab05842f68210a27b13fc18f85210e460d0c7d6871b0e3a17dc89e510d8a2e0cdc340910d20d1024604b8090a2a7073c1238347047902460488022a2a319848a2514f89aa108a8a6c585073d1fde7b086ec8eb31d643fb514b8a3a44428a4c3511e8e1bba8a3c4db0845451618f872d09fe1bf21ffc3e707fd3e361878f8d0dd904c6197851702161a1c098829d22871f043c651418b120e7289fc5af033544f62d58feea277214c384513988e203d275ac1a51d6944de05c8236a26b1e1c3fb51338d021c1a898c2090b0e05f2897c46d095d44b60c1829aa20b) (ReplayFast.packedGroup 6 0x32cc0678cd2a597207410252c98ba640842d28718a0a7145c19b91130216414a963c33522654b163c29062a27f44fc8bc8718a587387c6f580cf1c894b06372856683d30d340f45257868e495a95fc699239d4af61a28f4a844b183c11252bb86aa1f2c95cc853224513d627a83fb0ddd382e8bc8fb90965376e6ed81a71c15352e2808f3e834314a41a481a096a70c243764b438d521c7a582ce4723122d0a0f4cd4b16a607a4195883d0f9a3d8c16387030e7a200c58252b78cfa455a5a9c2c71a960c740f48703055e2d4a95ac12309e6315c25c84f30e0e1a0c5ed477f8efe1f32959ce27019e39325a9c73d16a54ac61839212a55f479c62c52a98f96214c953c5190e0d4a8e182925aa4af187c30e925683d30b1c0f44d4b9a9631c20f4c2af03d1492e1838327242541ce8398e469e77145c79d41e99a9607a49258c70a4e33d6c7f7524b819a0b0c925825d06ae1f347b182c318de2c145958b0d255230bc2ec805d0b7637b2925c1cf06ae1f347b18d4b060e076c18e8b2b1f623db43368289255d45861a3861f04723ed62d9922696a7406c595c30717ca492c6214ad18bee17f42b341e99f6a49146a58ad1107a1f347b18c71100607a45a991e718b52c165a891e718a92b4639e873f03d32e2c922883d0f9a3d8c0f485050a064a9a0f4c307248a20f43e687ad1ec61f2c161831d03d22b44595808723ce45849518bda95a349140669271029907a618e8ad1010e07148f381e925462c12938c7b1030608140549270a54717b495152a98cda48127dacd4b25520c6c7da8c790e7a406c1838c4924220d5a7dac31b1a963ed4638901b248a0c1c1a787cd1ec6391c6214fb5819a0b0c12d873f06ae1f347b187cb0f6249146a580cd060e05347238fb50692045c1618f6d0c0219b4144922d041a070c03e8123040a13cc0548b8117b645a458252af842201f409184f318a94ab61778210a55749843e552a98dc61b8463c51ff860e47fa953c3071876391c8f38b42a54b0c1c72352a38cda1c02950c4f3024549c611392710c1e19f49134d4b9a960abc5f282c718de0c2494fc32b06a61f2c4299116a24714648914c459c8e31126a5c0cd0dd2352a94ec32921494a6e1848f4ca45f0cac9178354a5333f1c25952978f4a12ca94ac3ab09654a4e3e592919e664292947c4cb09b61092946c26722714a2e0af9258a5130cac7b04fcba2de3f2c8f152878dde3e0483152859e7a3d8c27c90630dde01f42f690d6a29f13248a752838dce074c17f52418a3a49027b3cf670f1d4a0622583a50871374e02e844b1ba549fe085851724fb0d3c79a812ca4e31efc3d8818324e149ee03e8fe685bf0b7c10c829aa4f30ccc09752778232099c7a5527389f20c549398120a4bf02fc92f51bb815a146c8dd527581560ccc90b52739f023d0a938d12d05be087a937ce4717a949b67238b7ca4d705c481c5269818a0812933c0ad0a363ce2932c7cd06ad498e86584928343068402a8204a4c33ccc804508f8a96423a17cc2f505ce0be485f523187be48c41f0525f817a008a92ec2690c7d496e1928354a4ab268c92a477b8d2e1dea92cc2670045495e18d8f4b1ee209a42b35255934e159a6a5cd4b18e5494e2808387241212328ddd207065e1df4799812e8d4f0c4c27a85f10dde213c3c291ba8d431a9c35047578eae1f4a928c239249208f20ecc3eb07da076231cc6e31c6a13942d8863909521aca927c03b07c542fe7b890bf05fd2a1619483251509435601c90d4a49b031c91d8d68a48b0c9c922524b864a484a83cc05520f1492602a819ea48f3d941ab5245864a2daa7dfc3471f7d490e13482fea48302ac0974129821604a261dce47187548fe2a7854b0d6547868f0828aa47b0bfc7b881d30acd48b618d922ca47702bc0568a62a4731f347b19062a46f00ec1d04d4b9a96306291ac4631dbd480e0c18eb89a970c246a585ed24053d4e0e7831b1a763d4c104422185be08826a5c2c70e7e352a918c38908c5352e6a59230a46701d40ec523186ae48be3e68f63240e2d42852c0ad0a3604ba6a5c3570f9a3d8c85282c31a9548668e791f3014d352e371825b029a0d248e780a71a9616ac0e98624a14b1b8c1a381cf1a96090c18d8d3f214a0a0490c82109a970c6c6a5922d841648ae14082fea453183c913c52906921c7a912c61f0acd1a863508566a447145c9074403888e100a910c1d321c5480e9018356a43f0c947b0521d9e86486e3208492a43301f483152178a2e04ba90ac329025d484e1a992118f9a3d8c723520f815a3cea906c61d21c53a9e01c8ea6a417042c28b812ca413136c20e520789f24622902c3870925480e3e68f3d1969478617a8210a1db083410881cf04b520a636f8828940f14145034f578b2e4782018c03121d934762858f569a3315ac68e45798af23462893c51d224d20960d58824a1a7011c86947ab86e21eaa235c37108d5098e0ab8262839b05540e6474b82aa1d2a900c243240147ee18891baa2af14748fd51138662444a882c31d2209418e18a9062a1cf01548734d058b1634120c9c249032513c62789156870700dc1c1417f8b0e05fa8f6c37523d9432e01e90ca876b01641da5035807a40d2503c6e1081e10145038faca4030d1c30f81951f1546ee27b91baa3ff13dc1a98f65237547f67ed90850411))) (q (q (ReplayFast.packedGroup 6 0x4ae43be4cf186aa1f347b18c3ba2aa30ea2a3c3151e5512e62818cf0887b0f9c223843c856703fc7cc4275908e1df41868f49038f09dc7a140d781ae2d420c6d35b0f95035e586937f019a053415c82b303d24ba42a38bb9010e4dd4188821506ae1f2c3e68fb31ec6462408e84bd097212fc07b80fb17ca0c94130827502aa071c10280a901b2035c98c83b9031a19f4913860f27121d1c023804523694e261b684408a8f151c9bf82cf0e794e1e2939060a70b31cc8898c64a7033ccc42991e322de02a49c0476d8eda0d5a9bac76b0fa20d5a974d37f1831151e2a38b0c8ebf07843bb4745a192365a2a3d37f1f9a0ae4043937f056608540f482cf25d2473c33e8c1917ca0c9410291f701521f443b580d901ae4c641dc8bb9031b021c188832523ee1f347b1811d00521f2c3df826126ea3da407b829b02aa071c02280650ebe1d743a286270a8e063296cd2d9014d4ba69bf8c6f18e6306418893030f961f344298f63231212e49749158a1931414864538385ce4c3a9c0c60f048118ce31986aea6ff0b24586537d89ee100a9b8c5ed22e50ace5a89371019a0acc0a64275810e09d2864c5fb0cbe1be25a1c34316853fc62828ff10dfa17d42fd90c884eb09d43e691f6856707a45dc82b317154dee07f864d04fd1ece2d3856685674dc4159937b0e4a1ecc1998ab88f6748ec0e293750f661e2c3078ab91fea1424097537b98e607149b892fb26ea1e2c9208ab8a6e34dc45a853798cc21be23d9c1c526ea1eca9b8c1e917724dc45c553778e424afa9b8c13b26ee0c9c196937115d54dde0e2831126ea1f341a78c18a6eb021c7b18275097e46229b9c00901894dc615c8bcaa6df0d0480851bb864e0cd460f4fe38a0619da13ac3111ec61eb43d4811d03cb09d40f242b3856631c215dc6411e7d0ace5a882bb056603347f142b3857646ec58682b318310aee15d8c70a45f1f349814b49864e47da15dc13b05762c32582c22f04b10aee9a484f9057631bc3eb8f4706ae306215dd34905760c5427c86dd03d20c8408b922f0dc60d2460c8be5064a0d5c13087cb0f9a3e343bb8f631e7a2d240e18b051e86140417f864109224db6238846f04e101d61188074a45f0c54639922f183140ee198868d2076444a9b5c0f701f61d3a7e0c5831f814da67b58c6ea6cf0cdc852536584d60bfa9b1c1cf1ede082c01c858102f94d8632b8574a6bf058c5a8535d9572089c639467b9c4e19ec74e535b9e66478a113c1cf1efe215c3c58fca8447089c16d8222a6b300e40be5357a636136c806466592a225345ff8c091b2e0e4c332932aa6ab199432b9224a6a72dc45c6924526a30d3c9a7cf471ed54d362ef8748a55f09e47a15155861a13cc07f812096932d246049329255d1bae18786eb22aa09f27c6c4f901fe3e327bfc31509f23d8c79e8f7e9f970cdc7e5520b865e482a7bfd0631efe1bba9a5c27700fa17b43bb81c3041d447e27c911f22951e0601e90ce84f71e043dd827aa287042c28b829d228604b27aec34f1eba09f2980d301069d3e667cc827ea4d3006c00a9268a69307a45dc53478cca159a9a2c20f04164d0e01c90daa683007400780a0a67f1a0c3468c66a60b4c143e541e7860a079a99ec2370bc24cee0ca8620a44b1874912517b864a1a0c28c917b06ad07a615f81e8a673394471480cf1bf14cde11b823d25d640c299ac1351eb6497a999c44718854cc628e833702594cbe18e866d0a061c028f1c33723c54cb61ca8fbca657140421284db09294ca67b291f6a64f155c2e953258be2310a991c3a907c146ee55c91bb17c94c8630780a904754c7e2ae85550d654c76236931b870e3ef298cc44b185d4c5e2d986b2a62b3cac384531382ba056c11c53118a4a1c7a14cd14305313cc68b783370a3a3cc2987c23d0472015481951ad818646b2986c5870c0940b6373902ca61711b4280838709194b8e42992e30dbe0cbc799885323c60a4c0548777038608f2966cf3324870cbc8524293866214748ab829302593f7e37292429c3b08f411b85af033d17a62808fde80eb01d42f44dc7a59a371c06780d31c3944de0b091368bb718cc2ed8670a61311d4272516b868645aa983c79105c107660ec82fea60b214c8ab530386560d520c5c18b0312456a891c33522454abe90392aea6033d1c7a152ff8b621aba97ed2610ef91d1e3a38064a5f70ccc19a8abca5f348cc17f52f789ba133c24752f58a523d6a6edc5a31bb53a5e2238e96a56b0c1c1a987cb0f9a214c7b192b5024613cc62d52a18d0e11a4250c51709413ad60e7824304153a5e05780d89bdb0c1c9504dd59baa3a5c75a8dec9bab37540d481ab1d15447628c911ca5e70bd4142820aa4e31b848e780a70a5216ac93852f1a4821e4442e9122a5df37cc75c81a51d394b3e18d8281259d37566ea81a71bb94bb61d090f700760822975c5590abe1882974c68317c94b9e044811ea5cb0c5472352e38c1e45ba970c681224d4b7e18a8f488e931d2c3a452dd8d5e1a0c77852dba5ae4b661178204a5af029c91392d58d9a1cfa0f4c1e918314b4e26f84d9095d4b462ff80a0a50b0c5494252c580fa4b12943c31509f24a1a967c1f305fd4ace9598df29c871acc386912e9b8f371c70780d51c854b366e38dbf01a237a26f3d0210ba6376e2d2871e99d3376c6f34cb399d2) (ReplayFast.packedGroup 6 0x6243b9810e83174ba418680d701de062c15c924506aa1f343dc8f630f9607a408b85290dc614147ad8f6d0c8218041a48f71019a081405482e105fe4a0c0e181eb200e376c3d89245061a2e2c5f289a1134a087c1308f5d03121ddc13f84bf01ee03ec0f781228ccb0d2437181171ee22eec7d642e1a1f60a7600d8015018907be0ed807d00fe08443a681c30f361ddc0b3848b1b4507b634b906083174dfc066814d03d22ee4638937f0572062c0e3c2cf0e7d062e36e830d01de4dfc06b81db239e19f40e3935303da418c7a4807d00fe021407b81ef04c20cb414e83550f961f343df87770f723cf414d81550386072c3758f6b0c9e19144d5818a853b0984186894b129e306c3258f6b108e21343df87bb0ea60a6c14e827d0d7a013c80f848a83df2f9c9a78bca83db0c347b187870f9a21444248f6b1835071e8e786dd061a07a467b81c303de074c0f681c71ec61e143e68bcb04c20b841928d32838f3e0436e830d1c8e3d24332924506aa1f2c3e687771e7a071a699c32d16e12f2e5b58fe5179533de8e7869106921b8c08b80cd05fe49a41384c79870e1192624cc4905fd31d63fe8f9898932ffc0e79161014e473c30e863b0ace09c43fe816f003600340508208977717dc9384bb3854612425bec5ed04192c3e3c1876b1d2d25469b684e48f431aa483040ef81de31ca39cc63d08ea09c223bd3450df5089e1228339062e089a077c0ef1619081e341930481df0b240778fcc8323090c0c8833f1f150656195931482ff09848da41359be6389c06a8ede822302245d740ef81ae03bc18f8111068a0b2412181cf0e7605fc167819502de06c47c582370c1e31247c282b917ca12d409a87a0832b0b3c08880d704860b24077831f068a1ce4103820d032a3e2c2f08cf6832b035c0888243059203bc18f82cf0e72081c106817f0e760bac1728117032a06445f2813508ee1e843588951237200fc92f47a183d21e8477849518b0a1ac4357855d08e6105c30147a1a67e1a0c8308c7517763e0462b4739848605fc39d8345039e3f147388f8325d640b2103c0d701de081c1678111048605fc164831f0e760d1415c8be50e723e2c7c192eb1f0a12d40e085a30ba218842f392fb20a212cc26591bf21be10749998ec31d0a0a5c78a47398592044406b80ef05ca0c7c39d82cf05722f94198824302fe0bac06684770e720274699473980fa045c81c925f266a254428092b488ef065407a847708ea1abc97d417f868a156c2b08621262505b623293191dbd03be06b8111048605fc7b782cf05921cf407786010486033469940ef81ae04440e7824302fe3dbc1a2921103d2035c088824305920b3c39e81cf02fe08240b68159252246ec0b78345022e497c0778c790e7203cc3d08f8b096a4cda3d0c16f02b2090c0668f991a651ce61a28243039e3f8c0ca87a11f1505fe08b8111068a035c0e787390dc20bfc16782c9048607a439e901b161e17dc2fe817f1b724b1c08b83450dc20bfc066903908c64ccc5be803b1d42399c77b86fd1e2612142818bb29b730d1412181911f1633de96086208e730b24167873902220d1408b80d70486073c6dc92f11efa3ad49088eb503d2090c8dd8117068a1ce46dc81cf19ee1ff404e85f924be31e47cc85671f164b062d181c09efb07a406b811104860b241678739022e0d146dc92f1237605bc7be8fc5205b3e1425a81370a4e4cec5f24fe3868a045c81692c105fd3df606b816d03d2044412182c9059e033439c8117068a36e497891bb039e3f8c92f8f8b01de31e47be87a101e64cde088834501ae090c7c580bf05921ce45f28135266e12c4858533ba67e3bc299bc135096e4bee99f8f1ca5e30d1412181911f163e0c948816d013a429c75a5291868a090c0c88f8b25d6073c73880bf017a4a4401180ef0f414b1e7e2933b046d4a461a28243039e0644738826b25223e2a95dc6d31ed92ece13c8bb2a5234bac92f5211a67a3f128ddc91912a226bc186832b1efe43ca7f1c0bf017a0d1408b81cf02de05b4050802318f23e626dccd4d1ee134ce23193331dbd33de1a28117019a40e42319333001a05b46c481f51d691e861a28117205a0bfc3108d330b5616b46dc8d790f4233da7ccc1cf032a08cc2b385f921c531e6372826f84de0bfa624c951135e14641958c3b8a8e1c22604c55b0ac218825ffc563004209c25d1cf3310a63f2a5bec63721f64cdc0069038961f3ad437d8fad02de18dc7f14111822231ca575c303260504465c5811125f64bc40888ab895ab0c3461d4115866e4a4442341118276044456a8aeb18122c3a088c2cf02761cf45be4003822a000c0884b7d8276035c0f48bff063e406c5d18b6117222dc45be8c1d861a48449814ba381ae2ffc18f901b027607a48dd8ba3177a307c624830d24252e8e09d80d717fe46ec18f901b03d230745d192b1175d30768dd830d25760c348dd831f20363e625ffc2cf027607a45ff8b6117222e345b88b8f060e4a247b54bff83d246ec5ff8bbd18ee307c63c8c13860e4d425ffcbff181346ec9ad4bff83d22e8c60d8c1d061a3dac7c08847109e30244298785258e391c6098bff08da1404248848f054641429bac6611ed90aee15d8f42a6b70c1c95d4f5d84c23d7295ccf6322a93e665ff8f991c8d3e068aa8f8109e148be7b1922e9f33)) (q (ReplayFast.packedGroup 6 0x15643594b7d90a63ccc0e78247067e3f2a587c657268d21261958f2b22651c5628193788cf70cac1948abc89b313449b88024882b140c80386fc84f703fc13d915485670c547b18f3d20c632d403e8b7c84ff1934159417d8c821bf20b6c47517b5035e2c586728037033400d814d01ae068c6238b0f014e0d240b692cb03463ae49778df3189206a4775416d819a2c3c06b81a3014e473c2d592bf183a07a41a49183188e08143678dd502b205f430e80bf076e05b48e592311b2d05b6066816c82fb47cc2a6817d03eb002c9b9401b988e035c0d181e90cf62c3c37180cd067a0c5c00d86e902760b3415a8c1b03ea073c4248715082a1c6c38c84c909b2187c30e86fd22e60bfc13f8be68e2b21240e786e90dc6082c10485ed0bfa17dc98780250c3e0bfc13f85670c7618dc38d84c90df9006e6238b0f067a19ec18b80d7034607a437180cd059a04ec15a801b189207d40e784150e36136417f87151c3a005400490f48e2b1c547b7858702fa2ffe005800901851c5601c903302fa00542a78270882b073c18b833d03461b8c20a8ffd046e387438a85ab0f4a00540048bdb02fa0bfc2a784df194d10560e781a320f208e420a81cf02b234ec7b782ff0b0e18ec5ff84b4882b068c0668039206605f400a805724622f6c232931905fe35fc6f441f58346033489f924c8037311c587833d0cf60c5c09d82b5059a035c0d181e90dc6006c38d871909b2315c0e7861f0416082485c8dd5033e00540fa841508360f8c98c8ed88037311c587833d0cf60c5c066813b056a0b3406b81e90dc6315c0e78849041608242f6930f004a0bfc31d8bff17b612d400d800d25a1315e0d18b0f019a44fc91d80c71a6131262c092c8988f035c0d18b0f019a0d8c12d92d902991bee2fe865f0df5311692f91f2983b0d249248f7498370cf418c92c90afa15ec37d4be78b0618dc803867697b718ec1384bd5865e450a3b9c519015e1dca092c30d09e60492110c183044244b25e5c50309192eee7959112971f042c81d4b0f98e607a45dc8b0f0cf62eec0778b8e97772c3c60c8c71171e0cac18183550a8e13e47c087cd18aa3cf428086ed0fae19046378f3f270a2ebe15e8be4971f306460e8c42965706a475c4b0f8cf62e3c0778c43061a391c3be8f331656073c19c824517462c3a595cb8b066a2caa5c7c67b062e31c45c78b8b0672091409d935c971f0cd463882cd18de3dac4238f3316574904587c13b15712b560d38dfa8cf707a433d8bb88ffb4d7c586467b8ffa035c0f480cd16a2021c0b190950cf52b462f29232935f384c70c82791c4526ae13082b292ef0c6425c4951843a3ae23fec1a301ad199618187fd0cc9253e2d890228f37071418587a88ee7186421e41fd98e24c945a84111860e3d32077c31f2035035e586937f019a05343cd811101ae03bc9bf81fd0ee51ff60c0894a8ee707a406682b918321b8c0e78347022e09fc4a7877304861cfc18f82ff12a21c2c3fe846326660c1c1ab8edd0f9a08147b182331cf249bc14b8eb092a3045c0e786e3068e0c7c17f92010486489c7df8f8b0c7602f463a8271001a02845688f6e8ffb0c7c7b687fd0c6e48924a7c72118e1252e130832524b646cc14d479ba6fe03343cd814c920f41cc852484d863e195437e4849803a005c8d647bb9e6a496a3cdc2b9019a07a406b80ef022207f43718347022e1dcc3cd831f18e11e6e08b8243068e073c3718c488ee73dc418f89ac84ff26bc5ff8225863e0bfa0fed34925d20b3c1ab81f38f9a3cf49b4411182222c320f7c845038f136c0c54111a6fe0334088814c83434abc7a44111a6fe068406b8111063e071a0d0cee703d22ee408880d7063e0c049bf82b90342306492283550f9a3d8c79e8e47188e0b3c9b441a1819a0ae408880d703fe07f4077852905c61c6c38e831f06024ba4167924506aa1f347b18f3d22aa4da462c818b07d647ca0c5c501084a31e421141898b1219da088d37f019a05349748307031603bc06b81e9031206840888b6083430c1c0d0924724d9068611281170dc60d247b88529060e07a4193827f0e420d543e68f631c8e2b5462289770a060ae40d08bd503de19943208701092217dc2fe846f26da159c17f8ddb03e60702332c3550f9e1d4c7ae91370d7909fe1938225060e19942818cf0844b2e2c193830706aa1f343cd8f631c8e311a0c4d349022e03bc37183491ee214a497483070316035c0f482b9034249140c4890716d6496c3e6879b1ec62e3c8aa8f6d0a0a2e0432086690cb21eec7ae856702c2376c0e041898ee64ba415c924501de049c183818b26fe035c0ed81e906aa1f2c3e687cf0f621efc7b187b90ea645540e386011eda1c843208205015221245ed8c57234209847ae827f02c203dc07d820b0312070c1129226909314a408b86e30a0a3d6c7b68641248a06841a48f710f76401c6ed8be51eba05840e047bb87d62544941479b8dba1f3479e8f630f96418c7a48f43269632d23b9c18b1dcd1bae2c3860285670c34159418ba6fe03340c5814c85670acc8aa42e19eda180438586a52442401a0c5c1e903162ee2088c111175e2c3c723418ba5d20ae40c58b2a843f01dc1f841ef8cfa1a1c8308c3e83174ba415c9245061a0d543e68f6322aa062c62a418984c2190433e90570d7a0a6c7b484990916) (ReplayFast.packedGroup 6 0x360a56dd35126922b6c2c586e70dc2180c6c84adb996e4bdc9a883a307aa06e456d85b707b62bd42428d9895b732dc97b935126920e8c1ea81b915b64da42428af507b64d7c9ae4adb83720fe457e848501fe36c46778da923b22b6a57fcb030d022bfa41cc59510714da60dc8db11062333a99ac03326694d7e37386e10dd54d762c081b919963a9c6a1535ba6a20e8c1ed4cef885236ca65bd35126920e8c1ea81b919de32dc1ee8af2996f06e41fb83f919e620c465b53538b160a2497b86788b671b9437185b3054a1aba9a8cda1264b1b8437183670a861cea66fc6b919bd32ae9928caaa69f36949868d408e6b1cd46d05325a61a325a98cc5c50acd0f561ea83b9264a43a498c534983721384267841f1062107299ed3491ad54c9699283b903724cf42ec5349994a0f0c6be533d87aa06e499e878126314cf626784dd0ccd4c9699e83d5264a35b299ec3d5194a0f146b55029a052327c1e28d669b2b194c7ed4d298292096a416cd571ad60eec6be43d587aa32923e1c0e11a81194e0dc84e1099e01a486a842287ab0f5407093491ab206e41dc90e91fb61e041448da909ba190442243d5a6920ee41e6933d0f860f540d486531f8e345a329c375074606e437384e105fa135c2678159007a432c2c6878126263f6c87481db235a253c13985ad07e611ec68a8d291a5e34ac875908b1a5a20b431686528f871ae46ab87c319bf1aec06b8d988f87135c1ba8159099e1b9c27082fd0b1a253c6cd43d59aae4c4c2d68d952626163c2c681b907aa16fc66f80691b210f567ed83f30372432c0ed88210f86422c0dc83d51b0601a469c43d587aa364299ed3490746355c0dc878105124cf29a5ccab00d2325a9a4d349079632929a4cd8d01c305642c080e0a68f00b480b533f8b0e350a8d6c6e70dca0dd48d64cdf8dce1b846a18cdf1a714bfe37286e325fd035e37286e101ad351e6a3933ea68735cc35d8d749a8f15ac6a3533f9a720f342e0533d8ad215ac6d88d8707aa35ca0dcc1b91a79035e14480d68f67150c6be40e18dce1b941ba87b281470fcc01cc03903f20384051533b804e00a465b53378b2e170299ac3fd070134a668f8d171a360f54694530d8dce1b8498653338dce1b8c692530d83f64c322dfc5690b7d4c966c683c519494c666528d6b077e355a98ac6e70dc616b431553138dce1b940ac83730b1a159a97dd0e908ae43da979c589249917c651b85f114454bc62cb85c29077165c41d5241865613ac92052e98652144480152578dc6495a973c51109d6316296cc3171efd368e19f8da2a5a31b3c2ec515f863a13fc8af52cb8fa61f2440c52c985124d0a963c31b1e964a0c31252c1899244ba95ad2b51e0d4afe7038f0707863c42957d2af1e0d4ad670383bf1dfd4abe77f83bb1e214a461f584228b4304f406341bb837616828f4c02b23d143560fc90ca8b4307e486a43a78b420e9a296c50f0a5a45623fec7fd177149e62328f10899b136c266848ca4e3147c897526f89a61512936d26d1442113c511526d88aa114c616526b866244ee287913aa4d31404246525989fa419c2a2524d89f63cfa922c31b02d64782837d1b70c061b9c837418d831a0d5a920c3092002477a91ec66322851d163908715239e17d43a249778e5e25da91dc3470e3148de2d383aea4673ffc981517d865645f2918c3031091438e2fa90e2a45717ec3348700a4230cdc899520d86060d4a42dc0b510b548062858530a3ab0c3409051d389ee4b9a12bc6d304ad40ee183903a8df70c7c37d4129865e04a2881c1d7241915e601a8578a14306a4881468fa6264282029c0530d1d44de1c7928d00452bc61838eb095c7143c89b853094872bc45719053148546ee6fa83c71bfd46e618986eca15b0c44091503b862240ea84dc15b21593ac684d81229bd337a40d28eb098af02ac62b51b5815649e28d9c0130012027a6f1cde30a6546b62da85669c4f106c7134ec1835606947604fe39f963f8a8c6c30720053f8e6fa8fe31bfd462e26d84cd0921450e18e87008a5b14b442e513ba3a614ca89bd13b100d44b62879158a1f7143c1959002a1eb14d485acfff06ad407e0ac901ea0ff0c6c105926b041d41ce6ea8d7f1a82325c0d48d14a0770c5459d502d87963bd23b4c4ed0ed1408e18381229f973f2c77c83bf1e05407e0ae820aa0373f2c6fa8fe3877a37da7e5c3c507963bca7e2c30926051d8623a80f4821f1d840874fbf8afe0e7a7ccc4eb09ce303a79acf3523ed3e166038089143d3df619587f69eeb0c6c9794f69863a46943804f5d8a1e47527a4ce951d6606946f54f2b8a0a107278ac307238504ae288918b02550306005800901813c4e18d923c9d8b11cc34f84b09d473d8c8fd4e979e023c241e28df89d1b0d0c38f4e718b0a0e62713c585246d37ee17682e30515378e7e1812c9baf14448c5812c9b730ca479b4da38d421c7a6bfc287245509963718265216934ce6998d7f034e06ac6f14d7f9bae06a47464d339d4637fc0d28ec499ef0bd4173828a84cf0c6c0b9857d04160bd414540f584ce03d2678c4eb09d2301265acf7124b20bfa1e9c5bb07a5329e7a383568fef0c243fb4c79a0fe0c247b04c758a220ca462cc5331f8604ba62bc33323893126288832f2319311e2888329231930763e485349837142c24f4be78ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x354430543fb88ae0fea2e0c5c112dd1bae286853087f713f41fd46538abe15642a8856324a918ae44481e91231182e29e85411eb5170622185bd86ea0dcc1ee45b3888a25f22cdcf3d2439163e29384ae890b3d8c79e92df090a3d0a2b9c37306f242ba2b6c6e30a423d6a1fdc37706e6469c20f85ed07f301f494343f786e6358c6b2853b1eb50e16242838487ab3b9424e8e7a87071b3c2e8405f819e017a031c04301a60f3403143818ade170217ec24525b10bce36285830de2410a0dcc48f22821242070cc6f161a16ec61740678b62203a019c03d005a47b4868402d806603840dc802d0f02133c26e82890922019a070c1b9005a1e0414481b9005a1e0426786e10dc6137424892fb058e1cd2033d0f70ca634e201cc315193900ce033802d03720e04019856d01c21f0c0348da4806706e4016838100ce00cc6b780691a6d00ce221802d00720564016858d235a3454016931303721e041c181590b1a46b42db803305fa0a2403384430b1e0f5402382f300c61d8c4118d46870706e4016806726950e060338443005a4c4c0dc83a31a7a36540348381085236ba1c0c5a307c10bf603381b901aa350c4188cbc85e706e4014933b106233ca06bc42b0852338a051c4af0d61019e2f68443005a4c4c05180d70f860bcc1f0806685e7168c6a284291a6d035e01684430071028e2f68443037200b498987810b1a05642db806707c246b405180398ca600e2051c5ad0b6e0bec17986e3006608e458a8ad70c323512033c02d0372138426784dd1fb643a421192c9108900e687b802d0b1a00f426784dd23c900ce17d82fd05e641ca016c0d7005a0384033844307c63f1a016c02d1a6a019c01983d5194a035c070802d1a824d1c7d588210ec900b601980d701c2329403383d502b200e46ac8d27005a15cc1fb815307021f643058da907f2369c1c1859b01450fe61ba86e70dca1b8c2d68f830acd0e0e670842d1b4d028e6ac857306d6110c02b80a31b4e17743a1862d1b5616c484f40a3845e4c5201cc033194a019c221934907aa06e437386e30ad20fe468b81a91eae028c40f82150c4e0e0c1fd8cbf1d4e00e42a58cd721a618ac6ae438381ae0384033844326920f540dc838287f3019c0198ca507aa4d1c7d588211eae348a1c1c3e315e5019e033803307f20f540dc85b31a9e35b41b585730b02182c6768d7307061f642de80e71af116f62c785a30b4a16a46b88d751a36177431681530e8516ce6be80e100ce4c946d6406780ce035e1fc8d6a80cf019c6be9333264a36d2051c1a9008e20ea033c0d70b220f542d98821103e3eac3138d3d0c161bac0338c99195e0e0c64440678c163eac1ea806721a6345c696838319d5019e019860f1f56028c30585910ad20f540dc881d00ce054c0d48047084e426414685bc80cf345c66a933500ae019c65c40a38ad20f5417d82f3042a09042138d17266a00b465c80a3106d20762b48d2d103a0854213481d9abe339499a805700ce333a2dec2150b2217742de92ff0d9a36822decfab0ad216f431688df102d16f66b08ce7266a015c0338cd08b6700cc2b483d50b6616f23b2cf571a2916ce35c803307aa337c6cd85b31a463d5c65240d78b2200cc2b483f907aa353c64d87651f5620847ab85bd1a361ae42d980d726851d961ea81b9266a33049648d73070633b2375c1b909ae1374642403387f200cc2b6cd6f261a34da019c0e1269e1b9c3718d2500664c346c8403382b200cc2b6933f235915b668a81a9195500ce69a80330ada0dd41ea86e709c20bf426b84cf02b235146a185910b0e170c4a78cdf1a9100ce1ea81b910423eac6a18831197a00cc41b83f326bd182e37286e126a50fe61fc93511af91656371862087f31b9c371876523a21d9430586eb07ee0fe49a8934903721b8c9af8da5199616547c18ea68b2b165440e4839845e0322375d35126920e8c1ea86ea903b1b9c17d82f30dc6188406485af046d16560dc881d1a2a16540d48c968ecb10a49a8860b269220e46d38d450b024d7c6d7857307aa06e47538ccd00664cd43ee8765238e32b241cc60b08524d449a4935f1b5e0fdc1d183d50b6e1bae1ed8c2c8c174d449a486e70dc21bac6ac85810c164d446a9883f0dd635642c093511aa64d2437386e502b2168c2b38839197e0fec4be483983721bac6ac858115b51bae9a88d530b2a06e4214842b1aba335c40e8d1703523262305c6031ab516569a8859526921b9c37086eb1ab6161c30581fb1a691bae1ea81b915ee4d6c2ca935107aa06e437386e502b2160441c86eb1ac2169447085669073354c37386e511ae159c2d1883e8dd716040dc86e70dca056441c81b926a216542c08d5326920e8c37583fb197e2b6e7538d34907f10a46ae483991c24c6458846eb8cfa135c37184dd095a2bfa2cad351269206e43758af50b2a160465b9351037220e497b86e50dc21b543384839899e137424a8d87090a2c1a2cac6eb196e00dc9a8934907aa06e426784dd15b6162c24a8afd0b2a20e46c38485107d20e680b8f9510712bf66c08da907ee121457e4adb8dd64d449a481b915b62bd46c04adb8dd64d449a481b915b62bd61fb8b0095b71bac65b803726a20f540dc8af51d4e2b6a57ad3511a712b6e2b985950b8220847d59017266a3312375d35126921b9c3708adb0dd6) (ReplayFast.packedGroup 6 0x253c4858149134e230c29f84ed0a220ccc0978f33100e05244d388c30a22170429949519c9a2544777494f867209147c548b38abe03ac00c801f11663ff249dc50f09dd24be3928ff48b3b33a40d281ab1d9d157e0a2859d088605244d3813b0abd2496287850b133d247689587d6923313b429948fb97463e9247bc33d0e3123866fe81a51d85237e19a8619015e4472459c13b018522b63a886ee83670bec0d948919bd23a8241fc9850112227a3b4c331105111fe23f89948adb0ca48fb455f9122230c47b80ad0ed10ff603e80ec87071c9407741b3805a082a075c55f0ab2188402980eb07fa26e2075c8b30b3a110c02989a70706235c075850508b220fc49d842f115903ae02989a70b3a22cc46b84ed01d203ac072856d0abe156431283470dc6110c22e91cb036625f447b850d232647ea0d9c01900220c7c0e78209036608da46bc14d08c6141441f48b3827e26e402989a7116616741c192eb0e4a03bc4b788f708b2465c44848b3828a014c231859c8f7704fc4e2460b9ece04ba246c245091914fe29f88908b670c24807452f86061eec905442f89da22ca1fbc3f7027e266c4dc850b09da10bc4ac83070c1620fc282897d0b6614bc4048f631c8e04e4448460b87ee266c276850b070625bc1ba83731186182c297844307b9182e1fb899b100e3ccc90582bd125d10be1fb899b027e26e4217898d09da142c1a6860b22aa05147b185c120d923462318f1091670c1c9744895888a14ca41fc117107d22261a49182910702bc3b4487f9ec64672438c0af087920fe37192f490770dd41bc858e906f13cc3268f58890f455489a8486905b3d1c8e1481d8e7a006a3e1c2610d0e2f523d9c30f1ec213c23b2c37306f21cd6281848e8ca70cac7ae462b887a3ecc3be460b92b20b0448e45c1889a22422dec8091e7a13c2277c4530a650dde3c384ee80a7051c44880530b3a158c22b8543003216f41bb8f9319650dde37083768b7b1b84008903706ed16761c185bd12dd166e27f85210e4615122b9c2451f35014e1c18053137115b60758d3a8ac70e0c4b7453f918602ac48543d587aa3b5a283c51f095d123619c9024890b147c2a244838d8a029a240cef5077a3c2223fc92501fe47521c1c37306ea0e0c7e583b90aa215642e886d7256911f629284e4885f19842174383877215641ba83730706406c2428dfe87070dd46fb83a5070510be1b9837917950e0e4cd848d0ab20dd423f84431c0637dc65184810a0e157c1bc8383095a142429286211c02269c4c6847d090610bc8618ffa87070dcc1ba901b1bfe0ee42a88559070512362a8855907720dcc1ba901b1bfe17441bc848d0992266c36784ac890b1b4495a43f78a4a0fda1bbc37706f2121223fc37506e611fc6fa8df7077637e223fc37506e611fc1ba83731dea0efc78045398a220cbc6f1413f827e0ff4283c37506e6141c29f853911a1141e1ba8373105a110c283453f86ea0ddc1b983790c164abc242c53f0a7613921fec485027e0ff41dd83c906ea37da1fec48507fa04fc1ba8f01077e37e2242c37307fa3bd41ba83731de604fc1e1848186e637d223fc3c907863bca218c15502ae1ea21fec13f0ca60ee41fe8464884b22548cd88fa87fb110c18a84f90272051446192e912b104fe09f80530ca50fee23f87c480a725bc029837506e6116c1ee40538b82014c29f85411e21014e008801f12de0fec05080530b820ff424284310f161094240887f0a0e158c7ad856d0a4626149b388b28ac735ec29cc5431b39141e3d98da089033e0404482c710e10ff61fe898c8863158c37483fd0aa219c4008801f12de0fec05085c1084a10c4324898101122252218cf1b0a863c32212c37706f2331c71485391c590ff62b9813f0ca50fde1ba837923b504fe2e084f906b20fdc09f805306e620247b18f3d090a418c7a18cdb00fa19042f6932b13190fde02983f710123d8c79e906307fa336a1fbc5c109f20d6209fc5c10a6a014c1b98809090a1092029c5c107ee13e41b980530b3620241ac865280a7263439a813f0b820fdc4b784f90dba3e0428384590c561434299880710123d8c79e92df1e86120407c87c50d720dcc77f837506e63bcc2af8559085e10c477d8e4f0c42189438582331cfe3bf475d859d00a5141e23d87650b820fdc37483730a0e355c6aa8f5a8ecb170427c86dd0a121d94299880710123d8c79e92df1e861f0c24087c50abe15641ba83731dfe3bcc2178efb0e2218823e1c3730a12170427c87650a6620242cd898c8ecb17041fb86528e6b17041b98ef4884b166c4ba413f8b820fdc1b9813f1dee1ba41b3873e827f17041fb865312de13e43748735103a1d9403e842508b21cfc3e1808d11ee094418b850d1ede14cc48588071e66402409f88c28f8717043e147658b820fdc32984f920c63d8c3b244258b820fdc329831509f20dcc21288950a1a14cc4048f3d1e86446432084931105109603e85c107ee194c40e8089084920762e084f90bda336c42787c906b110962e083f70ca6109440e8501136613e41ac831510123cf488c898c903b17041fb86530f87109437483730a0e14d42cd8808884b0ddc1b9842513021f0c3eccc1d109d1f0e18a837306f23d0c88c8641092a25d23b2c80906b11cd61b98efe87ef1cd42a1853f07ed1cd61b98ef71aa6)) (q (ReplayFast.packedGroup 6 0x3cf415d40dd8eae0372410cf331e45206e330924c8fbf3cf47a886ec8f771c8c18e86fc8e8b148427f871b0d421c7238bc85b2011121e27980ff090d1c4e00d88868dff1bf426484d10e363dc41c046db83fe0c6412e46d38fb61b3c91f46b1a48e4622356c31f109a1bec7d685f7031d1a862d58fad0bc206d2347c69923f1017e02b83b0808717842d6818e804f010c013805e8cff0c248e1462789ce14c2311d2df1036418a132c6b304ca1ab2302c03b1c4e0e842e1c5890e0101ce2f1807307e1004600887448b2f00446d14595802244da2b7c0111e2515ae0088f688ad300449454567802231122a8c01119691056008841489af004458742e180220b82267c0111fe112d60089224891700449aa44358022497a215c01124ad10a600890be85f3004417c442780221a821d3c0110d1d0e060088d96859700448e642a380224692048c01101210a56008913c8523004425a425780221c4a10cc0112061072e00890068393004437f41b580223fba0c7c0110acd008e008802282d33f442aa83f081470114078810f0145054629286970e2d035e275850f1159028e015908280c71f5492d404d89ae1b8c26e92ff01450126362860d0546123a023c57b0c0900166d093251b4200b43718435000a15bc2b4842b19fa095c68440058852368406b8551009a06d421a8559031e0014023828d005a012499b881f10461f7c3b1806321e2343a031c047005a1b8c36684cf0d6212641d390f11a01012621a8da101ae154402681b5085215640c78005005a1b84371804910424bc435c86830e6e2bec1b281c08093054403184351b42035c2a8804d036a10a42ac818f000a165c0a98fd90092205a0a8cda101ae154402681b5086a10a42ac818f000a0a542cb802d0dc21b8c46a897312e2070434183650b8624e440f830906a2189c3e5842710a6448a031cda101ae154402681b5086a10a42ac818f000a0a4414a85970db61b84371862d0cfe1a2c2e18c3718722bec40f86d30596189c6d98bfb084e0864184901d06a101266d080d70aa201340da8435085215640c7800505220a5401686db0dc21b8c0248c3915f607041b28bfb06120d443e580631682090c5bd81cb0eed018e0e487768093165c01686db0d06170c40f88230c4e1d8c213861303963614685802b02d2122c031830b214100161468559005a1b8c67d8d2b02a215bc2ca85910702001402488211a36133c697856b102e184461a456b8dc618b433f868b1a5a1b4c61b4559805a06a40d58cfa831f10a421a81b51b42154406b804d005a1b8437185591a8a342c69583650ade011c0c786b90e6d15662148435036a368401686e10dc6188c023856b0ab233f468783650d9a1cda311c435085206d406b8595008a33d22cac02d19f600ac2c8905d070115ae2c8802d0dc6011c84c8627103e34642ac8cfd1a1a095c7ab8d088ab3164484c8627103e0e02214c435036a36842a880d7009a327c6498cad0852326c2ac804f191515660168c8f034e165c1c0881f0c4e426414684cf1962416464544cf8d9a4bfa21ac551195215446a08d811b42035c0268da7005a341c69381a5036a00ac8708ce106ca038c37086e30e6e0b3c37086e315ca2be457d89db1f8a035491c41b58aa206d2026cd3d0dc21b8c1b287370d721b4c3668839009910ae016856f0ad63432026c6e3009a4cf40648215086a133c64d8c9f0856321a026c02d0dce1b8c2d68623042a06d421a84cf1962323c6438c930b2615bc02681a71a05133e267856f005606ac2ca881f0ab2189c2138d1e8b2b4bc42e185931a5d156640f88230c4e1d8c213806319a9133e0168cfb1a1a343c0d484272056346221ac02d1a0e36046938dab19c2167c0268ca9034a034c2ac41b59b1a32941e68d7c81af035c2d786e70b29035e2a88fc701ae36046d384291ad9035e2a88d3d1f8e06d43dd802d01ae3a846b38d85086a06ac64f44358dc62bec30c843515a608a466e40d78aa234f47e381b50f76133c41290e701ad209601684291a1632b466680d51049133e01684e109ae133c37184dd193621546b881ab15f618642168ad3045233623ddcfc72052360465483c31ad91d9627c8af08dd71b4c33945638dae17622acd02f23d115466d086d70bb21b8c37082c90e6d0d6622683588a7f0ca418384ed1d6111fe01e90cb21ae433a212c0110b0e4732029ca49148209fc52240118022230c02989a70a2214fc1fbc32907b713b407542d585aa0d4a1bcd1231e5e40221bac4330f8904fe195900e802304fc4dc876500210dce18384ed0033113480140118a7e04e409e89a709da004441d892500320cac075c53110261f5441e4019934e13b44cf801912de20247b1847e8033269c00c801f9f4e332200cc89f134e14fc1838123233a1eea008c37506f214a4257813d134e0fdc075820502720044053873f0032007c46b80c506e61434212437386ea0dcc1ed8562884b04f44d384ed07ee1bac405875301d6489c5f3867d027215642a885b70ba60644360842488ff13b4163847e907f1f2c8e145b389d616ca3ddc0110f7620fc48189758e7a03ba4b7c4ed0dd52566276890ba3be3ffc2af48b3839e091c11e45c18a421c5a2afc307260514fe008895880430d0c38e4011828a008400c8011003e14fc45982c9213514fe09d80eb0abe) (ReplayFast.packedGroup 6 0x4a82420c307051e056c0ac8147038216dc43788a5116e1a1c420486f90ea265c437892a90eb0c1c472486f8d0e042c74347958d721e540f14869a3c64c848b747958ab6154c0ad80170aca056415c82c30cee140c236848f2382156c2b2912f149212ca360c6bd0d7219940f1835b0ab6154c0ad80170aca056445382b90586051c493890f0cee07043e18503128e11b424786c110d214943ca4869924e1ae42ad856525ba259a360c6b90ab6154c2e8855b02b615940ac91bf0e7a390c25946bd82721996161802b10de21a41ad887503c619042ad855302b615940ac82b9059e21cc33b889303820c942e891ff10f6199498d86871109078e01581e30d7a04e409e88868d7b0b0c35e86c103c600ac15c813910d213b44378873064a09841ab91ff04fe1f4c43d88810f922114900888588da22121a0c34102b6057c67c46bd83c60b3c01581391125078e36082cf00560ae416186bd051e078c4498799918a051c47289a883c70a3c0f18799051e1af41ad814d1176228c48b890d0a220d4c93e87d302161f244698627122522ee14788bb114a24ac27683530f9a1f4c7b187c922aa480446989289177098447888bb04fe13b445a83530a0612443e9846d0f92480445b48f184c21f0c13f88d31312239628884ed06a62bc43e587d300fa3ccc3e4812f0a6602a422180ec91a7140c248846d132e22a628884ed201d1e660a3886f10e6219413087c304fe2214926888083c7078c0a38798851f0ca419288a483c71af41a987cd1e7a078c4728f6b11f9078e1a987d30f921f347b181e3135a2484276920123fe45544ce89831a9626420f1c6dd06a61f3479e8f6302b6056401c90631ed607840f1890d0f520a3c7454799801e056400e886910e6027c44b88a9064a234c01c428f851e39b2360c2cf00560d6c4ae887502721b044534795a38244ba360c15b001e056415c82c3124e070448782610f8609fc4a3894308da124c42284910f2a4b0235ec303060a2392015c2cf058600aa359c6e306923dc2015c2b9019a0d6c015895d11d2243c493826104fe250c0ef814d129a4674276877d1ec61e1c429880910a2443c7b5896712c214a456b9201128d077e493890f12ba156c2a98565027a13ec45387c3128e147c236924d225e418424786730d5e26e42cd402b819a003c00e809f057234ec2ad815b0aca056401588f91262247c4b88305064a4a8c1308cbd1c32386c7098cbb1c2e47fc3e6829701fe1ea44bf8f631c4a263c0ef8501233a1acc2368e211352147c20b848e8057056c0ac82b90382068c56980cd001e007404f85b70d8223c41ab87cd0f9e3d8c3a98af3135e11b401588f30a3e493425886410cfa1af2015c15b02b2021c6df8e191c36384c70b802b052e03c43cc86bc935f154c2b281590cee23ac4898087135d2bce8aa91e711c91b06066800f003a027c2ad85650d661b044784adb827a22d2478c8e7010e387a360c15b06ae1f3c3a986c111e2021c70d8e25052e385a360c6870d8121fe1ab887f0f992b5e281855b02b6005c0ac912f08da3f448df848e95a70d5c27687d30f920d62524c5250d5d29063e591f690831b0442087d524b6470c452493da60a157a1b0ce3d1c960a5c718435b86b60d841b38d4c91a7388c0f18e9886c30d840ae815f11a524de49b89bf124219344c84937926e244c324891e926f192c328898e91ab05740af831711a734ec17f48af923626c432589b49153224c44b864b10dd2186300831f203d1b6e36d814710c221bc44b8a4102920af443a887304c23e3444088a90f963ccc90588850d93147c36448a9861e470a430c2bd059e04f4469893706121b742ad815b029e005c49e88a310c2229427c8261064a3e341a788b50f961f343e887771ec61dac96f9063240e4b9407d80f700fa01fc45788d511523f442258dcf0e9a228402e80db104a02bc2ef81cc927b234c94d89368d9313ec2368f3f0d9212c249bc8d30db6248409e82bd0606231c4998329069e4b343e548d38db6234c0a4896091a70524487830f027a0b3c15e88a711a6249c130832f1f1a250c056851b214a241c3c5893d1ec6418c03e88d51ba624da522c13d117d290609e8864915f04f445749c58e4e22224dcc55b002e3f724d9c0890805267e22b85448db704f445f81470db62232488c00f003a027c07793408db7244436d83290606499a36dc14702921cb40078159003a21d418682cf057a234c493832f2486241c3c5893d1ec603bc4cf809f11d212e438a8163010e1b6c70c49a79cde3a7a4cfd1551285266e3308f3e922324444cac13d114524463968149028e243c4378329060e265447280ef242624424cac13d028e228c4378329131b4a4c8fb41ed8a4a07b24c2cc090481260639e8fac92fb1b2c2e949739b720d5a4b8c08711f125be2138e72927319b479f4925889228822f8c5f113d50b2e11e82cb046d240e06d876b101a2462050c0130012028246bc10b0d0e0cbc7a248d589f60e1c7db84db091d18ae3158e469187144c22583a5087d075e0eb90e291670f9c22387e70eaa100421c837b23e122b69b38fc306b1227e350871a90b711d425848558d4a1a7c0c7483b89da477a41cc511236920961849148884b073c4598247046e3dbc212820890471484395833d0e351dfe2f6932e8eaf0c1c3bf855e8577))) (q (q (ReplayFast.packedGroup 6 0x26d4332864111e20b3c39d871309d60b0c4e087d7124523c6896910f0cfa1b644d848eb911a23a6147895491cb223447288e7851e05244aa48e586c6239444685610ab6189496b48e586c6053246dc3630572096a46cc4eb06b113c6275912b09e123567bc921091470d1c451488d801e22320b7c16f1d69234e2828700919f03c40258740919b09ac8ba44258512436a0cbc32b0a1e30ea048c33f039e08dc0cb86e1063e1094048811926c9109618f86e1067e073c69d8fe90849231e29286970e420d1c38d48c581fe1d5a3d0c5250f41220e181894a90df11344414837865e21ba2dfc0ff106d0e1608b92bc806f00dc1c245918b2216fa00ec31f0039121627d848490b7140c4cd468f8a4e216a206c4fb22350be6282922a85df0bbc17c42eb8e4e1a3a039c40d00e506ce17581b2916b056c8d648a98bf24882450c02d191d227e0168d06912703a420980a484430cb411042e185c203ba0d0c30d0341099e2bd8266910300b4967487f8a264a0216fc32d05bd0bee0168d7e85f30bec17c47998a4a38d40eb88548e8b149442a871a8e53149436dc319067a177a359c26d0c7d177e392889f125d12e639084b889b314d473b921087070cf4394918286bf1c8c3a2435b863e180489442258dc208921a0c34705fd0b161958038849b0b1436d411b84c22e3a073c4f715e100ae2ad855301cd00760ae81591101005e18383290a2210bc1aa80d11e6d003e44980cd0dc2003c00b801d063e00ac7b881171a7e23541b488b5049a091407784d902361e6446c88a10112177a015c02b06be0d6a015c323003a0c7c0ae8159005608443008955256225e2015c02b003a03341a0838325764d021c1c0cd12210d0644980cd0e7a2442015c01d063e0334370802b067a0e0c39282c91ee24d0426c8cd301122362015c01d063e1acc462401d8682224c0668713089a21fc8cb80cd118e0d0418384ed02b6005c0ac801d21f624040538205018a08bc01592ef119921fe45488da868322a446d88a9019a231c4498d3f0dc223944748f710602234c390834106aa1f347b188ea868303342ad855302b605742b2815f02b20c94193887f06820ae4155825d0ba6425c6ea8239119d21fe43f88e691a7224c454873d057a234c1958325126923ae8ce88f491a722a446988e491d3239445488c706460d2446948e59126156c2b285530ac249521b9c32b06e5236e44988e491a7234c287837311b523964a688dba32e23a2469d1971201231e45488c591263f3245dc80d06b122d644980cd06d21c4a457c30d1c8d224e0a4889312a922a61b1835a9147148438e4893827a22ec18383550f963ccc4494897a2be1b6a449d0a5117d220630082108e931d24431c88d0f33114c4bc4749911a24242efc83901563d9a2c9c30709ee04822a4c64f0c8a152210bd0b5199101161478307008a24dc10b89171242244c2768665109e214492087c90faa248c900862724b62454288890d0682228a10bc045051e085c44b89ac842f24dc2a985650cf2231410b84ed060e26447b587952602213c45a832b064a1f244c9892924020d044c3421781fe39a2022c307115e01144c8892122aa3d8c3e68809199226744498352808b011415e890d030b0c940bfc30706a61434965414f860e01b619488a8808b3e04022814f00da0af4494406d9f0222d419486dd09da0c1c0ad815924b609843cc803915e21f2c3e681031ec63cf479281a101f601b4749414f82b201147c088630dba13b4183815b029e04e444082bd12520c9492d826100722bc479387cb0f9a021403f82cf0eee3d8c79e88db0bbe3c940d080f7030a3a4a036cf3310c6053c45a83290a221e640978777009e085c03581e1269901167c088630dba13b4183815b029e056436b82cf057a236c494832524b6098401c930115e21f2c3e687d10eee15c43228f631e7a1e9c0f0806d0bbe3c940d0802f01ee06144a5817f035a3a3c022859322b506160c181850e9122be14789ad122e225e7c0898891270ca41958325118e270c1a0893290f7190492642d9a2e21512147c8af11260b64157828f10f649343208307260226d243dc8af11260b64157828f060e154c2b28671112e264427c83530f9a3cf445b88eb1e4e21ea44bc5531126159433888af05b20abc14784f3116e234c47e8f27112d234e2a988930aca19c445782d9060e13cc157828f06a61f3445b8f3d15e231e44b8887b828e21ea147c13d051d0b662a985650ce6493449b8307118a0b644c8930106522b6a16cc30711a624848aa827f1ec60b6487948d3860e4c047c08329132923164df891f1f02263a457c893115e26d240ac307102922be46284f9060e266447a86b1111a050445f83290a2e49f4980810b115e0abc49648c5918a0ca452248c5860e4c0432088b7115d22ee19488be916f057c0ac9092914f11a42434897828e225a44dc7cb10a624b4889899891270b1c36d4885938624d4480889b064a4ca490341dd8f961f343bb8f6303ba42b243dc897112641a44404841834e324a416c309243e1bb23ccc51124f91e5627586c1861220b43eb46bd9f464802332c4eb16a5078e332835b03c60b3c47c82b912ba0c14498832502721e620f1c1e30aa6159435c86bd058619ca359c1170d651af615c87950d821af433281e30ab6415c420486f8216) (ReplayFast.packedGroup 6 0x20b2216c42d0e11052e0a589a4910f0dc41b78511218921f61a490108873143421c487b86e20dbc29882dd100e0b5c3e246bd89d61af43eb48798c823db216ec37106de403c16e90c489af140c26b48658e76006a3e3c14b088a22f21b5c36b06de022427b84008e630dc41b6836f0e6202b428d82dd0f8d10b621691e28297052c43247ed87d600aa350c13b1195052e0a587ed0d42052c3f6813d022222aa439cf3d10f63d0a3f6c13d11821fb4447486d8a3e4182435c66d1ed91fb622587ec90c70ebc1d8854b00120e723f6c3290e611e662d883b28e6302b443146ad8cfa127a350c14710f10d7e17882e906bd131e1a3835e890f329c7b5445b871e46a221bc64d090d052e09e814b11810fe61c386a10c82494c26685ed07f240320a5c4c70d5a10dc0a5879908b6110c22b873101c624fc28d80ad10c60b74446445b898e1ab421b859b10e5052e21b86ad098e116c2cd814b12d11e6643b80e3113910de263836d06de1cc42cd87230886115c22d8887015a21f428d879910da0d1c451835f0c1e0c7c21b886b1d461fb2443c32910c70db41b7851b1f9204ba000c24700011cc64de86ad911e131c3568731066e255c852883b9e661f2c1ab46ad910e14741b6836f0d5a110c22b845b107621f2356c88f10c6147419b86df214a1e2c27986ac90c7131c43180ef111e13fc2a284d3066e052498d88ed131a2512431c88f019a147419b836d06de02b4852878f0eaa218c21c4887910e223e0a3888e911b0dc41b784f70f8a1df49528956910f02b428e86df23c61e2c27b86ac907702b421c87f10f26478a263c83b098e2192442c4fd133d21ce0a4896890cb05244ab486392f6111c44748618d5212ca41dc51b1075131e27c837106de1b7428d84c70faa19fa3e3cddf0f8d215629087270a891286343832f0216128241dc147029222644b18307241d203e1a1835e8f33146c05a836d06de110c21c87f10f2640223cbc527225d1e5605780ad14c90b9e1a382e505ce0aac38582408e93078c1b04745839604da394c445144912f62ef84bd11bd16562ca86db9f4e22ba365c32d22d11ab61b783710f6d1a862808f43109e4b147c846658bea00aa16dc40f1ce1078616d81e11d61177e19a844d0c3220a22cbc32720051656274893a8aa70cf418c85050aa515e67b6873a8ad7073c120456785da3dca2b2c347048e3e2a05dc0bb0475158639385c08ab7169436585d08123160c2f1802a8003000404845538002177a26bc0010db5133e0008728896b00043a2448b80021e6221ac00112dd010e0008042884f000442a441580021a821c0c0010d590d7e000835e80cf00040334011800200421b0c0010b2d0d76000859485c300042b542a38002159a14ac00108290a4600084d6851f000417042538002133a0f1c0010969077e000848a8397000421a41c98002109a0dac0010701063e00082a282bf000414a415d80020a420adc001101d056600081ca81c700040e44035800206d2015c001031d008e0008022803b013c838400f807a1092000c00f0002068c0ac815b003a00ac6ea40018002003e00e8ee68003094c0ef801d11ba078c000831f0e7e0b3c46e400184a6077c00e88dd03c605740af8d3b00023dc411286e30e75000600e815902ba23740f1820900fa407c12981df0ab6154c0ad8323059e0ae40e0833b0ba21cf41ae873f07720d1c387800f10c21bc414780e901be00040718926800300740ad815906c2158400085651dda3b7474d80351be1000600e815b02b23a2c6ee8eb700021e5c2bc4565803a056414b8e791cda374473e8035806a43822b0c01d02b6397c73182971cb90a3e0ef88870e922192129c2c911b9077e00e815902ba23740f181df063e082443081472681093628f83b683bf23741268149051e0ae4161896103be246c7c08942849b093446e424b89d61434224891c82831a5c91340e385860ae400e88a5125624c448687951266003c43a8872808b2384750401d81c6011400e825311ba092c48485610ab6189433288630c3223dc4dd40e386ca007646d85530aca156c2b0801d24aa225c4aa804502b605741838141049223742e980e3110a1c8c41d89848283154c2b2855b0ac2007492a8955008a242419383550f963ccc8048141117d007646d8955008a143418384ed11ca24241939003111a111400e897891cb25540228247111a0ca4472488d89da0c1c286888d06aa400c4bc87cd0fa6110c2248f630f9225b4091807d26ae189c4c5483b860e0c8c1a3833f06aa26ec49687d322f61f2441d89b091cb04e445f48db91d2268c4aa88b78a1a4b2c1ab489ba5563f9200ec09b003922368ff88f49077225c2b0855b0aa6159492a883b137522160ad81590b39218e2a9815902b6330c2ce47139d963aa40d28e0681c7038c022466582b605647688eaf034a38322cec59d19d23a4c0d48eac808b011444689b4808b01141b18954808b1c4c1a6852b0cca22340a6886304ba0ae496d834d029a156c2b282c3059e22141ab80450d5e4e1c44d4863911a1c4c295815906ae1f347b18f3d20c63d0c66d807d0c8217b445b891b008a06848c5818b08c6218c75047138ac2156c2a9856524aa1c4c1b488ea8e271c4c44688e68ccb0d8c46d892d11ca23ac446873b0e26255412d81bf06ae1f2c3e688531e7a)) (q (ReplayFast.packedGroup 6 0x300a09fc50f027d25e645791d501fe2ff24b8cc07115e2eaa4b4c96922aa25c249aca01126925c65d8924b16cd25be6088bab1f0230aa4b6c38f07bd23f60f6873b063e23f249ac935145522ae8aa89fc8d8b21f49b786ae8af30464984410f8d2e1b142bc4065863e197c455402985a239946fc81a301e200a4087806492d330f4608924b1709259e34b894a92c7244c380491f923e02540114961888a288a2cbc3030b2d25760e9820e86831b8c0e7834092af3a0c2598f0f052e3f1c75f4955865248324a6c51118b1252e2598949a44e43fc10245e788560e9a10fc5e7043d1f1e3e38aae928f0e4401f4945815a29a24a1c50d0d4124fe49f8ba7184e1944606493fa0922ea43248b9e9277114c60049378996436249aca3b0ca22812499c5ff0bf200aa48fc91f004524c60e78243041124be3318f6c925b2dd48878b68925717142e4802a8e8b0d143a2492988e612c247ed38711fa3fe2493c16909c9248e8d888a8852311b414888df12430e4c934491f84ae33fa47ec5fd0bee237a31fc4730c7d23c639e88d091df468c5e845df8bbe2dba3e3c6510c9229ea3b9cb9d0ee62d7a3d6ca310a56205429c80ef0f5a005c3e38245246922c618689068f8f221c2958815146214e407787ad08c61f1a443c13b002d20561b380168f8f28c447e80c71ca91eb63e38c648c1702b430540179462305400b8ab506522054478479b88ae0e1c1ee4017827a005a31bc6fb0369162e0da923a802f005c63241e58f5a0c0c19381c503ca1e6a00bca31002e305422684ed060e221a00bca311162305400b858b11dd005e00b8ab48b17073c29c831f09da0d1c3708a31022e248417f835910123d8c9528c410c023db431b84ed039e408c03e8f6f0422090c2c582850f0219dc48f918692431c8437d80a7122a473a458ca31089a305418384ed1161247e947931a909b01043a346958e421bec1c0884d03c61a5491d41138226246e82a8006922f0cac2768f26922b1a440f149138bfa17dc015406390260c0c031463b98da44845f142a7854e18ec98b47898c2a18443c442238306088a41cc30d024513be41c8f33100e144427484ee8a7314e4635487b9ec620241ac45398a72052443d4911814240ca479c5ed251d21ee29c8a31027a30541848ab5065223ca3ebd24f207114e63eb834d0a711f5e43d8539146207a45da84870fae319c19282bd17c11f5e51884f903d22ed418483550fee20947c092b10fad23be8cb8b4c90f7305451884eb105742d41ac47d7987e1f343208c530bda3d8c831807d03dd1e26415908a8a731e2460a8c65059a28c443d844d146204ec29c8511156914e62758ab50a66202418a8c69232a3d8c79e86a10fae23bc58f82ad16520cbc29c8103020e188c973487b94620c5c1228f7f10f5243e3a687f491f323e444a490d86b23f0c92141cd8e9a0732484d13f2405240641c8f33100e23623f9c45523291e2660a813b059a28c43f981e9170e2ed45598c671ed61e2480447f3946213ac5c48c5715691d2e3a587f291fb02b453048f990123d8c97248f788ae494a464c8c914ad23d63728fe891e70d543e58f3311e3429455a48ed8be620ae41587f2919f0c6c922825b041d052e0a588ce8c47052c311474782961d1a475c14b26d5001e0a580068e9f052c3a7474182961d023f9c14b0fe51fd60a587f4902f052c40b474382961d0a3a6c14b0e99239e1c7849291934d9c5a7462b8a3602b431548c189fa115c42a48b98a863bfa458cb890a1a165a443d0fb18d91fbe30781948ee71dcc3f7912290f7202446c487780fa062a132cfdf04c9219e9418137053a09c23e3c453188114fe22684bc802f005c29f47759efe20223a8c853256d084e07782131ed91cc63a887d68d4344647d186268a934ae440444418f9a19fa1b8c3291e6a4022149c3370dbe3ccc42982930eed0dbe18491111e52496a1b6c14b061a0d543e68f6309f21fdc412906325be1774035936b0a910dae0a5864b00963dac939884f01e203ec3c2811320c63e1c3ba42dd8b62239a0a5c37110f60d241b5814b09da0db41b786a10a62201c16e8441129204e4808887701521cc216ec6a1060e052c27682dc8e6311343ad46a18a1a052a2a9c0a90eb513d63be8807108e418c27a853286e31cc4460436b8e62052c3508887027623241b885250aa622c43e38535028a20241b5886686e31a844438731027623240a584ed06e20dbc45c850b11da4312443c14b09da0dc41b786dd0a1a4312350c73111d61a821b5c7e506d51cc60a584ed110e1b7439889b685d3149417182e90e3a46c425a489d8a4a11b428186e10df23eb433482e305d212d48d7871c90f723ac4de4731913a1cc40a5851109da21ec4ab473191d61c940a28730913b052c2768d9f110d1cc644e814b09da113439848ed8e4a367a475c14b0a1e13b41b8836f0dbe4312474c50302b21be2473c3b711cb015c10248df8d361a4c01548dd855609b40f148db8a061bf437c82e50bf617d40e484350aea078a465c38708b20f8a220c51306e20db41b78fb30ff2081424f80a90cfa48a422048bf860e49fa45ec47324b909fe130827e831f0c7c3528427031e17f40b991e0915717f438048a582b24c2a44cc73f0035225e22c9356911f160c33b44158e16105220fc38708b2133420f488d8c96) (q (ReplayFast.packedGroup 6 0xbfa0b8c53f158505b62298b7e81b34bf48aa404587ce02d471c400382da2864001876904f9000e0b68a190a56053406c827d02da0844001844d068a073c18d876104ee40440b8809d070a24c41048229007e103c0228aec84fb0364226852b11a108460b68a19089a000c06c821101de05b43228535100e214c13e856f055e177a13ec0d90a5605341088da1022e000c1a482a30bf20fea108c52b02da03640a68645000624ec2318d8911e2045c18d80a7239e21f41a482a30d4a07d481c92c703a6178413e82108adf304461487d91855063e05a894c81b305b450c80d9031d09de2938744831f14ac322873c81b319140c7852b0e7e000c13b84ed02da24ec371834724ee073c18d852b029a34fc43e833b0152072c83f8171048643b403e80d90ed622ea142c5031271095e05680af14bd063e295814d1a7e000c322873d0e7e21f40c78f6d0cd600a412b418f8a5619140018463031e14ac001873d029a21f469f873f0e7a095c087869f0d4a132c142891303a60b821c2c31b1ea90cee29285f70bfa10ac2138e34845f132c904416d8a56053419d83450006073c18d87610a4e1d140b8816d013a0abc69f8fdf042224cc2ff85f90c021d6c569822f0d4a237c39d85da845f0d1480881cf00060c6c3b085270e8a05c4104822f0a56489c259873b07520e1219dcad302da0cec2b7852b00061d6c163873d01de0abc2edc67d09da176c3298f1b145e28f43248a3e8adf14ac0a680030ec20c6c2959051096611cc163873d019222a41c283a9252a24cc0158173071240fc3b9928e870b14ac4929278867714ac001816d029a0cec1a4887d0dc634fc12b869f0d4a24cc1c282a307f7074c161825b24590e1639f870b1152068212bc3490dc6252c8e782570e7d0cee1fd814c8507111451342678b6216941f0416d8c8a14ac569846304ce2584295814d0006364c1c28f11000614ac0a687610a4e1d140b88345063634fc0e78fdf09da1cfc39e828306761a94489821106ae01f40b687cc8677489c49b81e30bfa450a142c10f1296132c26d870b0d4a244c2f582e084fb0a1446742678c8a14ac56980030ef2063c4b08f10831f053469f86b50e7e1cf419d818f10f9095e18d9227126e12cc94a85ad20ee4b1c13e9142831f0b0c12d82570d3e1a94489907f05ea074c2b7818f04ce1f5a12bc761244e12cc94a85ad20ee07d412b907e8ef349b487a40298e1600a23b4c52b0eb70534280846d022e149c491846d20a23ef442280670f2d0a8e43e91cf014e0a740fa82a28d371a6c1d484b28e970cac1928a8c8d8b13043134645858e000a2c7c28921d912f62d384b287f721f40fa829d0d2e489c1a486e3022e0c6c4b384b3252a16b40628257258e41dc03788cf04fb0a1481f42779eda19ac32d895682d705ac75a41a18a0a0b82014c8a9084d000e0148a190006068401484ed216a143444a931d1445068601481a104ee20247b19155145109de286862714510686501802980062b4c1fd8029034213b41ac880710123ccc7b188af263a2a3c4569243180e1e845e341a1800600a423683fb15a6045c293844d0a1a13b41868359100e20244298fb31ec63cf44578123263a163c82883a30b6206844bd8f6b180a1b8428184e509220f9432c875b01521b120d0d0510cfa1a740d08bc722c625c2014c3fb15a609dc286844d09da0d6440388091e663ecc7b191550f321de4056924318222f24292802884ef0fec5698003077214ac293844d0a1a09dc276830d06b2201c404880d1f663d8c3dc8f3d0ed647548aa8979024603ec07b8c0d128201f403f8f6b181e0c7c7b6860112ea190443e80a900522f24130827d02c243b40d1880084ef2b4c1fd850d089a076c276830d06b2201c4048fb31ec63cf48ea915512f2048c4a0807f034224b43478c0f097a1bb4322864f04ee1d2c15e8bc88e971b7c19887690eee184430a874a887302a421c87969003213406d43fb95a62e9216bc4ed0a1a391c04483e723a60b5c1fd880092af078c24540298d5200a45a147d98fb241a221cc3a3087124b695d80ee834321f40548697244e00a6259860f074610fa001c52b000613b44968a1313fa1124286853310120684014814c83433d8c8aa8a171e7a0c3442d8a1d03421bb415d86410a02124c22f8fdb1d4124b6001892521e923f685a85328f332a448aa8a6e800714ac001814c8ef322b45484773813a247a148d3870d360a42347cc1122aa2eaa2efc4bd1259120626d8f2a82db3d8c8114051978a455463140038a561134001802988ca049c08b84991e223a0c39e873f067621f44a5831f021e1a7c35286a90952132c48987391e021c0494180510da2056c2408028821f149c8288799095d000e226852b08ca000c47e8f10800714ac232844d0006043c444853502da20247b1868f12e213b42ef88af0ee51a3e34780ee821f14ac4c14003889a14ac2328f11130a2224226852b08ca049c29a816d100e20244298f63130e000c33e912d021e25a2001ce8309323c3c25989571f8e000c75f87790f4600724c3c1a304b63b62347cf6d0c021414087918f1e56108c04e862882db149c08b81cf068a4044112868f096642440b684ae8d1f0af41d985570d361a3c13848898e4222224c2c44d0a5611944c1c9670e763c424bfcedf1c9a034c6f9497b8112) (ReplayFast.packedGroup 6 0x105a2c5c505082a075c0e445558b6e232c0704253868e1c84864855504a60b942c581e303ae00aa2c5c7210caa3f4a2aac5550c3e162a268c5f50bf607220f3c5fb0341039e1a680e6838b07145a487af03cd132609383a7170d10ae4d5915525fa2daa06ccb9101b2316a1d3d2ab10b10b5617682cb85ea09a4165429b81ce310a131c307065247720b2c32b1775039e60c813901ce0a6c0b28ab9060e0cac8ff8b51048e0b545f2905324b631943e5821d8ea221a20d6c7d70bb1059609c80cd13422ae45c58b0d060e147419586df06aa48bc3e587cd0fa2263c2c98f3310a61e9c041808b266204bc8b7915701e2012c0a586170c26086c10e874d000e1d743d482930c621fd41318165035e06b42dc8060853704e407383a704920ae455c8be5060e0b3c28e8c6f0fde0a6a1d3c13901ce2ae41bc8b8a84171c842644173863e073c1058f6f068e1b8c93b8173074e187c30e842b09a20b8231bc30d26f50cee194833a888312cc49b80431f59039e60c80e7027213dc31b8c7315721a545c5898517ca31c42208995058e2ee24cacf81117e31540f68c648883091c63786c108820c6c5dc498582722ae46388329130a2ee460988f5857a31ba34ac89b18e118de5a886a718e1039e0738c188acb02a4258870b22a5039e0738c728677000415880a9177a04bc79987cb2419039e4ca81391572159406f8be5048e073c194831f060e1b841a980e7117e1f3403e8c651ec63dbc13e8525067617dc5dc842722aa418462a456595720ca418391dd171513261a38695099245fc38d861d0c6d037e12381cf068e0c7c00080df23d63dbc13e88f51226078c0cc8564928311b44a0499783c645fa4cac13916a22ae419491fe91ab109c45e485f96d622fc5314859a3860d4c1938a6282af11a421b415582aa055c3bb483f8c960c3c46a47179fee0f9c28d87168f8313ec24842d596fa20fa14dc51d06521a0c89391590152216442f823b0f821f540c082d505351f7e18a87de8e2f183c38b4207840e2baa4c9c2471edd26460e4871e931f13dc811498d8d0624f24c5cf752689262618f85fd0afa1c024c3c3e30b4e0f72311c0f10c45261618d824708833dfc22049838e4e46124bdc6970ac125e619283da82db05b44f949718f2a27d24b4d1fb16611bee28185ed0de21bec1ff46ff85a6391a37dc37b0929198e18d86e30e42198c88286fb0bee1bfa4b3d31f23e517e622285f892c347ec4f241e18656290418492890526078466d443988720812426c84d24b525464a88a2692bb288c8c48b4486d73dac4238f3326620dac8f14951a32e2d1a4a0c503236e227249cc47323ad21a64298f33252e21a22f3c0b70172008a23bc2e31efd05be1a3852522fe187425a871b0d3e187c37081cf048e0c7c19d891302de11da19dc347048e49dc69d8347048e073c19d90d71e5a025c0b985e689eb0c5427484f4926315e4011492588a627d2491c619089220a248fc44f186923c62298282811b022404689f088b7140c22d46458a1a22520d9c44d0365176e32285da917f0cbc45f441f8a02107a44ac4e91129237e22689248f5b11344b046378e4218da3a5c3290e9515de00187ac806f15dc01b41dd8622077237fc7210dfd2346194927c919f0c9c195832914d522ee193832914c92136794910e903302d48e24799888a11245f94771888a3002359c771000d054639081508bf30ccc0c745eb90de2ce2209c38f007d06ce2228a1480a30c34827404d8d9a12ca001c00300a204ec15f82c9056a0b34209804d0365104e19c8245039e104c70e800901421782108c21108f9176e4fd80b513ad12b62d384ac88eb274c8d189cc87f702d44fb4051800604ec02885db018e03244fa83fb0bd60ad423a45eb80060d8c4a845db87f6000c19e88190a4a1c7438d85ab047e15340e99077062e0d8c15f86b326b2082a2d7c767213a12ca23ac8191c150a8e0d58e9c826b3f6c8fe820a80a3000c02882a3026a20640d985db057e0136026805717fe32442f0404d862e0ad415f8339039e12cc0268feb08e906ce19c8245039e0c5c7fe848d0b5e06cc15f82b51c3a1e94259801508eb2f6c96982fe88272ffc48882bf0bc104d600183fb00a2091429584630826176c5ff90390269104e02880030a56118c1228798823314041c9848e80b739140698dea80a3176c06385f910320fec2f580ef000614ac959897f00fa0274203841308860ad42328e0b00b6247c08c84750ec211f498e805090330b24001405189da01422f5c00307f604ec06385ea9003022445987828d6b1ad425947d9815e02b453347d78ee6174a3ccc3fb12fd08fe06491f3047d12de292870b096d1bd637a85f722111e5e3268ab088fb1b8c23e4779a342174a39ac46d0e691dce1d485a509651da626490668d6741dc359475b8a4a2d0a39dc3e107ba15fc810473988e6105a35ac4730d5d1ace4ae862480a314d44048f6320c620e4028853f16c9194e239865280b70eac02d46538d461aca024c0490921191605680af14d517fe17f821117b612c20d9c6e5126606ca2fcc363000517ae2958463089a1e5472a45e1848a073c18b91310ae5177e66d8ac08bb704ec001417182e229922c3c54b217915be26f821089bb3ccc403881887f70d9c00142a3859a000a13ec20f0b0e0822108c4dd0e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e416547d795862a1c8d18abe85df0d1c385869f05dd079e2a5854d03cd1f461e18f0280b7016c76c47b38996451a177c2ef24a11ec61a28117017a02fc118855085473bac1518df28c4f13b4583850d2076048c7d386268f5f37cc5958eea8f530d1408b82f5054e1d7a3d3ce83093a3c023b5c52b0772112493c45c78b8e1734015475f85ea09a40f182388eb314ac22689dd13b508ce1198fb524911d467338e8511c2028c6fe46b58d6a12ba3a6c247039e0c6c8e4474788da4cb2397ca39232e2d62386c3130e1917c61f985f11ec63cf48fd8cdb13dd1c66090812c897f0afc25f4711a32e2742386cabf0d422ab22fcc4e90bf11b2e0018a1d0d4e279235bc3150a2247146eb85311f4e0482356c30920011a5626e9008831f1dc40c745b7866616da25fc4bf07ee13b419988188cf725a45f946798c8a2a8a25fc3f7097e021454a463d8c4e302a31bd1a32662478c02580f887ef0fdc5b1416d924a05b2318c4332189188e22485328bd70ca42d941218096188c09043f7857e0fda216c5111e66214c21640f9862242b40408121005e03e21fbc08507ee29922dbc51107b50fde28883f716e510ae04d80ec810b02142db813b16e50f4e02e83a507a5021604285b702762e92110c63d04e1074e08b8867243104161d28f00810b04e404240db85ba42c49134085827617ac2db86311432021431b80170a1614ac22681050d72036c336932f1eda17b4276891910121f944d98c00820b04142158c20820b18dc29582c701b70c6c39f81d2810b18dc00b8663055e2864057844d199220343b5880701b61dbc020808500fe1fe42858953179a302c343822108d2347424f8105074a1d1a331c2c71841088634382208cab0e94461887f0c1e131435692268bd704ec2db85ea8c6f000c09d85eb943221bc59b45ab8bd6286a11fc52906921b8c08b80a7239e08fc4b34265a0c6336c03e88f283a70d2408b80a7239e47cc2d581d304c918c609c863085bf1a1c50842218f7e1ec411082df0d9518c609d85b7184a14fc50c461784ce1ada309c6810d1a283a0ecc4e103b116fe2b888ec8b6f04e42db45b9889241b211fc5e907d608fa282c45907f112562828601092907460e88cfe8b6f2b4c25f89f48b27464c952458b842e15da2aac6811eb913265a5891718c112fe2768327060e143480744b986b21fac461443589da0d62215c3490cc50db61778238853313e436e8a4100721d7c5784249a0ee152c7c741f3835238da07ec14501fa30620c6c10b053204a207ecbb901fa023c63840fd8272063412480fc831b07cc33d830306aa1f2c4298f330f9a1b742188c7315720634998915722de012c2cc836c874f17b493d41f3860610ac1aa83a703e510ae1948ab8874f0af41d340fd860603f21d3c2d1150a1ecc62a81ed1572319419dc52f17c90c162108fe707261fb214dc29b1bb23aac0d48e9085cf0b9480a429b8536069c0d58de485373b340d28e08851f46ec6fc426ba1fa423c33c40fd97160e9c55c40e79766123a06cc6e1048e34ec7a7408f811e03f406c80e7063e1804077872f1ff224bc073831f013618044c9813904d60de45b88b6103ca2e02135ca9314ee079455540fd828a023c38180e712ea0a6a047c0d9011e03f407380ef0e4a306207ec145183d03660a2829a811f04e406c80e7063e023c135892f013618047b680ef1ff2264c320872118b62af42158bbc811f03641358ab9060e039c077834d0e7a0c7c04d860113260fcc54281db019a0b9c482885f0a360d5c26488d10f961f347998f63025e02c41478b8109e6408c09080fd0296023a147c525051d0b9e073831f013618044c982e6851f0a3c83040d982720c14073831f04d624bc30080ef1ff21c8455e8bbd0a360cec06c4305860a0c1c0738c771576037c19491dd17190c161358ab901ce03bc35c834d0e7a037c5c580e701de1ae41a6873d01be0b9e18383a684d70d3414d425384d644e2103ceb922f23bc20f2c4f31189039e0738145183106be3359142832b116492940e7897e2d440d780e717ca31cc0ca8bb9060a496c3e5885322ae1a0c1638c6e832b081c637811b18ca0c1492d87cd1ec6455442d8c5481cf04e41578ab901ce310c25c81af18e62d445dc830511ea14749188aeb032a31943e587cd0c1e3ccc4298f6323c6455c8aa80a90cfa31540f284b2835f12e40738c43035e2f9425f8f1504a631bc3e58f33241631940d08119177209fc62a41af897e039c62184b90a360ca41298b51060a0abc5dc834f0f961f343e88f331ec61e9c09791550152315415c8b0d0ffa15540d7818105ce162c20ac41511b617d42fd865903c610d22c5c7110e1a212a25cc4b9097f04e455c44b996a22e2c1938a4124c22e2a24ac31d247a2602173c347092a0b9417382ab09a2105224ac34705f2162c46e8e34891716fc3ac8636882b440c46d88e90cd2187c21a43618a5217d42fd84d106c2473c0f186f1218106d639090c90972198438a82e505c63f4c2fa81b500561c642d186d883cb075c4258199114a3f1a08ecf63215a047425f81e4834306842fa85fb12ae109c32d88bc834314148a19103034219ac30f848a823311b42828491023219644ab41138cd2248207cc0f902250bde17c85050dc2187430f841503c60a540ac846f0aea1c44469849505ee) (ReplayFast.packedGroup 6 0x15ba188c349057a1dec34b80750ade414210bc139042e221c2858cc910123d8c8aa8310842f085c09c834d002e142c66488091ec645548cd848b80da2c8210bc13900da28c466488091ec6085c09d88aa842f04e410b8a30850b04ec14284c902720a14514445f8276285a142c13909ce0a1418991551ec6202409d835914310c4e036813b13fa465c58d4311827601b44fe919b16350a1609c895900da491c14242a780da28248cb8b24850b455450491e7164906be8898f2906ad05d6130848a8173444c60a406d84e612fc16382af00d9028e0978ab680db06bc03680a3017203ae27683570fa61f2418840b982ea02e4276806d01d6028c2368285158a1a9c5528501263a1f7c28685b9153d0a1603680a3150e02e40d7834d0a561cfc075846d02ea0c1c03680a3064a0d5c42691ff0f9a3cf4142884515450a16320866f0cba3d0c22f8ac882eb02e40d780eb00da028c52e82af0a1a0c1c2768a51054e496c416846d0fa6190442287c9112a295205cc1af01d60abc142932f100619b418e85030dc205d41a6852b058602e2153ca5714a2142c4bc41af835e01b616382af00d904be1ab8fff240101b6189832900da09cc075847b054e0c1c26f91f70f9a3d8c0978beb117e31aa26fc31304e603ac31382a780da0b0c0758175028a14ac3708503063a19b4401932f01731cf41a384930922432c2c284d309be11bc67b828b03c61c7c98f82a70c0e159c04987ff017215a2189c2af00da05d40a2851109da12d4298406d84e603ac14282af062601b4313412f89d60ca42888a41025e2082313c30709da20ec7918b570a220ca423d867f09771f2c3e68f63025d0c4e13980eb02ea051414284ed08da144423d8b3718460c4c25d8847109e3ccc3c28bcd065e04b4097cf330dba04bc0aa8120897746e44028641108a300225ac8071e662f349058c1488bf14944cb442d967627949728b3288531eb448c428195162b248898ab681f323bc61340eb814603e40758a58830b1eb429940eb8a2213b40c2832901d5061621480f98502028c07c8185055e2a1a188d20115690a0607c81af8146117c54a41a18a2213b49198533065210b207cc06d05020b1c0d085110146466c07c8a35028a308207cc4ed035e051461283372346155407c41af8a2213b429888091ec6201c4298f33233628e444581af0c6d03e628884ed0a6220247b18311238a375c02580f90c4e25920d0c1a100db0c4403641a183420a0625d817483430b1c0ba81450a2218f44038f33050205d40a281a1096a305c157920b179d12d60a28c1505970abc41b8bcc834320247b191fb02ea05140d08c0085030a04165814f050210a621489eb028a2cda140c0a3096a10a44e882810a1a028c1888145152a4b2c1aa86b1864a1a9615e8a868503028c25a86a50a1a13b42988fa305011a9625a80a315811a7e19583da8c4f1b7c21844b5896a13b42148a37028a0c4433a8c22896b13b421483130cea12d451484bb828a302a25ac3130a2214c44048f3d0cea446423e81450cc511f61638a3488bf05140ba4429819a05d2209c8ad16b1101e288853110121b7418a86a108621ada1c8c4430f5a0bbe1fc88de8597028c52c42a3a4862cba140caad0e1a41a452d4175857e05d213bc32f0216128425d8dd684671134056894c8453042c46841e78f4a067c2d483e0835f27449088a3882eb14ac0a680a382720b1c16582050596028c09d82c304ba0d1408b852b03ce068413b80a508c61eb40ba92271296414430f861d046211cc01582fb128d05d613b828503420abc16182330dc6049c34f86a502ea00fc7508229021e0e6473884cb035d08a6352849907720e44177875083cf02fc16582af0276028c161823304ba0c743718345022e14ac00b80db0a1608a491382310f620bec17f875f03ce029423187ad007e1cec448857f1d2e0a02114c13b0596028c05f80db055e0b0c119825d063a1b8c33e923f0da61ea412e852b0452237c144c4651db10a064ed919b159908a61f083df0886432c14586411baa14d4404880b10263d8c3a987d50fda1afc11440a385960814161852b02760b2c42d82af068a41e4051928d03960a04144874708da0294209810e851314a491f82dd0512376c2eb905711cd0a26699896d0a5613b43ac86b11fc63a5c1ca845e85030a2493140a3817e0b0c295813b0596216c1578345024e045c39f92d704620bec14086d30bb212641dc80a285030b2c09d852b25ae187430f82c304ba1cfc276885b055e0d1408b82a3050209dc25a84071fa2119495f86b0880f0e441ef83e3007e12a42318407112611f2140c52b0e7e48fc7c78e070ed63c6431380311d5105d61a28117050e0a040ba84288d63276c57286b11599216e39f91ce845346744f040a39c0e3a247358ea90452028a42ccbdf2226318a13bc76104ed08a677382290e2520661c393572366467a3a3d28d0e8e09da264c4c918151fd62318ed885970b1c16547ef92c228523f6c357159518c675b8def03523ba2165c2c3027614ac39e825d1dcd09f6371834724ee0c6c123827d1a760d0213ec31b039e091c04d80930e9a083c13e82cb0045075629888071e660cdc5718f5d23c64cc424d8630823f261c1f185d30afa15ec92940b789da466408f409383aa02dc1f6809300f51fae22c900c8597)) (q (ReplayFast.packedGroup 6 0x308c8bb8c2103da0af425a403789da144429888091ec6475441c807d112e2fd4224895307e6202c3a9880d0fc2201c3df81b50232308460a88d7074a03145e688eb0fba0ae457685bb0d8600dc1e740c5816604240954007817e0234038847b09da144429888091ec6201c799806d174a254c59b8c251072475407d80f7066e2b8c7ae933123c602040258007086646ac24d862f0f5502fe008808d152902f629b842e811b023403884ed017a004452c8aa3248e47ea046c08d002222ec0bf408d80e2023427680bd88f6144429888130faa20247b183291bae311c2b6803f009601b44718f25204600bc078810100d61aca046c07100ee004454e850515822564561811901d501de22490f480eb0ccc05a8449129901c60388c0b00e213b40368011152a144429888091ec645545d24071829e00440368a7909be2ab2028c343055500fe18186748063385413c8e2a802304ec018801102721eb4295846304b23b62018c071028200c4008813900a214ac23187ad007e07b439f80a7160a3b7a01fc01102721eb4295846300e202fc0a0806d00620c84028888701b600fc05f80bd06921b8c08b919f25ae0e3c1c68231004609bc0f1406f811a077c913403f8a160044276852b0a663c4440488130e7e1b5c3ea8e971ec60d5c33d4031802204e402885290dc6050408b852b0a06118c3d6806f007e00c41c78205017a01d40e5922704a611c427283e507e24c7c3d68535100e3ecc21c4031828201c4018846d021d00c602881410022140c01f81390a56118c3d6806f00e201d405f806d206a036c09c80110a56118c3d68ea1027201444439227014e01c405480110f5a14ac2318df900620ae412e8ed8806314ac23187ad0a1610a440987d500da0b4491f931f04ea068c2ad8607006101d629486e3022e087c272847108de072c1cb81e2807f050409c80110a56118c3d68503014a01c4247847103960504249803f1a0a3b62038c20500a101be3908f10802304ec0a0813900a201b4295801103da01bc43e401180ea004409c852b04b201c439f8ee680e304e4295806d02820144038832106921b8c08b8699040a0a740fa904517b6076417f8ad1031501d6036801100a205042958077064214a43718117040a0924046873f2086029c91f8075054102360ef848280ef1404913885b03be124c248839308de078a008c285089a01dc0a08051027201b40468259018a0e1c102829d03ea411400884d1251e3e7408983eb0391004600883490dc6045c11f82710de60a42062c52b05110236028807705ba0d242948141049219a432c81e303ae05646ed808d070e0f7a046c051069214a40a08205049219a432c81e303ae05646ed806d00ee029c17980a905ba0a1409c88870a5611940469035072a3a840e5913905ea458412e81a3018a00c67858e9700621dba062c50b120502362408fbc80ef05040288139011a110c03b88de811b14ac0a0813900a2473c443808d04b2081406281f5070e411414c86f124090a4693486f7251d0a161428291028204e422182ef146d0a669478fbc84e34c7c5ed92f884931404248849308e20e543a24071a44e473c19083490dc6045c39f824921fa01c4102829d057a09c2038c2ff03b201c40c5429180a204e40a082850886237c1c3807705ba0f7203bc387239e01dc10281f5208a403421086f1099901de03b9226850b04e427688870a1614cc40987d506ae286213ac52b08ca3c041d28357142503164a484651daa3b7424e8e78811b0144913814100ef187c30e82f702b20b9424985750726078a028c13b0282023409c80170a4e4184062831300ee014422684ed0cfa143c299852d10123d8c8ca842c80a303140a0808d0272005c03b806d00a2149c830867d06260a1439481b3065644b4429844513d227fc13a8298850b03140a0808d0272005c03b852720c219f418984ed0a5a1b2c50a40778282140c0468139002e11b429384af20c216c433e80c506260a1403b936f0c66124203bc52720c2045c23684af0a061b8474085b1021e015c03b83f10aba116c357825300450a16276846d0d3a1eb49358284818b04ec0a08139011a0a44280806d002e149c236906108be039a037c4c908be11b429384af021e015c062930b07da01bc7e0818a899311b41a290112636043a22fc46d0a4e12bc83085b1022e1b842f483eb02b24c2c934810f082e404417188d28523221c28081170a4e11b4257906105221b9c1f58e8086e727c42298b46862313b403689f1168e2c94153c6db0a65043648d810c811b0c4409c87ad0a1604ec04684ed232a14cc4048f63054e0dcc9528b4486e701b4599859516350a9e15388af12a1023609d831102721eb428584ed0a6620247b187ef060e408c87d808d144d0c46285813b06220c4c1b99197166d0c4e09c872e8623050409c850b027613b424c8a3914320cac8c684431032237a142ca0d232e2cb210bc44d1405006619380188283050410b828502762cd2142c1390282085c8cb845e842f050409c8ad314510506142813900da085c09d887d09920c4c21b8311028216ac5ba4311827621f403683111436465c59c4437a2aa3d8c40484368ad321ec8aa44378d8a10da26fd24722a91326273850d216a14c2188c13b118e0c84188414182760d24444869702820c848288075057a) (ReplayFast.packedGroup 6 0x3e607c850f09da308418392330c4503e6082850f000e04e427691a30a62201c40488131e7a1f5414480f905220cdc5be840717d50a4654a924115810a26276850f000e04e429888130faa201c8d1828916fa053c5e64289952a1f5c575823381b229e2082c145046631f41198105027230942768307051219d416e4289919e0a241ed8511158108ce0828233027230842768abf053a112416a42338a1e13b4119813907ee0a4419a840707b6308a119c4ed0a1e14c440987d510123cf45758f6b18450416003852b0e7a03bc08282330a6a204c3ea8139184a0c1c4678354820b041409c8c21029e2afa155c44f1895041628784ed027214c440388091ec60a440828dd7238a0744155814f17490aae429915722de143c36f84ed061a10dc41c91d502aa00bc07b82aa8523143c29888130faa2a54148808b897e29e2041c98d09da1554183850f0dbe2bac578875711a23ce43e58083011603dc025908902aa246a16ec1d114fd0b5618684ed25d1068600381cf17460b8c7bf8c27060e068215dcac9250a29fa155c433016602c43e2874f093618bc23542a38abe2a5a07cc1391ed603e46158955159103e6003813909da2bac07c8b7d15310a7605f83f68523233c90640f995d603e2144d20d1e8e45da0c6c18304c206320b9c6e3048e0d1c04b927702e6179c2fe82d51a763d2a0c6c32f031909ee186827a84970bd44c54233923e313a110c3f311e1087e2a788d4820b0ca40824097812e1d320f3c6931271074613984be81e703cc1104163812a0742008c6e10de9001e008816303ce001c0368a590a22092c10f88091ec617c497282328497058c1258b44846722bc591400783ce001c1198725049614ac23187ad1e2108ce14881630496079c288829d066e13b411989ea84970a140f382ab0a720aec148824b09da0a240b182a30f424c744868b2685570aec14284ed051214040b1806d05ba0e1c21a88091ec63cf415582a705ca2c8a153c387107201f415392050b060a6216ec2850496001c0b1806d163a2cfc35e82cd16790aee1488511050a092c0f384ed051214040b189ef13ce0fe41c384430a6620247b18f3d05c90a8e14882850496079c276828902c60aec151838709da0d64280880710123ccc7b18f3d05ca0bca15dc1e702c627aa148c01102c62962142c0070496079c14485010022058c1428291099e2d32148c2910a2213b44f5844d054614cc4038f33263a2322151c8ad16810a4652b931d14a50a160038289049613b400881632402201c7998a5924160a1426b872509a60a4493a931b164e105458c42918496079c003828902c60b744f3428580da058c1448007002213b412581e712ee4804403885310123d8c52c83f308f60bdc90889f1164a23fc5a091d5107203141c380fb01ee01f403f874f0532124c3ee86f106fe3bfa125c1e709da0a24280801102c60aec14882850a7211b412582ff0a221e84298880710123ccc3ef82a313dd0bfe276850d0a62201c4048f330fbe0bca17bc9ed115a2d6a125c06d149e29741258a5a850b079c276801102c60a1452c841313d50a4615d84ed02c60a445ab850b00da11245aa891d16410a46664880710a60aec0088163050a0a4452c4285800e079c14242bb8512001c4bb81e709da1404008816305ee14e41c1850d0c46201c4048f3305760bcc52e42f7800e0a244bb81e709da058c2958cc910122d5c79e8f630a020c5483186ef0fbe071e03e85ed038d0bce4f7936716b90bbe88f836a85232d549088b5882c7058c0f3829109da14443d6853310123d8c8fd895c854f481498d846f0ce5058e17981e7054e0a240b1806d05de465c51b8a03263a1af429c42f383ce0a4427682a70512058c00382ef05ba0bcc19b8555232e4c7451842f3a32e28e2177d19714690b7626b84d32635047e22c8387023d0a9e14884ed0512058c28881e7054e1a9c16e91950a6620245118f631e7a14041c382e584ca1f7a153d197054d0b7622183f90f59058e8cb81e714420a440f3851100da058c15587f309da280c3988a3485570b340034163852214443f981e7055628dc00382c90512140c0038319052214443f981e700da459450185d90522079c00385110fe628d40b189de85570a4428887f3054f0a24003897703ce28da0b1c1630b760d9c75642918022079c388428985120a445a542a188a6464a14ec37306210a461488289091609be186826e85230a240088007028a27240368a4f09ce15a2144d1970512079c514428983ce465c008806d13a2280c185826f89ce03fc13742858e4a1daa13ac4e7115909c62a48cc883cf0514003405580aa079a137c5111f2e14c212ccba3218d08fe40f8590846333c45478b9d18063014288873082b30564605421f89d214cc22989ea83bf142c80741d995822ab40a08a7883af111455341b59f321bb43288c0a82b3308c0a0c5bd199104ae171938282332e9c5d082771731044e6078437184d04265d583372389041619b833316ed040615e8c2081d7114c1534007802214ac003814c817f0cd4491408d8c8a29c2040c449020901c62fc8c00800f001c05f8511011a00de2768531100e3ccc8048b72800f13b405f8511011a14c44048f63000e2cdc8fd8c00800f001c27680bf0a2214c44048f3d1ec60234038806d174a2cdc41c8081006e))) (q (q (ReplayFast.packedGroup 6 0xde06c80a30a2200da038c0711749037e1fb8f81170503660a780a2817b11245fa409188b20e1c20f87eb0842261c32b8090814704e445b8a9481271404049809b1ec63cf47bf82b30fbe080c238826508fe064c7f0408b9e7a3dfc1598f430402080c3208493059e11fa03ac075056501de18f8661026a124a03acf431fb6486a038cc2309e2302a000c1450002022c003807100ea028c03b83f308b209f405e4077811614dc0458c21085e01da051c001011601dc0038071048e01d427680a307e6026c22c80ed015202f415782e5238902f607c8bbe8147022c03b80bd0002022c03b8511000e01c41238c03184e30a427a864503422022000c1450002022c03b82e5184201dc0038071048e21d2000c00700e2073c123835b011601dc27680df067e000429b80a904b231d4614408b828a022a046cb9b04ee2eda045c0770a22001c038824709da022c051808d01b20c6c13e87710a6620247bf8c2281b3022c04680770a2201d461183150d42036422c83f91815036628884ed0ee214cc40488131e7a1f547b582dc81470234612807709da028c0468bcd065e001c03882470d06449c89d80a9088610ac3b840a3811601dc0038071039e091c03a833f05720abc15580a3023e1dc428884ed0a6609644048bab1eee30aa051c10512dd022e03b800700e2073c12384ed063e0d6c045834702e6037c046877101462e6408c832f0a4a05bc2b785651299028e03b84ed0a2201c4003808b048e073c1ad808d0ee214cc40487e50f723d8c06f8173063e0c3421b883900fa34ec104899306820584079817c8117001c03881cf048e0d6c04580770a2213b404687710a66201c4298bcd221e3092046c00700e2091c15580768117022c03b800700e2091c27680d9000202a415581088117001c038824700ee10dc1558c0b00ea001c038824700ee0aac0e7835b063e14ac281873d1f5a1bf42fb8641052a022c186851109da1dc429988091ec61ee4091807d041205848b38bcc8117073c123833f057200040cc8fcf01ca1cec11c4077828a04e455f8139152a028c00380710272091c18380e9011a01dc045831b04fa0d5c3e68f7f03ae0b5203bc08d0146001c03b8070811b028c00380710272073c123835b02fe05cc046417f8146001c0388139031e1d2c0bf418f827208ca074c0a3000e01c409c81cf048e01d40c782250dc60d1c1278263012e49dc2f382c322a608dc3d2873b01d23d4a131ca7d0a0a02361ab8fff0119093e11280070272091c27682b90f420abc53a8a7d2402202479e82b31e861e0490d4225800e01de09c824700ee0c6c15783570f961f344298f7f0576443c545418f8146001c0388139031e05cc53c418f8a561cf44018a78814704e454a813909da14ac21b818f049e1cfc0518225156222345414225831e093c295873f014604e403a829d263a0892051c13909da402c24380a2849f063c09c82911585063e00380710272073c123835b031e037c112ca8700c619e20c7c52b0e7a001c18f8437061a09cc0388139039e091c03a84ed15862ab41959231109a140c5788ab5150e3eb403e845b057244c207ccc4b18f60fe47c08c5c80e30514038818f184216dc07c418f80e22e4a07cc07101f1020e186900080e30514038808303a20fdc1318ba4811729f44a18a72810701c409c808a80e3051417a82f700ea10dc186800700e2093c04182251815020e199807509da047c041818e80e310dc1558c0b000e01c404d889680e30aac03842f7828a0bd418684ed0cea2dca17ac14500ea04e45328a95086e2ab42768327241a1f4c3e48af100fa225c33c4289861a077e27681de80ef29f49208a7e80eb01d403b814505110bce38584b085130a245fa8007048e0aae194887480ef051403a807703a22eb203bc07516f22fd403b808386660c3404142258666020e28880b51e7101de1448075828a089403b82f305ca01d4610850d09da31ec356862280eb01dc11282f305ca001c03a80830a1a073c12384ed0a5605cc1ad82ab08ba188c4a6880901523d8c17a807d204620e45d342f5848e03b2179c225000e01d404180770a1a037c61085eb18f50b961978329179d08960a280770272143427684490a66204c3ea8357152d01de0a282e500ea01dc1128007048e13b428885311012053c611928517490b9603b822509da144429888130faa202479e8f6b12aa308a112c08300ea01dc27685110a62204c3ea8347000e073c123852b063e037c0b9835b08ba0894172832f06ae471408c80a902de15bc8a982371f8e12da172c4ed0a2214c44048f631732311c81180a907f90b761ab8ba4844b001c18f81cf048e0d6c224817301be13b4288853110261f5440487e50f723d8c1a3830d086e20e403e8d3b13260824112816101e625540becc01179a302c8b385030df605f203bc14500ed0b5687a8a98853b2b0435e8ab480eb051403a40f982722afa03ac077029e13b403a8b7280ef04e403b8a948107051407c8c3501f230c4295873d01f20a74003813917ea2a74183884d24820cac5e98c3301b2020a14ec14501f230d407c8c3101f22db4295873d000e0a740e8808389da15544b58bf5175a0bbc0418c3301de30b214ec0f9051304e454e40f9828a03e409c8c25029e2b0a07cc14501f1096628784ed11f5041628784ed04b1) (ReplayFast.packedGroup 6 0x280c1378a28807f288c274803f140501060008a090506165a00cc0d91462000400c89fb02da136200cc4ed0666036451880010aaa176c8e24001811a14ac0208347003201b418d81cf0002000c157806300820064036808d000215dc079806f1992201c40488131ec61f943ea835714323004276808905ae100c3bf8c0a81bf28345e692a517ad018e07981171fbe0b1c031406f839e0d1c29486e324ee18041c2874480c71cfc42d80a7247e057200cc037000e006404685771992204c3ea82dc808300dc00c808501d100660468001000e15dc28580f3008209cc2958113060603942768019057a037c0a0811911f2018c03783910a6620240418f631e7a0c9441c86ef17ae01f40a7406397ba018c46c4119800e15dc0a084ed0a1628a45068325025d037e4158a36803313b41398041000e023400080e5060615dc2858019026a046406f414f8bda07ba06fc0df064e020c46c4135800e15dc0a084ed0a1628a44fa8327025f0e4408fc0830a65006651b8019172904661c888fc82270234000800701e6010413980e5022603ae18684ed0002001c2bb850b0a56046450c80eb0a0223644048f631e7a1f7c41c81c70ddd0466000800702b215da089c08d04e601040038001184603961a4872126ee0c7c10591cf0d220392084c9d5015e29a203bc0ad00ed03e626d887681d713ac50c88f91801033e1f58426808300dc0208ad3019d0106020808d1841033e0208a348103036400b850b09da286c0758c02803f30340039155003e15da020c0370082162c0034041819e03cc020810901f2001c22680030c0215dc046852b0a6a20247b184ed107201f40c584db05324c6c2028bf50102017c1024109811a03e449d853510123d8c4578c0081f722bc5e340f9811a2862067c03701da332485a808d019d03ce01b80e9811a3fb206cc003000d033e21b8c0a818b22ac50b4041818a023400080070006005c2858041019e13ac22688fc819f001c04680030212005a020c0c5011a00040038003002e050435e850b061e13ac1398c0d1436256c47c8c03089a2364404880d1ec63cf43f091d502460a9c37786ed01f601f403f8bf70bda19041d2932b06f60f441e780f7019e010402e84b90e8208fa062c007018a023400084ed011a000c0978016818b02340008003002e09cc2958a1d09da480440388090ff23d8c062885b0cfa113408988af180a0a9c5fc83a5183613142a98204818b023400080031532036400b8c2709da48044048f63143a09cc1868123022622bc03f8231054e2fe490088091ec6475404688070ff23ecc4af850b0e0602b406283a5118621fc47584c507d220cc24f86850c35036604684ed0002000c00b808d0002287462b8a99240220247b188070ff23ecc2858273022622bc60282a717f202bc32a408d806e04ec00382bf011a14ac39280ef08c603a410b8f10811b0b3406c80e9000e085c00185390a1613b4299880905fa001c00180e9178629f415a808c81d304ec06c852b01e61c9407487ad08c6001c1228ede81e703cc06c8007062e091416684ed0aee480440481091ec63dfc4578c4c81e7001c2bb82cd01e60364166833d000e15dc084850b048a0c5c07c860f023213ac3ba8530823309cc05684ed04de332425c8c5f101230cc7b182a6821328dc35e8a3481f3073c122857704e63ff498780a917fe17840c880f909da31245f440f98d7a09dc5f540f395821af455f40d9827600dc06c40ed8aee001a06cc0ed01b21c9429580c70f5a118c72a879512e2288c2fc89d081db0364074c72501de0a12072c52903a5036609d800701b203941668037000614e41fb86bd1725039600380d9006e000c29c850b09d6039447c8901089a2a8c29988091ec63cf483185df1e8601f42f6864101d20afc53c40e9806e14ac13981ef03b1039601b80030a72142c01b869513a103665ca8037158228dc05ec4ed18ad02e605789448147229c608409385be28f2048ca3d0f86284203bc0b513f101d6514827f141901c68c182ed03ce0b8c34b8151088224dc32f86fc806300c47504037828a000603a8007006e073c12380d90146000404d835b00e2116407680a900ee09f4045cc2318163e045d24077984a144426e91e280e3001c01b81cf048e00041ad807501b2028c28880bd00ee09f403840778a2213b42998809184601dc942896e80ef073c28884ed0a66096423b8808800301d40038037048e0364051851109da1dc429988091e7a000461183151efe0c6c0da8ba480030004051851109da03643b8853310123d8c03a8007006e082c03b82c70d1d01de051851109da03643b8853310123d8c403885300ea001c01b824716fa302c5e69155017208741618ba480eb0004003807500ee026c04840778002001c01b824701b2028c28884ed00ee1dc4299808b101101de06c8c230146144427680d90ee214cc40487e5006e0004003831f04163fe433085ed00ee301c1ff837b092501de0008007063e3fe401b80a30a2213b4299880710a601d40e7824701b20cdc89d825916fa19f41768bcd26c202e425983a9122501d60038037048e0364051851109da01d403b8093101202f42994077800e00dc0e7824700ea0d6c06c8c2280eb001c01b824701b2028c28884ed0f3214cc4048f3d00ea03640008007006e091c61181cf00ed)) (q (ReplayFast.packedGroup 6 0x2862003c0410a16007c0038019064a16ca00fc00118fe001c27680030082142c01b806d057e00042958495003e313c1108592803f000c000806d057e14ac24a800700320c9418384ed0082142c01b82832005006600182af00022fb2003c003057e00046124003806e018c02780030032001c00f813b044e29e2031c04f0006007c9208ba4809f13b400f850f0a62201c42980030032001c02081cf2226013c19c8245020a018c09d8a7d017e29b2031c041000604ec4038853222620247b189cb14e229b472382b705a644cc53d404f803e13b448580031749007e00180011781000e01b801f009e018c00c8001000e010400181cf1992201c429806f01020ce4122807f174602da040c0411992201c429806f222620247b18f3d003214ac0408f4312b21904505808301f502060208cc9100e214c037911317d501be0208cc9100e214c799800700060004037807f17e2482c05b406f8082332440488130faa3cf428580190a5602047a1864100de020e42284d304920532040c00106ae30aa03fc0190aee091418b87751991018e15a82bd00c6143c34f8063003e13b40208cc910123d8c41c807d10261f5479e801904a6143c36f830d067e14ac03f80d70d7a3d0c2f680810c824cac0ea83950546072c09b84d5031501fe031801f009e01fc2ca8041199220343f088091ec6201c42984ed000e00646138c050e0a0a9c3078bf9032211541e98aee80ff010466482bd00fe0cac041407f943a1af450d4063857a013c020800118fa000435e8c7e809f018c027807f00320ce40038041039e09142768cc9020a201c40488531ec6444c41c807d0ae61804042859502762a02042c13b139901fe00f8063009e001c020807f1992165440388532226044c5eb407f8082143c2768531100e204c42987d522262bac505404f8032018c00f852b000e01042768cc910123d8c41c807d009e09142b986010f5a1fd2027c4ed008233244048f631072475407b802f100e0004295808500fe013c15e873c809f001c0898019039e0c7c19f828d0a0614ac37e8fad0cb2244c0cc93810f5a118c7428ec3009e054c08640858a1e1a7c50c4063803e018c27680190002001c020850b199220244098f630faa20e403e808512ee15cc300808d115e31445ec82771f3d0236048813b13ad0216089806f86ae028a031c01f056a001c0208cc910123d8c000811300de22bc627401f8032000403184ed003e02142878531100e202440988531ec61f54186804110724554889807d10b2001c06b85ed0abe15cc5e4401f80c613b4042850f0a6220247b19155061a023409f801e811b006400381cf09da143c2988809067e091418b81051efe04ec558401f80c613b4042850f0a6220247b191551e7a303c7b582bd003d021603180010082021466490b512dd021600c8001000e0104122831704e233243ba8c6280c7023404280c50082143c34f801909da09c466488071012214c7b1911310722f2403e8063000d03160208085018a0c0c276813e818b023400c80bf04e2302a042c0ed04e2021205fc319000e073c7b68601048a0ae49a240b782760a02046c4ed011a143c29888130faa2bac02084ed011a143c29888091ec6201c4299113016e02fc1668019000e073c276850f0a62201c19c82451746214c889813b08ea165454040bf81f6031205bc08d056a13b4287853110123d8c06282710231023627680410a1603e429888130faa02341ab80b6811b13b4020850b0a6220247b18001011a04ec06c408d89da0104285853110123d8c000826f115e30f2042c00118c1018e300857280330064020c007006e15da00cc0190276006401b80630a160214046832b00821134276811e808301044fa40638082018a046cb73008303cc046853f008102360208019010a02fc020808d0032021402080e5006e001c2bb923101fd039601b84ed0a1e03a40c240bf866a001c01b80e50aee13b42aa8619017e20a4509844303660fe407541198b2a2ff2089c0010a56084a07fc577146e28d41389375145103ae01b8007143a286c9ba80e481d30c0c19a900081cb00dc003857704e2285a020c019027600640428041064e00dc00382890aed01060208019010a1ba407540a3800200dc0748a1e8083010400c8085000e00dc0518303064e077c2bb40a38032028c09d8007000214ac1098c2a8147006404280f3006e001c2bb8001185621e40514041803202141398001006e13b400385770a160394020859708a6313a020c0370aee142c276804081f300041388a2e81e704ec00c40e5800200dc00385770a16006404280e5027603a600080371f0a301c27682a1107102de2858001006e30447c280ff016d039609d8a1e803300dc00c408d8c32065a00cc001003205c404640d9915e2aa2046c9d10033074400c403f855e283200cc019007e023406c80ed04ea2e0c0728b9509d622b2072c4ed066e15545c99375000d03660468062817b03e43ef408d817a00fe4fa837900dd006600c803f00c62dfc2ca83f680c700045cb403f81b202ac277803f224e3104346868117ae0af4625403f89de0004627401993ea03645188019066600fc51a82cd00c501be0008a3880c703645188333007e28d42888a19061208a415e8a0c807f13ac00086bd0aaa282200cc019146e28d401f8a1912ee) (ReplayFast.packedGroup 6 0x262207ed0f7051503c638f92d50e3903b60a3824704a201aa046cb13162231e4583406b827201aa03ad14d073618a4469406b823203ac051889b021901960358065180101ae0a4810480cb0414183813d15460ca41a787cb1e66041409e8aa3028e4a7401f404b875e44942d68560808b0cac28a8681222900fe01f89d1027a04d201fc135029200fc09a8a19008a28e40258a35246224f40f28a310cfa21b4514404b811a28dc0228a390dbe2864194803f026a0af4506811b1462206c51489ab0c82012c8a289ea8097098413d84f303ba0d5a022c03f026a14840258a3100ea28d4393898312f61a5c8c182f100d6011451b8f81145213ec23690ab2362210a022c1350e4e460c171898313ea148427f80af1f5a0194221804480eb012c5188a19065200fc09a8c13146e1c8c80580fd00e9012e09a8a19065200fc0258a3518261f0c0ab8a37141a28a4391815f13d601ac20a91ff144501ae4f58a1906e227d2025c135007e0bac2978a0c807f01ac01f8a39009628d44c68a0d01230abc041403f826a052450c803f026a020c0a48a19012214840258a3509fe1c8c18e84c71f5a19b4335880f13ea28a4506883714621514221804506e227aa022c1350e46148407785f71446109c0224091826a02440a48a18812304d40418091007f00fc51b409189fe1eea025c083026a457c51b804b011b00fc50c406b9432012e0a48134807f13e418a888b06520d543fb88250f961f342b88f3310a63d8c83192df005e00fc51c851d0e0e45bc99891e30b3218b42ee804b01e201ac487403f86520c5401f83550f9a3d8c3e58f33010613e409a888b011a28c428b920b1e7604b4506812105d631e451a408d862a0d543e6813510e628a463c847c807f0ca41a6803f0dd204d47c08c13145228d40468a390a4245ac50683570a5e1f344398538807f04d401f8a390e4e28d427c872b14321b041948315111631e41aa8a290f961f344398f331ec628c490b85170e3100fe27c83150dd204d44458337007e1ccc50c808d14523e040418355104a1f2c3e682b11e66214c7b18a0d2662478c8b7906325be040c083829303c201ac2ee802f04360732046ca19066e147409a888b09f603b4518808d0106151c383916f0d1202440ed85470e0e166427c83150dba3df41aa88250c9e1f342ee87431ec61f7c413906308ce17cc1fa87b6812302444f5408d826a03b451890530562283201fc703146e13e409a8737146a05fc51480ed146220fc829803f011905fe18a8f812232020c4238853055a452c506417d9bd63b5c1e28ee082f33fdc7d4882280df115c057404180de01020b9cebd1cea1274769417195de2b647c08ae882df344c64a416d803204d20b0c25b011e1cfa0aec4f9107d05660a280a281d7023c0974083810603ac53c4083811a2e9419483070106499c50140fd88da13fc370851f06be22744a084e50bc60ba421382950b8216b4855408d82920232000c00101f9023e000808e82a70004432415180022072070c00101c1053e00087fc8037000400d4143800207f20a0c001150904fe0008fb0827700044d04135800228ca097c00118e1047e0008c648233000455c411380022d42086c001171504160008c4281ff000462a40fb80022f9207cc00118dd03de0008c7281e7000461740ed90e6215c8ab867d10d903ae000813d177103a628d808081cb183431f40e386561d92065c6ff2149025e0058009012e032a06fc6a90961035e77a90f91c5102be27f872d0a8902ae37286e70055029e05382eb0b8a173c2e480d70336051c06b80ab13be0bac3938a0d0306052412d8eb88157035c4fa40a785d617142e785c901ae066c39388c1019a037c055915f003e13fc071825d014a05e40538257018e383c69880e4814f473c05386c720ea1be2055c0df019a0bac2e785c901ae1c9c46080e901560d244e280a70a72183c0a1825b16e602bc4848ae6815f02bc28988710fe21ed41118aec815702ac06f85c901ae05245b940ab81d2037c17585c50b9e172406b819b118203ac05580cd018e03b45808aed088e1c5a076c0cd030634a471e40eb819a035c3938a470306031c3ca8e4081d3230406f82eb179a2fac5eb8ff7062a183c0a1862b150d03960438089159d037e06685c901ae168406685c901ae173c1a6825b0e4e393409e879481af1c9c06b80d8803f13fc00f40d9868e440206bc9152301031617190cc817f000458640b78002021460c40a380023062042c001028e021409c8c65157200045dc82bd0675024e00081470272021455c8c6518e6414c5d740918a2a0cac36f84f914823ccc429933123c6455c8b7849b06e902360008bb8810b0004042814718dd0216000807f010a051c6384085890e020e00081471771020619484f9060e3c5425d88d080ff00040a3808e80df01bc539864914f901be325879680db0a3c0368f0907923be2036c3cd2059018e29282f2809f013c585864b15b9013e324864d15c101063e38ac4806f000444c401f8e5a0e0200cc00103d1001e18786dd04c24c1c09440038c26024a000c00712b2001c0018041057e0004275801906621554331401980060afc1578bcc8003000c15f8c23003213b4003800300da00dc15780410a160afc000852b092a24ec29988071012214c7b1911301bd00660018037057e)))) (q (q (q (ReplayFast.packedGroup 6 0x57e1e180b482b30efc05a4153877a02d20a8c3bb0169053e1e680b4829716ec05a41458a4a037a04bc09717fd012e038804a81e7169c07941438aba087a07cc0f905c1050607c914281f7457c07d4121862a0482084c4f90fbd0046300801080ef01dc08440718002260c4bd8071014e423c1678f7a80e3000439386970db207b44c1897b058e01c4135413f887e130c21d40ed84aa03b412d413b902a005c8b9853882730af4167819e8037006c01f41318d2624a2097c5a512f9047e32986a3231e18d208ec02f018d00ce0d8803282330464000411b89f6000208cc5b500b20932089c7d907f6274a086c7732321041e0c2806d80da0f8c05a40ff816a176403640fb811e05b207cc19909fe05b207bc3a5016903ce1ec91ee8007000c51840f187c2046c05a40eb9fc602d2072c37d0169038625284c10945033628084f9062a3d8c79e87df0246336c26d83a6816b02ec05a8bf4817f147c2368485140e1cd205ec08926f902ee0a48000816f11b483740b581522a74059c111016300bc01f40a9827a0002051cf1b1e2e1aec78e4093899649ba043c51f05b102161ce92f3073502061a3915c80d718a42c4815b09120fac1ce4063848a0c5c9b190b90af6057a030c01b035500de041819b18f6194462e402f828e000200cc6a304da4184072400785c608f2000c001007e001c00c8082800f0004003811f007e024c07d802f01f20b3405e80a3035e03da017c007023e024c07d8687006e041c3e78753005e190435f402f800200fc003811f012603ec01b80a3117e046435c8151020e14a419292b100ca1f34017812f02ea03fc7b682490226021c0864037800200fc1b3801a805f1ae4000803f00361ba41b38036800f000401f801b06ce000401f809301f6028c19280070032020c18183530f961f349588f331ec601948aa80ff08be4a7408c4007800200fc08e81528003024c07d80810106098400080eb062a018c01786dd1f1a03fc03580bb0476018408c80a9068e0cbc11c81c30eee001c423811f1ed607b407c406b821a0214166806a810b02040668082810300bc047809301f60b1c16182bf0e7e02fc04080b30219020604980fb057e028c19280eb062a023c163802f00c60b0c1a887cb10a613e48a485ed01f21fdc32386430c82020407f80bf0e7e04ec10a80850226050c2f7819501c2176478f8ecf030e205c41791171b1d021604980fb057e028c19280eb062a0d443e680ed2509020604980fb057e028c19282c701f231e4075406382b20204041809301f604e408c832f00c603e460980ea8103024c07d813902320cbc03180f901d60afc0518c79057e028c13981390232146c04080ea80c70b1c04180eb059a028c05a8061010a3e048c280ff08da018a030c0b100c102d6064810d012603ec05a867d0e1602dc066808305860afc05f81830326081a066c09301f60cb4075830f019a0b24051813923ba0462066c2730126051416840b7816a0b341638697016d02d604980fb021a00bc05a80f9058e0b3c00080bf03063aca05ac0b5012603ec086808f0d721cfc16480bf030603ac15f80830c960d94017908f21fa1bac75b40b5821a024c07d91cf02320334292811f016a03c407c88bf0262028c15f808281e3024c07d82c7059e020c0c680be819b473c08c810d01d61c6c19e889b014502ce0c181931d7102c607b80eb012603ec09c811901620b3415f80f9223e020a058c0f7014603ac18481390232147404980fb06620dbc1a980f90f960b1c1678001043900be075809301f6051409c80a30232050418484f900c202c401780f703c2038c2af8039022601f43e585ed01da031497140b18146060404980fb1f72382c25982c30cfa220c0414061827204640a280a3012603ec45f811e805f0d1c075814501460c2409c80930282046404780cd01f604ec1a787cb0f9a3ccc7b1920b25be418c08f802f0a4a03c4115851b242a04b405980b102961d7407983b900c237aa079c0f31f8e05f425981b725a1047601b80bd8032006c390812f019a024c07d80a3064a020c13083571f1a00e43e684f9256203fc2f68af100ca140405e4117868e078c1b6410786ae028a043c303010d024e04982b5020e0af40a88139007d024e15a80a3020e03dc09d8119022e00fc07582af057a020c07c809309320bba08bc107056a0af40a84107820e0ad40514107836600fc00d834d055e0af415c80830e7e0c0c1ab87cd1ec6455445780ff00ca06d408c81170a5208140c5810d020e0c7c0898087810e0472083c10d007e006c1a681610e7e140c37480bf06860be46f381070e023db42f6813f029e0712083c2f90152140c00d86e30de2041c1f584e509124a3c20e807d08861db2083c6590392041c10c80511baa07d41258176831714a41b0824922061bcc0c541b5822200fa0d9c08f069a0abc15e873f201602120d5c145007d06861f384470801057e846894e82373a5c08d815f1bed065e63e912117d1013e0278197162d066e325864d18bd066627f808e832f1ba40278b090ca22b7a0c9c0ed04a906461cc8e710b85063e2fd866483170be432c8748830b174c4c385d882ff05fc6e48e3f034a38ea0bfc17f1b8a069c6e1417f835607ca0afc3c11bfd04d67508ec115aa378208dc3cd0fa1041e1a18990820b0b8c956410389fe) (ReplayFast.packedGroup 6 0x244c0528025807e01940418089088e00c200dc193032201b4006c08f01d612f2003c1fd0b0e001c04780ff00da39c408d80b6800f161c05480bb010e01b40788585075602ac30185e3000e0b0c15787a5001a046c10f838f23ea3a02006c6090636161430185e5214e34841d092ed01fa025c2b380ec800f021c03685850c06179485385870156182405480bb005e17b4883820f07422ffc006800703fe090c00d82d10316009414f4007800e4bb200dc1ff04860b4414f875b0e6e36da006c0a9010e00bc0368585220e083c1d08bff001a389c87b86030bca161c05580f10c1202ec00d8fb905a207040ff803f03fa320c2ff8041864602e406a8041127d03567088e5301aa372a043c587015202ec017857b216e180c15c81bf036e157412680870d5e045c063897f007d093639b8117018e016c01f416d9bf64c420a9c02f04b901460288f0102a63c22028c15102da3c0a000c051000107760ee8000849723dc00041038206000206cc0d90001011e023800084933ebc00041d383a600020e3c1c70001091e9388000831b063400042458a0e00020c1c183000108fe85780008337066c000418b8316000211bc7bd000108ce82f800084631f040004229910a0002042c0850001021e04380008097012c0004227a2a20002037c06f000105e60bc8000814f029c00040af815e000200fc01f00010896460800084471704000422190aa000210fc86d0001087645180008437121400042198d92000210bc2eb0001085620680008427166c000420fa49a0002105d2590001081e97d8000840b412c0004203a09a0002100cfb7000107f628f800083eb148400041f38e4600020f7c523000107b622b800083d31cb400041e78e4e00020f2c733000107862a2800083bf150c00041c98a7a00020d8c53b0001064e27f800082b713f4000414d8002150c02840818102000203fc31b00fe163c0a041499142210465441478362000209ec79b0001023e2ec808f0ba1043e36b92ee81c3042c34380f701c2482a067c009202502fe72480d31db5015e02b8fa0812738bc0698e60811b38d40678e80809f05dc305401b8036013c15a82bd0e6d013e000801b0e560bac15787a10eb60ae42d7908f204203b43068543020e1e046ea804f1dc5006e017801b0292006c09e80c7057203b472680618f2a00fa029d2b100c900ee8328192806f000401d8543006d00ee017803b006e119405f924c807700dc2328053027a00dc05f82bd055e0ae4030808d00a206c497d82db007642a47e8859d21662ffc355804f1096028c0898e5a811b3f5c25981d30afe175a030c2a52531014e01b80bf057a0abc15c85d9001200ec028ce07117202d478b403ba5f60b6c7df90b303623f1c2ce804f1e3500de01b803b0002147c04380930a8a1aac0a384fd1fa20534004808500d900ee01b814900c100de15e8037096603ac078403780023f1c08782af0572056c0368781056a0b9c05f82bd027a051c436803b1fa2002403a873700a2097c02980370535014e0b880530652023201dcfc70a9616b41cf8bff0076212c07681859b8e00fa0adc2b9057a1762087cfc70d5612ac25483b31fa2056c07f806d000a00040a3810f08320282087c6a9021e00040a4814700da19f40e48dc705720abc0c287811ba9072615e86a9000215040a481470d5602fc32981c8808304440204185830a271a0e4c73703920c7c4b141c9857209720adc2bd01d717640478f88817f02fc00280010a3e150c075886d225e1aac7e880090da201ae036806b01ff072465040eb817e00042a1851f057a03ac2588473055e0ae433b858901fd03ae05f80eb0de600042a186ab0da2056c7e8806d001201d20adc0bf00021aac368854301e103ae15e82af0c1902fe05f802f003502fe15e851f01d6418489786ab1fa20024236851f20c213ec15780e7017e060a075c2bd055e0ad415c90ef2342416c0a381df0966056c07541df8c1a13fc8d090ef0a3e3f1c0ef84b105ce11cc4478fac83bf3f441d984ff006a0c7c8d9825d258600fa0eec4230f6610848c783eb00ce141a0ecc32518f102e605c87d881c33fcc07040dd80ba03720acceff02b2381a0ebc5d9011e406206cc5a30bb2175488588350d9e036205cc0b904ae31e40568aac83ab2a245f7929b179d074e70388b902b3056478341998b3e06620e6cef51bf20564780408f837e023c0e68ed8811f06fc2e685cb1dce150c232808f05921cfa0e8ce81224903662e080d9211d05f6032817d016107362e681cb805e070e0bb803e8027152c0e180131fa1011e0368047084107266bd814f1b15011e3de85e3008d071e3968714838b4494823884a832b065431d41c38a9a0e4c1f841b99e2e053c788414d8372132c27d810f029906e671981b59dfe3c440ba8e06821f043c9b741b380e20b4206dc8e501b506c607885431c0e3c1c0b08f1683573d0c66d92070b7d067e3d38f0e81c729340718a4a832f1cdc7034195832e06543408bec8337147c2f440938126141a0ccc01d052e125a0cac687032d064e329818e831b40f442a418b8c8249340274187939e4ac455040dd81ba0d5a0c2c9d9127a278a0c1c4fb0371060618d820e81eb03d480282d0816b0f2c05a405d80ba02d20bec451016905de22580b482eb0f2405a416d878e02d20b0c3c50169)) (q (ReplayFast.packedGroup 6 0x7d40b78418817f0ab4160848d02f2032205cc09501363db42d683ad210e00fc2a8832301760b1c0549033047602e46b440778346023c8658003071207b405183a9075a01da051c15b005624cc94840778346023c8658003010e003c7b6878107160e1c01981ed076e42c484380bb005e0b1c05480a300d2220403b8163026602de39b87ae80ef00bc05d8273018608ec6b48dc7022601dc3188649017d028e05d815b0f66428c07a8022811f068c00181ed00da021e0f6815b0b4e0f5c2c0802b07d63c84418823680f707ec0fc8204808700ac454817a8007000c05b80031f8e068c91b85a70baa1604021808f01b2158c97740438006068c86e80870081000e0d1907d005e068c06280030b5a010c03d81350b1a43a4753830480f742a4004904700f6081c875820e80f7104499984052152002482381a31f8e323403d819b212a0d8c1cf90ed1f060c6c17381b280073f1c699812d018a068c01682070b1a00f43c0817b115200ac2d8821f0176017c0d18fc701da02940e2808105e20d140d8840f02b604ec4358405091209cc23d81df058e028c067810d0a2a0c1c8be816503aa000a096c0c50346056c09681350b1a00f43c0817b21d23a9c43583050f66453c2d881e106d2199c07680810e6d04d67e38d32825b068c7e380691a650316062840f02410316090812d03463f1c4088135040e00f40bd842508fe0314118820f09a6017c6b4813700c104d67e38dd4825b3f1c2c68dd480871614021412182423b82027c3dd009d024e0498dcc824337ac0a78ed8823707b403641179eca37b208ac02f0049043605d8c20821302ec39b82a90de643b207fc3071e2a4c0c56140fd8a9e4c9a06ec0891551002e036800b01e100060ef8001246e056206cc1a3088600bc07e8215029a03640ef8159212a0d8c3ce8fc721be03cc86e892d039e0904082807d058e00fc06e808a81fb1b540a640878466013c043923681d3040c3bc8f6c81cf13e418a86dd0a2e1a0419b815d221a4844893885710ba3d8c2188791024204b206ac3072445034e05d80d1805e005a067cc81185203a456340cb82360422060c05d029637fa050c02f01420ec205fcaad142e03a451640bd817e37ba05bc14d00d902d60fe81e0814b09742b580ec812f077c78c40878d9e463a042c07b0b6244947e88009010901ee0ad840503a101e67888e0702be3c1a03ac19b00bd01ce28d80f71f9204a2035ce071e2e02d477f401383263eb2005c00b019e3f52005c06b10c6001423681fd023603fc2728013073a0024005406b9c660e641cd854b1a2203c2033c3d5002d013e0e6804f1bea05446fb405b8176005a027c1cd02be05d4779404d8a36013a024c02f08c1011e7018ea5034a3b1a020c5a7011d00ee01c854b0afe0f7404740398966169416185d28017046c0c180ff0016249a00dc46d047e006c1c7820f0b12046c0fe824507520eac055821f00ce47d424483ef06ba008c07388cd042618ca00dc46d047e083c01c81fd000a006c0c1824501fe002c0048169091100e623681fd263a083c11f800500360e5483082450b6201aa014c0bd0fc61fa47998787019500960328447007d006e0fe808f01d612b200cc0a903fa02bc00c8ac1003202c40fe80af017604446114019816217b400c801b022a336a00dc01900e202ec2f68c25065200e200cc07101522b0c05d80a9152a17b41624011826a05fc06880d31b8236ec0d38dbc800f00bc01f800702b602a401781fd0022006437082130bea17ec00d8025035a06fc69d800d00f2171c35a8473075613947d080731b8d00960fe800702b6078400c86f1041e1bdc054802f00da106c012807517fe070c99c402581e201b437081fd00f20e2c1d5818f20821ce200dc1fd000e056c0f080190de2083c3008011006e01e401d4019802207f4003815b03c202ec39b86e3003207f4003815b03c2091c10f846d1f7a083c8db931d00920b0c2d887db072a01aa00cc0bb002207f4003815b03c21cdc01886e3015200bc00c82c3055e009403680f1003610242c2804321d203fc740867102d900962bd81ac803302ec00881fd000e056c0f08737006202a40178019057200942bd81bf1a7601043878029084e0c841f585e5042101060fe815b03c21cdc01884b30b4e41ec499808f008e0eac648805a806307f4762402580da106c2c2840901e218340fe815b03c21cdc37180430036453407f86391d0203040209310803703c403685850086056c0fe86e3081215e420d807907560e2c015802323ea179403d8639018d006605d81fd05a200dc43080190eb642e4021838900d900460fe800702b6078405480bb005e02bc10c82bd058e0b3c09886d7009a01b43d28781002205c40888a468023375409a909512660ea40bb4007815202ec01781fd000e02bc0388219057a0b1c01f806501161d2c9584007815200bc0fe80070326078437886f7041e006c01886050b0a0e840058079004a244c2398bff0022320c01f4025805e02ec05480070062021c0fe819303c21bdc378820f21ee181412e82c30049021e0fe819303c21bdc378820f0b0a0e843028bff030901e63b993228063001c0fe819303c21bdc378820f00361b84017806d021a15ec85b82c3037a06fc69d803109ca178c03983f10c0e01e4104403183fa064c0f086f108e6) (ReplayFast.packedGroup 6 0x1403c81b5005a06e47034005800a3a24006806b1b3a381c78b81611e0e00ac78e8049080a103c2088fc7012e38b476581a9003a1e7c3d18fd90ec6059c0138ea91cb201d4103402b9c0e05847838d9d000a0212006c031074600bc006805b00563c7436780ea801b003436784b280633c1c91b8e8900821b5424c804100621b3c78e40319e36010435c862d1f8e3b2c0cc871301e63b9a010c1f5004100b67ea92370012086c7df402b893a3a2200ac1930b4a00d43128202802300042a781a301fa03c4083838b005600446ea815b02323eec3d291ed023d0046000854f0346041c1c580fd01e200bc372855d0aae056c0768153039e0044109831f1eda03bc310865b0212102c04a80151f764204646829f05a10046000854f0346041c1c3838b01fa03c40ad8011016a3eec2ce401182b6068c0a980ed000203f407886e50a9e1cdc7a081c9005a00447dd91ed04560232008c60d01e200bc00086e50aae068c646829b05a200c449a826d210241ac008402d8dca068c13482af1e961e94646402b8002153c0d18107071615742ab90cb0f0200b4076916d1d4e07ac07c914f00563d04114402d8002153c0d181070f02432c07e80f100660e2c0178557084a3db405b81f5028608a484090270346000407e80f10a9e041c01985570f02432c7b680b7028642040308d688057153c0ad807b1d4e01a40fb87810846138c7ef400f83ea3a32001c31518450006001800f03da013c00781ed000603c400081a30f020abc05d802f000216340d190cb001e00ac01681ed014616a42d18039014a061201cc003017600bc00781ed02b602a4000858d0346432c015802d01461e042e2803b00720d2c01e8069229e078403f8f408073005c2d485a50b46068c05583d4805b003c00081a30f0216340ad81ed015200bc05d80031d4e010c078802d055e0d2c0fa82250072078400b812f07a900b600781ed0006068c000858d01e21e0402382af0059011e0fa82251bcd00b60d1800f03da000c000858d1d4e00bc05d80f102b600b2021c0010346432c0f8858d1d4e00ac3c0815b001e07b401780bb00060abc021823d01e2078c01640438002068c2c68ea7001e07b400180f1007b0d1c00081a30f020abc2c6815b001e07b401780bb000600b601680170c2e0f52016c0b5025e12ca015c00f0002068c8658781007a16340f680a9005e02ec00180c7055e073c0788055005600b40dd8047046a010c1338056808f068c11c82c70e7500b60e7815b08460604271822d05f500ae007802f03da02a406380010346432c3c082af00aa000c0788069126618042d185c51f163d04773400f8006003c027800f0002000c0d1858d007a1e0487490cb10d600ac016818d0bb2051a016c1a30f0202ec1638736805743a40d1878102b607848de85d901e1003e00080030346003c3c090e5028d003e00181df03a50006007802b0006000402380591256068c031802d1dcd018e023871280b302ec017815b016a005c11481f5009e15fc0d185d3211a169402c815301de065c4d381a502e501660d1804f0afe42349774047800600ac09e800f0002013c2bf81a3025e011c39d8059009e15fc0d1908d025e00bc05d80ed02a6020439b80e900760abc00b89a7032a38140d28ec880b3013c2bf81a30ba600bc05d80578ee6019a023c6d7001d00b605d80ed02a608ac454402b801e000c00081a30bb21b5c03c4001801e000c0d181ed00564b4425981ed000100ae0d181ed0afe17542d485630e25003e001800e804702ec0568a94801f03c40f681468007056c0d1800303da003c011802d017600bc054802b0b5a16d403180470846083408280570149011e00181ed001e00bc0d18023005a016401585b5010e0eb41c59087075202a41c3803f00223fac23c8077082d00ae05d800300b20e240d18023005a003c0f6815b0056028c1f58063008e108a02cc0030046068c08d802d8b4e0f5c100820507d624ac85b4023805e000c0f6802d001e008c05d806d08160e241c3924f0346054c0ad806302323eec02c85b50f4a1d9c45a85790e8a3244157813903123a5401f8083012609e405e40638346054c6ea402d8176000c1eb85a70046003c0f6815b034600b40158f210ba6054c0878047800e3eea016c1ed0b9215f42bd83d70ed208cc117820b008e0fb401681a3013209747a4404787da068c7dd87a50ece00b404c825d008e037c39b404783e6234c85d80a9025500b6017809e8047003c00181ed02b6068c016808f0b4e24cc119822f1e42082c27184e1125600ac08180231f7601643d28767033a05140318736804707b4105822f012a027402383ab00460d9c08181a30e6e05143b082d0808f15f4125810303da082c04d807d02b604ec05d873701b602e4157803f049601f40238aad0222302a023c0bf127e011a05cc0c3017e308405c8c2281872ab460588bf17b902fe08b83568173192402340ab81da0d1c052408f805a046c00140878292156444f81a51a4d01de0e4859c805b056c00181ed013a02541c483d7081600540078fbb1a6500560fe9323075602ac498400f8006056c0d1802d011e0e2c86580770816025400781fd075624c2007c1a3011e432c03b81f121aa000c043800f1eda1e04143838b07120e1c019802d0172010c1db9081002a11e405f82c7016e))) (q (q (ReplayFast.packedGroup 5 0x2f34012878b1ec6072c00b812704fe007c0418b3700a63d7c08e80631cb1014e02d800115da176402a404b80b6000401b8bcd004a1e2c7b181cb002e049c003801b181609fc00f8df91ca2020c59b8053023a0c6c0b58aec8063005c28d804b00620b4c3f887930045018e0ef8e5080c3077c714405d8036016e35c80018152000202cc19f0966034202bc0dd0161015606080b080330064114405380ba02c2027c1a10161013645880b0805f00bc488404b8c5602c2023c9070161010e45980b0807f3c9c0584035a6ce02c2019d2a5016100c621e80b0804b490c0584023a14a02c200fd1e70161007600c84b0802f02b4058400b811202c2004c0190e39001600c81e08003002c01180b101661ac402980b1000a02cc52c86b123ee1f347b1920700022b02002c0b1000a0ca4029800500760024058815b044200d2004c0b10652014a002c0091586079c00280b1042e2a1c192805280130064058802f060e0d3436f832b0a32002456080fb015e24b400f8227010601940c380490112007434d80168013076c35280b10656151c95384f90dbe0d5c416868b0f964ac416285710011008e00583070065002e05d8c21001600bc058806509ee022454a8025004600c46128337120e22c400180fb010500c601780b107ce146c0388217002e2f3409480730f1e029c459400b816200bc54a8c2102b6008c28d8031184a079c0388221042e089400b844300162f32018c0b112a62a549b38f31224e1e2c30886151ec63cf40188001184500a601480b0807b006c01dc1df0009002e07b800a807302c427c880125c900c60588f430c5a00c201ac329214a3ccc3e580fe806702c47a68abe800b0064114800480030064037800080634b940d5402b82b60772013c1ed07f1006605d802f00560c1c013801903fa005c0f781f5157e00b64248ac2805707bc00c8a94804f00bc0fe81ef00322a540fa8ac3002e06bc352401d88d20ddc0924019805e07f40fa8019002e00fc06a8c24803300bc01f802f03fa005c82981ef0032008c5e692e102010066056850912e5002e905810b0f1e1e346bb87550ff6131409f84a70c1e19f4111400990a60cac28c870902aa1e22000c001003a051a000c00103be0012000c00b003a0b3c15e802f00b602ec03683b500960ebc82380270762017c2ab854b001200041cf80a9038600fc99c812100fa421405281c70646290c02680e280170b3c00281df005e07f4005815b000a1b340f281e900e20af41639061003202a4098918f0002108c0b8807d01c61d2c026803e801700740054027805e1184005401d8dae0012006c1ed0021000e1838002800b) (ReplayFast.packedGroup 4 0x190402280d3006e4a7c54340138176000400180a9001a2ab454a821300232b040ec8f81001f0244543400d80b602ec00180a9007a034c54a8307001a084c56080cd24c9003605d8001000600b454a40098f9a3d8c01940038166016c00780bb024e00440698003003207b4006801b15da302c00991550011004e000877d0f0e3ccc428803520d230940f98c2280130b0c041400380ca002c0148031002e17b43078009008e0c04009800280130c8c19b80091849004602d800f01761264008801f00ca002c018860f002e008c6128009004208741118323263e005400180468047000405d800f003e019401485ed066e039c0268c230492020a00bc115002e049c031802f00c1007e000801700324b8461281f31846009c60582cb011500460008017003e019400c81ed00224b845e68c25025220dc25081f30f16302c23380cb1845007e00b851b09ee002c02187830f1e048c16980228023007c0088048803f005c28d8019000a01940c9803918450046000805b002e146c09392e1184a07cc611803900220192007c0bb003e034c07b8025179a012c02d80010082075c075800f1e0a1a04612404b804a2f3400f804b00be051a025c001002e395c0a5804985722bb2012c0e10001007e02d804b0092007c01e8c0a803f00040258049006e)) (q (ReplayFast.packedGroup 3 0x54195801101a2006c5568007002619f400b807d0f66007200bc30709e63ac200ac0bb00b60004001801101a22a6c07f801b000e1f345568f631e7a45546f6906914fe01f402b8ac900560502008c00100261a040084013800602ec54a801300062b0c95480fe80270cac008c0031585003602d80bb0002000c5618a950036084c0088aac800b016c05d8005008203ac0e58058800b02ec00180a9000a05f4006805d152a0194019800b09ee1e0c71487e701420144027400d800600140be80a9155a019400580e501ad001602d80bb0002000c054815b000a00345568a95060e13cc009873715860cac01f8a591eda) (q (ReplayFast.packedGroup 2 0x2ab40ab81d9001d001601d8004800f02ec0018a95000e002c0f68009065620f4003800b03da1f347b1803300c9002605d800315362aa400480fe8017000c56180010176000c00986830d02034401b8a86800f000c05d8a9500b602ec001801101a2006c55680150656005c003800b00c9001e02d80bb0006) (ReplayFast.packedGroup 1 0x15202ec0018a95000201949238032800302ec0008003000e00140f682130e06003456080d1004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28856 : (runProg 6 (evenMask 217) (s28856,get4 s28856 0) p28856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h76 h80 h92 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z4831,Z1138,Z1138⟩,⟨Z1946,(R (R Z5721 u56 56) u120 120),Z1946,Z1946⟩,⟨Z2780,(R (R (R Z6865 u44 44) u68 68) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z255 14),Z4022,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1335 92),Z5249,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2146,Z5872,Z2146,Z2146⟩,⟨Z3005,(R (R Z7369 u64 64) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z483 u12 12),Z4366,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,(R (R Z5386 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R (R Z7769 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z936,Z4612,Z936,Z936⟩,⟨Z1735,Z5567,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u24 24),(R (R Z4864 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,(R (R Z5747 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6977 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4190,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1390 92),Z5278,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2212 u44 44),(R (R (R Z6002 u44 44) u68 68) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,(R (R Z7539 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4462,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1552 u78 78),(R (R Z5439 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2411 109),(R (R Z6422 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3291⟩,⟨⟨Z988,(R (R Z4693 u56 56) u120 120),Z988,Z988⟩,⟨Z1763,Z5602,Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1200,Z5195,Z1200,Z1200⟩,⟨(R u39 Z2003 39),(R (R Z5803 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2946,(R Z7106 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z347,(R (R Z4239 u56 56) u120 120),Z347,Z347⟩,⟨(R u92 Z1452 92),(R (R Z5308 u56 56) u120 120),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7606,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),Z4525,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1591 93),Z5472,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2477 80),(R Z6472 u24 24),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3317⟩,⟨⟨(R Z1038 u68 68),Z4726,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1824,(R (R Z5649 u56 56) u120 120),Z1824,Z1824⟩,⟨(R Z2651 u56 56),(R Z6725 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3907,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5849 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2984,(R (R Z7230 u24 24) u74 74),Z2984,Z2984⟩⟩,⟨⟨Z382,(R (R Z4300 u56 56) u120 120),Z382,Z382⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5350,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5516,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3355⟩,⟨⟨Z1105,Z4796,Z1105,Z1105⟩,⟨(R (R Z1869 u68 68) u108 108),Z5693,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),(R Z6810 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z4837,Z1142,Z1142⟩,⟨Z1956,Z5733,Z1956,Z1956⟩,⟨(R Z2784 u120 120),(R Z6871 u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4032,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u92 Z1348 92),Z5255,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2170,(R (R Z5964 u68 68) u74 74),Z2170,Z2170⟩,⟨Z3011,(R (R (R (R Z7382 u44 44) u64 64) u75 75) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z530,(R (R Z4406 u56 56) u120 120),Z530,Z530⟩,⟨(R u29 Z1504 29),Z5400,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨(R Z3235 u64 64),(R (R Z7797 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z953,Z4654,Z953,Z953⟩,⟨Z1750,(R (R Z5573 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z6628 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1180,(R (R Z4885 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u39 Z1983 39),Z5751,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7009 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨Z1404,Z5284,Z1404,Z1404⟩,⟨Z2229,(R Z6008 u68 68),Z2229,Z2229⟩,⟨Z3044,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4486,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5448,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6432,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3297⟩,⟨⟨Z999,Z4698,Z999,Z999⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1233,Z5205,Z1233,Z1233⟩,⟨(R u39 Z2035 39),Z5810,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2958,(R Z7115 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R Z351 u103 103),Z4247,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5312,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2313 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3082 92),(R (R Z7616 u44 44) u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4531,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1595 93),Z5489,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R Z6488 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩,⟨⟨(R u29 Z1051 29),Z4769,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z5656,Z1831,Z1831⟩,⟨Z2668,(R Z6742 u68 68),Z2668,Z2668⟩,Z3613⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3990,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R (R (R Z7275 u44 44) u74 74) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z394 80),Z4326,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1487 93),Z5366,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z6166 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z7675 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z907,Z4551,Z907,Z907⟩,⟨(R u80 Z1652 80),Z5521,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2523 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨(R Z1119 u24 24),Z4804,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5702 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2720 113),(R (R Z6821 u24 24) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z4848,Z1146,Z1146⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨(R u39 Z2801 39),Z6898,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z276,(R (R Z4036 u56 56) u120 120),Z276,Z276⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5978 u68 68),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3026,Z7498,Z3026,Z3026⟩⟩,⟨⟨(R Z535 u12 12),Z4434,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5412 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2386 45),(R Z6398 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3245,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z967,Z4666,Z967,Z967⟩,⟨Z1754,Z5580,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R (R Z4890 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u39 Z1990 39),(R (R Z5783 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2908 49),(R (R Z7056 u24 24) u75 75),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4219,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u92 Z1443 92),Z5296,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6024 u68 68),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3048,(R Z7570 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R Z750 u13 13),Z4502,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1566 29),Z5454,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6446 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3306⟩,⟨⟨(R u92 Z1017 92),(R (R Z4710 u56 56) u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1813 u103 103),Z5624,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2615 113),Z6680,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1241,Z5210,Z1241,Z1241⟩,⟨Z2043,Z5815,Z2043,Z2043⟩,⟨Z2965,(R (R Z7145 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z357,Z4260,Z357,Z357⟩,⟨(R u92 Z1461 92),Z5322,(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u109 Z2317 109),Z6096,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,(R Z7629 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5499 u56 56) u120 120),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z6538,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3331⟩,⟨⟨(R u93 Z1076 93),(R (R Z4780 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u44 44),Z5661,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2675 u120 120),(R (R (R Z6767 u24 24) u68 68) u75 75),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4000,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5238,Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2993,(R Z7323 u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u1 Z408 1),Z4346,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),Z5372,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z6206 u44 44) u74 74) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R (R Z7687 u24 24) u64 64),Z3195,Z3195⟩⟩,⟨⟨Z926,Z4583,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3417⟩,⟨⟨Z1127,Z4812,Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5707,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R (R Z6827 u24 24) u68 68),Z2754,Z2754⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R (R Z4855 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1968,(R (R Z5743 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R Z6947 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z286,Z4043,Z286,Z286⟩,⟨(R Z1381 u28 28),Z5266,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2189,(R Z5992 u68 68),Z2189,Z2189⟩,⟨Z3032,(R Z7509 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5421,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6414,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3259,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z980,(R (R Z4678 u56 56) u120 120),Z980,Z980⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨(R u49 Z2586 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,(R (R Z4900 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u39 Z1999 39),Z5788,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2933 113),(R Z7083 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z332,Z4231,Z332,Z332⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5303 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2297 45),Z6052,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R (R Z7577 u24 24) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4515,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1581 93),Z5461,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R Z6464 u24 24),Z2469,Z2469⟩,Z3313⟩,⟨⟨(R u92 Z1026 92),(R (R Z4716 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1818,(R (R Z5643 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2644,(R Z6712 u64 64),Z2644,Z2644⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1251 u120 120),(R (R Z5218 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2069,Z5845,Z2069,Z2069⟩,⟨Z2978,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4278,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5341,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6136,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u108 108),(R (R (R Z7660 u24 24) u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4540 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5505 u56 56) u120 120),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩,⟨⟨Z1091,Z4788,Z1091,Z1091⟩,⟨Z1850,Z5679,Z1850,Z1850⟩,⟨(R Z2679 u120 120),(R Z6803 u68 68),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4011,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R Z5243 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2133,Z5868,Z2133,Z2133⟩,⟨Z2997,(R (R Z7335 u24 24) u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z466 14),Z4358,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1496 93),Z5380,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6350,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3205,(R (R Z7748 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z931,(R (R Z4606 u56 56) u120 120),Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6600 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3428⟩,⟨⟨Z1133,Z4824,Z1133,Z1133⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨Z2770,(R (R (R Z6856 u44 44) u68 68) u108 108),Z2770,Z2770⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,(R (R Z4834 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1948,Z5722,Z1948,Z1948⟩,⟨(R Z2781 u120 120),(R (R (R Z6866 u44 44) u68 68) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4024,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u92 Z1337 92),Z5251,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2153,(R Z5954 u68 68),Z2153,Z2153⟩,⟨Z3006,(R (R (R Z7370 u44 44) u75 75) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z524,Z4368,Z524,Z524⟩,⟨(R u29 Z1501 29),Z5389,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R (R Z7776 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z941,Z4614,Z941,Z941⟩,⟨Z1736,(R (R Z5568 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1171 u24 24),(R (R Z4872 u56 56) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1974,(R (R Z5748 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2835 u120 120),(R Z6979 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z296,Z4202,Z296,Z296⟩,⟨(R u92 Z1393 92),(R (R Z5281 u56 56) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2213 u44 44),(R (R (R Z6003 u44 44) u68 68) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3041,(R (R Z7546 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4466,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3293⟩,⟨⟨Z989,(R (R Z4694 u56 56) u120 120),Z989,Z989⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6655,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1228,Z5197,Z1228,Z1228⟩,⟨Z2030,(R (R Z5807 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2947,(R Z7110 u24 24),Z2947,Z2947⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4240 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5309 u56 56) u120 120),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7611 u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4526,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1592 93),Z5476,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2481 80),(R Z6476 u24 24),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3318⟩,⟨⟨Z1042,Z4730,Z1042,Z1042⟩,⟨Z1825,Z5650,Z1825,Z1825⟩,⟨Z2652,(R Z6734 u68 68),Z2652,Z2652⟩,Z3589⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,⟨Z1278,Z5230,Z1278,Z1278⟩,⟨(R (R Z2080 u103 103) u120 120),Z5852,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2985,(R (R Z7236 u24 24) u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z387 80),Z4317,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1484 93),Z5352,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z894,Z4547,Z894,Z894⟩,⟨(R u92 (R u80 Z1649 80) 92),(R (R Z5517 u56 56) u120 120),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u113 Z2518 113),(R Z6566 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩,⟨⟨Z1114,Z4798,Z1114,Z1114⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5694 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),(R (R (R Z6811 u44 44) u68 68) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,Z4838,Z1143,Z1143⟩,⟨Z1957,(R (R Z5734 u56 56) u120 120),Z1957,Z1957⟩,⟨Z2785,(R (R Z6873 u64 64) u68 68),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4033 u56 56) u120 120),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1358 u74 74),Z5256,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2179,(R (R Z5968 u68 68) u75 75),Z2179,Z2179⟩,⟨Z3012,(R Z7489 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z531,(R (R Z4408 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1505 29),Z5401,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,(R (R Z7798 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z954,(R (R Z4658 u56 56) u120 120),Z954,Z954⟩,⟨Z1751,(R (R Z5577 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,Z4886,Z1181,Z1181⟩,⟨(R u39 Z1984 39),Z5752,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2839 u103 103),Z7013,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z308,Z4215,Z308,Z308⟩,⟨(R Z1412 u75 75),Z5293,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2232,(R Z6012 u68 68),Z2232,Z2232⟩,⟨Z3045,Z7554,Z3045,Z3045⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4494,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5449,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6436,Z2435,Z2435⟩,Z3300⟩,⟨⟨Z1005,Z4699,Z1005,Z1005⟩,⟨Z1800,Z5607,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨(R u39 Z2037 39),(R (R Z5811 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2959,(R Z7116 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u103 103),Z4251,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u92 Z1457 92),Z5316,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z823 80),Z4533,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1604,(R (R Z5490 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R (R Z6490 u24 24) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3323⟩,⟨⟨(R u29 Z1057 29),Z4771,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨Z2669,(R Z6745 u68 68),Z2669,Z2669⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3991,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),Z5234,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2107,(R (R Z5858 u56 56) u120 120),Z2107,Z2107⟩,⟨Z2990,(R (R (R (R Z7277 u44 44) u64 64) u74 74) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z399 80),Z4342,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z6184 u74 74),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R (R Z7677 u24 24) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z920,(R (R Z4573 u56 56) u120 120),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z1122,(R (R Z4809 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u109 Z1905 109),(R (R Z5703 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R (R (R Z6822 u24 24) u44 44) u68 68) u108 108),Z2731,Z2731⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,Z4849,Z1147,Z1147⟩,⟨Z1965,Z5738,Z1965,Z1965⟩,⟨Z2802,(R (R Z6905 u24 24) u74 74),Z2802,Z2802⟩⟩,⟨⟨Z277,Z4038,Z277,Z277⟩,⟨Z1376,Z5263,Z1376,Z1376⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5980 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3028,(R Z7500 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R Z536 u12 12),Z4442,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1509 29),(R (R Z5413 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6402 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3246,(R Z7816 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z968,Z4670,Z968,Z968⟩,⟨Z1755,(R (R Z5581 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R (R Z4894 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u39 Z1993 39),(R (R Z5784 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2921 113),(R Z7059 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4220,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u92 Z1444 92),Z5298,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6026 u64 64) u68 68),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3049,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z758 80),Z4506,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z5455,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3309⟩,⟨⟨Z1019,(R (R Z4712 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5633,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2616 113),Z6692,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1244,Z5212,Z1244,Z1244⟩,⟨Z2045,Z5838,Z2045,Z2045⟩,⟨Z2970,Z7149,Z2970,Z2970⟩⟩,⟨⟨Z360,Z4270,Z360,Z360⟩,⟨(R u29 Z1468 29),Z5330,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z6098 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u92 Z3091 92),(R Z7632 u64 64),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4537 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5502,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z6540,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3333⟩,⟨⟨(R u93 Z1077 93),Z4781,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1843 u44 44),(R (R Z5668 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2676 u120 120),(R (R Z6770 u68 68) u75 75),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2994,(R (R (R Z7325 u44 44) u75 75) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),Z4350,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),Z5373,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6216 u74 74),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3197,(R (R Z7734 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z927,Z4587,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5538 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3422⟩,⟨⟨Z1128,Z4817,Z1128,Z1128⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R Z2757 u56 56),(R (R (R Z6828 u24 24) u64 64) u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,Z4856,Z1164,Z1164⟩,⟨Z1969,Z5744,Z1969,Z1969⟩,⟨(R Z2809 u56 56),(R Z6959 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z289,Z4046,Z289,Z289⟩,⟨(R Z1382 u28 28),Z5267,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2205,(R Z5996 u68 68),Z2205,Z2205⟩,⟨Z3033,(R Z7510 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4454 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6416,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3260,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z984,(R (R Z4680 u56 56) u120 120),Z984,Z984⟩,⟨Z1760,Z5596,Z1760,Z1760⟩,⟨(R u49 Z2588 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3857,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,Z4901,Z1197,Z1197⟩,⟨(R u39 Z2000 39),Z5797,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨(R u92 Z1448 92),Z5304,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2298 45),(R Z6055 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R (R Z7590 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4516,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3314 u120 120)⟩,⟨⟨Z1028,(R (R Z4718 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1819,Z5644,Z1819,Z1819⟩,⟨Z2648,(R Z6717 u68 68),Z2648,Z2648⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3884,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1252 u120 120),Z5219,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2074,Z5846,Z2074,Z2074⟩,⟨Z2979,(R Z7171 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4286,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5343,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z7664 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4541,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5507,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3341⟩,⟨⟨Z1095,Z4789,Z1095,Z1095⟩,⟨(R Z1865 u108 108),Z5688,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2680 u120 120),(R (R Z6805 u64 64) u68 68),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨Z244,Z4014,Z244,Z244⟩,⟨(R Z1328 u28 28),Z5244,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2136,(R (R Z5869 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2998,(R (R (R (R Z7336 u24 24) u44 44) u75 75) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u14 Z476 14),Z4360,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1497 93),Z5381,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3206,(R (R Z7750 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z932,(R (R Z4607 u56 56) u120 120),Z932,Z932⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3430⟩,⟨⟨Z1134,Z4825,Z1134,Z1134⟩,⟨Z1940,Z5716,Z1940,Z1940⟩,⟨Z2777,(R Z6857 u68 68),Z2777,Z2777⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z4835,Z1140,Z1140⟩,⟨Z1951,Z5723,Z1951,Z1951⟩,⟨(R Z2782 u120 120),(R (R (R Z6867 u44 44) u68 68) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z258 14),Z4026,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1342,Z5253,Z1342,Z1342⟩,⟨Z2156,(R Z5958 u68 68),Z2156,Z2156⟩,⟨Z3007,(R (R Z7376 u64 64) u75 75),Z3007,Z3007⟩⟩,⟨⟨Z528,Z4401,Z528,Z528⟩,⟨(R u29 Z1502 29),Z5398,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6378,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3232 u64 64),(R (R Z7780 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z944,Z4620,Z944,Z944⟩,⟨Z1737,Z5571,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R Z1172 u24 24),Z4874,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1975,(R (R Z5749 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6980 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4206,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1395 92),Z5282,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2214 u44 44),(R (R (R Z6004 u44 44) u68 68) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3042,(R (R Z7549 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4468,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1554 29),Z5442,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6426,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3294⟩,⟨⟨Z992,(R (R Z4695 u56 56) u120 120),Z992,Z992⟩,⟨(R u39 Z1770 39),(R (R Z5604 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1229,Z5201,Z1229,Z1229⟩,⟨(R u39 Z2032 39),Z5808,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2953,(R (R (R Z7111 u24 24) u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R Z349 u103 103),Z4242,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u92 Z1454 92),Z5310,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2306 45),Z6072,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3079,(R (R Z7612 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4527,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u108 108),(R Z6480 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3319⟩,⟨⟨(R u29 Z1044 29),Z4732,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5652,Z1828,Z1828⟩,⟨Z2662,(R Z6735 u68 68),Z2662,Z2662⟩,Z3591⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3982,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5853 u56 56) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2986,(R (R (R Z7265 u44 44) u74 74) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z388 80),Z4318,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1485 93),Z5363,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z898,Z4549,Z898,Z898⟩,⟨(R u92 Z1650 92),Z5519,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2519 113),(R Z6568 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3359⟩,⟨⟨(R Z1116 u24 24),Z4802,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,(R (R Z5698 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6815 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,(R (R Z4845 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1960,Z5735,Z1960,Z1960⟩,⟨(R Z2786 u120 120),(R (R Z6880 u64 64) u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4034 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R Z5974 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R (R Z7494 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z533 u12 12),Z4422,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5408 u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6392,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3243,(R (R Z7800 u44 44) u108 108),Z3243,Z3243⟩⟩,⟨⟨Z959,(R (R Z4660 u56 56) u120 120),Z959,Z959⟩,⟨Z1752,Z5578,Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,Z4887,Z1182,Z1182⟩,⟨(R u39 Z1987 39),(R (R Z5757 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2895 49),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4216,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u92 Z1440 92),(R (R Z5294 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2236 u108 108),(R Z6016 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3046,(R Z7556 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4498 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6440,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3302⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4702,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1801,(R (R Z5613 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2613 113),(R Z6672 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1238,Z5207,Z1238,Z1238⟩,⟨(R u39 Z2039 39),(R (R Z5812 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2962,(R (R Z7117 u24 24) u64 64),Z2962,Z2962⟩⟩,⟨⟨Z353,Z4254,Z353,Z353⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5317,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2315 109),Z6088,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3085 92),Z7620,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4534,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1606,(R (R Z5495 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨Z1065,Z4772,Z1065,Z1065⟩,⟨Z1837,(R (R Z5659 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2670,(R (R (R Z6752 u24 24) u68 68) u74 74),Z2670,Z2670⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3995,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1293 93),Z5235,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R (R Z7308 u24 24) u75 75),Z2991,Z2991⟩⟩,⟨⟨(R Z402 u68 68),Z4343,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1489 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6200 u74 74),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3181 u64 64),(R Z7683 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4574 u56 56) u120 120),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3397⟩,⟨⟨Z1124,Z4810,Z1124,Z1124⟩,⟨(R u109 Z1906 109),(R (R Z5704 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z6823 u24 24) u68 68),Z2734,Z2734⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z4850,Z1148,Z1148⟩,⟨Z1966,(R (R Z5739 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u39 Z2804 39),(R Z6909 u74 74),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z283,Z4040,Z283,Z283⟩,⟨Z1378,(R (R Z5264 u56 56) u120 120),Z1378,Z1378⟩,⟨(R Z2187 u74 74),(R (R Z5982 u24 24) u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3030,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R Z537 u12 12),Z4446,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5414 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2394 45),(R Z6404 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3254,(R Z7817 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z969,Z4672,Z969,Z969⟩,⟨Z1756,(R (R Z5582 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,(R (R Z4898 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u39 Z1996 39),(R (R Z5785 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R (R (R Z7061 u44 44) u75 75) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4226,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5299 u56 56) u120 120),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),Z6030,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3050,(R Z7572 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z759 80),Z4510,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6456 u24 24),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u92 Z1020 92),(R (R Z4714 u56 56) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1815,Z5638,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R Z6700 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1249 u120 120),Z5213,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2048,(R (R Z5843 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2973,(R Z7151 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z366,Z4275,Z366,Z366⟩,⟨(R u29 Z1469 29),Z5335,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u92 Z3093 92),(R Z7652 u24 24),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4538 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5503 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3335⟩,⟨⟨(R u93 Z1082 93),Z4782,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R Z2677 u120 120),(R (R Z6794 u24 24) u68 68),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,Z5241,Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z5866,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2995,(R (R Z7331 u64 64) u75 75),Z2995,Z2995⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z4354 u56 56) u120 120),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1493 93),Z5375,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6244 u75 75),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3198,(R (R Z7741 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z929,Z4596,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5539,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3424⟩,⟨⟨Z1131,(R (R Z4822 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1934,(R (R Z5713 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2768,(R (R (R Z6841 u44 44) u68 68) u108 108),Z2768,Z2768⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨Z2828,(R Z6974 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z292,Z4047,Z292,Z292⟩,⟨(R Z1383 u28 28),(R (R Z5273 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2209,(R Z5998 u68 68),Z2209,Z2209⟩,⟨Z3035,(R (R Z7511 u24 24) u64 64),Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4456 u56 56) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1533 93),Z5433,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z6418,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z985,Z4686,Z985,Z985⟩,⟨Z1761,Z5599,Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,Z4902,Z1198,Z1198⟩,⟨(R u39 Z2001 39),Z5801,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2939 113),(R Z7095 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z340,Z4235,Z340,Z340⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5306,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2299 45),(R Z6056 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7604 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4518,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1583 93),Z5470,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u92 Z1030 92),(R (R Z4719 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R Z2649 u56 56),(R Z6718 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3570⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨(R Z1253 u120 120),Z5220,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5847 u56 56) u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2982,(R (R (R Z7176 u24 24) u74 74) u75 75),Z2982,Z2982⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4298 u56 56) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),Z5345,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7665 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4542,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1639 92),Z5508,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3351⟩,⟨⟨Z1101,Z4794,Z1101,Z1101⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5689 u56 56) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6806 u24 24) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,⟨(R Z1329 u28 28),Z5245,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2144,(R (R Z5870 u56 56) u120 120),Z2144,Z2144⟩,⟨Z2999,(R (R Z7339 u24 24) u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z477 14),Z4362,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1498 93),Z5383,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6356 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3207,(R (R Z7752 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z933,(R (R Z4608 u56 56) u120 120),Z933,Z933⟩,⟨Z1723,Z5554,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩,⟨⟨Z1135,Z4827,Z1135,Z1135⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨Z2778,(R (R Z6862 u64 64) u68 68),Z2778,Z2778⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,Z4836,Z1141,Z1141⟩,⟨Z1954,Z5724,Z1954,Z1954⟩,⟨(R Z2783 u120 120),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4030,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u92 Z1344 92),(R (R Z5254 u56 56) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2159 u44 44),(R Z5960 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3009,(R (R (R Z7381 u44 44) u75 75) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z529,Z4404,Z529,Z529⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5399 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2381 u78 78),Z6380,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3234 u64 64),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z945,Z4650,Z945,Z945⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),Z4875,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1976,Z5750,Z1976,Z1976⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6981 u24 24) u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4210,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1401,Z5283,Z1401,Z1401⟩,⟨Z2215,(R Z6006 u68 68),Z2215,Z2215⟩,⟨Z3043,(R (R Z7550 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨(R u29 Z1555 29),Z5444,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6428,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3296⟩,⟨⟨Z993,(R (R Z4696 u56 56) u120 120),Z993,Z993⟩,⟨Z1789,Z5605,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1230,(R (R Z5204 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u39 Z2034 39),Z5809,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2957,(R Z7112 u24 24),Z2957,Z2957⟩⟩,⟨⟨(R Z350 u103 103),Z4246,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5311,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6074 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3080,(R (R Z7615 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4530,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1594 93),Z5480,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R Z6484 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3320⟩,⟨⟨(R u29 Z1050 29),Z4768,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨Z2664,(R (R Z6736 u24 24) u68 68),Z2664,Z2664⟩,Z3595⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3983,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1286 93),Z5232,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5854,Z2083,Z2083⟩,⟨Z2988,(R (R Z7271 u64 64) u74 74),Z2988,Z2988⟩⟩,⟨⟨Z389,Z4322,Z389,Z389⟩,⟨(R u93 Z1486 93),Z5364,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z6164,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z906,Z4550,Z906,Z906⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5520,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2521 113),Z6572,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3372⟩,⟨⟨(R Z1117 u24 24),Z4803,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5699,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1145,Z4846,Z1145,Z1145⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨Z2787,(R Z6889 u24 24),Z2787,Z2787⟩⟩,⟨⟨Z270,(R (R Z4035 u56 56) u120 120),Z270,Z270⟩,⟨Z1374,Z5259,Z1374,Z1374⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5976 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3023,Z7495,Z3023,Z3023⟩⟩,⟨⟨(R Z534 u12 12),Z4426,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1507 29),Z5411,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6396,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3244,(R (R Z7801 u44 44) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z960,Z4662,Z960,Z960⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨Z2575,(R (R Z6634 u44 44) u108 108),Z2575,Z2575⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,Z4888,Z1184,Z1184⟩,⟨(R u39 Z1989 39),(R (R Z5779 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2907 49),(R (R Z7041 u24 24) u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4218,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5295,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6020 u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3047,(R Z7563 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4500 u56 56) u120 120),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6444,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3303⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4704,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2614 113),Z6676,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1239,Z5209,Z1239,Z1239⟩,⟨Z2041,(R (R Z5813 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2964,(R (R Z7130 u44 44) u108 108),Z2964,Z2964⟩⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5318,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3087 92),(R Z7622 u64 64),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z830,Z4535,Z830,Z830⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5498,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩,⟨⟨(R u93 Z1070 93),Z4777,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1839 u44 44),Z5660,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,(R (R Z6766 u68 68) u75 75),Z2674,Z2674⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z5236,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R (R (R Z7313 u44 44) u75 75) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z406,Z4345,Z406,Z406⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z6204 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),(R (R Z7684 u24 24) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4576 u56 56) u120 120),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6584,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3399⟩,⟨⟨Z1125,Z4811,Z1125,Z1125⟩,⟨(R u109 Z1917 109),Z5705,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,(R (R Z6826 u24 24) u68 68),Z2743,Z2743⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨Z1967,Z5740,Z1967,Z1967⟩,⟨Z2805,(R (R Z6920 u24 24) u75 75),Z2805,Z2805⟩⟩,⟨⟨Z285,Z4042,Z285,Z285⟩,⟨Z1380,Z5265,Z1380,Z1380⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5984 u24 24) u68 68),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3031,(R Z7506 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5415,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3258,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z979,Z4674,Z979,Z979⟩,⟨Z1758,(R (R Z5583 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u49 Z2579 49),(R (R Z6642 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,(R (R Z4899 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z1998 39),Z5787,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2928 113),Z7082,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,Z4230,Z329,Z329⟩,⟨(R u92 Z1446 92),Z5301,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R Z2241 u75 75),(R Z6036 u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3051,(R Z7575 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R Z776 u75 75),Z4514,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u29 Z1569 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6460 u24 24),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u92 Z1024 92),(R (R Z4715 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1817 u103 103),Z5641,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6706 u64 64),Z2628,Z2628⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1250 u120 120),Z5216,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2067,Z5844,Z2067,Z2067⟩,⟨Z2975,(R (R Z7152 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4276,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z6132,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u92 Z3096 92),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4539 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z5504 u56 56) u120 120),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩,⟨⟨(R u93 Z1083 93),Z4783,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z5676 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2678,(R (R (R Z6799 u44 44) u68 68) u108 108),Z2678,Z2678⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4007,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5242,Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z5867,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2996,(R (R Z7334 u24 24) u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4356 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1494 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6292 u64 64) u75 75),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3199,(R Z7747 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z930,Z4604,Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6598 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3427⟩,⟨⟨Z1132,Z4823,Z1132,Z1132⟩,⟨Z1936,Z5714,Z1936,Z1936⟩,⟨Z2769,(R (R (R Z6849 u44 44) u68 68) u108 108),Z2769,Z2769⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1169 u24 24),Z4858,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,Z5746,Z1972,Z1972⟩,⟨Z2831,(R (R (R Z6975 u24 24) u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z294 u78 78),Z4048,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1388 92),Z5274,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2210 u44 44),(R Z6000 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3037,(R (R Z7532 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4458,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1535 93),Z5437,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6420,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R Z7839 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z986,Z4692,Z986,Z986⟩,⟨Z1762,Z5601,Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3861,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1199,Z4903,Z1199,Z1199⟩,⟨(R u39 Z2002 39),Z5802,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2942,Z7101,Z2942,Z2942⟩⟩,⟨⟨Z343,(R (R Z4238 u56 56) u120 120),Z343,Z343⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5307 u56 56) u120 120),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2300 45),Z6064,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z7605 u44 44) u108 108),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z811 80),Z4519,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1590 93),Z5471,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R Z6470 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u92 Z1033 92),Z4722,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1822,(R (R Z5647 u56 56) u120 120),Z1822,Z1822⟩,⟨(R Z2650 u56 56),(R (R Z6719 u24 24) u68 68),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R Z2078 u103 103),(R (R Z5848 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2983,(R (R Z7215 u24 24) u74 74),Z2983,Z2983⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4299 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1477 29),Z5349,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7666 u24 24) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4545,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1640 80),Z5510,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3352⟩,⟨⟨Z1102,(R (R Z4795 u56 56) u120 120),Z1102,Z1102⟩,⟨(R (R Z1868 u68 68) u108 108),Z5691,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2688 49),(R Z6809 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4016,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1330 u28 28),Z5246,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2145,(R (R Z5871 u56 56) u120 120),Z2145,Z2145⟩,⟨Z3003,(R (R (R Z7355 u44 44) u75 75) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u14 Z478 14),Z4365,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1499 93),Z5384,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z6366,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3208,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z934,Z4610,Z934,Z934⟩,⟨Z1734,(R (R Z5555 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩,⟨⟨Z1136,Z4829,Z1136,Z1136⟩,⟨Z1945,Z5720,Z1945,Z1945⟩,⟨Z2779,(R (R (R Z6863 u44 44) u68 68) u108 108),Z2779,Z2779⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28856 ok28856)
