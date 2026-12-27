import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s19523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527046286976412385308) (lf 57349) (lf 57349)) (node (lf 61026049777679) (lf 1062957274601717828) (lf 61026049777679) (lf 61026049777679)) (lf 102762974726248130400518164) (lf 3490077)) (node (node (lf 42334217805837) (lf 7527136372163099492404) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 78072305614862) (lf 101717107859607) (lf 101717107859607)) (lf 14832804045) (lf 3375445)) (node (node (lf 12147925139) (lf 1071941932593037320) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 107760730013744) (lf 16980091061) (lf 16980091061)) (lf 16980484331) (lf 918841536031588368)) (node (node (lf 3691372583) (lf 747687708499165220) (lf 3691372583) (lf 3691372583)) (lf 7181279307) (lf 16577650871) (lf 1008911876090257472))) (node (node (node (lf 1409359877) (lf 8265096193911231774748) (lf 1409359877) (lf 1409359877)) (node (lf 3288719377) (lf 1062963871671484496) (lf 3288719377) (lf 3288719377)) (lf 65426781003799) (lf 3408175)) (node (node (lf 112711552966797) (lf 8265060179407863906358) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 747687706687225892) (lf 12416639157) (lf 12416639157)) (lf 15101313244) (lf 3539291)) (node (node (lf 14429642887) (lf 1130533258238197772) (lf 14429642887) (lf 14429642887)) (node (lf 12953575599) (lf 891820486949388356) (lf 12953575599) (lf 12953575599)) (lf 8523735087) (lf 963877533110681628)) (node (node (lf 7046832167) (lf 936839992360697894) (lf 7046832167) (lf 7046832167)) (lf 130305886871693) (lf 2072827) (lf 1008923970718318659))) (node (node (node (lf 2617319431) (lf 8265006130714777223212) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 1130534364192292972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 189122443157588) (lf 3391803)) (node (node (lf 79174434898054) (lf 9371909865326282195008) (lf 79174434898054) (lf 79174434898054)) (node (lf 1548467) (lf 828752499980042276) (lf 1548467) (lf 1548467)) (lf 7315726437) (lf 3162487)) (node (node (lf 1269899) (lf 1071941932995690510) (lf 1269899) (lf 1269899)) (lf 614467) (lf 16577896691) (lf 1008913530458210348)) (node (node (lf 11745468587) (lf 138002668585008) (lf 11745468587) (lf 11745468587)) (lf 1504262754050588686) (lf 70927023792239) (lf 9371720687753653223440))) (node (node (node (lf 1188959098322862084) (lf 9371756733043346669614) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916265447589) (lf 74772696662024) (lf 103916265447589) (lf 103916265447589)) (lf 2056395) (lf 3293509)) (node (node (lf 114908697059465) (lf 1130493675550572552) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575925) (lf 91266444820518) (lf 4362575925) (lf 4362575925)) (lf 7047274535) (lf 3408255)) (node (node (lf 6510092305) (lf 1130537656821645332) (lf 6510092305) (lf 6510092305)) (lf 8412670172895966150788) (lf 16443547829) (lf 918833285130903604)) (node (node (lf 90673421238057828838834188) (lf 936849887965347896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5839167571) (lf 3318163) (lf 9297978747454954586128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084360458003596869660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 1130538759554515012) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1098999269653364932) (lf 3440927)) (node (node (lf 95117487743115) (lf 9298023803242437673012) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010591510958326464662) (lf 7674584206371291693076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832738461) (lf 3359063)) (node (node (lf 14295474325) (lf 698136016963354636) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8590655536) (lf 1564735) (lf 1564735)) (lf 16980484325) (lf 1008885487811190800)) (node (node (lf 127005875298439) (lf 137999715532836) (lf 127005875298439) (lf 127005875298439)) (lf 44535388921925) (lf 9372058511608756486326) (lf 1144019869408149568))) (node (node (node (lf 10000343173) (lf 9371954881531346681884) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605713) (lf 129752774836312) (lf 35737416605713) (lf 35737416605713)) (lf 12618104419557713788950) (lf 3522863)) (node (node (lf 7527046286980976582794) (lf 9371954895824997842998) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1515703) (lf 936838887815643172) (lf 1515703) (lf 1515703)) (lf 942183) (lf 3490145)) (node (node (lf 10134659209) (lf 747682759824424974) (lf 10134659209) (lf 10134659209)) (node (lf 17114325167) (lf 1108015258624950376) (lf 17114325167) (lf 17114325167)) (lf 16040911023) (lf 1144000075715338268)) (node (node (lf 3825606693) (lf 1062940781927301158) (lf 3825606693) (lf 3825606693)) (lf 8117504253868195217548) (lf 2072701) (lf 1135030259721961539))) (node (node (node (lf 9597689991) (lf 8265060173910305767468) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 6125057697579801018376) (lf 29140480991253) (lf 29140480991253)) (lf 1827037) (lf 3522875)) (node (node (lf 1187857) (lf 8265105227498765598796) (lf 1187857) (lf 1187857)) (node (lf 1564851) (lf 936838888352776228) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 3449251)) (node (node (lf 990878240020267148) (lf 137998641790996) (lf 990878240020267148) (lf 990878240020267148)) (lf 1663171) (lf 9224480056519836713138) (lf 864786796906020910)) (node (node (lf 8633859947400709554314) (lf 16845176880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5436448785) (lf 1148555360443678942) (lf 7527055287578597376016))) (node (node (node (lf 9731907717) (lf 7822284274044454305838) (lf 9731907717) (lf 9731907717)) (node (lf 6936804533563976614036) (lf 828737104132898824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510321749) (lf 3260743)) (node (node (lf 936828446616682632) (lf 137997836484616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094074925) (lf 828753599491670054) (lf 4094074925) (lf 4094074925)) (lf 16040911015) (lf 3539327)) (node (node (lf 1400995) (lf 85222217875478) (lf 1400995) (lf 1400995)) (lf 14430036103) (lf 69826975031351) (lf 1135006073083625524)) (node (node (lf 130303739076749) (lf 138001058168888) (lf 130303739076749) (lf 130303739076749)) (lf 14430134419) (lf 3547567) (lf 7896071233846752313360)))) (node (node (node (node (lf 1335429) (lf 7527136358968959959068) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 1062958374113345606) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9003002017000365523092) (lf 3211553)) (node (node (lf 86321394720901) (lf 9298167918430513791028) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 7674584207470803320854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17114587351) (lf 3178841)) (node (node (lf 117110136348821) (lf 137998104920076) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 1108015258624950320) (lf 8523358271) (lf 8523358271)) (lf 16980484269) (lf 819740898585133084)) (node (node (lf 1035927981061849222) (lf 1062939682415673380) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 59928820162573) (lf 16510779576) (lf 1008918473160097859))) (node (node (node (lf 11074117765) (lf 8264925065921484406828) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 138004547862632) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951430) (lf 3424565)) (node (node (lf 3154255887) (lf 9298077853035035983936) (lf 3154255887) (lf 3154255887)) (node (lf 1581241) (lf 1098968476816900132) (lf 1581241) (lf 1581241)) (lf 1876163) (lf 3211625)) (node (node (lf 101165137297544) (lf 828747553117241358) (lf 101165137297544) (lf 101165137297544)) (lf 96718788228421268288241712) (lf 1144045712696983726) (lf 864785697394393132)) (node (node (lf 7046897701) (lf 91268056047654) (lf 7046897701) (lf 7046897701)) (lf 8707854109071898083468) (lf 114852675792889672121417788) (lf 1144052852273938499))) (node (node (node (lf 10134610055) (lf 9298167914032467279916) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 738665112659066888) (lf 64325255864341) (lf 64325255864341)) (lf 1810587) (lf 3440961)) (node (node (lf 26939175837705) (lf 9298167937122211463254) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466539) (lf 936838891037130788) (lf 1466539) (lf 1466539)) (lf 15906676901) (lf 3391869)) (node (node (lf 188431) (lf 1130512368053829652) (lf 188431) (lf 188431)) (lf 46734412128261) (lf 13724904574675183108148) (lf 954870335063883822)) (node (node (lf 26941055082509) (lf 138004682096688) (lf 26941055082509) (lf 26941055082509)) (lf 14027432081) (lf 9408965512754617893054) (lf 7084360451406527102992))) (node (node (node (lf 1006739467) (lf 9371810776238875213870) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 74775381344264) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820749) (lf 3440973)) (node (node (lf 1543675923) (lf 1130512367248523272) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 9076861025044543668262) (lf 8389107757) (lf 8389107757)) (lf 7449976939) (lf 878287698908119056)) (node (node (lf 99517413499013) (lf 882787998591647766) (lf 99517413499013) (lf 99517413499013)) (lf 14027366537) (lf 17114783987) (lf 1008906378532118582)) (node (node (lf 1062952877763674252) (lf 891820488761327684) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 64327403610181) (lf 3244301) (lf 8265060158517142978576)))) (node (node (node (node (lf 1335435) (lf 9298023790048298139676) (lf 1335435) (lf 1335435)) (node (lf 3288719405) (lf 1130538759688732742) (lf 3288719405) (lf 3288719405)) (lf 65426915254343) (lf 3440941)) (node (node (lf 112710479126669) (lf 7896071254737473241142) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 6789149506826970382372) (lf 3825655861) (lf 3825655861)) (lf 6510288977) (lf 3391835)) (node (node (lf 10256777044238822162438) (lf 936833944040112140) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516143) (lf 101163660410936) (lf 516143) (lf 516143)) (lf 9298226494919463764140) (lf 918820090991370268)) (node (node (lf 2617548809) (lf 1130504672680280102) (lf 2617548809) (lf 2617548809)) (lf 100344827885064449117683724) (lf 1024123) (lf 963886881576763476))) (node (node (node (lf 13221798021) (lf 8264961094718503436332) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 138005084799080) (lf 12148170899) (lf 12148170899)) (lf 1108007568553853078) (lf 3424567)) (node (node (lf 385039) (lf 9298113881832055013440) (lf 385039) (lf 385039)) (node (lf 516139) (lf 828752497295687716) (lf 516139) (lf 516139)) (lf 1892515) (lf 3285391)) (node (node (lf 12349259912) (lf 85221681463310) (lf 12349259912) (lf 12349259912)) (lf 12953567416) (lf 15973843152) (lf 954857684640227372)) (node (node (lf 7046832137) (lf 138001863180336) (lf 7046832137) (lf 7046832137)) (lf 7449747471) (lf 1139548161054572732) (lf 6641602564839673528336))) (node (node (node (lf 13355901063) (lf 7527082325669036064814) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025196665124454420) (lf 747672310840082440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1826971) (lf 3178821)) (node (node (lf 44533509398537) (lf 698136016694919176) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056363) (lf 9076861023945032040484) (lf 2056363) (lf 2056363)) (lf 1892455) (lf 3506557)) (node (node (lf 794653) (lf 85222084116500) (lf 794653) (lf 794653)) (lf 15369609413) (lf 16980549861) (lf 1135002774548742190)) (node (node (lf 90671650296583557193433100) (lf 8590942256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 15101206673) (lf 70926889394241) (lf 9297969740255699828752))) (node (node (node (lf 7453250302387237781643) (lf 9298167915131978907694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 738668407435853838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241755165) (lf 3408207)) (node (node (lf 1220629) (lf 85221278810120) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 101160975794224) (lf 12953559197) (lf 12953559197)) (lf 9224444023324234301610) (lf 864780748316999696)) (node (node (lf 1026915284114751620) (lf 137998776467478) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13960265864) (lf 17114783959) (lf 954868679756505152)) (node (node (lf 26941189316623) (lf 1130517868833275972) (lf 26941189316623) (lf 26941189316623)) (lf 102762974726248130400632900) (lf 3375389) (lf 9298167898639304491024))))) (node (node (node (node (node (lf 548869) (lf 8264916049926136627228) (lf 548869) (lf 548869)) (node (lf 91276186993368266130636814) (lf 1130533261996294212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 134704470319301) (lf 3522845)) (node (node (lf 81000833945388945089052676) (lf 7822284277342989189172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669479) (lf 1098956382189322254) (lf 135802102669479) (lf 135802102669479)) (lf 16980353237) (lf 3391829)) (node (node (lf 14295408787) (lf 1130534357481406472) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 108858631045168) (lf 12684992669) (lf 12684992669)) (lf 15906726093) (lf 954842291477438480)) (node (node (lf 100617059360903) (lf 747687706351681572) (lf 100617059360903) (lf 100617059360903)) (lf 13758980235) (lf 140204310421719) (lf 1008913531800387648))) (node (node (node (lf 4630618117) (lf 9298113862040845713436) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622097) (lf 1130537660848177232) (lf 35737416622097) (lf 35737416622097)) (lf 65426780905495) (lf 3440943)) (node (node (lf 6346382602072256233604) (lf 8265096208204882935862) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 828752495148138532) (lf 12416639157) (lf 12416639157)) (lf 15101313232) (lf 3318163)) (node (node (lf 14429905047) (lf 1071941932861472780) (lf 14429905047) (lf 14429905047)) (node (lf 17114341567) (lf 936856483223175236) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 1008895937198424092)) (node (node (lf 3825524745) (lf 1130517866820010022) (lf 3825524745) (lf 3825524745)) (lf 130306155323533) (lf 2089211) (lf 1135024762163740739))) (node (node (node (lf 4764803079) (lf 9298023798844391161900) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1099008061853302892) (lf 1482805) (lf 1482805)) (lf 761931) (lf 3440955)) (node (node (lf 95667176464522) (lf 9298167925027583557696) (lf 95667176464522) (lf 95667176464522)) (node (lf 1548459) (lf 7305793448880598712356) (lf 1548459) (lf 1548459)) (lf 7852597349) (lf 3252619)) (node (node (lf 1946329101) (lf 1130534357884059662) (lf 1946329101) (lf 1946329101)) (lf 680003) (lf 16443662515) (lf 1144008874291871788)) (node (node (lf 11611234443) (lf 10402594864) (lf 11611234443) (lf 11611234443)) (lf 1504262753647902734) (lf 14093889002893577470014) (lf 6641611572038928285712))) (node (node (node (lf 9731907719) (lf 7084369475098456277038) (lf 9731907719) (lf 9731907719)) (node (lf 101716973625493) (lf 74773770403848) (lf 101716973625493) (lf 101716973625493)) (lf 1663131) (lf 3342661)) (node (node (lf 114908697043081) (lf 747682759421771784) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362575917) (lf 1098969576328527910) (lf 4362575917) (lf 4362575917)) (lf 7986798663) (lf 3441023)) (node (node (lf 1297089473536032784) (lf 738675561106538518) (lf 1297089473536032784) (lf 1297089473536032784)) (lf 1630279) (lf 16443416757) (lf 963869282075697204)) (node (node (lf 90673421238059478307602444) (lf 1130517868027969592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430150867) (lf 3449251) (lf 9371765723749927010320)))) (node (node (node (node (lf 1106053) (lf 8264952078723155656732) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 1130517868967493702) (lf 131403384938639) (lf 131403384938639)) (lf 990909030104334484) (lf 3473695)) (node (node (lf 112709673787531) (lf 9371810779537410097204) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925158) (lf 828743699055116308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353181) (lf 3408215)) (node (node (lf 14295408773) (lf 738675560435449868) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 130849266532400) (lf 4362592311) (lf 4362592311)) (lf 15906676941) (lf 1008913528579162128)) (node (node (lf 819750800901554310) (lf 882795697320525860) (lf 819750800901554310) (lf 819750800901554310)) (lf 59928551710789) (lf 16577896633) (lf 1144019866924638272))) (node (node (node (lf 11074084997) (lf 9372080982320913285148) (lf 11074084997) (lf 11074084997)) (node (lf 4362477585) (lf 138004547862616) (lf 4362477585) (lf 4362477585)) (lf 12618104419007622332438) (lf 3326257)) (node (node (lf 7527046286980775231620) (lf 7822338327135587500096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 90165859450916) (lf 12953526453) (lf 12953526453)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 12416376981) (lf 1130494775464869902) (lf 12416376981) (lf 12416376981)) (node (lf 1144019871287656622) (lf 9076897092324469669996) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 17114718383) (lf 783720904101576748)) (node (node (lf 3288637449) (lf 1130533259983028262) (lf 3288637449) (lf 3288637449)) (lf 8707800064226900869260) (lf 70926889558125) (lf 1144037461594194016))) (node (node (node (lf 10134560903) (lf 9371864818334892130348) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 738665108900970504) (lf 64324987412517) (lf 64324987412517)) (lf 1810643) (lf 3350935)) (node (node (lf 26939175854093) (lf 9298167931624653324364) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564843) (lf 936838889426518052) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3187075)) (node (node (lf 990895282651873428) (lf 1130504671472320532) (lf 990895282651873428) (lf 990895282651873428)) (lf 1728707) (lf 2007157) (lf 864786790463569966)) (node (node (lf 1417261) (lf 129752774836272) (lf 1417261) (lf 1417261)) (lf 6510223377) (lf 1148555360443678910) (lf 8264925050528321617936))) (node (node (node (lf 1122437) (lf 7896071250339426730030) (lf 1122437) (lf 1122437)) (node (lf 9002857885867424759972) (lf 828737105206640648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510321741) (lf 3293511)) (node (node (lf 114358941237388) (lf 828747552714588168) (lf 114358941237388) (lf 114358941237388)) (node (lf 4094074909) (lf 91266445148198) (lf 4094074909) (lf 4094074909)) (lf 16577781927) (lf 3178881)) (node (node (lf 1466531) (lf 137998776008726) (lf 1466531) (lf 1466531)) (lf 1035945575395639430) (lf 65427854778423) (lf 1144013269854871604)) (node (node (lf 846771849111306380) (lf 1062950677531951160) (lf 846771849111306380) (lf 846771849111306380)) (lf 8929188018558074372242) (lf 3178761) (lf 8265006115321614434320)))) (node (node (node (node (lf 1138823) (lf 7822284264148849655836) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 1130533262130511942) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1098999269653250196) (lf 3424553)) (node (node (lf 95117487743109) (lf 9371954894725486215220) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653868811560468630) (lf 82470352125974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 139653010940118) (lf 3211609)) (node (node (lf 1237015) (lf 882790748511567884) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 134149009473584) (lf 4228309039) (lf 4228309039)) (lf 15906480301) (lf 864780749122306076)) (node (node (lf 8486322024707295297670) (lf 1071946881670430756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 59928551661581) (lf 16510779576) (lf 1135019264605519939))) (node (node (node (lf 13221601413) (lf 7084360466799689891884) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 130852286480488) (lf 3557187603) (lf 3557187603)) (lf 999917328870719638) (lf 3473717)) (node (node (lf 139279) (lf 9371864829330008408128) (lf 139279) (lf 139279)) (node (lf 499755) (lf 1107975676205858852) (lf 499755) (lf 499755)) (lf 1876131) (lf 3260777)) (node (node (lf 10067542152) (lf 882790748645785614) (lf 10067542152) (lf 10067542152)) (lf 106115624304824) (lf 16040960209) (lf 864785690951942188)) (node (node (lf 7046733833) (lf 101165472088112) (lf 7046733833) (lf 7046733833)) (lf 5436432399) (lf 114852565098911132447113276) (lf 6346382602065745772560))) (node (node (node (lf 11208351879) (lf 9371954890327439704108) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 738665114269679624) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1827027) (lf 3473729)) (node (node (lf 3288473613) (lf 9372081014206750490710) (lf 3288473613) (lf 3288473613)) (node (lf 1466523) (lf 90166933520420) (lf 1466523) (lf 1466523)) (lf 16443547845) (lf 3416479)) (node (node (lf 157234323701774) (lf 936833944576983060) (lf 157234323701774) (lf 157234323701774)) (lf 11953940561512599404548) (lf 16980549875) (lf 1008901980485435427)) (node (node (lf 59926672416805) (lf 134150821412912) (lf 59926672416805) (lf 59926672416805)) (lf 15101206733) (lf 70927023841377) (lf 7527082309176361648144))) (node (node (node (lf 9597722763) (lf 8265060175009817395246) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 74775381475336) (lf 1499191) (lf 1499191)) (lf 8389369941) (lf 3457357)) (node (node (lf 10109185075051545919507) (lf 936833943771676680) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8389107741) (lf 1098969577134391334) (lf 8389107741) (lf 8389107741)) (lf 16040960235) (lf 774708755769425936)) (node (node (lf 125906229502117) (lf 1130511268676403222) (lf 125906229502117) (lf 125906229502117)) (lf 13960265924) (lf 16577880279) (lf 1135007169977540662)) (node (node (lf 8707709974640019669132) (lf 891820486613844036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972254741) (lf 3358995) (lf 8265096187314162008080)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371810766343270563868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 138002668650576) (lf 35737416622125) (lf 35737416622125)) (lf 48934106488855) (lf 3457325)) (node (node (lf 112711552868493) (lf 8265006136212335362102) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543159) (lf 7674593222366639472676) (lf 4362543159) (lf 4362543159)) (lf 8657838169) (lf 3440987)) (node (node (lf 12282159251) (lf 85221547245580) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 101163660542008) (lf 8523341871) (lf 8523341871)) (lf 1957999) (lf 918841536836894748)) (node (node (lf 7046750245) (lf 882796796832153638) (lf 7046750245) (lf 7046750245)) (lf 100344827939109294114947084) (lf 1040507) (lf 1008922871206674499))) (node (node (node (lf 7231862348606289805445) (lf 7527136367765052981292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 138005219033192) (lf 16308936883) (lf 16308936883)) (lf 53332287348821) (lf 3506487)) (node (node (lf 96216999387275) (lf 9371900858127027437632) (lf 96216999387275) (lf 96216999387275)) (node (lf 417835) (lf 828752498369429540) (lf 417835) (lf 417835)) (lf 1925283) (lf 3482023)) (node (node (lf 12349243528) (lf 137998239596558) (lf 12349243528) (lf 12349243528)) (lf 12953551032) (lf 1949904) (lf 963864884029186092)) (node (node (lf 7046897673) (lf 108862053597232) (lf 7046897673) (lf 7046897673)) (lf 7449698375) (lf 1139548160517701820) (lf 7084324422609508073488))) (node (node (node (lf 13356032135) (lf 7822230230848925761582) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 747672311913824264) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1728715) (lf 3195205)) (node (node (lf 5436219409) (lf 698139315229851656) (lf 5436219409) (lf 5436219409)) (node (lf 2056347) (lf 1098968477622763556) (lf 2056347) (lf 2056347)) (lf 7449944167) (lf 3539325)) (node (node (lf 532497) (lf 137998642249748) (lf 532497) (lf 532497)) (lf 15369674949) (lf 16980549845) (lf 819754099167117364)) (node (node (lf 90673421238059478307651620) (lf 882806690289319992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1712273) (lf 1729453183866994784) (lf 9371756716550672252944))) (node (node (node (lf 1155085) (lf 9371954891426951331886) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 6789149494732342476814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8389369885) (lf 3457359)) (node (node (lf 46732801187861) (lf 137997836943368) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 101162049536048) (lf 16980123837) (lf 16980123837)) (lf 1941613) (lf 864770297789153296)) (node (node (lf 1026919682161262724) (lf 1062934734277804054) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 13960249480) (lf 17114783927) (lf 963875879145463872)) (node (node (lf 61026184060967) (lf 138001863344196) (lf 61026184060967) (lf 61026184060967)) (lf 102762089264516544363790356) (lf 3391773) (lf 9371954874934276915216))))) (node (node (node (node (node (lf 548871) (lf 7084333436405832597532) (lf 548871) (lf 548871)) (node (lf 91277957943850287122169894) (lf 1071964473856475204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 134705007206597) (lf 3359007)) (node (node (lf 81000834017446539126980612) (lf 7896071253637961613364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669463) (lf 9076861011850404134926) (lf 135802102669463) (lf 135802102669463)) (lf 14832803997) (lf 3424597)) (node (node (lf 10537312389) (lf 1098963530357309448) (lf 10537312389) (lf 10537312389)) (node (lf 16980091053) (lf 114356189265968) (lf 16980091053) (lf 16980091053)) (lf 15906726061) (lf 963849490866397200)) (node (node (lf 127005875364007) (lf 1130494776941264932) (lf 127005875364007) (lf 127005875364007)) (lf 1053954476615417994) (lf 140204310323415) (lf 1135012670153392192))) (node (node (node (lf 4630683653) (lf 8265105201110486532124) (lf 4630683653) (lf 4630683653)) (node (lf 4362477613) (lf 1130538760359821392) (lf 4362477613) (lf 4362477613)) (lf 12618104419557713788998) (lf 3457327)) (node (node (lf 7526974222789667537028) (lf 8265105215404137693238) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526455) (lf 882795691481890852) (lf 12953526455) (lf 12953526455)) (lf 15101296848) (lf 3375457)) (node (node (lf 118209782145159) (lf 698139315632504846) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 9076861042636729712710) (lf 12819292335) (lf 12819292335)) (lf 16040943791) (lf 1008892084880957468)) (node (node (lf 7046897703) (lf 91269867831334) (lf 7046897703) (lf 7046897703)) (lf 130305886822541) (lf 2056435) (lf 1144031961552699459))) (node (node (node (lf 4764917767) (lf 9371810775139363586092) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 1130537662727225452) (lf 31339638579237) (lf 31339638579237)) (lf 680011) (lf 3473723)) (node (node (lf 95667176464518) (lf 9371954901322555981888) (lf 95667176464518) (lf 95667176464518)) (node (lf 1548443) (lf 7674728330355460833316) (lf 1548443) (lf 1548443)) (lf 7047258181) (lf 3277175)) (node (node (lf 10478164998020038557708) (lf 738675560972320788) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1614019) (lf 16577880243) (lf 1144008871808360492)) (node (node (lf 11745452171) (lf 16845045808) (lf 11745452171) (lf 11745452171)) (lf 1712209) (lf 14093889002893577404478) (lf 6715398548333900709904))) (node (node (node (lf 1122439) (lf 8264961095818015064110) (lf 1122439) (lf 1122439)) (node (lf 134702591025317) (lf 1098953083654111240) (lf 134702591025317) (lf 134702591025317)) (lf 9224371956932425629850) (lf 3162439)) (node (node (lf 79724123619464) (lf 1130494775062216712) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575901) (lf 91268055433254) (lf 4362575901) (lf 4362575901)) (lf 16577847527) (lf 3473791)) (node (node (lf 1351843) (lf 747682760361295894) (lf 1351843) (lf 1351843)) (lf 12027736550504384708614) (lf 9298262528114529304756) (lf 1008905283517022260)) (node (node (lf 95119232770189) (lf 138001058037816) (lf 95119232770189) (lf 95119232770189)) (lf 14295916691) (lf 3482023) (lf 7527136352371890192400)))) (node (node (node (node (lf 1138821) (lf 7084369465202851627036) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 108862053875782) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098999269653364884) (lf 3490079)) (node (node (lf 95118293049483) (lf 8265060178308352278580) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 81372450783252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321431) (lf 3424599)) (node (node (lf 14295670933) (lf 1130494775330652172) (lf 14295670933) (lf 14295670933)) (node (lf 4362592303) (lf 134148204068912) (lf 4362592303) (lf 4362592303)) (lf 15906676909) (lf 1134986279256612880)) (node (node (lf 1035927981531652258) (lf 891802896575283236) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 59928820162629) (lf 2015476) (lf 954875276826345539))) (node (node (node (lf 13221568645) (lf 7084333445201925619756) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 138005084799064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 135804653068487) (lf 3375413)) (node (node (lf 7527046286980976582788) (lf 7896125303430559924288) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953526453) (lf 90166933192740) (lf 12953526453) (lf 12953526453)) (lf 1892581) (lf 3309923)) (node (node (lf 12416376969) (lf 85221681004558) (lf 12416376969) (lf 12416376969)) (lf 1581121) (lf 140203773485231) (lf 878297596391964716)) (node (node (lf 7046832165) (lf 1071947981182058534) (lf 7046832165) (lf 7046832165)) (lf 8707854109071898132620) (lf 114852675792889672658419804) (lf 1144037459110920259))) (node (node (node (lf 11208302727) (lf 8265096202707324796972) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 7674584199774221926408) (lf 64324987412501) (lf 64324987412501)) (lf 1810635) (lf 3375425)) (node (node (lf 5435957263) (lf 9371954907919625748556) (lf 5435957263) (lf 5435957263)) (node (lf 1564827) (lf 8781587017975575740452) (lf 1564827) (lf 1564827)) (lf 16443613413) (lf 3219847)) (node (node (lf 990895282651873420) (lf 1130511268542185492) (lf 990895282651873420) (lf 990895282651873420)) (lf 1613893) (lf 68727329169461) (lf 918841538044854318)) (node (node (lf 26941055131685) (lf 138004547862576) (lf 26941055131685) (lf 26941055131685)) (lf 53331750395921) (lf 1148555360443547838) (lf 9297942718657935556624))) (node (node (node (lf 1187977) (lf 8265006131814288850990) (lf 1187977) (lf 1187977)) (node (lf 9002857885867424759956) (lf 828737106817253384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8389402717) (lf 3375437)) (node (node (lf 114358941237384) (lf 1130504670667014152) (lf 114358941237384) (lf 114358941237384)) (node (lf 8389107765) (lf 91268055760934) (lf 8389107765) (lf 8389107765)) (lf 15503777959) (lf 3211649)) (node (node (lf 1351717) (lf 828747553654112278) (lf 1351717) (lf 1351717)) (lf 13356277897) (lf 13798732086116386390102) (lf 864791194952532022)) (node (node (lf 1062952877763674276) (lf 1130533261190987832) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 48933972369477) (lf 3211529) (lf 9298023783451228373008)))) (node (node (node (node (lf 1204359) (lf 7896071240443822080028) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 1130534361642156102) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1761367) (lf 3375405)) (node (node (lf 112709673787525) (lf 7527136373262611120182) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515577) (lf 9076861016248450646038) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 3277145)) (node (node (lf 5838659591) (lf 891797947766325260) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 936849884542795832) (lf 516151) (lf 516151)) (lf 139104127590605) (lf 864776894858919964)) (node (node (lf 3288653861) (lf 91269867372582) (lf 3288653861) (lf 3288653861)) (lf 100344827939109294114947140) (lf 2015416) (lf 1144026463994478659))) (node (node (node (lf 11074183301) (lf 8264952087519248678956) (lf 11074183301) (lf 11074183301)) (node (lf 7717953587) (lf 138004682096744) (lf 7717953587) (lf 7717953587)) (lf 1108007568553951382) (lf 3359031)) (node (node (lf 3154255887) (lf 7896161332227578953792) (lf 3154255887) (lf 3154255887)) (node (lf 1007677) (lf 90168543805476) (lf 1007677) (lf 1007677)) (lf 1990887) (lf 3309929)) (node (node (lf 12349259924) (lf 882783600545136654) (lf 12349259924) (lf 12349259924)) (lf 106115624304824) (lf 1949932) (lf 918828892922937388)) (node (node (lf 3825606665) (lf 138001057775664) (lf 3825606665) (lf 3825606665)) (lf 7449747527) (lf 1139548161054703836) (lf 7084252365015470014480))) (node (node (node (lf 13355835527) (lf 6715425586424339398702) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 747672308155727880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827019) (lf 3522881)) (node (node (lf 5435957261) (lf 9372081019704308629600) (lf 5435957261) (lf 5435957261)) (node (lf 2056371) (lf 90168544133156) (lf 2056371) (lf 2056371)) (lf 16443547813) (lf 3441021)) (node (node (lf 237585) (lf 1130517865612050452) (lf 237585) (lf 237585)) (lf 11953940565910645915652) (lf 16443662549) (lf 1008901984982138926)) (node (node (lf 59926672416781) (lf 138005084799024) (lf 59926672416781) (lf 59926672416781)) (lf 14027432081) (lf 70927023841345) (lf 7822230214356251344912))) (node (node (node (lf 11476770955) (lf 8265096203806836424750) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 9076861008551869251592) (lf 65424767508503) (lf 65424767508503)) (lf 6241820701) (lf 3490125)) (node (node (lf 12013707411) (lf 85221278679048) (lf 12013707411) (lf 12013707411)) (node (lf 12953559221) (lf 882806686598234160) (lf 12953559221) (lf 12953559221)) (lf 15906726091) (lf 774698305241579536)) (node (node (lf 810742502000967812) (lf 1130517865746268182) (lf 810742502000967812) (lf 810742502000967812)) (lf 114362498449544) (lf 16577880247) (lf 918839882200670272)) (node (node (lf 1062952877763625100) (lf 1130512371275055172) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 64327403610133) (lf 3195157) (lf 9298113855443775946768)))) (node (node (node (node (lf 1089541) (lf 7822338307344378200092) (lf 1089541) (lf 1089541)) (node (lf 26941189365777) (lf 114359612014672) (lf 26941189365777) (lf 26941189365777)) (lf 65426915254295) (lf 3506477)) (node (node (lf 95118293049477) (lf 9298023804341949300790) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543157) (lf 747687704002871332) (lf 4362543157) (lf 4362543157)) (lf 8657838161) (lf 3473755)) (node (node (lf 14429642899) (lf 137998105378828) (lf 14429642899) (lf 14429642899)) (node (lf 1040447) (lf 9076861034940148318264) (lf 1040447) (lf 1040447)) (lf 69826438291503) (lf 954848888547205148)) (node (node (lf 3825606695) (lf 1130511269750145062) (lf 3825606695) (lf 3825606695)) (lf 100344827939107644646129676) (lf 1007731) (lf 1135023662652096579))) (node (node (node (lf 1105927) (lf 7822284272944942678060) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 16845373544) (lf 12282388627) (lf 12282388627)) (lf 189121973370964) (lf 3277113)) (node (node (lf 96216999387271) (lf 8265105220901695832128) (lf 96216999387271) (lf 96216999387271)) (node (lf 11585104751533025017898) (lf 8781478931584518651940) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1990819) (lf 3195253)) (node (node (lf 1286299) (lf 1062934733740933134) (lf 1286299) (lf 1286299)) (lf 565315) (lf 1933520) (lf 1008900885470511148)) (node (node (lf 10920940896786848202788) (lf 138001997414448) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 7449665551) (lf 9335178535360133824700) (lf 7527046280379342618640))) (node (node (node (lf 7305658333200028598407) (lf 8264952088618760306734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 747672313524437000) (lf 101716973740197) (lf 101716973740197)) (lf 2056403) (lf 3227973)) (node (node (lf 79724190736521) (lf 698140414741495816) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150015983770) (lf 828753594659766310) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7986815079) (lf 3359103)) (node (node (lf 794641) (lf 1062934734143586324) (lf 794641) (lf 794641)) (lf 14295801989) (lf 16980549813) (lf 864790095440904244)) (node (node (lf 90673421184014633310388236) (lf 1130511270958104632) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 15101206673) (lf 3285391) (lf 7084369458605781860368))) (node (node (node (lf 24740957921293) (lf 7084369478396991160372) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 9076626824669780443150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980386013) (lf 3490127)) (node (node (lf 10182836931262867980292) (lf 1062934733338279944) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058221) (lf 1098979471933243440) (lf 12685058221) (lf 12685058221)) (lf 68726792233005) (lf 878307490117713936)) (node (node (lf 8412526040113556504708) (lf 1130537656955863062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663051) (lf 16577781975) (lf 1008911876090232867)) (node (node (lf 61026184060943) (lf 107762542248004) (lf 61026184060943) (lf 61026184060943)) (lf 102762974726248130400632852) (lf 3440925) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 548883) (lf 8264925057125391384604) (lf 548883) (lf 548883)) (node (lf 91277957943850287122169870) (lf 1130537660042870852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 134704470204565) (lf 3408159)) (node (node (lf 86321394720907) (lf 8265006135112823734324) (lf 86321394720907) (lf 86321394720907)) (node (lf 135801968320663) (lf 738671705970737172) (lf 135801968320663) (lf 135801968320663)) (lf 16980353229) (lf 3473749)) (node (node (lf 12147990677) (lf 1107970729612066824) (lf 12147990677) (lf 12147990677)) (node (lf 16980091037) (lf 6980042800) (lf 16980091037) (lf 16980091037)) (lf 139104127639725) (lf 1008895936393117712)) (node (node (lf 127005338427527) (lf 90170355744804) (lf 127005338427527) (lf 127005338427527)) (lf 1679437) (lf 140204310192311) (lf 1135012667535679552))) (node (node (node (lf 9463472261) (lf 9298167905236374257692) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 16845176920) (lf 3288702993) (lf 3288702993)) (lf 12617969311018801217558) (lf 3506479)) (node (node (lf 7527046280383705464964) (lf 9298167919530025418806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526455) (lf 891802890870849572) (lf 12953526455) (lf 12953526455)) (lf 942181) (lf 3408225)) (node (node (lf 963870385950048390) (lf 738675560569667598) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 1108015258624950360) (lf 17114325175) (lf 17114325175)) (lf 17114718439) (lf 1134992876326379548)) (node (node (lf 7046750217) (lf 137999850209318) (lf 7046750217) (lf 7046750217)) (lf 8707854109071898132676) (lf 2056427) (lf 1135030262339436640))) (node (node (node (lf 4765048839) (lf 7822338316140471222316) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579221) (lf 1108015261108060268) (lf 31339638579221) (lf 31339638579221)) (lf 1558312547454173258) (lf 3506491)) (node (node (lf 95667109314694) (lf 9372081002112122585152) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056381) (lf 7674737337554715590692) (lf 2056381) (lf 2056381)) (lf 7047258149) (lf 3309943)) (node (node (lf 846763051944411276) (lf 85222083657748) (lf 846763051944411276) (lf 846763051944411276)) (lf 1630403) (lf 16309182643) (lf 810743601377476654)) (node (node (lf 15772016811) (lf 10402725936) (lf 15772016811) (lf 15772016811)) (lf 6510223437) (lf 14093884496544902529086) (lf 7084333429808762830864))) (node (node (node (lf 9731907717) (lf 7527136368864564609070) (lf 9731907717) (lf 9731907717)) (node (lf 134702322458773) (lf 74775381016584) (lf 134702322458773) (lf 134702322458773)) (lf 1810525) (lf 3211591)) (node (node (lf 936828446616682632) (lf 85221278351368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389140541) (lf 828753597881057318) (lf 8389140541) (lf 8389140541)) (lf 16040911047) (lf 3506559)) (node (node (lf 1368227) (lf 1130494776001740822) (lf 1368227) (lf 1368227)) (lf 15503909063) (lf 2023543) (lf 1008905279020490804)) (node (node (lf 130303739125901) (lf 101165472481336) (lf 130303739125901) (lf 130303739125901)) (lf 16309215443) (lf 3514795) (lf 7822284257551779889168)))) (node (node (node (node (lf 1204357) (lf 8264961085922410414108) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 138001997692998) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1098995421161226388) (lf 3522847)) (node (node (lf 112710479093899) (lf 8265105214304626065460) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 738672805482364950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114603743) (lf 3490135)) (node (node (lf 99516339626117) (lf 85221546786828) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 8590786608) (lf 532543) (lf 532543)) (lf 16980484301) (lf 1143993478645571600)) (node (node (lf 1035923583015338118) (lf 90170356203556) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 44535388872717) (lf 16510779576) (lf 963882476215304259))) (node (node (node (lf 10000375941) (lf 7527055302971760164908) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 129752774836328) (lf 1466419) (lf 1466419)) (lf 135804116066455) (lf 3391797)) (node (node (lf 1171471) (lf 8265060184905422045248) (lf 1171471) (lf 1171471)) (node (lf 1515701) (lf 1071946878650023972) (lf 1515701) (lf 1515701)) (lf 1925349) (lf 3178857)) (node (node (lf 12416360585) (lf 137998239137806) (lf 12416360585) (lf 12416360585)) (lf 8657575993) (lf 140203773452463) (lf 810742495423397932)) (node (node (lf 3825508361) (lf 1130534359494672422) (lf 3825508361) (lf 3825508361)) (lf 8707854107422429315212) (lf 114852675792889672658288700) (lf 1144052854756982908))) (node (node (node (lf 13355786375) (lf 8265105209906579554348) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 738665111585325064) (lf 31339638464533) (lf 31339638464533)) (lf 2056413) (lf 3408193)) (node (node (lf 1140957193) (lf 9371954912317672259668) (lf 1140957193) (lf 1140957193)) (node (lf 2056383) (lf 9076734923155465437220) (lf 2056383) (lf 2056383)) (lf 15906676933) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 891797948303196180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 55531042086981) (lf 13724936101522781798484) (lf 954858789453594670)) (node (node (lf 59926672416811) (lf 130852286480432) (lf 59926672416811) (lf 59926672416811)) (lf 1712333) (lf 1148555359906676926) (lf 6715425569931664982032))) (node (node (node (lf 1138699) (lf 9298023799943902789678) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 74773770731528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321693) (lf 3391821)) (node (node (lf 114358941221000) (lf 882790748243132424) (lf 114358941221000) (lf 114358941221000)) (node (lf 4094009373) (lf 91268055892006) (lf 4094009373) (lf 4094009373)) (lf 197919140266084) (lf 734172510832263184)) (node (node (lf 3557138469) (lf 1130504671606538262) (lf 3557138469) (lf 3557138469)) (lf 14027382921) (lf 13798700558169410289718) (lf 1008906383028650038)) (node (node (lf 1062944631225090188) (lf 1130537659237564472) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 64327135158341) (lf 3326217) (lf 9371810759746200797200)))) (node (node (node (node (lf 1204363) (lf 8265006121918684200988) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 1130537660177088582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48934106587207) (lf 3391789)) (node (node (lf 95118293082253) (lf 7822284278442500816950) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 747687701318516772) (lf 35737953558581) (lf 35737953558581)) (lf 8657838173) (lf 3359067)) (node (node (lf 5838921751) (lf 1130512367516958732) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 101162049798200) (lf 8523341879) (lf 8523341879)) (lf 139104127590573) (lf 878307490923020316)) (node (node (lf 3825524773) (lf 137999849750566) (lf 3825524773) (lf 3825524773)) (lf 100344237589254090412032012) (lf 1999032) (lf 963886874261880899))) (node (node (node (lf 13221666949) (lf 7084369473998944649260) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 134150821412968) (lf 12282405043) (lf 12282405043)) (lf 1108003719927611542) (lf 3408183)) (node (node (lf 122891) (lf 8265096213702441074752) (lf 122891) (lf 122891)) (node (lf 516147) (lf 7674674287159932289060) (lf 516147) (lf 516147)) (lf 1892547) (lf 3342701)) (node (node (lf 101165137297544) (lf 1130512367651176462) (lf 101165137297544) (lf 101165137297544)) (lf 12953567420) (lf 15973843152) (lf 918841537910636588)) (node (node (lf 7046897713) (lf 107762541953072) (lf 7046897713) (lf 7046897713)) (lf 5436399631) (lf 1139548161054703804) (lf 8264843985735028801552))) (node (node (node (lf 11208417415) (lf 7084360467899201519662) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 6789149491433807593480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 2056415) (lf 3547567)) (node (node (lf 44533509398541) (lf 698134917183275016) (lf 44533509398541) (lf 44533509398541)) (node (lf 1400987) (lf 90168544264228) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 3473789)) (node (node (lf 532509) (lf 137998642118676) (lf 532509) (lf 532509)) (lf 14295867589) (lf 16443662517) (lf 1008901980485607470)) (node (node (lf 59926403915789) (lf 135250333057072) (lf 59926403915789) (lf 59926403915789)) (lf 1843409) (lf 70927023611969) (lf 8264952072126085890064))) (node (node (node (lf 13624254603) (lf 8265105211006091182126) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 738667307924226060) (lf 30239992635415) (lf 30239992635415)) (lf 8389369933) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 137997836812296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 936849882931986480) (lf 12953559213) (lf 12953559213)) (lf 15906726059) (lf 810727102260609040)) (node (node (lf 1026919682631049378) (lf 85222218334230) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13289160840) (lf 17114783975) (lf 918841539252813888)) (node (node (lf 1433647) (lf 936856485035114564) (lf 1433647) (lf 1433647)) (lf 64327135043605) (lf 3162391) (lf 8265105194513416765456)))) (node (node (node (node (lf 872488965) (lf 8265060165114212745244) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 138002668781648) (lf 4362477615) (lf 4362477615)) (lf 47834326425623) (lf 3359023)) (node (node (lf 112710479093893) (lf 9371810780636921724982) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405158271937331252) (lf 747687705076613156) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 12987084341976316444752) (lf 3490139)) (node (node (lf 12282159239) (lf 1062934733606715404) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 891820484265033796) (lf 12953575607) (lf 12953575607)) (lf 7449927727) (lf 954870333855924252)) (node (node (lf 3288653833) (lf 1130512369261789222) (lf 3288653833) (lf 3288653833)) (lf 100344827939109294114897932) (lf 1007723) (lf 1144030862041055299))) (node (node (node (lf 1543577607) (lf 7896071249239915102252) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 1071986464089030764) (lf 16308953267) (lf 16308953267)) (lf 189122443157590) (lf 3359035)) (node (node (lf 783705509597364358) (lf 9298122889031309770816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564861) (lf 9076626836764408348708) (lf 1564861) (lf 1564861)) (lf 8929278100447367282850) (lf 3309941)) (node (node (lf 1269907) (lf 1130533258372415502) (lf 1269907) (lf 1269907)) (lf 581699) (lf 7986913395) (lf 1008900880973979692)) (node (node (lf 3154485291) (lf 114359611818032) (lf 3154485291) (lf 3154485291)) (lf 1504246260973486094) (lf 2089087) (lf 8264916043329066860560))) (node (node (node (lf 1122313) (lf 9297969756748374245422) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 828737101985349640) (lf 134702322573461) (lf 134702322573461)) (lf 1728667) (lf 3260741)) (node (node (lf 114908697059469) (lf 738675560167014408) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548349) (lf 91265371078694) (lf 1548349) (lf 1548349)) (lf 7047274567) (lf 3383707)) (node (node (lf 794689) (lf 1071941933398343700) (lf 794689) (lf 794689)) (lf 125908377247941) (lf 16443547861) (lf 864790088998453300)) (node (node (lf 90673421238059478307651596) (lf 1130512370469748792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1728595) (lf 3293443) (lf 8264961079325340647440))) (node (node (node (lf 42334217707533) (lf 8264961099116549947444) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730988573316399126) (lf 936826793724870670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101304989) (lf 3539279)) (node (node (lf 10537312403) (lf 1130533257969762312) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 101163660148784) (lf 12685058205) (lf 12685058205)) (lf 13429720636300764741676) (lf 918813493921603600)) (node (node (lf 1368103) (lf 1130538756467507222) (lf 1368103) (lf 1368103)) (lf 630859) (lf 16577781943) (lf 1008911880586788928)) (node (node (lf 61026049810471) (lf 138001863475268) (lf 61026049810471) (lf 61026049810471)) (lf 102762974726246480931749908) (lf 3473693) (lf 7084324429206577840156))))))
set_option maxRecDepth 524288 in
private def p19523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3121b2c33f06c9171e2cd85c68b87166c2e145af8b3216ba2d8c5990b6117162cd85c48c1f195c30746038cae180a322c6ab0c8919f635586a88ceb1aac33e464b8d5619d2315c64b0c5517be32585ee80131a8c00446738d7619ca318c6c90c61184e36486128c871b4c32145df8da6177a337c6d30cdd191e36f864681e71b7c07946358dbe18d234cc6b90d8912ae35684aa888f1a8422346978d36111a34ac69d088d191e34b84468c8b1a7c22346438d32111a15ec6470579190632182bc8be7191415e45df8c820af2079c5f301e500262ef80088d1f04f436545cf82ca2e622ddc5a10b75173609e8b2e81ef04fc07b45498b4a15220e4c169039117262d185c88b7b168c2e643858b46173a0c7c167031d06360b3818c86930d241c24147827a051a0a4c13d0291053e09e814e82fb05940be417b82ca05ea0bbc16502ed05e60b281788317059c0c54361868a0d8227cc5a709f116e62d085b88b6f16842db45b58b4216d2120c16b04810fae1a583ea82eb05940ba44a78b4216f2143c057050d07d61938b708327016c0c941918d1e2b1c2538a4d03ea011c54d8acb155206dc55b82810096059c0c884e90a751a3e5688a9b03ea2f1c5e6465b898a198414841f58cb62f320f7c1ef058607d232dcac915962a4432d8ba9149a0114563866b159e107426e836d158a131427786b30d721a545dc465b975229340b384a70d1e09cc3358acf15221074565812f1512196c1b68ac48d8f013c1b5465b867a131432d4291804a0a4235ac325168d180630082bd0d56191a335c04d1765129e5688a4d153601345658ac71592137c5e68bb3159e10645d6866b0d461ad436384ef149a01345d98acf094e15bc1398acc979f0e0c1d640838286020a5d4ca9b15a32aa40d08aca8cc32ea43304acd949a01345d98acf02ce2b2c0c884e9159a2b442e084ef094e15b25bbc4c309dd2db62488b76850f059c1438b6c979b2adc56581b715512f2e0b3828309d606325d9c16717651a0e369868285230cf4262829097870cfc5e14bc980b62d9a1aac33d06a929365268aa8978f059c5e34bc388360d92526cbc314992f1e140868e978b01541b54bb389d62eca5e1c1b915952f06240840c977f132c1fb855089e30754264839309e118fe36f863f05792ef619183369777059c34744138b020a3a207c40f0896104a5dccbb915a11b362c084368d9712140a4465b804a0fcc0788355023219642fbc6cb0bed13fe32d83f30d9a1a4c22044f189e213fa25bc4b70972006a5dcc49b087d2ede2b884be976b059c0c845e18bc21982360c6cb0d8117b62f6806097670a0c0c84bb180f603ba5d7c1c705b917b62f6865a975b0cfc271841906c92eae3358ba989de1a8c35a4ba796f61aba21cc33d09960fc41aa4437886e114c21c44a587c610d2148c3f306a90a3e14782c9052109c601380dd094909be13882c104dd1a3e02d868e974b0424242840c9747113c22483270b9910162bd8404974305940188174973f0f5c2514b9d8dae186e35d861a973706fc1034b9989ae05f25cbc32505112ce633786d30cf114c6103859b167112be25684af0a6214da252c073014d128e252844909452e563748649857a195c3244b9384fa1b8c31cc6c90c712e461a284d306c212142038b2c829b04f40a64b8f80e602925c6c141027a02925c5c6670d7b1b3435e4b8980e603025c3c1690386006a5c2c32106652e0e0b384e9097d17b636685ec8ccb199436585ea97030fe45bfc6d50d0b1b243424b7d861a0cc21a9c33d06a52dee36586648b5b16642d64b79867a13141a940ad86fe11ac1cb40a9815200340564b718b4612442c385cc88870f3c29e439f85e213f42d843998732110c1cf45bb890e16ea19dc16500561354132817a86730cec15f8338800b168c2b885cd08a61522000c00500022dc25bbc3290ba12dd61548594880b0c9c2e54403880610142324b738ac6164a2eec5dd0d2a10f22e8c5a30ba118f635c863c8d7f0d140b28039003517d636685f48bc3178435f4941928625042324079828201e25b8c43d16b20d525b7c6b90d292cfe2f2860a8cf72cfc33d4b6d89d60642597c47f165d2dae181814a8217040c085801a829712140a54b698902102a1b5c34706d52d9e1a384ed06d52d7e09e8b5e8327059c276819296cb0be419b46c38cba17c636185f096bb04f45ae46778dbe19da5b1c5a10b752d86366865a8d1f13b40c846898dbe1a222f2c5e50cf5185e36986168d1b1aac34745e38bc61a325a9c13d16a52d7e2448b5d85f205325adc43d16b3196c3668692966312245984b578c621b242fe4b5389162d4a2e5c5a30b952d560a080c096a70c1c0a64b518c621b2436a4b4f8382083a599c6dd0d9d0b461558b32842f0b4410b4b4d82d205ac16e4b4b838207c2062c30b018917ee36985fa96932d0c198462f8da618ba214c3e108512d1e11b8b4583820bf416e4b438da2193a5a0c2ff020e2cb2062c23104f9030e06180130189195637483310bd317a432a46298bd218a259ccb390b892cfe35d86e4967b047c09c4b3b840e2ce637286258d76189230fc6df0c3d2cde1f1840c8da31b4c36846058dbe181259ac6e70c1b1aac30646dd8dbe1b72599c2f506652cc609e80a1165f0c0c0a645e78bce18020a5c13d0212052a596c13d0295) (ReplayFast.packedGroup 6 0xb1416b81f1193e04fc0a089a91936006c0b28ca699370b1416b81f1193e26a464d8ca7832a264205fc0e1017d327e09f814102ce006c2588c9f194605e44c84ca3835a28ba64fc45108c60d141d78c9f03a61cdc6518ca5835a246a651c345072632860d689fc993f12c41a28c9f03aa1cdc1c981791315327e0bc890a8e5b04fc0a0872d0e56006a64ec1d31215326e258817899330f6c5aa45dd883217745d6450b84ca05da281c5030a1612fa1a5c34b068e10ca64bc4cf099a1022646c307091632345b18553094d194631c865099132d4c0178c7284cf099c6444b9188d630aa253c5090a0212fa22dcb5309160c1c596802f06c22e4428484a685670c6c290853083c7116c22a843483bb078c15981dc992b05643da43ef87de0e72639c48b18e5324e083826e99230b8c10d8c82991f122c646c3070b71322e1ea83aa9863122c6184c8989aa05f263bc48b18ed321e19482158af212442de4211842a0b2c1084c8582121a3a314c2ff0c510e7e235867d073d320e0df81de99030f843234c7b8a5631ea63fc10908150fb61f6864698fb048409c4c7b86520e1263cc47f168131de0838c7298eb02645a94c73860e2cb22ddc3070b762d4a638c225189516ee1d185ba98df02e4636c521040d31ae04c814898d319cc3054c6786460b4259dc5211676171a0c6c4eb0319319603d814698c708646254c618a9a095a07bc0ff07d203da5b2c2fb03cd0c861908b6498bf0ac419a4c5d85f62d8a59ac31d0ad22cd262dc0530315309e61386d498b30c742e24c578c620952314c107028d0f0610386290781315619082d098a70b7411781bf168d2cd608b85c7166a054a628c63f0c2a076a627c55d04d53136156833498970ba4118829902de094c61781e2989313440bb4c478af616f2622c1bf043230260c085f3862a19042f986390c4a3022621c1810405310617c81e696a32d4412a4c3f81f2051a61ec4d509a2129a61dc09916bd30e617d8c378a1e16ea61ac16f04a930ce27e84770b6530c61838b62985311dc1cf42b9860e052a15bc2e31852193c19882b9056e077c12b8c2f8c621862614c6170c5e30a20e6c2bb039a09525f2c54d17c930b6295840498570dfc1cd4c2983be0aec12b4c278d0a0ff2612c50d0a0a12fa611c06701dd308618885c2983f0a745be4c1d85da15342d740938606025c0a380ff020a018c5c38c0680b3016409c40898126022223ec30508f90226044801a87130e241fc4c1b8c8a1b625a1c331168616c260ccbd30729305e1bf8394982b11fc60a448f891e128260ac5cd165a00bc04680ff00352f961768be50b5d304e31c860898231b3c33b83c0981f14ac194820f00a6084a606c3e501ed302e0cc8ae0980f025c6034c0984f205441014c07828e07c40f5810509a205ea602c2f71779300e083826c98030bdc5ed4bff812e2d4a5fec18104f50f761ee84a297f70dfc1e04bf980a6006a19cc2b106712fde02480c688fb11f45fac51116c519f636c867d093d2fce131803502f52fc605c8152967f2cfc1e04bef846206042f9862504092e562cd856904622e525f6c2fb17b52fae05c859b0a420f0433c867f0bca190c30786e502a610842e34be986fe19ea5f3c5210b892f965a882568cf7171433d83c097c70ab419c4be18aba16e25efc68507f12f762ad85b8972b2e542e34bdb86420cda5ecc5690b852f5e174847101022f5607d81448c5318a433f468d8d1a1b9a5e9c64b0db12a4e26a817695032a040a88a9297a30d242324bcd812e05325e1c03502e90a9e153833896b705dc0ba84ad0016063a0f3c31f03cd1996332836488830fcc2208b6f004a197c565435587e600945ad8354977300ac0bc4ba980e603ba5d3c0f504812e6610386250be52de603980c68d670fdc3594b778c52111a5b8c5e50d29195e0298656968f18fc30a81de804300845654b2f806205e2595c2dd0a87150c1204b29806a1354133817a884b1a2c2124b2789ae00e41b04b2587362c4633986948233046420a836a950b13b40c74a75950a29d458881b916512c76342869695e313540bd4ad9846e0c941464ad1889210d2567c2fd16952b3608e80f6958f0abc2c94a85958e2a12565c3f306a92b1e588812d163a06dc5944a9580922e22542cac7150a01245888a95164a0dbc59485370342195c5784a95964e2a54022841b1652137c5658ba706c92b2e58881b7035a2c7456c833b16ee2caa564c4d702f52b1e0a88a94958b0b2c0f84abb89ae05e255bc4f7083617762ee8668955300ac0ba4a9b820e0bfc2448b2c876318dc13e43ab875611341d84a998a2614da32bc20b0cad13de0228bc283cf0a9419941c983ce13dc0e44a9183c22a2630d85f2949b08dc13446df880e0d820e4c07503911b0e26480710046075404286c306a51b4e0d08ad28d970fcc21e4083804a0334038838f01051b2619382dc8d8b2dbc33446ab975a106435546bb8d6213ba27fc4ff05211ae6273836a8d3f008c34f46b389960d52149c2bf05251ab617c8b2c8d5719a45b7843e8d371a6c55d8a9903422a8a354c48902911a8e205845b07511a861c180788d3f0e3c5bc45418b2e15042ca469d810e006a34dc69b155a067454f469b834a06dc54b465789d2063a06dc0cd01b629e21cfc599073d02b61e380ac8b6716642d940c5852e)) (q (ReplayFast.packedGroup 6 0x1c6c0a18157129e1ddc09783328043268400f81a11439007600f80d10042007403040cf940a24cc32b899a80c323e409f81410356263c35f8374803b007c01080d111f2033c0a0813f068e07540b3801b003a13b40d5898f006a2564148897700c209cc5dd4061807e03c403085eb0bee0462148cbc705210d4e2a985b8850b154c2a441d58042007c36188f881a3008447c81d5003e116422f819f036a03444d289e709da2f1c11641d58042075416b82cd141a0a1464c8212852306d44f34285804207545198141077a031c49c42679082082e0ac87fe83af0a8c13641d58a6600ea06cc03504cd03460cf81b5134a2ecc4f34021803e06e401040cf81b2034448c402191ea007c09f81410042033c47786bf03a706b446f40cf8372007a010c01f037206dc26288d711d6008c0d681a111be238c01082910872236c594890480432ecc48384dd0cc1007e4e3801f1366075c4e3801f136600840b280ce8043271c4e1801f121e00844d940cf8362261a010c13f027a114422f814100d6006c1a284b1136e06c44c3817b0042251c205814307e61c7a010c34713760d144db845902522ca408689690696274c20d83f10f31007e4e189c7121e04fc09e8141004207544eb801f12d2074c067866b025e26544a3814306d6006c1a38721083626ea067c021027e05040678345068e0dda0e9c90f138e270c01081d513ae007c09f845902820d2c067c1d30035007e09f812d050a239c093801f019e105421789bb09be010c332806083ab271c09f845908be05042b3820b0552049c218834703a9082e4e3813f028225a40ea8345068e26dc4dd8377008a177409783f3128d00864e189c706a626545d989d7072225a420e802100d6239a010c20b027e05040d989870d7e00d44db894700422d643654391827e116422f8281024e2f1c218436b82ca066c4c343538336069c4c3802b11cd08b621a836a8417131426389b70072261a0b8c17103d5074e0e989c683af06ec47341d58036074e0b281670197261c0cd899480fb055c3bf4067827e050425b403b83a6019c01d89b7005a239c01c8041930e06cc4e3403b80ce243c4e581d3003a118c09e845108be0d342648393075e00ec0eb8987005600d447389471386102c01083f30cc620742f7807d00c2010c020803f137626544b48b6706ce048c5da403b88a2118c1a683af00ce243c4e5839303a60b1416b81f1007600d44a3834d08a2117c10589c2810b1354285403b88a2118c1a683af00ce243c4e5839303a6007416282d703e20214473803b0196239c4c381af1365032e1c984c9025625a401f80cf0bda0d4a042c13d100200a40a1894680cf019c0e9808511fa00ac6518990810b019c0dc8a2e80cf074c16282d703e2118c2288067045a0e440168029075e01a40428ca10e6d02160ea83930f7a1cb406580d7124a329c4a9407180e2032c042439183a6019c116846308a213c41a68393075e074c03382c505ae07c4116839103aa0f6446c80cb01ca1ef21ecc13d1002050406083d902b221221c8c1d5058a0b5c0f8846308a20eb4479839101ae18aa396c13d135908b646b802b105d082e20583f3108d019e4a0806703a608b40dc89390e5a082c361c19f134908b60dc822d13fa00e435bc1ab131d08b6068822c8c5703bc3de422d87261b0a033c0670372246c228846303a60b5c03381ab037208b41d782c503e2075409e898f13fa00d41c989ad12b108b601c898e80cf074c033822d069a13c64258736845b019c46b81d5058a0b5c0f881d3059a1cd4109890108c604f42288141075e23bc27883930d6e200431580c103ee03240ab822c80cf074c033814105ae0b3439a80c104252406231813d08a2248c48081d5005a00a41d78a0512be0e4c4d647378e6e00e401688de8e6f23bc015898a8e6b1cd439b898111be06e44c749818e6e06ac425c1ad11f11cde39a8737105f329448540bf828202fa39bc45108c6074c01683af058a0b5c0f8873513261cdc01689f713160e4c41781fb109626024fbc02d035a27dc1c989fc93ef20bc11080670f79264e4c981ad14651cd60e982c505ae07c4231813f027a11440a086bf006a0ebc39a8a051246257c1c981d5135b050c400473588a2118c0a0813f0d7e0ebc0e9802b058a0b5c0f8873511ae25060dc891a8e6b05040ea8941072620bc42580c70e69212e4178459059a063c27585d10a42212a4a0c8ef037227f2489c1ab11f91cde39b8c9d123d1cde0e881d513211cd639a81fd03f226b239ac46308b2114422f892903f62502396c141018d074e16282d703e2118c09f84510282074c4e5890f0e5a261c39a83af068a006c0b389950336271a39ac98703ae04fc0a0873507220e4c4df89b7068a006c0b3899506e20664473472d858a0b5c0f8838d827e050439b41d399360b1416b81f1027e05041c681d303aa1cdc485438d99360b1416b81f1193e118c09f8451028232b41d7872d0e6a0e346538cab0e6f05e40b284b100351cd609f81410e6a1cdc00d438d93ee0e441c6891293ef24641c989f68e5b0b5c09f82cd028208343968cb1003632bc39a4cb18e6e32be05c893307262422656c2c505ae07c464f813f02821afc6544cab995606540d588e2995726040cf88de995332a40d681a1130132a64c781951349329e0708b549937) (ReplayFast.packedGroup 6 0x192c30e446385fe2cb222cc5250a5212fa049c1f90125073617481cc8223158c088443985f6317a217c3e318fd10a61e38b9088230bfc6014025804a2b2a1ecc31717b104661808118874711cc60e4393804a1aca1c8c2f118650e361818bcc84bf0be40a5403b84be00ea01bc4d3006d0dae01c8aba869700e42e742d3822610d2166c14d1912029a088c2370222075a15ac31d0b850a962ba857f0a050a461818c1483f3025c31441e9813232120eac57b0519074e17f814a83a310ec214414386fe11c422341198aba16da07ac20f042601cc5fc40f185960afc28981f081a715e42c840cb89120532054c3290a56172a051c577176d010615a8694807703d42a14037806e1b7a010c157115d007e28980a4803b00ec00f80690042012c00e805b003e0084025801d00d2014c02081b9127228341de83b7146614cc50e4041803e01a4010804b003a014c4dd892d077a0edc4e78533137d008602081b90d6d007e00f802111ce23e40e9804b8062012a033c5e1177d00b60918134803f019c016801f0092028c4b681511261028e00f802d009a0124054815112520674496404b89a207a40bc401f803a009c065813f0282007c00d81670145007e1668067058a0ccc025806d003d012e09e80f0805b04fc0a0804b003a009c06580a302ce00b400d834700da034c1b940a992ca06744b4406780ca02a40b3813f027a0504036806b00ce006c5da82a5003e03c60aa815b0e2d034e1d18b8c81a30aa45da40a980ca0344032812d0152032c00e40a98152258c0a88926815302a4069815112c9034e0cd815112ed032e0f48118815324e40cd8928814732a406589c6807700ec4c88a2f035a272a01dc0a3001600c401d40a3945e05940698a010146288409f845908a2117c0a080a911fa0dbc5148a1101e2290c20483f102860194094801b12f60d2c0e841438146288405488fd145203c40698a0106de284426f84c502ca04fc16282d3028225740128acb0cb22dec27b897b0096006c258817b025a09b2078c0a3144202a447e836f142228a40698a01098a0cec4f58b2912ba0d540d28419083626a4523828712f5034e0518a2106e223f451780a98372272a051c0a9127a07540a1836d015203c4069891f078a0b5c16281ed01da028a0a1c0f1078a114423183a70152034c48f814301da0b5c162813d0282009c0f680aa82870f142288463074e03c44c880d3123e2e34013829111f902a64e580f11322034c48f83c505ae0b140f680a301ba244a051c463027a11440a080a9014600cc1d340f181a6247c1e28463027e11440a08031028626a407886bf074e2e344e581f901ba067c47e41f981a6247c0a08031027e03c40b2801b068e0daa078c0f1142207e44e5804911fa050c0cf89a881e3013c47e80f10287050c029805b06d7075449e414381a6247c0188165027e050400d83471422050c0fcc3b71279050e069891f028200c409f816500360d1c5088657076a28fa069c07b028624f41b581f901a623f21b5c9a900a60072148c1ab139507e60a1893d00f6012401d4143827e05040fc88fd052226a41db8a11068e013c517836b003605940a1436b8056050a148c1f911fa01ec026803a83f301ec078801d00b607561db8a108287066c4c840f19352034e0d38a2e818f002c06340cf80b62a1205fc61b0ca5020e5d9843480d301a44ca81b9134901a60cf81a7138d008600e802111b2014c014c8e30052239a010c8e7003a008402b88e30053068447c402182a2237200fc13d0de2055c37e401d803e02fc00e8021005200ac041801f035a242c4a282c505ae007401581eb003e034c0a18069003e0b1409e82cd0f66089419b87b48043007c09f813d0282006c258802101e208ac06781550e2d074620d879881e304f437884b102ae033c37e402187b60082067c067058a0b3416881e702f62ed46544083803a033c0168082819f007c05fc16502ce32a2041c021007614cc00e801f0076020c07882d7059a084c5198021003a02fc5428939077a2832041ca3313fa0b5c09f82cd08a2117c0a089a5041e07ec654819d09a200ac0bd89e700360cec1318a37082225641fb87508043020c50e801d0042020c29d84e9003e00ec5da80cf09a200ac0bd81b705462782067c08303f2007a041c083004214ec28d801d02ce00b40bf81d113e20edc06741d1828204fc010816703a2006c00f853b0cae0a4406b846308a2007401683a9071e03ac38041d18106007c0e88021003a14ec32b802b035a249c1db898c8107007c0e88021003a059c016853b0cae0a4409f8141068e006c015802903aa1a7c32e85f1035a249c041894483ab00ac0ea41d18042118c228801d02ce00b41d4853b0cae007c14882d7027e0b140a089fd071e0dac1a3801b005600a40f5898f12b20744396436b92720edc50642919236007c010853b0cae242400e8167027e0504148802b00360d1c1db8914852306b448541f9835a06420eac9fd035a262a08cc02b0719018615481230b020a32016c13f02820d14016801a80430084654801e8043008400e801f08c60b5c09f82cd08a205040b286bf00560ea400d806101e2083408c81d503f20edc49441f983f2068449c41d58e9a0e3c1db893282330edc48440f1803a03460368b5480c30d1c00e82c5027a0b3448a89f1071e))) (q (q (ReplayFast.packedGroup 6 0xc4c5f740f5923203d252ac3171729294e18e8bea948f0c0c6034a0d862e218a366c1230d9908e661487fe821b057c50640ab855e0432009c013001602aa080c1010471290e19582dc874b13b425f4261874a0982218c287086128be5178b0714c206ec57c4a3f843a211251bc1070275003e00b800f014d239e0b28a3684bb23ac12e88db939223a4232c1a7132d06d623288db036a06e44f4405391ce014a51bc16903d928ce235846911551466268851884730fa411c4a2f945e06d40db8a6e945f29a40dc8b169453122c5a98073059928860898432943b11b423488b891cf239c50e81a1036e295a50ec8e714b606745354095812a006a508c4d1177108e611c8acc941b0564389482388da11bc23488228bdb057c0ac8810899f087c4754261899e17b212ec26104b91b262d182370d91237e46f8a0d033606cc52c4a0d949e069c54e48df95a629bc0cc8aea80a7014c56e8ae103762952029c05314c6069452f4053834e068c57d405180a2014c46f4a0582ba057c64a4a0188da11ac4584665969a199416e40cb8132032a13dc30b04f527f61898bfc8abf045c0a944838aaa157a127c483049d27de55e85c1157d27c615f85bc93d708640df820493cf0dac62489e197420eaa4ebcb330b61274e11885b2939f047c0c1828e93972e845e18146938f30bc12949c385f22ef2217c485085d26fe242814c937713440be478382b61e0a4bdc97b112126de04e8105028d26ce1188b988a2f145c2a2c5590b6d09062a28240935b15ec483828d0226054a0c4c189051d062e175847517a9015e0c585e100ae04c24d4c4cd0ac926462448105132126960ad8155102d195632a83d893430e8c1f08c1a933705544034247822e254a122c245048e0512050c3030141155e18b8556932b01ec5a9499385c2095a4c8c09f0291263e42e829710c9263617385b0931715cc2be8c24816b06fc10e80b4930f0c5418e88a88b6706fc17485de8a4b144c292424b85da16ca0edc6170bbe092c0ed49078c0e182c2ef8625045e241c1014353860a0d4a2a3c54707d209024c0c23f05150956118825492f70a5c45349778b0216523d5c7ab0f4d25b62418bdc92d308f4146433785ee0cda4b2cc570c811456243851492c70b0c49c495f8ab6164228ac51512bb15642da495985820a32127c55b0b69091e127824715120762122c2e90489092612481d891fb188447e42458bf217fc31f861b057609140ec4953862e15a45c983d8841b060c106494f8b02048c20980cf086d251e07d8c60807300e45644945928a21fc14e889a928b0a6414d88868abf157c25f426983e207b40188af0805f00c4017826892830c04626493d85c6076a49cc213041e014c5c449338026002c053493185fe24a2496c179005609a2494c107121e18a21ccc39917a630a217ac2f51709249e0d28a5c924b0d9c1bc4923869a0e7248fc5d510a5246e1f1835716d11eae3bf85d50f5524660b48167041d0f06609827882f309a41e081788aaf15a42e344d3846e15842ab84d2922b169c5d74913842608342748bb488870c045f0428989f6110a0bfc203022605fc144490f87822cbc1344445864e311a1e0c26909aa09b205ac31b016a14841e4837f078108a63378683072e11141fc42238452088c43646c781f231ca15ec60d057909ae13584d10d8d242e03f84fd03b9242620882c905a1088e111821d1081241e0bf828a920b06fc0ec49018a36101247ec31b016a31b2263c2f107222e7426348f983622b8247ac5270b9523ce22e844f081523be34183fc91d723ac5568c0b14c523ae47581a703662a5a476c049009a0832475ca4b033629521b0c361164e00cc0f548e7836a06e40cf8ae68dbf0f9c2b985570dbd238e53981ad14a5237e11b8288803f007c0f5410f85fa043c04e814691bb1b3c36e83d891b7119447681b711f5119647489b503762722137c26f14b90fae1f5846491b308dc2bd828a91af01345da46638652198a0c6c18d0326062c02b843684df294c0cd8a7282e708dc0b986b50b4a09ba425c203057609e23a8c751114d211e17385ae905f02bc0bf8210903b0c042ae81190a121b1a400c301186d1ef617282e3100509be11b86b5064a169c269410d8ac6043413746638a5e14b433147998a2204620f7c51303dd1dde31584eb041d07ce16581f28ea3060443c474d8aae10423a0c12106d210da39bc16b0cc9194e0e083290a5602a431584eb169d05ce17e81730ac209aa050c0a10ca51cd60c08a7a8e5b05cc2b0826e8e430f8c5d2471f827e08e45a2471b84060aec13f471782da09a2380c3cf15311bc602b818e8aff11dc27e857e86b30d642f546df84761522033c06707251b1e135826d006a05e2361c73d0e8212fa35fc23b0aae001235bc47708f6207a359c57916d9199611c801a8cc70bf45a28b4d047612fa32cc1d3116d150e10e81bf05e211dc27e807f098e187432585428ca712240a7462b841e18ac10945f7965a17dc0a64229844608a441845ef861a17ba315c053176917de01780a68bdf0c2c43245ed80660d822f5c37b0d8e0dca2f0c04d0315173e1ab840e84bb097416e457f80fe150e1e48c2a898f13f42634525860602840f8450b8c363242278c10d081d134e25f84c9030a0a2a264c5750afe12fa263c07f03bd12de0ef839b0963) (ReplayFast.packedGroup 6 0x12400084d7089e117419d8070804700041b584d7068a169c2d28b2700462e0c380402380022c9c1b5870100022c9c011836b008e144c5154047800201241b68ae109ca2c9c012802309b20dac023833b0831011e02385131489011e26184ef0a261abc50989ab14ea2dec0238bac80bf14fc5d68b8b0aa1009602480230002135c1b5844f08ba28c4012833b17e610342898b26804b012400089c9045a283c26b83450b4e16944f4819d134e2e0c01240498002017c03380491476283a024c06700be0ccc0b2800109ae0e9402480678002017c26b8165163223c202fc36301c50126033803880470f140008ae109f6017c024802311e2017c02488fb11d2020c02f80490002135c1a285a70b4a2e0c0d2404980022b8411680dd09d2012450780d71379012606e800106d613ec16c82c703e2012457084e9076e094206ec00106d613ec16c82c703e2037402481fa81bb08b406e8a14845b0db400040dd89f600041b582d9058e07c4000836d077224dc024c04901ba2e220fdc3b7128506961da890282f72dcc01c405f89f60f140008ae10046017c071c3c506f101c65f9840c80cf017c16c82db059e06d40dc825c804b0ed451a402389ce14da000c025078a000402f837a8003019c0008025141e038c00089f5098a00941e283a700960b5448b89bd0396008c1c7869f0cba2d842f886b100e224dc06b8657142a136c27740d78342267a033c16502f6035c03388ff09a20e94597408383422392033c025078a013c03381a51482139c4e681a1135606dc4f680830bd506961a385a70b4a059426883a5097e139c4e881a1135d019e0b28067140613441d2899c80cf136c01284c509de1ac45b0869f009e00ac1a383c5074e0594033804b09a20e9413a4067858e113c4908067077224fa06bc17b068e00941e283a70b4e0b642d282cf02ca28c44ff88fb0096134448e83a5097e27241c789a709ce035c51a820f03f601b43e4408388ae11745e3808282f7009427d80e3878a14f2033c0dd00e62e3c00d80ff1659009600080e3004a019c14f8a0e80cf00940008a0f004a272402f81b5033e05ec4d3402581c608b40008025168a0dbc0da4025804a0dbc474817b0349009601284c1000223c40338b610d6213bc26e84e10cd62862116c001066608b40bd81b908c908b602f81b482f7115c22e84ed1776016c5e382830459019e00089f50676285c1c9812f12a10096000802513ea284c26889bd141e0cd4478802b02f6090c0db89df0676098c50b806712a10cd65078333837226f2012c165004a28c426883a51392269c0cf829f86de23ea012c165053e0e94268836f00490a7e0d28997034e0dbc47441a5834206e41b788e481c7287c14f80011416287c0718a2313f213140d289a317762f1c139828312ea289429f84dd09de1abc360856f083a286a0d2ca1f03422702071c0011416287c2d285a102ca135459483a501c6268c0d289e285ab169c2d0851880cf13141c9806716c212a435d429f93c606dc4e0400180020d8c1b94275922206844864251927624bc0d0892a81c709944798564800300041b18376804b23fc0dc89cc800319840008b290676009412880e3129606dc4a442518cc20004594833b13720092071c66100022ca419d802509be196a012c8f313fe256c1f989e9058e115c167844f147a0cd4250849b065e22da000c02b0cc21694163844f0b460b5422e8409000227fc51c84cb07e209d44f4833312f204a4136895b0d2605ec0ba802506aa094425684d10cbe110420a858901c618f413987d502c20a7a199c9e907e2132c1b182c708ae0b3c22e8113083610cc21e829d066622d213ac4cb025e256c012865f16de04b44bc841b0d95000633084df15a60004503827509ee25f4096800111ed09d63338b61004a258409788f680032b4c26f8661159a000413a8419883226640db8996883306940d089b484eb04b44b381a112d500063308ad309be255c00084f70cd21a6455b83f107ea28244a6853f159209cc13a88d713ba12b45f940018cc22b4c4ab896f025a25fc4b983f1083200042ee496f95a6164c4abc4df0cc219ac143895709ee25bc0db896a92af137c5d546618cc2279451348f793de06dc4ea4661944e137c5138661138a23da330c9fb067628b4330812f12ad19862628661072527160dc89c493cb27940db89c4937327740db89b881c70b6416380e2874f118422783a900960e9a071c0e303e1250e1da8942933b26740d089b8968b277c0db89bc9477059426b83a514752c661d288e5163223ea597c8e5163306844744a3b934e067c4e44693947227fc51d895b0a7e1a4a1d2c5a70b4a0d1c1d247b7940a26943f581570f6d2c5e4d1804714152b862d385a502ca0d1426b84be89c3137c270899e95a713142618a06959b2eac27b4acb85f2051a564c41909c615ba349c25100cd198e2d18662887b2adc20d84a9087a154435e8692957f065c5724a85950a29c255ec29d06612aee026818e951316045dd4a8595aa06bc58c4a7b8a1e093a535c297066129a619485ca94bb279c52cc16f0321295e1d1854d184d05de18e8152801705d40bb800b095a2ed246cc2a311b1242615589088d6f121463f4517860a145a2afc3150abd0b5e23686b6858b0c6c5f3411185fe044200ec2d7003a13ec16281f09233)) (q (ReplayFast.packedGroup 6 0x5bc361419580322e7c0b4812f18e60ce427a4011844a00420b4c16502ce23ac00c85a5173e004411280190b4a0ce40b581650b961d740b78169033e0684528416982ce059452481b9153d004619c873100221cf410f85d70e56083c3a1401986720062086c16702ca2b040ca8ae880332e7c0b2810d02d2146410780190c0217c427a856f06e609bc3a4876d0a0e1cc2137c15f04de16dc283876e8c03059c0b2819704860abc5cf85f18eba1da42ec87648a630c6c29845eb87a203ba00cc327003117760b7825a8ba30bfc06541ad8f4e06b43b245cb855e207200cc57b003109be0af875483332bb456a819914e106a60d4826f1542069c56b45198a321eaa2dec46d0cfa0e8a28cc5190f12174c3c245b987c6129454484328aeb175c3fe4431977610c2279c53b09e614f22b2c575047e0a32292c55b0b19111e23b837f088d0e6627e839887a70f4c251401d827e022400e43ab80720eaa011c023032113be293840488ab1014154857b0a46149c2418590800b11542ad800485e70a8c17944db83f2291a0d6c30103590e8619484da836b0a8c0da4077874201da000c0011309129e00088e0848b0bbc12242f786261c6a179c325094d0b36179894682e70a8c0b942c786362cea145c15d134908ae15489768443156c39040ab86460852052c1c10a49007e055836b058d00660b581670515004611585a5044208ac00882f7060616e42774011802200640b4816503d6025c00f825f17c61d3c3ac84b3097a1d1c2b2854d059900660b4816503d6004404b8b9f0add0046473851302d205940f580110032029419c85b88b4b0c142d241ef813607ba110c22b067216f410f82210df116f619c816902ca0dcc2dcc3dd09e9007e190801e86e70c0c1b9422b86721cc411586f307ba16de0af873c835b05ac0b28c4e821b059c08681ad15ca066c58741ad832a06b457745a7852e08c44c945a58a22239a107c16702d2083a278c4f10eba0a6c3ad422b8456089c39845898a6608422b7c56f02be057437c456f8efe056c38345518552253a107c329041d14fe2e983d885170aa414542cf88da0b3a28cc5d90bae1eba0fdc48b03f5145e0b38165156a2afc57f450782ce059410c818102de2a5a281c52101722cd227cc63f0c5a30d227bc60117ad0b360b3816505990cee3698a9c821b059c0b2833a80fb2e7c086833900f9043619c810c89eb043403e8722803f0bdc008816902ca006400f88e689e30a6414e876c89df13bc0ab815b0ddd13be38981550df1139623880d689c311c426ec37f1649083e295820e88ab15dc2b8843d049d0e1628084dd070a112422a8b63058613e226ec2bf05962d8c22684f889b714ac2e841d7846e075a26cc59908e6190a26bc21b16f90e261c4864689ab0e4c1d144d38b0a160c20641db83b6092a265c2af0269123e24885c888ff11fc247406b80d6019400d44c98b72112422885bd169a028a1a9c30506a6145c5b185070819131627984e7081913061d5834b032100164b6824f05820afc00285cb0a4e10f21a4c57b16e9012e0dc81b300962aaa03bc4f500ee0d2202fc05f0e6d12fe02f86648907017c24144a980be262a253c05f09a5128602f866282e7017c0b940f580be03d2051c05f01450a9602f82a48523017c148446580be309222cc05f08b1115e02f84c88217017c085444180be323221ec05f094d107602f85028113017c044409380be024a20cc05f170d103602f84be8037017c00d4409892215e42e443f587c211cc52b439387261b3a021c0430d550fce0008988841b16cc327418f809a12b40c74141832a06ac472405180be0c940e082370d6a1c7c0a0801d005e006c028820c84cf0e9c13383f182ae200a1dbc16f03b9025602f808b01290ebe02f80910d3900862f68021103d0e9e0ac815f0ffd04b61508ad881bb04b42ca405f80be03721d2c6850ce1037619c8b9f01b906962a58c8e81bb03740d243938dba0b121c7c4fb18610dce04b81ea86db0f6c29d43458ba630a20d4c26f033206cc57741978d36065c0d481ad032a2b9a0cbc345032e23e21aac12f06ed0d1e0d58195035a296a1a2cadd03362bea19dcab515ae0684550433593ae3162199c0af00f603a206ec15f01b90b66164891285ab01ec21442cf8bb2211a109c329042500961ed806d01d9008e0128022859b2b6c589819515e5079e4ac81e6858f158c278429f8a2230c2141c50f186109d658e83fa84bb122c1838c31186e0972136c3050a2216da132c30517e9098e0b782251545097628882cc84a313ec1d7422d8a223172109c52b042507ee183814e83ab122463541b7860209b20dac237064e07520d2c3390f06017c385419d85da2d241d1417b878e0e7a071c32711b103760ae86fc81af0dfc1e48a52810715942cb4071835a0654575406788fe128202fc347068a01b41bb40498c06050a023ca6f149e06b45304025835a008c0d88af680472c540d48b048003008c012800113c627040db8a1e8003008c0128a1b000200e41218ae109ae0dac227845d04ca2fcc511840d12aa2c9c1fa8a1f09862a6427384e909ca282c58b805f144900960008039004a158c02340258002009426b8bf3089e11742068047879e2c9a012c00106e206d2011c02500022b84023802309d61062011c047004605ec00040478046) (q (ReplayFast.packedGroup 6 0x1d9a19dc215057e032a167c151054e0cdc3d882cf0f2a0cec3878b9f02ba1eb219dcb9f0f5a11b42cc833d06860d0419d878b0d2a1a5c3398685074a2d74565848501f20fec3cf43a5973e1eb4236833d068201ec04b839d09fa1d1219dcb9f02be1eb2167c151054e0cdc3d88387059e0cec1678b9f0f5a097c0b0878a859f1e7c167854d15361daa167c79f173e1eb4236833d06860fe434286d5059e0ce43c54337866e30c41d2850f0f290e9619b83a505061e3a1d2c30712da323c61883a5186e116a1d2c553099a0cf419f840906a62c7a19bc387173e0cf41a1834118620ae4647816709f612a42a5833707f21a1c3398395078e1e8419187ac866f1e5c3cf83238a4e1022153c2a706721c52153cb9f0749079e19f8341077d05460a884b30e2a0cdc15387290b3613d421282b10226045c2b38711063e079a153c15109661c541918337054e1c4408b84bb0b3210e439344b3973e05441d2c15f0e490cde0a88b9f0e4a11a438e846b0e3211b453d872682a32e7c2d28151066e0e9438484b3057212a2259cb9f0f22146433b80b309651466245833d068219b434085190b6e198228ccb9f067a0d0c07c810907f61e6a1d2c5a502a2057419b86ff078e31cc07c81090e0626541d243378c7a197419b85190b0e057437d86ff0bb20f1c19e8341093e0e7c35386f50cde0c0c63283968b0f14645cf85870e1112e619e8341097226322dbcb9f00f601fc0a783030e7d146619b863d0cba2e7c19e8341159601ec28c87090f2216dc1e483968b6f2e7c12f879b067a0d0c338868507f2152c2a689090ecd146619b8acb00f618f432e833d0682057437f83c7072e19bc4e186a70a32127a19bc63d0cba166419e8343068203e408485b70cc60cdc03d86650cce1e341e684828ccf19942cc856e8ccb2e7c3cd879107920e922dbc1070212180408481070b6d0cde08480f90c7a16645cf8663066e1e442b7878c8cc7041c0848b9f0e121c0c37b84bd1386146219bc2f9020e042407c865d173e0cf41a1815d0f361d9c1fd854d0d0a1b541c8824b0e7e13ec19b463d8e1a2e7c0ae87a882a316945cf815104be0ae45b58c850c7a19743c9846b0f5119765cf846d08ee1e4231ec07b173e0cf41a183410c7a1ea43c8873f0b3213f4323866d073918f603d83430682172c2cc815f0c8e19b432d44f18236047c14844a9973e197c3cd84710f21109e5cf833d068618a40a387670606153439f83f916fe0e420a8c5a5067a0d0c19f863d0cba12a427881510f26198c565807b0cca109c345866f0159199608b8c410ee5198e07c856f0b36270c3d841518cba197c19e834316a631cc22d80f9083a0fec0a8868089e312a42d2865d0cbe18f419e83410f3a13c45a98c7308b601ec20e81510cda19861c7839c82a30d0c19f83410d12191c0a884268953169432e84a90cbf11a4235878c8953169432e863d0cbe1a042e5833d068631cc07c83fb02be12a232fc65d0c7a0d0c19f83410d12191c21386610cbe057c3ba466196a6172a32fc65f18e6172a32fc07b01f210740a8845b078e0e943ce4151867a0cfc0a8465d8c7a2e7c19e8343067e0d043d4879b0f222d4c639845b08e2107407c83fb0d021a24323842702a327cc0a88055126918f65cf833d06860d042cc863d168218a40fc846700f6191c3368be30cb6057c39f85170f21196e19e83410e66145c3ba463d8c020ce42db4601973e18f22d2cb9f091216940f48c3b01322d045a986010f5218f63cd81e50ecd18062db85cb82be1e1a2dbc15f0b6d169614185a50b96097c0ae85f182be1bea2e5c5a50b96057438645cb9536057438181e50ded16de3bc81e50ebd16965cf87090f5216943cd81e515361d9a2d2cb9f04be161e0ad8780897b11cc25e41e58b320cf41a1834108e615340f2456f867a0d0c1a0846904e9146638685d30e1d145e27e839c836f0a8c0db43a5867a0d0c1a083a4866f2b1419b450786860d042cd8646884b0d0c19f842489eb166c25d43a588e20e5c1d283fa89e3097c3c644d3867a0d0423b8c19185112ee1a1833f0975131629c855302d512f619e8343074615345c0442588aa109225dc4550d16109a25cc6d70ce60e72259c33f06820f241df44a98ef20ae438a448396220e5a232c06d026511662c3843686771ca43ca81e90e1d07965ef869680e301c419d40a783ca029a0d1cb1b14e6068c57741b7846e06da22bc1c104d111561a083430c850f961ab848102121adc35183e5011e01ac1bd4441879e0dea21ec7dd02ba226a20ec0ff052110361838a28875f0c0c0a6421784622f92008c2c9042d00160088004803b004400e437380221152035c01100d50d4e00884c485e7004426942a580220d4a028c01100a10a4600883ae812b004404a426f8022120a107c011095106b600882f282e700440b940a38022028a0d0c01105490656008846482d7004422c41698022115a085c0110215059e008844082cb004421e410d80221072044c011011101f600882908037004420640198036004600c833900220434639807d0e25043600c8b9f0b4a0ce4008877f0e6205a40b3816b02ca04bc09485cb0eba05bc0ca82190e922e5c278810d09362ae20cac1650a2e126c555401180322e7c2d285a9097612e425984bd02ca00440ca8517065e2a8c57c849b035a) (ReplayFast.packedGroup 6 0x9d62bd844508a609d45d184050a4e148c0b2895d003509d611f828484c31b7c08c855d055e05942be859083cf168422181190602157422584490a12140426480a3059215242e4852702c9069615785630b2d058e29285090a0203f62be85730035033627d824e80b3148c1c24041973e0ce43c0815700072e7c0018041034a1eb2020c34106862e7c00180410f36058c3d480cd0f421364303872513861e041a487710abe056c057870900da03f402c40cd973e000c020879b02c61ea42398599019a06965cf800300821e6c0b187a908e60d0c1a0850709b21b3c37083390f020b9c2ea83a30b5e0ad43b3854b0ace2b1a0b1c003173e1c941418b9f000601043cd8725067a0d0c19f83410f2212a422d81a50f42079c3d68c7713861d9c6478c3102c61e042a985590c8e27cc1a984050ee2045c14b897113b604ac63941e7973e000c020879b09521e44392850702c5069602084a900062e7c3c8879b0e4a058c28387ad0646059a0b1cc3109f6323c2a5833d06860d043368681073a0ffc03d80f903f505860d285a682a3047c04f404180062e7c02087a9173e000c392825f0f02056c642870901fb01ec2cc8b9f00061c9419e83430682026404b87910cba0cea066c4250f5901065cf800305721c92001c003054d001e1ab84408007057407e859b0082001c1a1834100061e74386846900da115432386790cda03343c98c3b0b95033619e80ad078e079c03d80af00b30f6c07340038082000c0af8c7316a603341678163083a0ac4031805902a103360af8161019a1bea0b0c48b16822d4c6398041067a0cfc5ff8c75083a116c031812102720ac45e1875f0e6605bc1b48ac281fb0104003800301fa05843cf843b0f4a05441b3816682c3000c003804101fa05440b081f38812139c0b3416182be05820a8cc31067a0cfc5a9826109362c8204fc08f013e006207ec7b10f3a10ec21c84b28083001c15c825f0b95001e0a8846d0b32000c1a183411836001c24d846d0082097c0a5810905be16bc2a5815f0b9e1dd2020c00702be0cda003c499093611b42cc833d06860d041c38007008213ec1d282750c8e19b41cb807b190a18a459383f901fa10ec1d187630e5e085418181f284eb12642368599067a0d0c1a0827500f6120a13ac49b09320e942368007067a321431483f901fa0e8c59183db04e903f66428739180a03f21fcc79f0ed61d141818c3f067a0d0c2a683a316fe0ffa19bc161066e12442368599067a0d0c1a080ab0ef21dd42448a9b0ebe191c2bc854d0d020ffc07c89f116590cde0b087950f1612244c88b5f0d5a023c07f806b056231f400c416182c6270c3d2843b0f3d0546001815102c20cdc21d85d309320ce40af87790eea2dac003873287cb0f3c1f2433782c210ec19b815d059e097c2f84337987602640af8c850ef105862e983370f1e0e940b087051876057c3bd416182c21dec12f8a9b0f2e0e8c3b143a588da16641a1834118350cde236859906860d0460d85d30932001c39d830308da0cf41a08337072e01ec1d78147090a1e5c1d181070ec50cde236859906860d045884041867a0d0c1a083950ce61b5c02085b0859f1c1421d870282c71dec21d877882a3174c236859906860d040a8814b0e420b7c2a58c1b0b5d0546001815108da166419e83430682058c1678a9b0c5201ec323849902ba19b41cb86fe859f174c236859906860d0413a8c1b074509d60ae86f683cb041c080862905220484031813282c701b419c8163020e0404314813302420a420b1c5d308da16641a183410c8e1b3c1d1815f0ebd054619c80fc800f13f42694003854e0544001800702c611b42e985a90b360d0c1a0815f02ba191c37d86a50cc6127c3568489078e1bfa0b1c16303aa11b42e9859b06860d040af86470d9e079416f830305f216c439984fd0ee907962e9846d06820d0c2cd86470d4a127c336815f03aa051c0a5807b012e196c1e3878d097a2f8c3b041638b3603e419c8109066e03f60af8778819b0ac425d4007800e054400182a701fa042407c859b067a0d0c1a0815d0ade1c0c3ce877918762d4c32f878d00f6033207ec59b067a0d0c1a08c730f0e1ab45658467091201ec3c980cd8c8e19b4056400782be000e0a882a7173e000c3c0800702b61c22003cb9f000e1ea42ea83f90f22197406680fd084e32143cd40fd973e01ec04b82cf097103365cf810702120e92003cb9f067a0d0c1a08c7316a60ae463a80f900f61e6c3c884a907f61a1c339866080072e7c15381510b36001c001832d04be1e6c066870902c630ec30882750bea03e407e8c7303ca1ea2066cb9f04be166c06687a918e603e461c8274819b2e7c12f879b0b360cf41a1834108e6136430086470c0e0aac0838a9b0c5219b43c8807b072e04d406684f5822605da13acb9f067a0d0c1a0879b095209d225dc1670afa165219dc6470e7e19b428b433786860d042398b1d067a0d0c23983fa859f13f439f4151854e05445cf8337059e0cec25984bb0f4202ac3c044bb8976270c3bd44bb88da16641a1833f068212440558c7b08121d2c28d80b916e20f0a259c7a301561e1a19dc33b08732e7c0af87a886772e7c2cc815b02be1e84384833b0cba10962488b9f067e0d0463d84090eae146c05c84550cf20f0a1fccb9f03d22a6c1d2c79b097a))))) (q (q (q (ReplayFast.packedGroup 6 0x320413e80b701e616742cf856b000502fe13a80bf10720fc402c848b18ee0c1c6188b2d191e2d4c41a850901f2152c2fa841c817f02fc13a85ef056e18440ab8202891f05bc0ec4203901e0a5c11881bf04360b8c2df85a90bb61bac1bf80b90d82060410185f30c46189c2ce86390c1a19d413d855f0ada147c27183c2856f086c2f78059091631dc1838c31165a323c5a984fb0a1203e42a5807b128a324430a86190c0a187c318856310fe02e42af8b9b091e223a05fc275017e0adc2f8c157100d0ade418848b18ee0c1c6188b2d191e05344c7885d09f603e42a5807b044a0ada05fc275017e17c4308c1e70c03055c40545f184ea17bc05f87bd02ae099c407821b037e0a5c1188b7d0c9a276431f40bf80b22d4c6398c771862323c03d80f9083a13ec284854b128a17c405f88348be317c441c85f58b4e02e431686050abe213c179c2f30e8117c610d82b68ba7070426d45cf81f203ec0db88868b970c4432a45c984620a5c12345c3824604e22ddcc85021213c409a404180820a6c10f864d16f916de03180188b4b01b451b459180da04ea2c3c8410102205a2c2c0b31669004e00980ee883f107c1e1401380262de2159c1bf04360aca285c4fd0a1630a22c1c1bf0436117a285c50b0dad02fe64880bf06bd09de13b81768aeb14ac05485770c5507360e686488ae302e42af456f815e03b2024cbd707c201222b1c2e30bb9123e28d848e88bf148422f4561822615922a4c50d0a79151e30784468a6303e42984541858607142fb4459951a2c0458484ff161d0c0632880c481c710140718459036909be137858c84d7086448241198602157408c82a3046e09aa1e5c3cb023107ee43881fb190512fe27d824a84730cfc45f42138a56101432941718472206200ec5a306521c7c0e082fd0426303c05d801d011205c425f453185c208940b7893d0576094a0dbc55d036d0b6e2c48c3082e71424280816880a305cc16d805087cf0b8c17087b8850b0f9c14243b7844e0eda28cc6730afd145e25c85d91055141e3dd85d70f810fe61ed83f8830f061c10844f7878e296226bc0bb017a0062268c34d182d12e640c85d3103501461518050867713f419d4481862606044f5445f817214c222ec31b0b36274a22cc4e90de10b4617d855d02321e6416882ad07970b24135417d879605f220cc4190a0d010614d8040888f1664223428185020632221c3c717f50d4619184b884db1e64136405185fa01421a7c4090646148c25c400386a20d3c0014437913a30a441b40b5816a210a0b1c163049d104e1ed853c86bf0b8c26b42ef85de08c427b41fb947e21c20bec3c70fc900d636f8561003500c60be8035006207ea140c0cf17960a0421b424183662ad20dcc241088506ae0dc81ab15ad0d0e240835f08150b7659c80ac8337033c0c6812308b101761b4805c80e301c45558adf03362c1a0d1c1a3068629b40d38ae883e3117c16e40838a82020a0f5c1f109a207aa092c183024a104a16ec45d0a8e0b72283c019013a01e21d7c1c3075d139e5a8824a89a70c8c02c801a897309bc25c44c98ac2165a25ec30b061a1f12247c2f3091d12e62bc858c88df0dfc1e383be88d311bc234881281bb037421b44b38606027420c8105029d0a96245857d054912ae3f387ed07461f42254c44b15a1120e01c837686870d0c0d1442786220c6c5064017802e0fa45e843ed811a0e82096c12302590e8609084a8813b023404e404f824210cc0278132872b22c445583a311010c5e2c58c8e832b12540ca81f386721eda0cac1f3032a30040ae815f084e321c3f7428d86fe0fb41ca4195860607cc5ed830303e606540ae815f0fde052c3f3829f08721fb414687d0832b070424883290a560e842c1858503290a361a981f3038212542a683a305da1b3c36a86dd0c620c5c21e858102460c94154802d051a1d041178482862f0d4c18183170462170c2b3874109062cb40a3844b0892023421a84a9823a0062241c30301f203fc12c801902da02340f542cf863202e41674457823a03fc09a4439821e10e2221c41905b907ce19c81f2888300640358c7c83e70d4c0af84390886057421387ef0fa20c0c0a587e70f8e126c24e840903e608543f682cb0a9a030c05c844088870d4c21c844288ab1f943f683c70b7907ce1a981f288870574181814b16620a7c22184910af2172428d815f0f8e1f943f687e70fa20e8c05c844d878e0dfc60844438886057c3f7444382be1f1c3f687e709aa1f42220ca7f150614cc1344439820e0404314808d0032048426541f398e62d4c07f808d003204842bc81f3086d109e2df829f08490ebe0468079089a0eba212c4250bb215d2212c7ef0ba61fb21fdc16707f314a429d43058b76128a136c3050a22115c13643858a560e1463d8449015215dc2b8839702ca25721d2c0f90b4d0e5e0518a688493185c170830d037e09242d9409d813a00621abc03706f500265cf8339001106560ca893916950026004815b05bd0d4e18189b680130b7c0ae88bc8007002400143438376249a001c003095500260018008868311cc2a6824a867f174c2ec88c085bf2e7c16f433d89fa30a419dcbd308510cde112819c85bf1fdc19c815f0fd10b3e29083c717d10a9e0c0829b043e2b72020c6350c3e0c2c10f81811095000e00181590081) (ReplayFast.packedGroup 6 0x29c2cc846d02be05640ae88050f8e074c31481f915360794434807b105a219c435843b07c213f40bd849d09b9002e11b82ff020e18a4278800a81a70abc19180d30812148c01a40a782be05644378c77100900be0178075014d096e35286a70dba1b441ec8437112909461ed806d06f107462b483d90d1a0742127c43b02f509361a28b330a7d09261ea809b0a260eac0f7424584620c4c2d983b0841b0c645f842098a5614ea101c3db06f5036609d80d90b2d07f61ed837883b70f544f341bd989214d20c4caa315522d6c0294173832231242604163822e0f042af4161823625a20a1c2ed0b321b440ed4131855204da066c37d069a0942063c20d06bd0206160829280b3247c428400d801a031a002c03d0009006e18e859b037e148405c85df04ee0822002c1610009002e4968130800b0ce4002800b0506099a005c339000a21040058848800b0ce4002888700360a0c300401b8672221c005888c800b006c292824f09f629ec00282db12da0b0c15f817302c60ae419c8059115e22f444d8231010221b44a281bd0a361dda040c231063a166c17481bf08ba2954066860703fa157a00dc2e90672006c2cd8081090e0a0c287827d0b6a152c0a18427128a062444d886d046206fc27c418982ae092440341438102121c28785b50a9630dc15f82c1050609f41ea801b0b360ba419c8061028622dc40b886d117a173c23a831d037e05bc10c83e10312091403d83ad06fa2ddc126418984b60ab4316414385520f5415b80fb853a098a040c01b0b7e0ba419c8143031222dc457889b0462020440b894501f5020619c889b01be0bbc040418982860ce400588a100420ce406f82030311050e00d859b067202dc17288b7115e205c2e7858717ae17fc2fe86030c3619cc318816f02860aee27d8412828711c417481e1057609641bf83ef02850b9605b80598672002c010401b86720b9414182f3090e143c2da8553186e0afc28a8059014623d400d42f383062312172c33905b60e1413a82e5116e22bc436889b063202e4177881717ae17e4302855f02a622f40898579042a0c8c25482c9057e05945b142ef986231cc5a984fb01f201ec63142e58672002c43980210672080a16dc339118a002c46642b78696278211ec23d02063032156c61f04990206436808110e50596280850902ca03f4142427d890e143c1ea8515098a16d2126c31b18dd08165d08aa901c9077615682fb128215741e541bd863a045c2b48b930aad061e15485c2819b21042c38b4680630c1c2458c3d006102fe0368138807b1444209400b807a002c0ab80df04f9002e0ab803d01be200c0ab80bf007a061c12180df02de08940058163019a06f403681dd017a084410285c1155e195c47542119892104a102cab3176623aa0eec3db01d906f655a8bc306d61162005c80f048620942b48117018a18ec31c860d0dc6157c2ab80af0a3608445e4800b077a2a9a0c3c38501be060e0ab882881bf122c1838b2d16a6059c1fd841d0a52037c0c340bf807a02fc15481730232055c066c8031042202c0b78225053a2a8c5e1836b15262a2c57a83f715f902fe2458307165a2d4c20e8063017a060c16d80ec807b00f405f80cd0102058442e408190ca20c40c4880705c608c414b808102c621d407dcbd701f617f4318816f04a5020643288310312201c43d859b10ee012443a824f0ab613ec1bf82251062201c040847910ca05bc62581dd01f21874207864b12450626418848b060e2cb45a98c77186203e403d885d09f631c2066c0b70be102fe05f80cd02ae0624102803d037a093413ec161101509365a9807b186213ec64885210c2a187c2404205901e31dc43f41bd91260586157855d0b2d033605f803d019a03cc1f841458462166c48c86410b8218e44fe40f38b4204f42458307165a2d4c6188c8f039200ee01d8a42819b0b8405f830d007a086c0df816108f20204066859b01e60914327835f028a08c40c08204828b020423c824302de076430a861d0c7e179c5eb814511460934127855b18922ac2066c081037e086c170830d0b5222a4118829704fa176c37686bd037a0bbc5a380cd119d06f604081bf0b3a06040b781d90c32187430986310bce06f412a8bd70986153a13ec1bf04360b841af864f04f7185c2474205837e086c18686210c6e08142e0827a84070b84121848b060e2cb45a98c8f01f201ec2a589450406177212bc2030b4d05860b082430b420cac124813d09160c1c5968b531862323c07f81c9165509262cd81bf04360b844078231052e30220b0c2e1105222a42458307165a2d4c07c807b02c2080e0df821b0c66186c1c781de817f055c05f40f384360b942fd8249028902fe01e80bf01e506264018c77106903ce05b8119101502fe05f8803016f122c1838b2d16a613c420e8c310a0214240b382a9016d02fe05f88290b060cbc07941738552093c0b9895e81e7090c10d816f05522a8c1548a930b2d02fe2458307165a2d4c20e84f100f603e41708c31191e13ec2a58c910c3218c42ee85090a020a540b380b782d2062201ec275017e20c417185f110ca1d4c2f7805909160ae463b830718622cb46478b5310ea263c42e84fb0a1203e42a5807b083a11c4118837f04ae00f431686330ce60e7405b82f310ed02de31a860506fe11c408b855f07c2)) (q (ReplayFast.packedGroup 6 0x2c0af808f01c2021c04a8255112a0966036818684ab00cc44088b111560e542a681ab8daa18c405bc2e902de06aa04ac15f011e021c45880e10016220445680b7112a066415488ab012a03e42c840b782be023c456808711621664070800b11020ba41398231016e052c15f82c30532091c4598575188a219a05bc8ad022e220418a88b10b322804455839505e60f8436786d90b7a191430283b302a5021e0708c7316a61074031808701f2023c0af82b9191202dc44a82590742095409c4259811e057c4558a33115a0bcc1f0815f011e038408b81d111660e144338c8f041a152c4778606815b0ccc0564255862e1d02019c109085e1a3c019808707421192127c10905aa1a3a0dec30b14d5066615485ba82f3089455e40e780da0f6c0fe8bc501cd01de63980ff16a6122c2d0813d1862059c2498077096a0faa072c6c707f9023e072808f02e7057c0ae87ba811f03940af815d02e6002c070899102ea05e403d808f03320f943f3419982ba1f440b787ed05d212542a683a30d9e1b5436b86dd0c62186c13587c70332002464387ef056a159c075843d03570a6412a419988762b520bcc7d102de1fb41748489092a3214354814d09561f9c07c82c1057e1b542a6863104b208c421e8061012a00220b9c28301c105c615f896281cb038463a81e902be287406582c3057e075407f80f91322026400580e51066210c41e83a30d9e1b741e8817109ae20b4162884503560d340de821505f503960708c7503d2057c06582c3057e075407f89910132002c07283d502e2076c0578179033205ca0dec54d07462dfc20041ab813226440ea80ff07aa12241d483830032018c077417381c20264005817282f3287444180a7063206fc10c845f111605e40d58199893201b41bc80cf033106ae24f843b042a22120bcc2190d4a187c1568b9b120221f2072c0e101960b0c0ea80ff1322026426b86a10032018c07241718d4216dc07340e182b22814070815f02f220443ff824f015e06ac40c81710d9e19dc2cc846b06fe05ec23784430c8e146c20b8409023106ae070815f0ffe002c404824f070a09d4402880d037e0ba462d8219030226c412040e182be206c0af831d02f2204412780af078e0dfc33d851b02be05e440883c70ffe002c404824f001606f40b7819101c206aa120c231053230220bcc3d502f21264036823d945e0aa4120417982be002c0bc88088237046c11e425b87aa0822127c025140909362958c7b08a611241cb8c970a6904de154811f026d077614e853082e705bc0b941798ffe0f540ed8a5882c3049c24a8a5d04cd049e0af8159101104660ac815f102903ae15489cf064a058400c400780da001a06cc21b052e172a04ac43b07e9015e21d85bc8017057c00f800b08ce2d0441181dd08d100d61ea8078801f2a6c3148933001e041c15781ad006a049c09a400b855e046406c86291682112408380eb05fe02540af815d00ae002c0bc41a3855e16920bcc62900f60a4c19e87e480af0abc06c86291682112408380eb05fe02540af815d0f76002e0058091010e31ec02b81a31251046606c86291682112408380eb05fe025408c815f02ba1fb40058091010e0abc63d817900ae068e02f806303450366075809502be0564502801f055e204c0698815087601b406c8a84834314ac1b640eb98ce025604a81d306720a4c08c815f01d6093c00581e5034220f445588b9112e093445a41a1812a046419c80eb049e0794005862900f60a4c0af833b068a068412d843b03a2127c1e38894834306844564345906e074441f433b913a074445f424f8c5201ec149815f02ba1fb43f287bb03430cec1a240eb83a60a4c0af815d118e21143f788b31176079412788c0812b0ce408c815f02b2206c157809506be28141ea806d06f2033c029409582be056419c8a05003e204c157881b02320d7c1ea8079020220540e8880d064a05840d0853c80f301e407580bd012a308c00c435f940a057c0ac85ed02e21b3c36e82b50ace0d5e03683db0b260d5c09d411983ce31dc168815f02b2206c00f881306be074408c880c83a3045c0e8435f82be05641308814835b041c17f813d046e0c940d681d680170a8400542fb907a10ec41f4035855e15e4359852f0a5a00d42c942f3915a10ec455412d8b0204b20e2c6291536003c499812681172b8c53281a7161901e60e280bb0706022c03c42ef82d614ea172c5170bae12e2167cbc900a509061bc837b17760dac46f41ad922a06b20d5c2410356238a120cb0f0482299a0fcc11703c3151c10640eb81da03ac031809482db08745cd401b97c6029c00d82cf02be00244568319055e056440a82ff18ee041c0fc8629117e20fc03d8599037e0bc427e81e10722152c649841102da08bc54841e18d9e1b5c31f861b045e1c5c0f042cf8036029c0af80d304c20b3c16d81e502b212e216dc15d08490b3e06982db05ca0564167881a85cb057406981e5059e1fba16dc15f056e07942f642b782ba1f9200dc01b02be056414988148037006c400815902be0a4c06984b8855b06fc10c8c428037029c400815902be09dc14988190aa22034069826310360e9c17882c50dc21b9437386250c1a006a131c09b04c5070e0e180eb17ee03ba149c5d104ef2a6c50240a7814e057c19c885684c701b42f540a78672) (q (ReplayFast.packedGroup 6 0xa4c02386a680970704194852b127100ee007824e802f003c6028086801f05740078339002e109401d8c77140900ee19c803b002e1f442eb87da801f057400b8339001e0654004804b03ce084c0d280cb07c2018c01d80a702be01c414981e10fc9003e02581e7067200ec00b815f140a05cc038862905261f94007807b09fa029c00d80630129032e19c80170fea17643f340718672005c13b40638672044c08b81b50195012e19c803b002e057c3e84047991e1a0c2a580e48077057407980f702ce090c644829f186226ec00b8283081a2d4c6398339093a126c0318507007614a40af816f0fde06442c4818509d601c414c89f7025e04ac540804b008d00ee07980f700c60ce400b8b5318e6097403a8c310a02323c2ac83070b4204f4073803a81ef0ce4031801705b503ce00b8339140903a65d08bc3029d039e15481690b2901c600b87e30bae1f72031c3390486005c0318195190e15e40cd858d152601c2031c063093a005c1218a0509122cc403b817302de0f3c0c840df895a0f3c1ac4063802e0d240318a048197005c3f085d90fb9018e00b8009092a018c0af843c80c7005c0318213065231ec22485410ae901de5d08bc30291018e00b8063030202e40b1406382be05743e3403d86862f042aa82ee802f0ce400b4021874203dc00c401782be080c01e8021002e046413081268043008400b826d04fa00f41218159042220441ed8076802f005c172803d8042037c00b820300e608e2010c15f00c600f40104099846206fc0b781810532260c4b24021802e00842a8806301e6080c00d81270042154400b806301e608f40108551002e018c079820b002e00842a8806301e60a3404c81591019026617481bf040a086414c814480ef0bec16a4063802e0b940398021802e080c010849500ee0462010c33f0472175c46940178342080c00d8017024e005c101801b004202640af88848043005c05382030036080c24b815f111222142cc84910af2102410a851b057e02e40658313110210d41bf8062802f080c00b802102320266191821505920afc09f81650a8a134a010c15f002e080c00d802101d20f5424e81608043080c00b81190812146c10a83090a460d442bc8491092a08f401081591026206405c837f088619e433f84d90c1e0f7c1698152802f080c00b8c3117fe09d40b38b5318e613ec191807b01f2057c41f889918c621aa00bc203002e07d42778405088a15ec154851b0892163c1c6854b0132057c43588bf107e22b405c8266813302640734267889a0e4200bc203002e03a406582bf02be0854133401782be005a133c2ad1131005e24b849b0406006c00b889910c6227444a84910af2102418985990a3610d41bf80b900c7110c1ef8b70802f099c2d182ad092215e420482150a460afc4e583130952066c00b814d00c60a42189c215057e04740908291028e04ac01b42ad90d622fc41f82ed049b08640b781bf0b320c4c118829918a216ac4b2423d82b22012102c15910350806100827e84070ce4101410d821a14f2006c175001a0812038c49b00e1080e1ed8203055a08f2101c24d04060b960ac82e481d3096c1ea80e8838f0ca40e342fb8ffe05bc404424d882a0bea0e3c24d038e15d2161c3db06da152416142fb80da0db40fe80250a4e2f1203bc2b900ed095e1708b5318e601ec07c8256847b126c11e42f38aee23d2101c1a30936105403681fd04062f2401c88de80c7018c46f41d583aa03fc03c42dd882a01b41ed837907f22f1401242d5878e0642161c4f30a4e028e051826e81d301b404d851303fa03a429b80550d72105400d8248855b144429e40378b2e01b410180370b210a3621388710626227a098c40702610a16036811b09ae0d741bd424f810e093c133c09701260f6c07742558bd20b8410f8c1e82c708c414c8162849f0ce4043806d040600941ed81fd069a02bc077807b01360d8c24a802105ba11ba10bc51303de05ec04d8ace83b70d8c5104163862a058a0dec473042d06a617081bc82f709240ed413f8ae60a12070c0a710b9006e121801a802f04fc00b40ad80d62cf400c408f8ffa07443f040878672021a009c06d07b6004c012407380da0f6c01280ef00e602441d08133083a0da41bc408782be021c0058833011e20ec070815d0f7605ec42181a9006620f41d186cf0dae19dc339806d07b60de41018363069a0f1c1bf80ad077d06a6043815f02ba1eec00580e100da0f6c1bc8203069608f417d8199177606a20bdc08702be057412a87ba810f05ec133808702be023c0708293049e0a3415b8109085e1a3c1a6807b02fa0e62146c08f02be021c0bd8267052613f461486d70ce61b3c2cc846b001605743e8817d051a1152127c08702be099c0bd829318521b5c33984fd01c2002c156824f056f05743f342ad801230a436a86850d9e1664235843b07c20e7c1e687d10a9a0e22149c15d0fd909ae036820282f7021c235826b185213f436b867300da080c1a6817b0932305a135c267010e057c005888900da0f6c101834b09ed08f603683db047903762be836701ba0dda133c08f01c20ae4639845b04ce059c25d836706a9099e07082550572002c018815f001205743e887e7087605bc56a425581c231cc5a9841d00c6023c15c845b040502562148c690419021e0af808f056e) (ReplayFast.packedGroup 6 0xc0c192802f0a9a006c45b402f80160c0c00181c1001e0294457837f055211dc2cc835316d622dc640802f0d9e12fc0f6402f95e2165a007c00b001e011c007802f0076056c00587df022e15a464780c50a9618dc639862f0749003e00588c30fd6012c44d807d108230c414184fb115e01fc63980f9001d01f600588c304da000a025c00b118600ee6478c310ab21404073402f8016000c01780470016000c1c2815b0ff500be00588c3070a231200bc3010351000e001802f18f2005c3e1807d05f2097c4e1885b10c20f8401d885f18be0c7c42a81170ad202cc0bb804b166901f60178c790006005c3e1815b10ad00ee001802f18f2005c15c885b07c22d4c03d847f10c2166c2518c31060a0f1427d84e110b1005e19c803b005e31e400180a7002e01f40ad850310f9005e0538017005e000c0ad8c791066150c1e98880814f00ec00b802f18f2000c3e885d50172140c15987cf0f7201f6154802f00fa17341a9808d002a02b201dc02f08fe31e4001888b005e11fc0018c7902b61f6a00bc339007600bc63c8003002e056c444401788fe31e400b403b805e11fc63c80030fb21f6c15c8b530b361f546188305094601ec1f084fb00761f4a017c00b005e1f2c005815b067221b2017c339005d025646e85ae80e3002c3f587fb0fe21efc2ea850a805f000c0178095016a0bfc54d814b014e056c005843d115e01c445b40b58016000c0178095014e0abc08384150fbe02d4065c1c5026902d6005811705fe2cc43f8814b0fe60f840f040a798ee021a017cc410006025417f81070222075c0db854b010e00bc053815b0016000c04a811105fe041c0eb854b036e021c01780a71682119c54d88c501ae22ba053c00b0fd61fec3f982e70baa11cc1c985ae805f0bfc08382a9046e293409e86c90c522a6c01740878016011c04340958016018c443408f80161962043c00b118631dc44340638016056c3eb403187461fca001cb9f0016000c018815b0f95000e031803100062e7c0ad800b02120bb404387fb0baa2dac64287bf00f6036428587df0fe20aa404a408780160c3c1b987df16d61efc0df806f81720202031c03102b62e7c00580630062000c3f987cb0ff6175426a4063801600c4187800308fe1fcc3e58063018602e403787f116621efc0df808106921f7a040c2ed0b3208c415e855e80df002c05c83e106fe078426c81170cf21f7c19782a90af6101453e851b08460f0a031c3a304aa1b6a026c567009900c65cf8030809b32140a581090236027c08f8133009a0202018c3390016000c3f5886d01620c6403188c50062210410e81bf00de226c154808f190a22dc1f0854d098e22bc24486a9029a03e416082bf010e11cc2a686830286136406683fe811f023c00140958236054409a408f801601ec43687eb00c623140188841043a06fc176827b11f9021e303862102fe054a018c00b00c62314436830302962cc445b8031115d01be18c82ed0b32045c11885690abe2cd4303860b0c12177c312863903fe0bda031c00b10da0c6405882ed0b32018c420821d037e01bc2ef822f0462226c1548327135901be00583190c0e18842af82071202226a031c00b00ae002c43683e1166222bc0fc83491135015e5b588b68097181c30484d90bc60eec215403188e6035a001c03102b6000a018c00b0062000c19682430f96012c3e64031973e00c2025c47f002f2d4c6398c310392005a018c00b000600c4023c15b0ff100c6001815b0016000c12180470ff6166c14f80310f7e012c3ef81170ad20a5c122404b80161efc15480fa808f002c14f87bf191e152c13a82570fbd00ee1e284e080070ce4001400f844e312a001c00307a6002c00182831185000e00780030fda21bc458803b16d602d2001c5bf0486122c18382b916a631cc001847d0bee01d400bcc310a02323c26683070b4204f42a980e7002d000e0058c7301f22d4c03d848b0b361df445787eb10da22dc18e80b107c211c46478c3104ba09942a584fb00de2104174821d037e2d1c0ef82350466185430c86050c3e191c342815302da0e041ff81150a3a000a01dc8b109ca22e200bcba71485003e0058017001e270c61c83d311a9003e005800f0506005e19c800b001e30c427d829f05722d4c03d801708fe1fbc45d88b3108a0f241bf847105d20e6c25881fa802f002c45787eb10da22dc42083c906fe11c4174821d037e12da007c8c308fe231a005c15f02b20ce4007824f002e1254005828b0f69002e0ae800f010e2dac12782b716620654004800b0fde07443ee817d001e093c043819500122dac3f383e108762cc43f2830308da166402b849f0fa21a9435381070c52191c36881d700f6152c114838b0b59005e0ae8339002e003c12787b4802f005c023803b0016003c043825f032a1fd40048c41011d011e00b800f049e1fb200bc00f002d006e08489bf023602744768136802f0a7c043400b801e125400b80630016006c00e804b0c521eda00dc063002e011c24a800f0036093c3db810708c611242228c7700160bf40a58b31014e05740af87e505260adc21e807187c207e2031c00f049e011c00b815f02ba1f4202bc00f00ad011e0238017001e125412787b6808f057c01d800f008e06540434047802e0024007808716622dac519817d056e10ec1f085bd093e)))) (q (q (ReplayFast.packedGroup 6 0x148410681db078500de005899a801b002c00380051186221c40b88bd10da0c640068037108206fc024806f113501260058841000a230c2cc8373116e012402a88ae806f002c43688bd0692226c00580051186092445781f907c20b0c45b400d8016001c45e886d118a003401b8503113500de1548249006d00360058007118a21b418c80051186221c40b82eb117a21040df800d113608c408b856908ba020452a863704010036003800b118a0aa4005886d0a4202e442081bf06320174006821914f22abc5cd82c70cae189c2b3860d09ea0a3a009c00b107215a4427400780160f74002806b00160f74300800b000e0f740ab882500ce019441082c306e6071c0094067801611cc2cc8065103e0dfc64086cf05760d02032c00b061e0b9c2cc825b07aa092440388030172086c0df8081101e0aa42bd832709de241c0868561041901561ea825b055215ec19384ef021a15943788980800f002c1ee800500d6002c1ee818307ba0194003806702ae002c2ea8825103e20842e483a3101e1b3c15486dd058a201c10b817b00a9019600583dd000a0194035c157104d01961ee80070016060c2ea806702ae002c23b8599104a0194410406780161802032c37f1341015600580fb1005001e1ee805502ae002c003881e80ab055c00583dd101620a400288270baa20942e4880f005a201c1ed8285004900b623b859906fe0b1437086e50dce190c2f2860d005900c602a86b8805b083429080b9083d0086005801500961fe42cc800f0f7e1f5c1f380030012019c3f88489132201f401087fb0baa00c436786d50dae1b74318861b058a30843e5856700ca0aa40c386cd005a0494075845706de13ec04f8bce8043002c3df800300420022033c00b002a012c3fc8599001e1efc3eb83e70006002403387fb0043321c0fa8021097a1f2c20487df037e02e40354067801600540018009001e1efc02587f909fa1f5c18885d518521b3c36a86d70dba18c430d85c5058a146c3e5802d00ca052c0b88c8480cb002c3fc87d70fe615343ef829700c900b615481dd0059012e1418066802b000c004801700fa0054025407d8212246a035c51b1365012e005815b116e002c001800902b6003c00b8283118608ac44d82890016221c2a6884103560d0200bc00300120054005806702b6003c42088af11860174025801680cf000c004822108b6019a02cc00b00b1019e06e816680cb002c3eb87eb07ce1efc3fc80310fe61f7c18785990daa1b6c0ce82310c620732031c00b106a21440ce884c80bb002c420816f110d0086010804d8016088a025c00b1082089c3f5402180161fac3df821b0f95003e19c80030012003c02581c106a60c0c026820f169607b4046805d0042030416c405d86d20194241404d80060024181804d00ba03fc09584a9029a1d0404e405d86a60c0c596814707da12a2026c0030012003c14f835303820c0c0a58457088202340f5808280970d4c1818581024603ac254808d0299003e0018009001e00562468066801f000c004800f0b0215e4195820f054a0d4c181814b01860ebc1d0806317960054026804b165a04cc224843306de14f200ac00300120054035805c80c7002c00180090742030c09a813901f217844a2807d02b6018a007c0c3000600241a983af074212a40f18303165a1d04007407d80161f5c3f587f90ff61f7c3f985d50379018e005886d113602c439a4057801625ea026c303027a041407f800f08c206e2025c30308960fa425981f08063002c3eb80310ff1003e08280ff0831000e001800f18aa006e00d800f055e000c0d68107082a032a023c2af04761d3200dc04702b6002c0078c79008e04f400182af020e1cb4314810f1682113c02580a1003606b404788af087a23141f081170166111c30781768097070419484a10e3e03d2023c00b001e041c050800300360abc0d68c790fd61fc43ef82e708ee045c02387fb0baa02542a58411045e0a6c4a940478426000a01dc5d507b1006e00d800f18f2090c043401b98ee003e5cf800b0006003c190888700c6003e0018321001d005e2bf84b11215003e007815b0035003e005801b001e005c2ea803b00061f7c3fd821318f602a43df84530ace045c06286370c5e02dc2a5854d174a1fca00bc01b02b6002c01d801b00061f7c1188297008e1efc08b82470ff602a42b38225002d011e00580030426091c3fd403b8036003c001803b0baa056c0058c2d0ff500ee00d815b0016000c01d80a5003630b4187800f05da1fec3df829d044a067419887f30c9a1b740268c208077006c007815b0016000c61682ed0b321fc43fd847700761efc27e8c29066a1b3c36b86050dba19cc610837f0c8e32041ef84210fe605dc242810907721344205403b801611dc2cc837f16d626843f9401b8016003c3f5801b1082012c4578047001600ec44d87eb00362104059855f0c0e18bc05b404b89fa01fc1db861d0c9615fa023c54d008d00ee005801b1082003c3f5803b115e0f9400587eb00362104007803b115e0aa42d4841501be020a023c3e5116d00ee15485190dae0e44017c54b0b2d006e00587eb001e000c10980a5118a22bc23b801b113600ec017854d00ad00be2b4831d005d00ee28d8584805f045c118853509f6092c36786050c6a157c417827e8037002c001800f0382) (ReplayFast.packedGroup 6 0x12400f800f0b520ce4052830b04e60114027812b00320abc080801b00d200f402d809f07aa01e4041818d054d016e19c80a509fa08940a1403d86720a6c052401b8036006619c80a50b520114027812b003e003c2cc830b012a08c414b803d011e00640638082807b0ce40528297008a16a4027812b06160cda00cc04f01420ce42d4812b007a006404f403d87c60f5403c81030079011600f8039801e00c61b6802500620942013c0af0049007e19c828a8037072c00f4019814a0c44002811518521b3c36e84fd08ee0e1c15a8567044a050c14a8356800300040a088da8017002c0f782f307aa009c01c401786720f6c1eb800f079e002400c8017020e006a00cc00f0032005a004c3db07ae1eda001c0030011006603380191681010e0c58b57059900fe0228a4b007e2a8c0dd8aac807f00fc553804514962ab40d38a9700b613b4068403f808a292c0218a8f007e2aac20d81090d222dec1b284df1559010e556804514962aac47581bb050e2a8c5598bc700862a9a022c06d011a29dc0228191010e2a5406d408d808a064406a806d0946003a022caab06de0dc45568aa7154a04d45438045083604a4547404595562ab41b88aa506de2a9c26f8135150e04a45478109008a1b141b24087973e003a042c06d00a50086010808180da003a010c2b1055e053a00dc32d001e052c010800316822a6c004844b08920044080801a802f032400b4021865a008200ac0c9002901ae17684e6809f2e7c027405782b6003a027c0ab01a6013c007801501561edc027cc87009e0d3c02b406988e611ec047405781a615e41248409042a163415f82cb00da09a4286853306c20dea027c0d3015615440cd813d009e00bc02b812501c205bc0c4857900da163404288ea80af013c0cd85790b2a16340368085099d013e05585510336001406980cd01f601fc05480c1028a015c10c824d15c900de03580e0805f089410f812480230ce4064802f020e118c008815b003100be14580c900220aac04c8069006e08740df804f005e131a038c083043e0292033c0050021012e0968550802316a40248c7716ca1eda007c011001e07cc08d80808023020400780d30096023403380110baa04445f1800e80230ce404380b300ce012c046811105ce07cc00782ff03a603cc2398081020e0abc54d86291682132c09d810f00f6112c224827109fa01c419a81270a360042043c00f03e610e4040400f801e07cc0108110801f07cc620800e810307cc00182de806f0bd401b40758a0a148c29c406b82b6049c0ab80830332039c1d186cf00d6090c187832d0b3205342a8819d044a020409283e104c6191c1bf808680d711ec041847308ee039c0f48086801f003c0f9405785ce0bc405440498092015c0358339029d01ae1688c770515015e024833902b60332027c155022901260258339011a01240d181468093012c19c808d009e035c0a380cd016e03dc185805700d604fc03a811f013a092404b8093071a0464077844b089214841bf83c5009203a42e381130185027617080ad037e086c12040758ba602b4112821100da23ac5dd81fc80af0334643811f042a15e415f82cb0b2a0a0403684db1396133a027c04b01ee02dc1188339019a015c046830b022e0b7408f85710c1218e409b8278809b146c1b6404b8672001402587b6808f13cc07e40278d7e043200dc04f0139006606681510912032c224844b0b32044400a814b0036041c17f8047055e01ec06c80d30236040426584c9009e04ec04e8027015209c400c84fd05e201d4026816b0023243c2188010809b02a409c8451089e01fc195804d18a5054614581108237041c09184ca806b046c01a400180020fcc0cf84a6805705d45d0802b01dd053e064801505150536070829d00fd052e064862900290196032807f063601f2032c311061a019209fc59b0b3201aa02cc059015104ae09f811481d302e459f820c8187159c25440a786721ffc05383dd02b61eca04cc155014d01a60aa809e805301a4014400f801e023404c8bed024d0266007808d16a601ec63980f9091604ac06182310532026411680b281330ba40df821902de271c0ec400f82560c5406182f905da003c001814b01660024079854d03560e440878bdb0912049c074818d0131052603682cf03f9051e06681570229051603f818101f5050e1738b42827f02942ea80a08017026c2898c8a800b002c00240438016010a09ec00b128904e60058986826f002c3a84135801613fa097c00b114904ae00587de824f002c3e54125801620c208fc00b10f1046600588ca822b002c413411180161faa087c00b0fe10426005843e820b002c40740ff8016228207dc00b113503de00588a681eb002c45440f380161fca075c00b116d039e005887481cb002c42740df8016209206ec00b1191036600588bc81af002c46840cd8016230a065c00b115d031600588348187002c3eb40c18016221a05bc00b112102d600588928167002c3df40b1801620e2056c00b10a102a60058840814f002c40140a58016205a050c00b1051027e005881e812b002c405408f80162082046c00b0ff1021e00588728107002c4034081801621da03fc00b10d901f600588c480df002c466406b80162352033c00b0ff50196005887a80ab002c42940498dce183437285e50172)) (q (ReplayFast.packedGroup 5 0xc400f8001002e001c01482af04a22eec042402981d603ec008800f018204f4118804300f601b407740018022003c00b800100a209441b4803302150006008800f008e00040368017005210b4279892504dd00a60088251001d0006008800f00a20124014800104d60d7404284030072162c0f1405180220202023c011008e003a024c3e3086216e2023cb370892103c00b835b06ba00e402384a4807301b400b83a100672ea4012401f8022003c01c801f006603aa00fc03901f604e40188011001e11cc00b81e5018204f4118854d003e01162e984db012e070a00fc011000a030400f8031027e003c054805d005601ac4b281cf007d00e60088038808315bc59a403780aa30a403740318022003c024822b006100d60c985e106f1004619c80c90021005602c8225007e05bc00a80b6805f055c0034015816a17540604011801e00443db8015001d000e19c804f005e000c3db401180220a2a017c04f006100b611280b08023003c54d80030872004200fc2e105da033200ec29d02de018a00dc05502de02d200cc0a900fe0864060805d007e01dc5498aa916b61214045854d01d5002e017807f043202a2004c037023d0016002800e800f001c00d8019014e002c00e80e30011002e00380090672006c00281150032029c050812b00a2020c131809f005a012c06f40078672029400d80070012096400d40098672006c00c80a70082037c036800b02420474044800901dd002e082801f006a1ba42f486e10c5e0ce4052801b000a0454173800b00da0c3c05f8133052a0abc07c8331012a08c4128825317760d1a01ac339014a006c002811505ce002c036803501420c3c00c80a70b8a146c10b800904d6027c16b8537069a0dfc27d85b10dae19cc5d8839c803f002c01a80a101060b1437485e9003d010619c80a500361054003803d855e052201ac339014a006c002811505ce002c00c80a7009e037c0038117003a020c05c80408017006c0028019014e0ce4095804f01be045c01a800b013603c201ac04f01be006405382130106006c00281150672027c0f0800906da0f842a480750a4e028c047401f81060ce4052801b000a0454173829b00e22df200cc3390f6e007c04a8019020a00d4150812d029100d600f80950672019c01e812b014200d4052403d8032041401e8c2d010500f60fb8019020a007c0718094803f0ce4052801f00ae090c19c80a5009e001a00fc339014a028400d80050256007c01ac5830105007e19c801b000a04ac05280a106220b8c00f86db0bd205e200fc339003600140958115003204141d18c29011e00d404f401b8672015c052401984e6) (q (ReplayFast.packedGroup 4 0x6c40d78009019e298c0118b03157613a41da8b0a80130ce400080050006007c1518196800f001419c80010006007c151800b007e014452f81b315f5001600183390002002c008800f002e001400f803100ca15440068199003200ac00a803f0012006c00e85830189000600b853d000e005c10483390001001e0088005001e0c9415480070b02012c03081230b2608fc036826b026226a2003c011001e0aa40a440018022003c0368011001e007c0008157000e174c0098005002e03b407780bd017602440108ba100290086157805f1261004e000801302ae001c008800f034604f2009c01f0062000409c8021002604bc008800f002e00b40138024805b0b9c008800f02ae0cc400385d30059009607a8011001e19342f486050dba054c15a81570842001c22381d501fd004e008800f002e0b9c0ab80070ba60094057802f06620754009402f805e0894072402f8abe1834373803b044a0152012c011004a003a009c64d0c9e1b743688037056a00ec0098c2901b90086008800f0002055c0398006803f004400780170002007c022802e803f005c00f80210bc2065c014cbb9142212ba00fc01f002e00d41bd836b11d5007e0058011001e005c022800702ae0006000807d0022003c0368011001e005c06c80fb009a0102000c011001e) (ReplayFast.packedGroup 2 0xb9f0022003c000803d0005000619c8001009e154400f400380060ce40008011001e005c022800c8007001419c80010006007c1518017000e0024014805280130dac0678375031e2ee2003c00506720004001801f0546002c00b803f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19523 : (runProg 6 (evenMask 217) (s19523,get4 s19523 0) p19523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h76 h79 h80 h88 h100 h103 h108 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s19523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5093,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,Z6550,Z1167,Z1167⟩,Z2162,Z3456⟩,⟨⟨Z267,Z5599,Z267,Z267⟩,⟨Z1394,(R (R Z7152 u108 108) u116 116),Z1394,Z1394⟩,(R u109 Z2360 109),Z3707⟩,⟨⟨(R u76 Z488 76),Z6014,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),(R (R Z7651 u88 88) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 Z2762 120),Z4016⟩,⟨⟨(R u20 Z941 20),Z6350,(R u20 Z941 20),(R u20 Z941 20)⟩,(R u45 Z1879 45),(R u124 Z3035 124),Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5173,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1207 20),Z6610,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2205,Z3538⟩,⟨⟨Z293,Z5675,Z293,Z293⟩,⟨(R u76 Z1442 76),(R Z7500 u128 128),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3741⟩,⟨⟨(R u76 Z547 76),Z6084,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1581 93),(R Z7740 u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u39 Z2807 39),Z4168⟩,⟨⟨(R u20 Z996 20),Z6418,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1960,(R u109 (R u93 Z3141 93) 109),Z4675⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5459,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,Z6676,Z1304,Z1304⟩,(R (R (R Z2268 u12 12) u36 36) u60 60),Z3591⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5742,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R Z7521 u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2523 49),Z3850⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6154,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2921 113),Z4352⟩,⟨⟨(R u93 Z1070 93),(R Z6464 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u39 Z2001 39) u47 47),Z3216,Z4812⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5520,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1344,(R (R Z6822 u88 88) u108 108),Z1344,Z1344⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨Z386,Z5976,Z386,Z386⟩,⟨(R u29 Z1501 29),(R (R Z7572 u88 88) u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2579 49),Z3882⟩,⟨⟨(R u16 Z797 16),Z6224,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1763,(R u124 Z2987 124),Z4435⟩,⟨⟨Z1120,Z6502,Z1120,Z1120⟩,(R u45 Z2084 45),Z3326,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1174,Z6564,Z1174,Z1174⟩,(R Z2183 u108 108),Z3463⟩,⟨⟨Z276,Z5606,Z276,Z276⟩,⟨Z1407,Z7207,Z1407,Z1407⟩,(R u109 Z2364 109),Z3716⟩,⟨⟨(R u76 Z498 76),Z6030,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1553,(R (R (R Z7672 u88 88) u108 108) u128 128),Z1553,Z1553⟩,(R u120 Z2771 120),Z4031⟩,⟨⟨Z982,(R Z6356 u88 88),Z982,Z982⟩,Z1925,Z3051,Z4550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5186,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1215,(R Z6634 u108 108),Z1215,Z1215⟩,(R Z2212 u47 47),Z3543⟩,⟨⟨Z297,Z5701,Z297,Z297⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z7504 u88 88),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u49 Z2496 49),Z3762⟩,⟨⟨(R u76 Z593 76),Z6118,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1594 93),(R Z7835 u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 Z2820 120),Z4187⟩,⟨⟨(R u20 Z1000 20),Z6430,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1972,Z3158,Z4703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5476,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,Z6793,Z1315,Z1315⟩,(R u109 Z2313 109),Z3596⟩,⟨⟨Z353,Z5802,Z353,Z353⟩,⟨(R u93 Z1489 93),(R Z7539 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2528 49),Z3861⟩,⟨⟨(R Z719 u80 80),(R Z6188 u88 88),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),Z2942,Z4378⟩,⟨⟨Z1091,(R (R Z6472 u88 88) u116 116),Z1091,Z1091⟩,(R u39 Z2034 39),(R Z3258 u128 128),Z4817⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5535,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1354,(R Z6832 u108 108),Z1354,Z1354⟩,(R u45 Z2330 45),Z3647⟩,⟨⟨(R Z402 u88 88),(R Z5984 u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1505 29),(R Z7587 u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6246 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u100 Z1800 100),Z3018,Z4462⟩,⟨⟨Z1140,(R Z6512 u116 116),Z1140,Z1140⟩,(R u109 Z2122 109),Z3339,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5139,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1197 u88 88),Z6582,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2187,Z3470⟩,⟨⟨Z284,Z5645,Z284,Z284⟩,⟨Z1411,Z7312,Z1411,Z1411⟩,(R u109 Z2420 109),Z3725⟩,⟨⟨Z504,(R Z6056 u88 88),Z504,Z504⟩,⟨(R u29 Z1557 29),(R Z7680 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2775 120),Z4143⟩,⟨⟨(R Z986 u84 84),Z6382,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1940,(R (R u124 (R Z3101 u108 108) 124) u128 128),Z4603⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5426,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),(R Z6656 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2236 u108 108),Z3566⟩,⟨⟨(R u15 Z308 15),Z5723,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z7509 u88 88),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u113 Z2509 113),Z3794⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6126,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1628,(R Z2839 u103 103),Z4326⟩,⟨⟨(R u20 Z1004 20),(R Z6447 u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1976,Z3182,Z4731⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,(R Z6800 u116 116),Z1323,Z1323⟩,(R u109 Z2317 109),Z3616⟩,⟨⟨Z365,Z5855,Z365,Z365⟩,⟨(R u93 Z1493 93),(R Z7545 u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2555 113),Z3874⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z6200,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z1730,(R Z2970 u60 60),Z4396⟩,⟨⟨Z1107,(R Z6480 u88 88),Z1107,Z1107⟩,(R u100 Z2069 100),Z3263,Z4827⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5541,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z6868 u108 108) u128 128),Z1359,Z1359⟩,(R u45 Z2334 45),Z3674⟩,⟨⟨(R u1 Z408 1),Z5996,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z7625,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2682 49),Z3980⟩,⟨⟨Z926,Z6255,Z926,Z926⟩,(R u100 Z1857 100),(R u124 Z3026 124),Z4495⟩,⟨⟨(R Z1145 u88 88),Z6534,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2150,Z3375,Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1202 20),Z6596,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2197,Z3530⟩,⟨⟨Z288,Z5657,Z288,Z288⟩,⟨(R u20 Z1415 20),Z7490,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u16 Z2453 16),Z3735⟩,⟨⟨(R Z536 u12 12),Z6070,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z7717 u108 108) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2785,Z4155⟩,⟨⟨(R u20 Z992 20),Z6408,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1947,(R u45 (R u29 Z3115 29) 45),Z4652⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5449,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R Z6664 u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2240 u108 108),Z3575⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5736,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1474 29),(R Z7515 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2514 113),Z3823⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z6146 u116 116),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),Z4343⟩,⟨⟨(R u20 Z1008 20),(R Z6456 u88 88),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u39 Z1987 39),(R Z3207 u128 128),Z4800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5512,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1332,(R Z6811 u108 108),Z1332,Z1332⟩,(R u109 Z2321 109),Z3632⟩,⟨⟨Z372,Z5958,Z372,Z372⟩,⟨(R u93 Z1497 93),Z7559,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2575,Z3878⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z6210 u116 116),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,(R u100 Z1750 100),(R u124 Z2983 124),Z4414⟩,⟨⟨Z1116,(R (R Z6491 u88 88) u128 128),Z1116,Z1116⟩,(R u100 Z2074 100),Z3280,Z4836⟩⟩,⟨⟨⟨Z244,Z5579,Z244,Z244⟩,⟨Z1381,(R Z7083 u88 88),Z1381,Z1381⟩,(R u45 Z2338 45),Z3682⟩,⟨⟨Z459,(R Z6006 u116 116),Z459,Z459⟩,⟨(R u93 Z1529 93),(R (R Z7636 u88 88) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2731,Z4006⟩,⟨⟨(R Z932 u84 84),(R Z6272 u116 116),(R Z932 u84 84),(R Z932 u84 84)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u124 Z3031 124),Z4527⟩,⟨⟨Z1154,Z6540,Z1154,Z1154⟩,Z2157,Z3451,Z4896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5097,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1169,Z6552,Z1169,Z1169⟩,Z2170,Z3458⟩,⟨⟨Z269,Z5601,Z269,Z269⟩,⟨Z1395,(R Z7155 u108 108),Z1395,Z1395⟩,(R u109 Z2361 109),Z3708⟩,⟨⟨(R u76 Z489 76),Z6016,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1534 93),(R (R Z7654 u88 88) u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u120 Z2763 120),Z4023⟩,⟨⟨Z979,Z6351,Z979,Z979⟩,(R u109 Z1906 109),Z3037,Z4536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1209,Z6620,Z1209,Z1209⟩,Z2209,Z3539⟩,⟨⟨Z294,Z5688,Z294,Z294⟩,⟨(R u124 Z1443 124),(R Z7501 u88 88),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3756⟩,⟨⟨(R u76 Z548 76),Z6086,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1583 93),(R Z7747 u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u120 Z2815 120),Z4170⟩,⟨⟨(R u20 Z997 20),Z6420,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1966,(R u109 (R u93 Z3147 93) 109),Z4687⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,Z6678,Z1307,Z1307⟩,(R u45 Z2299 45),Z3593⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z5745,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1486 93),Z7522,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2524 49),Z3854⟩,⟨⟨(R u16 Z682 16),Z6156,(R u16 Z682 16),(R u16 Z682 16)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2928 113),Z4366⟩,⟨⟨(R u93 Z1076 93),(R (R Z6466 u88 88) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u39 Z2003 39) u47 47),(R Z3234 u47 47),Z4813⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5521,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1347,(R (R Z6823 u88 88) u116 116),Z1347,Z1347⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨Z392,Z5978,Z392,Z392⟩,⟨(R u29 Z1502 29),(R Z7575 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2589 49),Z3883⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z6238,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,Z1765,(R u124 Z2988 124),Z4447⟩,⟨⟨Z1121,Z6504,Z1121,Z1121⟩,(R u109 Z2110 109),Z3333,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5122,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,Z6572,Z1193,Z1193⟩,(R Z2184 u108 108),Z3464⟩,⟨⟨Z277,Z5607,Z277,Z277⟩,⟨Z1408,(R Z7227 u88 88),Z1408,Z1408⟩,(R u109 Z2365 109),Z3718⟩,⟨⟨(R u76 Z500 76),Z6046,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1554 29),(R (R Z7674 u88 88) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 Z2772 120),Z4032⟩,⟨⟨(R Z983 u84 84),Z6362,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1930,(R u124 Z3082 124),Z4551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5192,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1218 20),(R Z6636 u108 108),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R Z2215 u47 47),Z3551⟩,⟨⟨Z298,Z5718,Z298,Z298⟩,⟨(R u76 Z1451 76),(R (R Z7505 u88 88) u108 108),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u49 Z2505 49),Z3763⟩,⟨⟨(R u76 Z594 76),Z6120,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1604 u79 79),Z7846,(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u120 Z2822 120),Z4314⟩,⟨⟨(R u20 Z1001 20),Z6432,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1973,Z3169,Z4706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5480,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R Z6794 u88 88),Z1316,Z1316⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨Z356,Z5809,Z356,Z356⟩,⟨(R u93 Z1490 93),(R Z7540 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3866⟩,⟨⟨(R Z720 u80 80),Z6192,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),Z2946,Z4379⟩,⟨⟨Z1095,(R Z6474 u88 88),Z1095,Z1095⟩,(R u39 Z2039 39),(R Z3259 u128 128),Z4821⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5536,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1355,(R Z6833 u116 116),Z1355,Z1355⟩,(R u45 Z2331 45),Z3649⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5986,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1506 29),(R (R Z7612 u108 108) u116 116),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2616 113),Z3887⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6248 u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1817 u103 103),Z3019,Z4467⟩,⟨⟨(R Z1142 u88 88),Z6514,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2133,Z3351,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5141,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),Z6584,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R Z2188 u108 108),Z3510⟩,⟨⟨Z285,Z5646,Z285,Z285⟩,⟨Z1412,(R (R Z7377 u108 108) u116 116),Z1412,Z1412⟩,(R (R Z2433 u79 79) u103 103),Z3726⟩,⟨⟨Z512,Z6062,Z512,Z512⟩,⟨(R u29 Z1564 29),(R (R Z7686 u88 88) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2776 120),Z4146⟩,⟨⟨Z988,Z6386,Z988,Z988⟩,Z1943,(R u124 (R (R Z3102 u108 108) u116 116) 124),Z4615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),(R Z6658 u116 116),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2237 u108 108),Z3568⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z5724,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1470 29),(R Z7510 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),Z3797⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z6130,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R (R Z1653 u80 80) u88 88),(R u120 Z2869 120),Z4327⟩,⟨⟨(R u20 Z1005 20),(R Z6450 u88 88),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u39 Z1981 39),Z3183,Z4753⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,(R Z6805 u128 128),Z1328,Z1328⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨(R u16 Z367 16),Z5862,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1494 93),(R (R Z7546 u108 108) u116 116),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2556 113),Z3875⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z6202,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,(R Z1735 u36 36),(R u124 Z2973 124),Z4401⟩,⟨⟨Z1108,(R Z6482 u88 88),Z1108,Z1108⟩,(R u120 Z2070 120),Z3267,Z4829⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5554,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z6873 u116 116) u128 128),Z1360,Z1360⟩,(R u45 Z2335 45),Z3675⟩,⟨⟨(R Z429 u13 13),Z5998,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1510 29),(R Z7631 u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2708 113),Z3990⟩,⟨⟨Z927,Z6256,Z927,Z927⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u124 Z3028 124),Z4507⟩,⟨⟨Z1146,Z6535,Z1146,Z1146⟩,Z2151,Z3401,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5147,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,(R Z6604 u108 108),Z1203,Z1203⟩,Z2198,Z3531⟩,⟨⟨Z289,Z5658,Z289,Z289⟩,⟨(R u20 Z1418 20),Z7493,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u16 Z2454 16),Z3737⟩,⟨⟨(R u76 Z541 76),(R Z6078 u116 116),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1568 29),(R (R Z7722 u116 116) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2787,Z4156⟩,⟨⟨(R u20 Z993 20),Z6410,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1948,(R u45 (R u29 Z3121 29) 45),Z4655⟩⟩,⟨⟨⟨Z87,Z5455,Z87,Z87⟩,⟨(R u93 Z1287 93),(R Z6668 u116 116),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2243,Z3578⟩,⟨⟨Z329,Z5737,Z329,Z329⟩,⟨(R u29 Z1477 29),(R Z7516 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2517 113),Z3830⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z6148 u116 116),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),Z4347⟩,⟨⟨(R u20 Z1009 20),(R Z6458 u88 88),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u39 Z1989 39),(R Z3208 u128 128),Z4802⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5514,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,(R Z6812 u116 116),Z1333,Z1333⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R u16 Z373 16),Z5962,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u93 Z1498 93),(R Z7565 u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2576 49),Z3879⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z6212 u116 116),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,(R u100 Z1752 100),(R u124 Z2984 124),Z4422⟩,⟨⟨Z1117,Z6495,Z1117,Z1117⟩,(R u120 (R u100 Z2075 100) 120),(R (R Z3285 u56 56) u60 60),Z4837⟩⟩,⟨⟨⟨Z247,Z5580,Z247,Z247⟩,⟨Z1382,Z7096,Z1382,Z1382⟩,(R u45 Z2339 45),Z3684⟩,⟨⟨Z478,(R Z6008 u116 116),Z478,Z478⟩,⟨(R u93 Z1530 93),(R (R Z7637 u88 88) u116 116),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2734,Z4007⟩,⟨⟨(R Z933 u84 84),Z6274,(R Z933 u84 84),(R Z933 u84 84)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u124 Z3032 124),Z4531⟩,⟨⟨Z1155,(R Z6544 u108 108),Z1155,Z1155⟩,Z2158,Z3452,Z4897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5104,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1170,Z6554,Z1170,Z1170⟩,Z2179,Z3460⟩,⟨⟨Z270,Z5602,Z270,Z270⟩,⟨Z1396,Z7165,Z1396,Z1396⟩,(R u109 Z2362 109),Z3710⟩,⟨⟨(R u76 Z496 76),Z6018,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1535 93),(R (R Z7661 u88 88) u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 Z2764 120),Z4027⟩,⟨⟨Z980,Z6352,Z980,Z980⟩,(R Z1920 u103 103),Z3042,Z4546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5178,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1212 20),Z6624,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R Z2210 u47 47),Z3540⟩,⟨⟨Z295,Z5693,Z295,Z295⟩,⟨(R u76 Z1445 76),(R Z7502 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3758⟩,⟨⟨Z558,Z6102,Z558,Z558⟩,⟨(R u93 Z1590 93),Z7789,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2817 120),Z4171⟩,⟨⟨(R u20 Z998 20),(R Z6426 u116 116),(R u20 Z998 20),(R u20 Z998 20)⟩,Z1969,(R u109 (R u93 Z3150 93) 109),Z4691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5463,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1309,Z6680,Z1309,Z1309⟩,(R u45 Z2306 45),Z3594⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z5746,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1487 93),Z7523,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2525 49),Z3855⟩,⟨⟨(R Z696 u13 13),Z6178,(R Z696 u13 13),(R Z696 u13 13)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2934 113),Z4367⟩,⟨⟨(R u93 Z1082 93),(R (R Z6468 u88 88) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2030,(R Z3235 u47 47),Z4814⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z5527,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1348,(R Z6826 u88 88),Z1348,Z1348⟩,(R u109 Z2328 109),Z3642⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5980,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1503 29),(R (R Z7577 u88 88) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2612 113),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1789 u36 36),Z2997,Z4450⟩,⟨⟨Z1127,(R Z6508 u108 108),Z1127,Z1127⟩,(R u109 Z2116 109),Z3335,Z4850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5127,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1195 u88 88),(R Z6578 u116 116),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2185 u108 108),Z3465⟩,⟨⟨Z281,Z5620,Z281,Z281⟩,⟨Z1409,(R (R Z7237 u88 88) u128 128),Z1409,Z1409⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨(R u76 Z501 76),Z6052,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1555 29),(R (R Z7675 u88 88) u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 Z2773 120),Z4043⟩,⟨⟨(R Z984 u84 84),Z6366,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1936,(R (R u124 (R (R Z3099 u108 108) u116 116) 124) u128 128),Z4595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5420,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1225 u56 56),(R Z6644 u108 108),(R Z1225 u56 56),(R Z1225 u56 56)⟩,Z2232,Z3563⟩,⟨⟨Z299,Z5719,Z299,Z299⟩,⟨(R u124 Z1452 124),(R (R Z7506 u88 88) u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2506 113),Z3773⟩,⟨⟨(R u76 Z599 76),(R Z6122 u88 88),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1606,Z2828,Z4316⟩,⟨⟨(R u20 Z1002 20),Z6434,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1974,Z3179,Z4707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1317,Z6798,Z1317,Z1317⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨(R u16 Z362 16),Z5810,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1491 93),Z7542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2553 113),Z3868⟩,⟨⟨(R Z721 u80 80),Z6196,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1712,Z2965,Z4388⟩,⟨⟨Z1096,(R Z6476 u88 88),Z1096,Z1096⟩,Z2045,(R Z3260 u128 128),Z4824⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5537,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1356,(R Z6838 u128 128),Z1356,Z1356⟩,(R u45 Z2332 45),Z3671⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5988,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),(R (R Z7617 u108 108) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2617 113),Z3888⟩,⟨⟨Z883,Z6250,Z883,Z883⟩,(R u100 Z1848 100),(R Z3020 u60 60),Z4470⟩,⟨⟨(R Z1143 u88 88),Z6516,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2138,Z3352,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),Z6588,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2189,Z3527⟩,⟨⟨Z286,Z5654,Z286,Z286⟩,⟨Z1413,Z7390,Z1413,Z1413⟩,Z2435,Z3729⟩,⟨⟨(R u15 Z530 15),Z6066,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7706 u116 116),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2777,Z4147⟩,⟨⟨(R u20 Z990 20),(R Z6402 u88 88),(R u20 Z990 20),(R u20 Z990 20)⟩,Z1945,(R (R u124 (R (R Z3103 u108 108) u116 116) 124) u128 128),Z4619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5438,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),(R Z6660 u116 116),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2238 u108 108),Z3572⟩,⟨⟨(R u39 Z310 39),Z5732,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1472 29),(R (R Z7511 u88 88) u128 128),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2512 113),Z3799⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z6131,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,(R (R Z1655 u80 80) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),Z4334⟩,⟨⟨(R u20 Z1006 20),(R Z6452 u88 88),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u39 Z1983 39),(R Z3205 u128 128),Z4757⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5509,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R Z6806 u88 88),Z1329,Z1329⟩,(R u109 Z2319 109),Z3619⟩,⟨⟨(R u16 Z368 16),Z5868,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1495 93),(R (R Z7551 u108 108) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2557 113),Z3876⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z6204,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,(R Z1736 u36 36),(R u124 Z2975 124),Z4402⟩,⟨⟨Z1111,(R Z6484 u88 88),Z1111,Z1111⟩,(R u120 Z2072 120),Z3268,Z4831⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5567,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z6876,Z1370,Z1370⟩,(R u45 Z2336 45),Z3677⟩,⟨⟨(R u65 Z440 65),(R Z6002 u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1527 93),(R Z7633 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2713 113),Z3991⟩,⟨⟨(R Z930 u84 84),Z6264,(R Z930 u84 84),(R Z930 u84 84)⟩,(R (R u100 Z1867 100) u116 116),(R u124 Z3029 124),Z4519⟩,⟨⟨(R Z1147 u88 88),Z6536,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2152,Z3413,Z4887⟩⟩⟩,⟨⟨⟨⟨Z35,Z5158,Z35,Z35⟩,⟨Z1204,(R Z6606 u116 116),Z1204,Z1204⟩,Z2199,Z3533⟩,⟨⟨Z290,Z5661,Z290,Z290⟩,⟨(R u20 Z1424 20),(R Z7494 u108 108),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u16 Z2455 16),Z3738⟩,⟨⟨(R u76 Z542 76),(R Z6080 u116 116),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z7725,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2805,Z4163⟩,⟨⟨(R u20 Z994 20),Z6412,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1949,(R u45 (R u29 Z3124 29) 45),Z4667⟩⟩,⟨⟨⟨Z88,Z5457,Z88,Z88⟩,⟨(R u93 Z1292 93),(R (R Z6672 u116 116) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3585⟩,⟨⟨Z332,Z5738,Z332,Z332⟩,⟨(R u29 (R Z1483 u13 13) 29),Z7518,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2519 113),Z3843⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6150,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u49 (R u1 Z1669 1) 49),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),Z4350⟩,⟨⟨(R u20 Z1011 20),(R Z6460 u88 88),(R u20 Z1011 20),(R u20 Z1011 20)⟩,(R u39 Z1996 39),Z3209,Z4804⟩⟩,⟨⟨⟨Z139,Z5516,Z139,Z139⟩,⟨Z1335,(R Z6817 u128 128),Z1335,Z1335⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨Z380,Z5966,Z380,Z380⟩,⟨(R u93 Z1499 93),(R Z7567 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2577 49),Z3880⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z6214,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,(R u100 Z1753 100),(R u124 Z2985 124),Z4426⟩,⟨⟨Z1118,Z6496,Z1118,Z1118⟩,(R u120 Z2076 120),Z3324,Z4838⟩⟩,⟨⟨⟨Z261,Z5587,Z261,Z261⟩,⟨Z1383,Z7126,Z1383,Z1383⟩,(R u109 Z2358 109),Z3686⟩,⟨⟨(R Z480 u12 12),Z6010,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1531 93),(R Z7640 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2754,Z4008⟩,⟨⟨Z934,Z6284,Z934,Z934⟩,Z1871,(R u124 Z3033 124),Z4533⟩,⟨⟨Z1158,(R Z6546 u116 116),Z1158,Z1158⟩,Z2159,Z3454,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5110,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1172,Z6560,Z1172,Z1172⟩,Z2182,Z3462⟩,⟨⟨Z275,Z5603,Z275,Z275⟩,⟨Z1406,(R Z7203 u88 88),Z1406,Z1406⟩,(R u109 Z2363 109),Z3712⟩,⟨⟨(R u76 Z497 76),Z6022,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1536 93),(R (R (R Z7667 u88 88) u108 108) u116 116),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2769,Z4030⟩,⟨⟨Z981,(R Z6354 u88 88),Z981,Z981⟩,Z1924,Z3044,Z4547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5185,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1213 20),(R (R Z6632 u108 108) u116 116),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R Z2211 u47 47),Z3542⟩,⟨⟨Z296,Z5700,Z296,Z296⟩,⟨(R u124 Z1446 124),(R Z7503 u88 88),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2492 49),Z3759⟩,⟨⟨(R Z564 u79 79),Z6114,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1592 93),(R Z7825 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2818 120),Z4183⟩,⟨⟨(R u20 Z999 20),(R Z6428 u116 116),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1971,(R u109 (R u93 Z3151 93) 109),Z4702⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5474,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1310,Z6682,Z1310,Z1310⟩,(R (R u45 (R Z2312 u13 13) 45) u47 47),Z3595⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5752,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1488 93),Z7531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2526 49),Z3856⟩,⟨⟨(R Z718 u80 80),(R Z6186 u88 88),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2939 113),Z4370⟩,⟨⟨(R u93 Z1083 93),(R (R Z6470 u88 88) u116 116),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u39 Z2032 39),(R Z3237 u47 47),Z4815⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5533,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1353,(R (R Z6828 u88 88) u128 128),Z1353,Z1353⟩,Z2329,Z3644⟩,⟨⟨(R Z401 u80 80),(R Z5982 u88 88),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1504 29),(R Z7582 u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6244,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u100 Z1799 100),Z2999,Z4451⟩,⟨⟨Z1131,(R Z6510 u116 116),Z1131,Z1131⟩,(R u109 Z2121 109),Z3337,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5133,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1196 u88 88),(R Z6580 u116 116),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R Z2186 u108 108),Z3467⟩,⟨⟨Z282,Z5638,Z282,Z282⟩,⟨Z1410,(R Z7308 u88 88),Z1410,Z1410⟩,(R u109 Z2411 109),Z3722⟩,⟨⟨Z502,(R Z6054 u88 88),Z502,Z502⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R (R Z7677 u88 88) u116 116) u128 128),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u120 Z2774 120),Z4047⟩,⟨⟨(R Z985 u84 84),(R Z6378 u116 116),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1937,(R (R u124 (R Z3100 u116 116) 124) u128 128),Z4599⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,(R Z6654 u116 116),Z1254,Z1254⟩,Z2235,Z3564⟩,⟨⟨Z300,Z5720,Z300,Z300⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z7508 u88 88),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u113 Z2507 113),Z3793⟩,⟨⟨(R u76 Z605 76),(R Z6124 u88 88),(R u76 Z605 76),(R u76 Z605 76)⟩,(R u16 Z1625 16),Z2831,Z4319⟩,⟨⟨(R u20 Z1003 20),Z6436,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1975,Z3181,Z4730⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5494,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,(R Z6799 u108 108),Z1321,Z1321⟩,(R u109 Z2316 109),Z3615⟩,⟨⟨(R u16 Z364 16),Z5846,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1492 93),Z7544,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2554 113),Z3873⟩,⟨⟨Z722,Z6198,Z722,Z722⟩,Z1729,(R Z2967 u60 60),Z4394⟩,⟨⟨Z1099,(R Z6478 u88 88),Z1099,Z1099⟩,(R u120 (R u100 Z2068 100) 120),(R Z3261 u128 128),Z4826⟩⟩,⟨⟨⟨Z194,Z5540,Z194,Z194⟩,⟨Z1357,(R (R Z6863 u108 108) u116 116),Z1357,Z1357⟩,(R u45 Z2333 45),Z3672⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5990,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1508 29),(R (R Z7622 u116 116) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3978⟩,⟨⟨(R u20 Z894 20),Z6252,(R u20 Z894 20),(R u20 Z894 20)⟩,(R u100 Z1851 100),(R Z3023 u60 60),Z4494⟩,⟨⟨(R Z1144 u88 88),Z6524,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2144,Z3359,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5143,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,Z6592,Z1200,Z1200⟩,Z2191,Z3528⟩,⟨⟨Z287,Z5656,Z287,Z287⟩,⟨Z1414,(R Z7489 u88 88),Z1414,Z1414⟩,(R u16 Z2451 16),Z3733⟩,⟨⟨(R u15 Z531 15),Z6068,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1566 29),(R (R Z7712 u108 108) u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2778,Z4148⟩,⟨⟨(R u20 Z991 20),(R Z6404 u88 88),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1946,(R (R u124 (R (R Z3104 u108 108) u116 116) 124) u128 128),Z4651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R Z6662 u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2239 u108 108),Z3574⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z5733,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 Z1473 29),Z7514,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2513 113),Z3817⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z6136,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u120 (R (R Z2889 u88 88) u116 116) 120),Z4336⟩,⟨⟨(R u20 Z1007 20),(R Z6454 u88 88),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u39 Z1984 39),(R Z3206 u128 128),Z4763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5510,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,Z6807,Z1330,Z1330⟩,(R u109 Z2320 109),Z3620⟩,⟨⟨Z369,Z5954,Z369,Z369⟩,⟨(R u93 Z1496 93),(R (R Z7556 u116 116) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),Z3877⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z6208 u108 108),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,(R u100 Z1749 100),(R u124 Z2976 124),Z4403⟩,⟨⟨Z1114,(R Z6486 u88 88),Z1114,Z1114⟩,(R u120 (R u100 Z2073 100) 120),Z3274,Z4833⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5572,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,(R Z6947 u88 88),Z1374,Z1374⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨Z455,(R Z6004 u108 108),Z455,Z455⟩,⟨(R u93 Z1528 93),(R Z7635 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2714 113),Z3999⟩,⟨⟨(R Z931 u84 84),(R Z6270 u116 116),(R Z931 u84 84),(R Z931 u84 84)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u124 Z3030 124),Z4520⟩,⟨⟨Z1148,Z6538,Z1148,Z1148⟩,Z2156,Z3422,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5160,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1206 20),(R Z6608 u116 116),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2204,Z3536⟩,⟨⟨Z291,Z5662,Z291,Z291⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z7495 u116 116),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,(R Z2456 u47 47),Z3739⟩,⟨⟨(R u76 Z546 76),Z6082,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1580 93),(R Z7734 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u39 Z2806 39),Z4164⟩,⟨⟨(R u20 Z995 20),Z6416,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1950,(R u45 (R u29 Z3125 29) 45),Z4671⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),Z6674,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R (R Z2267 u12 12) u36 36) u60 60),Z3589⟩,⟨⟨(R Z347 u79 79),Z5741,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1484 93),Z7520,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2521 113),Z3848⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2895 49),Z4351⟩,⟨⟨(R u29 Z1044 29),(R Z6462 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u39 Z1999 39) u47 47),Z3211,Z4808⟩⟩,⟨⟨⟨Z141,Z5519,Z141,Z141⟩,⟨Z1343,(R Z6818 u88 88),Z1343,Z1343⟩,(R u109 Z2324 109),Z3637⟩,⟨⟨Z383,Z5974,Z383,Z383⟩,⟨Z1500,(R (R Z7571 u88 88) u108 108),Z1500,Z1500⟩,(R u49 Z2578 49),Z3881⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z6218,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,Z1755,(R u124 Z2986 124),Z4427⟩,⟨⟨Z1119,Z6500,Z1119,Z1119⟩,Z2083,Z3325,Z4844⟩⟩,⟨⟨⟨Z263,Z5593,Z263,Z263⟩,⟨Z1386,(R Z7145 u108 108),Z1386,Z1386⟩,(R u109 Z2359 109),Z3688⟩,⟨⟨(R u76 Z486 76),Z6012,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1532 93),(R (R Z7642 u88 88) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2757 u56 56),Z4015⟩,⟨⟨Z936,Z6288,Z936,Z936⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z3034 124),Z4534⟩,⟨⟨Z1161,(R Z6548 u116 116),Z1161,Z1161⟩,Z2161,Z3455,Z5091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19523 ok19523)
