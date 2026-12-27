import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s26555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771571191836) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 112160387203096) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906611405) (lf 1130531059751780372) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 828752497295687716) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479126669) (lf 11543273516) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 105563719991326) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254295) (lf 891809493645049904) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 9445669815625443835960) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650343447) (lf 10470162460) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 117659421818926) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 1071986464089030764) (lf 14832804045) (lf 14832804045)) (lf 3293453)) (node (node (lf 999886538786652302) (lf 1008923973939626070) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543153) (lf 131955086458956) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 7305649324896429572116) (lf 16443547813) (lf 16443547813)) (lf 3375437))) (node (node (node (lf 2483200005) (lf 131952335257712) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 6641602571436743295004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 1130531059885998102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 70926084153393) (lf 8560226089090658467876) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 96217938927759) (lf 12214362166) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 139648580960286) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 1130512370469748792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 1108015258624950360) (lf 2056315) (lf 2056315))) (node (node (lf 118207768879239) (lf 900814493138354220) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 1153059509825962102) (lf 2089183) (lf 2089183)) (lf 3227941)) (node (node (lf 417827) (lf 8855139800492854706200) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1130494775330652172) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 6493992586751244533782) (lf 16577847527) (lf 16577847527)) (lf 3277145))) (node (node (node (lf 13355901063) (lf 1080953530968047640) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 7896071240443822080028) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 1130512369127571492) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 8781713118765142343716) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879456909) (lf 14227767363) (lf 11879456909) (lf 11879456909)) (node (lf 65424767508519) (lf 7527172396562072010796) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691792317210304249880) (lf 1062958374113345606) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2105473)) (node (node (lf 48929945346069) (lf 918833289694380084) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 9445480640251838119948) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 10846928735012479320070) (lf 6715398552731947221016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575462789254) (lf 1130537656284774412) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974505) (lf 9076590800270807924758) (lf 1974505) (lf 1974505)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 783715955963707422) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667154988) (lf 94568603549726) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14430134419) (lf 1130504672680280102) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 9002839867066505691184) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 900803498022076440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 8855256906177794457646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1153059507275825232) (lf 1728715) (lf 1728715)) (lf 3187075)) (node (node (lf 1302683) (lf 1008911879311720512) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 8855401031261475225664) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 8560027918612425900046) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 1515685) (lf 7896026202248525037592) (lf 1515685) (lf 1515685)) (node (lf 15772262603) (lf 137998239465486) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 8707610890496253411364) (lf 132507057627309) (lf 132507057627309)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 94567664214060) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 8855401009271242670104) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730827) (lf 1130538756333289492) (lf 16040730827) (lf 16040730827)) (node (lf 1974385) (lf 9002839860469435924516) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 1080959579020197934) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 92487031301390908245950482) (lf 109961766567966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 96767425839152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249001705) (lf 9445804923614265196600) (lf 17249001705) (lf 17249001705))) (node (node (lf 84022336846697872777953286) (lf 819742003264143390) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526425) (lf 7896026217641687826484) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 1108015261108060268) (lf 8523620447) (lf 8523620447)) (lf 3293455)) (node (node (lf 2080612377) (lf 16107307120) (lf 2080612377) (lf 2080612377)) (node (lf 96718788228421268288241712) (lf 123159530176596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 8707601874500905631764) (lf 7986815079) (lf 7986815079)) (lf 3539277))) (node (node (node (lf 4764852231) (lf 139647641436227) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 94568469331996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1130537656955863062) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 9076734923155465437220) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671480971) (lf 1080969474624847936) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460757) (lf 8855220876281263800364) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603593) (lf 1130533261190987832) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 9076870070726705397868) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 11543904300) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 7527136373262611120182) (lf 1466539) (lf 1466539)) (node (lf 70925010280529) (lf 6125057699778824273932) (lf 70925010280529) (lf 70925010280529)) (lf 3211559)) (node (node (lf 1466531) (lf 6715326495137909162008) (lf 1466531) (lf 1466531)) (node (lf 15302492360) (lf 891797947766325260) (lf 15302492360) (lf 15302492360)) (node (lf 16577781927) (lf 738672808166719510) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 13490069639) (lf 711654507528044572) (lf 13490069639) (lf 13490069639)) (node (lf 8781505959783715651750) (lf 9371810766343270563868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 1044925283906158628) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443662547) (lf 9445831934216913190948) (lf 16443662547) (lf 16443662547))) (node (node (lf 936845489248256140) (lf 15033172035) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93694038668630720082395158) (lf 109962706092076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 679963) (lf 1130538759688732742) (lf 679963) (lf 679963)) (lf 70926084087873)) (node (node (lf 3825410069) (lf 12080775220) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1152998479011446796) (lf 827427) (lf 827427)) (lf 3195187)) (node (node (lf 12282355879) (lf 8264925054926368129048) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 698140415144149006) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 9445624760937472376854) (lf 16040943819) (lf 16040943819)) (lf 3285391))) (node (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 8264952079822667284510) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230546) (lf 137999850078246) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975162423) (lf 9076689893756261417008) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99516339626131) (lf 1080947483117223960) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405154423445291032) (lf 7822284274044454305838) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1663131) (lf 138004547862616) (lf 1663131) (lf 1663131)) (lf 3260675)) (node (node (lf 1946329101) (lf 918844284810657864) (lf 1946329101) (lf 1946329101)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 9445471634152094990350) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 1908913) (lf 7379562404179991855128) (lf 1908913) (lf 1908913)) (node (lf 1679437) (lf 1071941932995690510) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 6789194542823244169252) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 100066498052150) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 131951596797976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681671) (lf 1130494776001740822) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913489) (lf 891802892078989348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 25840603750411) (lf 900818892459933748) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 8855392005370522796062) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1062946279485440048) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 1153030364848652358) (lf 17248985273) (lf 17248985273))) (node (node (lf 84023517546408279848181766) (lf 963857191340261406) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499763) (lf 7527136372163099492404) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 1153051255569866860) (lf 8523603999) (lf 8523603999)) (lf 3277079)) (node (node (lf 6509813785) (lf 6420169582758764707864) (lf 6509813785) (lf 6509813785)) (node (lf 869299194305118384) (lf 139653010145376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 6789194534027151147028) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 9666409167489918418951) (lf 783715955561054232) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 61026184060967) (lf 95667980976156) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 747687708499165220) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1071946878650351652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11745222791) (lf 1144019866924638272) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 8855247897879028072492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 1153022670079524920) (lf 48934106505241) (lf 48934106505241)) (lf 115457138711704186634616894)) (node (node (lf 6715326495144419672198) (lf 954858788178526254) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 7896107283534492270646) (lf 2056363) (lf 2056363)) (node (lf 106390194929471084095537232) (lf 7674584201973245181964) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326247)) (node (node (lf 10773348927599370608674) (lf 8264852997332330070040) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504451858498) (lf 85221547114508) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1621357445551800420) (lf 9002749780780306956310) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3408225))) (node (node (node (lf 1253521) (lf 864776894858919964) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 1071946881670430756) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 9445561719338782097446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 9371909854331165917228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1130531063778312272) (lf 1810643) (lf 1810643)) (lf 141304358904001)) (node (node (lf 10268893333) (lf 954863186225037366) (lf 10268893333) (lf 10268893333)) (node (lf 4362592311) (lf 7896125303430559924288) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 6051198666989325418510) (lf 1892581) (lf 1892581)) (lf 3473719)) (node (node (lf 100617059360903) (lf 6715425574329711493144) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646791) (lf 747682759824424974) (lf 1646791) (lf 1646791)) (node (lf 62129722712109) (lf 9076861016248450646038) (lf 62129722712109) (lf 62129722712109)) (lf 3482023))) (node (node (node (lf 9887797112474035109892) (lf 10603749406) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953460909) (lf 7527091324072197799966) (lf 12953460909) (lf 12953460909)) (node (lf 134704470319253) (lf 1130533259983028262) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1107982273275953200) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136316053) (lf 774704907478728732) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 105564793733166) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 140747891277912) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 1080973871396290632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 8265105225299742343240) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 1152999578523074574) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 3154485291) (lf 8855301930079440338968) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1130485979774369812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995246) (lf 8560081973902582349860) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 109962102702152) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 7084261378811794538524) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040648847) (lf 1130512368188047382) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695729) (lf 9002902910864219226148) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365067) (lf 864791188510081078) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130537658700693552) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134904) (lf 1062963868517204048) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 87421443301511) (lf 1144001176435408926) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 7822320306140008218676) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 1153059509289091182) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 6510092317) (lf 7379400274593406222360) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231119024) (lf 1130484879725854732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040927463) (lf 9445669795834234535956) (lf 16040927463) (lf 16040927463)) (lf 3408215))) (node (node (node (lf 1630343) (lf 900803493189935128) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1130504672546062372) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314385) (lf 8781695104366632828964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 97316511015053) (lf 954875276826345539) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 108862053744710) (lf 53332287234073) (lf 53332287234073)) (lf 141304358887615)) (node (node (lf 7896026205551489900678) (lf 11678122030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575925) (lf 9371846809433940754486) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 8781388846397831544844) (lf 140752589668572) (lf 140752589668572)) (lf 3506477)) (node (node (lf 15369412773) (lf 7379472332187444281368) (lf 15369412773) (lf 15369412773)) (node (lf 14430052551) (lf 1062934733606715404) (lf 14430052551) (lf 14430052551)) (node (lf 1621357445551784008) (lf 6789194535126662774806) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3178857))) (node (node (node (lf 109961364504710) (lf 10940022812) (lf 109961364504710) (lf 109961364504710)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 1153011674963247140) (lf 5839167571) (lf 5839167571)) (node (lf 1675403389523623988) (lf 9076861025044543668262) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7748434236364146507923) (lf 783709907710230552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7379517380278345973806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1130534362313244752) (lf 1827027) (lf 1827027)) (lf 17248821441)) (node (node (lf 101165338640532) (lf 900825488254632000) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 6789140487533087719438) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 15637815463) (lf 8264952076524132401176) (lf 15637815463) (lf 15637815463)) (node (lf 1712329) (lf 1130504671069667342) (lf 1712329) (lf 1712329)) (node (lf 132507057873069) (lf 7305658340891777351716) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))) (node (node (node (lf 112709673787531) (lf 900814494413422636) (lf 112709673787531) (lf 112709673787531)) (node (lf 132504104607917) (lf 7527136360068471586846) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 1130538757541249062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 9445804919216218685488) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813074) (lf 900805697045331996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526455) (lf 109962840309806) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1130534363923857512) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 2080563215) (lf 1008922874427998292) (lf 2080563215) (lf 2080563215)) (node (lf 9371810785588483047582) (lf 139651399532616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 6493929535256949604372) (lf 16443613413) (lf 16443613413)) (lf 3260743)) (node (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 13758980237) (lf 1130504671472320532) (lf 13758980237) (lf 13758980237)) (node (lf 16175194287) (lf 9076590807967389319204) (lf 16175194287) (lf 16175194287)) (lf 83572547674136))))) (node (node (node (node (node (lf 90117) (lf 89620802043934) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 8855392002071987912728) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1130533258775068692) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452463) (lf 8560118002699601379364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552868493) (lf 864786796906020910) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 7896107270340352737310) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 1130512369932877872) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001717) (lf 1153022668267257912) (lf 17249001717) (lf 17249001717))) (node (node (lf 47830836387863) (lf 1144000076923781148) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 1130534364192292972) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 999903581552459926) (lf 14362476630) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862534705) (lf 139651667968076) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876133) (lf 7674584206371291693076) (lf 1876133) (lf 1876133)) (lf 3391821))) (node (node (node (lf 1105927) (lf 131951059927107) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 7084324429206577840156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 1062934734277804054) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129454063665) (lf 8707800041680603316260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671497359) (lf 900825489529700416) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 7084333445201925619756) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 1130517868027969592) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 1153051255569743960) (lf 1040507) (lf 1040507))) (node (node (lf 118209782161559) (lf 954857688666898476) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 112162266251316) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 9445372553860781031436) (lf 1826975) (lf 1826975)) (lf 3260709)) (node (node (lf 1351843) (lf 85772107743256) (lf 1351843) (lf 1351843)) (node (lf 14295867593) (lf 792718755963994124) (lf 14295867593) (lf 14295867593)) (node (lf 16040911047) (lf 6789140491931134230550) (lf 16040911047) (lf 16040911047)) (lf 3293529))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 8265006121918684200988) (lf 131404458746023) (lf 131404458746023)) (node (lf 16175079633) (lf 936838892849070116) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 9003074047650059616292) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940557) (lf 14362001475) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508503) (lf 7896107278036934131756) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1130533262130511942) (lf 778333) (lf 778333)) (lf 70927023743073)) (node (node (lf 3825410071) (lf 954862086713409588) (lf 3825410071) (lf 3825410071)) (node (lf 12953559221) (lf 131953610063926) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 9445525676248111906828) (lf 876645) (lf 876645)) (lf 3211569)) (node (node (lf 10847144912193109418018) (lf 7084333434206809341976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 1130538755796418572) (lf 1646665) (lf 1646665)) (node (lf 1908937) (lf 828744800714293270) (lf 1908937) (lf 1908937)) (lf 3342697))) (node (node (node (lf 11476787339) (lf 810734798842003486) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 7895990176750040891422) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639890) (lf 1130512369261789222) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443416757) (lf 9076626843361478115376) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657363) (lf 918817896531591192) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 100067235512366) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 127553751547992) (lf 2056403) (lf 2056403)) (lf 3195139)) (node (node (lf 1269907) (lf 1080969473349779520) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 117660629778496) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 8781388847497343172622) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 1908901) (lf 8264961083723387158552) (lf 1908901) (lf 1908901)) (node (lf 13758980235) (lf 1044920335231418382) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9002758795676143108132) (lf 130307497500845) (lf 130307497500845)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 95668451541038) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040730823) (lf 1153059503249293332) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 9076626836764408348708) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828891648401546) (lf 11678277678) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282405043) (lf 7896125284738862252062) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 138000521166896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17249001657) (lf 9445831945212029468728) (lf 17249001657) (lf 17249001657))) (node (node (lf 84023517438318590189256710) (lf 864777999537930270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1581241) (lf 8264961099116549947444) (lf 1581241) (lf 1581241)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079)) (lf 3195157)) (node (node (lf 4362330141) (lf 17046831230) (lf 4362330141) (lf 4362330141)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 8781388850795878055956) (lf 7047274567) (lf 7047274567)) (lf 3178833))) (node (node (node (lf 2617434119) (lf 734172511369134104) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1130538756467507222) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 9445669804630327558180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 1080969471201927232) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1130534360702631992) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 9445804952201567518828) (lf 2089087) (lf 2089087))) (node (node (lf 100615985488007) (lf 819750799357165614) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 7896071254737473241142) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 6493992581253686394892) (lf 6510288977) (lf 6510288977)) (lf 3227943)) (node (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 1130512367516958732) (lf 15302557896) (lf 15302557896)) (node (lf 15503777959) (lf 8560027923010472411158) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 1253511) (lf 774708756574732316) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651726) (lf 8265042150715703230492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1130531060825522212) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 6789194543922755797030) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855355984270085161004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007691) (lf 1153030366660919366) (lf 1007691) (lf 1007691)) (lf 17249067249)) (node (node (lf 5972893717) (lf 864791193677463606) (lf 5972893717) (lf 5972893717)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 876647) (lf 9076861010750892507148) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 11745419399) (lf 8855220865286147522584) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 1130485979371716622) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 936831191771381782) (lf 16040943787) (lf 16040943787)) (lf 3342703))) (node (node (node (lf 24740957888523) (lf 900806791725080606) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686383) (lf 8855247890182446678046) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731860) (lf 1044926383417786406) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826975031351) (lf 9445624775231123537968) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108525670547) (lf 10201727000) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937331224) (lf 7896071250339426730030) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956932425629850) (lf 138004682096728) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3285391)) (node (node (lf 85837127663780156267462668) (lf 954873081829687368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 9372026958916594040896) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 9445480641351349747726) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 1908921) (lf 7822284261949826400280) (lf 1908921) (lf 1908921)) (node (lf 59928820162573) (lf 1130534357884059662) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 7305703376888051138596) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 100065222352950) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 9372026936926361485336) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624729743) (lf 792718756635082774) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913457) (lf 8560181053094384680996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1215988393071165446) (lf 12080930868) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 1130533260654116912) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443580601) (lf 9076861042636729712710) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301523) (lf 1008893187614048286) (lf 87421443301523) (lf 87421443301523)) (node (lf 516123) (lf 8265006135112823734324) (lf 516123) (lf 516123)) (node (lf 15101321431) (lf 1153059509154873452) (lf 15101321431) (lf 15101321431)) (lf 3293463)) (node (node (lf 6510092319) (lf 6641530511643681980440) (lf 6510092319) (lf 6510092319)) (node (lf 9445602264933595545776) (lf 139654083887216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986798663) (lf 792714904183635988) (lf 7986798663) (lf 7986798663)) (lf 3391829))) (node (node (node (lf 1171591) (lf 783709902542848024) (lf 1171591) (lf 1171591)) (node (lf 61026184060943) (lf 7084360458003596869660) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271052884082760) (lf 1130494776941264932) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363505) (lf 1107975676206186532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11745353871) (lf 1080973872671359048) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 1153059505665212472) (lf 53332287332425) (lf 53332287332425)) (lf 115457138711704186097745982)) (node (node (lf 7895918115861830975622) (lf 963865987433283630) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056347) (lf 8265042165009354391606) (lf 2056347) (lf 2056347)) (node (lf 141302345474257) (lf 738667310608580620) (lf 141302345474257) (lf 141302345474257)) (lf 3375405)) (node (node (lf 10773348923200854310916) (lf 8855148807692109463576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 137998105247756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040712) (lf 9076536757075279380502) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490145))) (node (node (node (lf 13490135185) (lf 900809546141335580) (lf 13490135185) (lf 13490135185)) (node (lf 35737416622125) (lf 117658213859356) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353681) (lf 1130534359360454692) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 9445624769733565399078) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 702645114417414168) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 123156845821996) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1062963871671484496) (lf 1810635) (lf 1810635)) (lf 141304358772929)) (node (node (lf 101715094462613) (lf 963870385479794742) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 112163071557696) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 6051207674188580175886) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 1130494775464869902) (lf 14027399367) (lf 14027399367)) (node (lf 62129722466349) (lf 9445795897723312766998) (lf 62129722466349) (lf 62129722466349)) (lf 3195253))) (node (node (node (lf 9887797121270128132100) (lf 783720904101576748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 8264961087021922041886) (lf 11879686289) (lf 11879686289)) (node (lf 16443482325) (lf 1071947981182058534) (lf 16443482325) (lf 16443482325)) (node (lf 16577880247) (lf 1153018270220746800) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136348821) (lf 783712106733486108) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9371810776238875213870) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 140754333728856) (lf 6510321693) (lf 6510321693)) (lf 3482023)) (node (node (lf 990895282651873420) (lf 13422952520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 8855446071655795523656) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 14027432139) (lf 1130493676355878932) (lf 14027432139) (lf 14027432139)) (node (lf 16175194347) (lf 8707655926492527198244) (lf 16175194347) (lf 16175194347)) (lf 3506559)))) (node (node (node (node (lf 89070240874630) (lf 109960827043907) (lf 89070240874630) (lf 89070240874630)) (node (lf 130304812916909) (lf 7379409283991684235292) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040845455) (lf 1130517865746268182) (lf 16040845455) (lf 16040845455)) (node (lf 70926084186193) (lf 9076689887159191650340) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 9731956875) (lf 900819991971561526) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 123155906297886) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951430) (lf 1130538758212337712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 1153035862406791248) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100615985504407) (lf 783720902826508332) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1130538762775740532) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 6510092313) (lf 7822122132363240767512) (lf 6510092313) (lf 6510092313)) (node (lf 1153027620096901296) (lf 738675560435449868) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577798375) (lf 9076861015148939018260) (lf 16577798375) (lf 16577798375)) (lf 3424599))) (node (node (node (lf 10134610055) (lf 900809545872900120) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 7379562406379015110684) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 891802890870751259) (lf 16174948557) (lf 16174948557)) (node (lf 141303419117745) (lf 9003056033251550101540) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456911) (lf 13691543628) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796951) (lf 7896071249239915102252) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691792317210438565912) (lf 138001997561926) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 9445881521099734106334)) (node (node (lf 7896026205551422750854) (lf 819754097892048948) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942032) (lf 9002749775282748817420) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522861)) (node (node (lf 1026919682631049378) (lf 7895981166252251250712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 1130533258238197772) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908967) (lf 7305703369191469744150) (lf 1908967) (lf 1908967)) (lf 3211625))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430828) (lf 139648446742556) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 1153059504323035172) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 9445795906519405789222) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 810731505474502680) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7822239238048180518958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 1130537660848177232) (lf 1827019) (lf 1827019)) (lf 141303419248833)) (node (node (lf 237595) (lf 918839886764146752) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 8855392024062220468288) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 7305649321597894688782) (lf 1990887) (lf 1990887)) (lf 3309881)) (node (node (lf 1515687) (lf 8855247886883911794712) (lf 1515687) (lf 1515687)) (node (lf 1908937) (lf 1130512367651176462) (lf 1908937) (lf 1908937)) (node (lf 130307900154029) (lf 7674593222366639472676) (lf 130307900154029) (lf 130307900154029)) (lf 3277175))) (node (node (node (lf 95118293049483) (lf 918828892922937388) (lf 95118293049483) (lf 95118293049483)) (node (lf 132503030833297) (lf 7896071241543333707806) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1153012774474874918) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9445831940813982957616) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087519248530) (lf 954848892573876252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515703) (lf 7896161322331974303790) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 86441664369572064459407374) (lf 1080980468466057300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 6125057704176870785044) (lf 1941733) (lf 1941733)) (lf 3293511)) (node (node (lf 15772016811) (lf 8855337958876459368472) (lf 15772016811) (lf 15772016811)) (node (lf 14832771277) (lf 1130512368053829652) (lf 14832771277) (lf 14832771277)) (node (lf 17114718443) (lf 9445525689442251440164) (lf 17114718443) (lf 17114718443)) (lf 89620399390744))))) (node (node (node (node (node (lf 155653) (lf 86871082819614) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 116558433779736) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 1130534358286712852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 8707691955289546227748) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 900815593925050414) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 8265042151815214858270) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 936845489918836784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896681) (lf 9076861034940148318264) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447000599) (lf 774706006990356510) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 139649654702126) (lf 1515701) (lf 1515701)) (node (lf 14832738461) (lf 1130537662727225452) (lf 14832738461) (lf 14832738461)) (lf 3244303)) (node (node (lf 999903581552459918) (lf 1080987065535823968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575993) (lf 8265105231896812109908) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 738671708655091732) (lf 1892455) (lf 1892455)) (lf 3440973))) (node (node (node (lf 1543626759) (lf 1335440) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 7895981168451274506268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 1130533258909286422) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 70926083956785) (lf 8781587017975575740452) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 11745239183) (lf 963875879145463872) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 7822203208151649861676) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 138001058037816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153055653616320600) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 963864887921655852) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 6051198665889813790732) (lf 17114587295) (lf 17114587295)) (lf 3309861)) (node (node (lf 1368227) (lf 9371648634557661675544) (lf 1368227) (lf 1368227)) (node (lf 125358554317000) (lf 1130500272888872972) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040911015) (lf 7305649325995941199894) (lf 16040911015) (lf 16040911015)) (lf 3342681))) (node (node (node (lf 10268844167) (lf 10201096216) (lf 10268844167) (lf 10268844167)) (node (lf 131403384938639) (lf 8855301932278463594524) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 1130517866685792292) (lf 15101206673) (lf 15101206673)) (node (lf 7986896947) (lf 9076861023945032040484) (lf 7986896947) (lf 7986896947))) (node (node (lf 114910844559501) (lf 1080987066810892384) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 8265042159511796252716) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 1130534361642156102) (lf 778315) (lf 778315)) (lf 70927023743041)) (node (node (lf 5972893719) (lf 1008905282241953844) (lf 5972893719) (lf 5972893719)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 9445561705045130936332) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 10847144907794593103878) (lf 7379481339386699038744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 1153006726154289164) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 8707691947592964833302) (lf 7449976939) (lf 7449976939)) (lf 3195245))) (node (node (node (lf 13624270987) (lf 819741998096760862) (lf 13624270987) (lf 13624270987)) (node (lf 97318524526737) (lf 95668115193886) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 936839992360697894) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 9445561724836340236336) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 963853892805378072) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 7379562416274619760686) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 138004279394392) (lf 1728667) (lf 1728667)) (lf 3219847)) (node (node (lf 1269899) (lf 12886081600) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9371909865326282195008) (lf 12953575607) (lf 12953575607)) (node (lf 1089999768121016482) (lf 9002749776382260445198) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3522875)) (node (node (lf 1515697) (lf 8855256894083166552088) (lf 1515697) (lf 1515697)) (node (lf 1925323) (lf 1130531059349127182) (lf 1925323) (lf 1925323)) (node (lf 1080994218402152652) (lf 9076545771971115532324) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95667175841838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 8855446045267516456984) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382927) (lf 1130493676490096662) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946257) (lf 9445561718239270469668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918828892453732493) (lf 11677491246) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1044931880975925296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 9445669823322025230406) (lf 16577798329) (lf 16577798329))) (node (node (lf 84023517546408279848181778) (lf 900806796556959774) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526425) (lf 8855256909476329340980) (lf 12953526425) (lf 12953526425)) (node (lf 8523604055) (lf 1130538762238869612) (lf 8523604055) (lf 8523604055)) (lf 3277077)) (node (node (lf 6509813789) (lf 5829873772398985314328) (lf 6509813789) (lf 6509813789)) (node (lf 141300197728433) (lf 131955757547606) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274535) (lf 9076536755975767752724) (lf 7047274535) (lf 7047274535)) (lf 3244369))) (node (node (node (lf 4764917767) (lf 734173610880778264) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060971) (lf 7822203199355556839452) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843418185) (lf 1153006726825377814) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 1044925280483475492) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911367) (lf 12886237248) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1130537659237564472) (lf 53332287348809) (lf 53332287348809)) (node (lf 115457138711704186634747998) (lf 9076897092324469669996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118208171532423) (lf 864786795630952494) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 8265006136212335362102) (lf 2056371) (lf 2056371)) (node (lf 8657838169) (lf 6789140486433576091660) (lf 8657838169) (lf 8657838169)) (lf 3260711)) (node (node (lf 55528894341157) (lf 7379409281792660979736) (lf 55528894341157) (lf 55528894341157)) (node (lf 15302557900) (lf 936833944040112140) (lf 15302557900) (lf 15302557900)) (node (lf 1908841) (lf 8707601875600417259542) (lf 1908841) (lf 1908841)) (lf 3318163))) (node (node (node (lf 13490135175) (lf 783715955829489692) (lf 13490135175) (lf 13490135175)) (node (lf 8781505959783715618958) (lf 109961632350236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 1062939682415673380) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880275) (lf 9076590809066900946982) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 8265105209906579554348) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 1153059506604736582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249067233)) (node (node (lf 48932092846101) (lf 900819990696493110) (lf 48932092846101) (lf 48932092846101)) (node (lf 12684992669) (lf 9371846814931498893376) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 9445795892225754628108) (lf 942183) (lf 942183)) (lf 3408183)) (node (node (lf 12282290311) (lf 95667712540696) (lf 12282290311) (lf 12282290311)) (node (lf 1477229061658452038) (lf 738675560569667598) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 9224444023324234301610) (lf 9445669796933746163734) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 1008895937332641822) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783057) (lf 7084369466302363254814) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416787) (lf 1130531060959739942) (lf 16443416787) (lf 16443416787)) (node (lf 13798700558169410289718) (lf 9445669811227397324848) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339658901) (lf 1143997877900525592) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937314840) (lf 8265006131814288850990) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810525) (lf 138005084799064) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 846763051944411276) (lf 963880281084444744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 139650862661696) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 9445561706144642564110) (lf 7047258149) (lf 7047258149)) (lf 3473729)) (node (node (lf 1044936280432230564) (lf 7896071238244798824472) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12249124504285802504266) (lf 1130538755930636302) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1957999) (lf 7674638258362913259556) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 105564056191040) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 139648178307096) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 1130500273559961622) (lf 16040681615) (lf 16040681615)) (node (lf 62129856716849) (lf 8707755005684329529380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1215997189164187654) (lf 12080144436) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16308920467) (lf 8265105202209998159902) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1071953478740197424) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248886969) (lf 9445795924111591833670) (lf 17248886969) (lf 17248886969))) (node (node (lf 100615582834835) (lf 1080950781652107294) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558540946620442) (lf 8855301945472603127860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843423) (lf 1130537662861443182) (lf 1843423) (lf 1843423)) (lf 3326231)) (node (node (lf 4362313753) (lf 6715317487938654404632) (lf 4362313753) (lf 4362313753)) (node (lf 1153027620231151800) (lf 137999849668635) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 9445561709443177447444) (lf 7986798631) (lf 7986798631)) (lf 3424597))) (node (node (node (lf 1237127) (lf 864780748853870616) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 98966515908636) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756680) (lf 792723704772952100) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507191877809) (lf 1153011673150980132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6420178585566483398790) (lf 13422362691) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 7084369473998944649260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 936857584546742342) (lf 53332287332377) (lf 53332287332377)) (lf 115457101795695841518534718)) (node (node (lf 7896026205551489900690) (lf 1008901983707070510) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9224227824150015983770) (lf 8855337975369133785142) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942032) (lf 8560027917512914272268) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391789)) (node (node (lf 10773348927598900822020) (lf 86871619387416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 1044920335097200652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 9445471638550141501462) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3514795))) (node (node (node (lf 1646737) (lf 900805692213452828) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 9371909845535072895004) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 1130537657895387172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1675403390463148084) (lf 9445669805729839185958) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 12013723795) (lf 711652313672171544) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 139649520484396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1130533262801600592) (lf 2056413) (lf 2056413)) (lf 17248952545)) (node (node (lf 12416393367) (lf 1008906381753581622) (lf 12416393367) (lf 12416393367)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 6125057700878335901710) (lf 1990885) (lf 1990885)) (lf 3178809)) (node (node (lf 1368229) (lf 7379508360984463310872) (lf 1368229) (lf 1368229)) (node (lf 15638012103) (lf 792718756098211854) (lf 15638012103) (lf 15638012103)) (node (lf 13429734148749317144652) (lf 6494001601647080685604) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3277173))) (node (node (node (lf 86321394720907) (lf 783720897659125804) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174686381) (lf 100066161770526) (lf 16174686381) (lf 16174686381)) (node (lf 14832803989) (lf 1130534359494672422) (lf 14832803989) (lf 14832803989)) (node (lf 17114783975) (lf 9076861030542101807152) (lf 17114783975) (lf 17114783975))) (node (node (lf 810733705035423890) (lf 819740903752515612) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526455) (lf 8265042160611307880494) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1062977065811017832) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 1080976070419546188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 123158724870216) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 9445795893325266255886) (lf 16443580645) (lf 16443580645)) (lf 3211591)) (node (node (lf 11611234443) (lf 9371810764144247308312) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1130494775867523092) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 8781442902787499622436) (lf 16175194343) (lf 16175194343)) (lf 3539327)))) (node (node (node (node (lf 1409392645) (lf 116557896908867) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 8264852999531353325596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159878) (lf 85222218203158) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722499121) (lf 9445624768634053771300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87420906365063) (lf 900819985864613942) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 9371954882630858309662) (lf 31339638579221) (lf 31339638579221)) (node (lf 999917328870719638) (lf 1153018272033013808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999036600) (lf 9076861048134287851600) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 118208171548823) (lf 810742500590780460) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 8265042163909842763828) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1153055655428358260) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 303139) (lf 7895909108658213191704) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1130493675819008012) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9445831925420820168724) (lf 15638257863) (lf 15638257863)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 900803493190197272) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 7527136358968959959068) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 891802896575283236) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 9076843009546522525732) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940559) (lf 13690830915) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508531) (lf 8265006130714777223212) (lf 65424767508531) (lf 65424767508531)) (node (lf 12691760790363645214744) (lf 1044943975603830854) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 864790094165835828) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 8265096208204882935862) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 9076536751577721241612) (lf 140752589668560) (lf 140752589668560)) (lf 3359023)) (node (node (lf 1368103) (lf 8264916047727113371672) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1071941932861472780) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 792716003695263766) (lf 1908965) (lf 1908965)) (lf 3228009))) (node (node (node (lf 1006739467) (lf 1144000075715338268) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660497452) (lf 7895981169550786134046) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16309199059) (lf 792724804284579878) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 9445831935316424818726) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 819738704729260056) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130538760359821392) (lf 2056415) (lf 2056415)) (lf 1157564758318907584)) (node (node (lf 253979) (lf 954868683783176256) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 116561118134336) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 7674584203072756809742) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 1908903) (lf 98966247473176) (lf 1908903) (lf 1908903)) (node (lf 1663051) (lf 936833944174329870) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 747687704002871332) (lf 132507057823949) (lf 132507057823949)) (lf 3309943))) (node (node (node (lf 112710479093899) (lf 1080958479508570156) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953460881) (lf 8265006123018195828766) (lf 12953460881) (lf 12953460881)) (node (lf 65426915254343) (lf 1153059504457252902) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 9445840948013237714992) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1008892088102420508) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 116559910174766) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 122606218043535) (lf 14228258900) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010417) (lf 117661435084876) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 6493992585651732906004) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 8633859947400709554314) (lf 109961363914776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513101) (lf 1130517865612050452) (lf 15906513101) (lf 15906513101)) (node (lf 140203773485231) (lf 7305739405685070168100) (lf 140203773485231) (lf 140203773485231)) (lf 83572547936280))))) (node (node (node (node (node (lf 90119) (lf 94568939913260) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 8265105198911463276568) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027415751) (lf 1130537656821645332) (lf 14027415751) (lf 14027415751)) (node (lf 9372026984762366017710) (lf 8781478931584518651940) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 774704907479523466) (lf 1008901984982138926) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3691421747) (lf 8855337962174994251806) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 1130517867491098672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896633) (lf 9445795916415010439224) (lf 16577896633) (lf 16577896633))) (node (node (lf 47832447049751) (lf 783713206245113886) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 7379517383576880857140) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (lf 3260687)) (node (node (lf 8191210140077751713934) (lf 15033565280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575985) (lf 117661971955796) (lf 8657575985) (lf 8657575985)) (node (lf 7449944167) (lf 8560027921910960783380) (lf 7449944167) (lf 7449944167)) (lf 3490125))) (node (node (node (lf 2617368583) (lf 1179715) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 1130534358420930582) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 111225898279995991998988336) (lf 9002947946860493013028) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96217938911371) (lf 1008911880586788928) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 8264925065921484406828) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 1130531062167699512) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 9076861061328427384936) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 1080958478233501740) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 131953475846196) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 6789077436038792790028) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 1400995) (lf 6346391613663047041048) (lf 1400995) (lf 1400995)) (node (lf 14228750536) (lf 1130504670935449612) (lf 14228750536) (lf 14228750536)) (node (lf 16577781959) (lf 7674584207470803320854) (lf 16577781959) (lf 16577781959)) (lf 3359067))) (node (node (node (lf 1187975) (lf 734173611149213724) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 105563585773596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948497) (lf 137999715860516) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 9445795905419894161444) (lf 16577896691) (lf 16577896691))) (node (node (lf 14027202705) (lf 15033720928) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 8855337969871575646252) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 1130537660177088582) (lf 778267) (lf 778267)) (lf 70927023611969)) (node (node (lf 48932092846103) (lf 1080962876280012852) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559197) (lf 7896107289032050409536) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 9445624755439914237964) (lf 827459) (lf 827459)) (lf 3260721)) (node (node (lf 10847144912192639614982) (lf 7822203197156533583896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1153059502712422412) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 9445561710542689075222) (lf 16040960235) (lf 16040960235)) (lf 3244399))) (node (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 7527082316872943042590) (lf 12953460911) (lf 12953460911)) (node (lf 64327403610133) (lf 1130517866820010022) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 891809489148756016) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 1008889889079164952) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542169) (lf 7527136368864564609070) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 129752774836312) (lf 2056395) (lf 2056395)) (lf 3227907)) (node (node (lf 1286173) (lf 1144019868133081152) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9076536752677232869390) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 15637881009) (lf 100065759117336) (lf 15637881009) (lf 15637881009)) (node (lf 1663115) (lf 1062934733740933134) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 9445480653445977653284) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 98966986424372) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 70926084202601) (lf 7674737337554715590692) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 7896161313535881281566) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 1130531061630828592) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 1071965570348023878) (lf 17248985321) (lf 17248985321))) (node (node (lf 84023517546404981246148614) (lf 918821195066474526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515673) (lf 9371765743541136310324) (lf 1515673) (lf 1515673)) (node (lf 6376054815) (lf 1153051255569743899) (lf 6376054815) (lf 6376054815)) (lf 3162391)) (node (node (lf 4362330137) (lf 6346382606463792283672) (lf 4362330137) (lf 4362330137)) (node (lf 141300197695665) (lf 131956428636256) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927751) (lf 9445471637450629873684) (lf 7449927751) (lf 7449927751)) (lf 3293521))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 8855220867485170778140) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1153059503383511062) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1062939679261392932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480967) (lf 12885450816) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 7822230229749414133804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1130538758749208632) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457138711704186634747966) (lf 9445831973799331790956) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 118209782210711) (lf 900815592649981998) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 105565330604086) (lf 1400987) (lf 1400987)) (node (lf 8657838161) (lf 7305649320498383061004) (lf 8657838161) (lf 8657838161)) (lf 3309863)) (node (node (lf 10773132750418740527108) (lf 7895918115857467949080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 1130517865075179532) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 8781388851895389683734) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457))) (node (node (node (lf 1646727) (lf 864780749122306076) (lf 1646727) (lf 1646727)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 1130533259848810532) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 9445525690541763067942) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 138002668650576) (lf 1827037) (lf 1827037)) (lf 17249067201)) (node (node (lf 5973155865) (lf 918834389206007862) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 7822338327135587500096) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9445831921022773657612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 15503646887) (lf 9371729699350954491928) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 1130493675953225742) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1153003976569585686) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 9887652997285959254020) (lf 10940039198) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132503030849681) (lf 7379517371482252951582) (lf 132503030849681) (lf 132503030849681)) (node (lf 14295916693) (lf 1062940781927301158) (lf 14295916693) (lf 14295916693)) (node (lf 17114783987) (lf 1062946276331159600) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525703317) (lf 711654512695427100) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719541) (lf 8855301942174068244526) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 138005219033176) (lf 6510321749) (lf 6510321749)) (lf 3326211)) (node (node (lf 990878240020267148) (lf 1008916277358231624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 112163608428616) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 9445624756539425865742) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 1153059502846640142) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 792723700276658212) (lf 69826572574767) (lf 69826572574767)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 105562780491840) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 1130504671606538262) (lf 14966907023) (lf 14966907023)) (node (lf 62129722695761) (lf 8781541981979301953572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1215997190170861574) (lf 864791194952532022) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8929043885775664726162) (lf 8855401012569777553438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068439) (lf 1130534360165761072) (lf 135804653068439) (lf 135804653068439)) (node (lf 140753999134952) (lf 9445831952908610863174) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118207768879251) (lf 10604380190) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1130538762373087342) (lf 17114603743) (lf 17114603743)) (lf 3490077)) (node (node (lf 6509797401) (lf 7084252369413516525592) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151792) (lf 698136016963354636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6912794663) (lf 9445624759837960749076) (lf 6912794663) (lf 6912794663)) (lf 3359063))) (node (node (node (lf 1368199) (lf 864774695835664408) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 7084369465202851627036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 1130500274499485732) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347121) (lf 8707908128071660404772) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 1144024264971190339) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 8855256905078282829868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972287513) (lf 1130517868967493702) (lf 48933972287513) (lf 48933972287513)) (lf 141304358953199)) (node (node (lf 7896026202252887867526) (lf 1080959577745129518) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 109963377180726) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 8707601870102859120652) (lf 123709958095056) (lf 123709958095056)) (lf 3457325)) (node (node (lf 12148121765) (lf 7084324427007554584600) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504384708614) (lf 1130531059214909452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800392) (lf 6494001593950499291158) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3195235))) (node (node (node (lf 1646745) (lf 1008895937198424092) (lf 1646745) (lf 1646745)) (node (lf 62126769446959) (lf 123155772080156) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1130538757407031332) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 1153012772662607910) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 774702708455473176) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7084369475098456277038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 1071971070926241872) (lf 1810587) (lf 1810587)) (lf 17248952513)) (node (node (lf 12416393365) (lf 12214992950) (lf 12416393365) (lf 12416393365)) (node (lf 8523358271) (lf 7896161332227578953792) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 6493992582353198022670) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 1450151) (lf 7822230218754297856024) (lf 1450151) (lf 1450151)) (node (lf 15638077641) (lf 1130500273023090702) (lf 15638077641) (lf 15638077641)) (node (lf 132507057873101) (lf 6789149506826970382372) (lf 132507057873101) (lf 132507057873101)) (lf 3162487))) (node (node (node (lf 95117487743115) (lf 864785697394393132) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 7379562407478526738462) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416725) (lf 1130537658029604902) (lf 16443416725) (lf 16443416725)) (node (lf 17114783959) (lf 9445795912016963928112) (lf 17114783959) (lf 17114783959))) (node (node (lf 954848893111279762) (lf 864776900026302492) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106115288719513) (lf 8855337970971087274030) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 1130533264412213352) (lf 6241820701) (lf 6241820701)) (lf 3424519)) (node (node (lf 1302559) (lf 13691387980) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 131954818023496) (lf 17114325151) (lf 17114325151)) (node (lf 1908965) (lf 9445831922122285285390) (lf 1908965) (lf 1908965)) (lf 3227975)) (node (node (lf 15772000427) (lf 7896107267041817853976) (lf 15772000427) (lf 15772000427)) (node (lf 15906480331) (lf 1130500273425743892) (lf 15906480331) (lf 15906480331)) (node (lf 17114734831) (lf 9002803831672416895012) (lf 17114734831) (lf 17114734831)) (lf 109962102112323)))) (node (node (node (node (lf 2483134469) (lf 123156242235488) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 86871887822876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 137998776336406) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 70926084153425) (lf 936838888352776228) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1153059505128341552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864818872) (lf 9445831958406169002064) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 100615582834823) (lf 864785696119324716) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 109963242962996) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 1153059509691744372) (lf 14967038111) (lf 14967038111)) (lf 3195173)) (node (node (lf 319523) (lf 8264843990133075312664) (lf 319523) (lf 319523)) (node (lf 614467) (lf 747682759690207244) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 6125057705276382412822) (lf 15638257831) (lf 15638257831)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 1008895936929988632) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 7822284264148849655836) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206729) (lf 891802894427799588) (lf 15101206729) (lf 15101206729)) (node (lf 8892402629997261095088) (lf 9445777891021384646692) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559503) (lf 1144026463994478659) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 1130531063107223622) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445881521099197104318)) (node (node (lf 31337759301653) (lf 900818891184865332) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 8265105215404137693238) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652176) (lf 9445471633052583362572) (lf 140752589652176) (lf 140752589652176)) (lf 3457327)) (node (node (lf 30239724199943) (lf 94568200896536) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430036103) (lf 1130534357749841932) (lf 14430036103) (lf 14430036103)) (node (lf 16175145161) (lf 8707655918795945803798) (lf 16175145161) (lf 16175145161)) (lf 3260777))) (node (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154990) (lf 8264916051025648255006) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916691) (lf 1130500274633703462) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 828759094365454384) (lf 16443547861) (lf 16443547861))) (node (node (lf 83417800140907063963435012) (lf 864774701003046936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 8264961095818015064110) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1153035864219058256) (lf 1826971) (lf 1826971)) (lf 3162371)) (node (node (lf 1286299) (lf 963875883037933632) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 8265105220901695832128) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 738668410120208398) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1450149) (lf 7379517368183718068248) (lf 1450149) (lf 1450149)) (node (lf 1679563) (lf 1130517865209397262) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 8560036937906308562980) (lf 132507057823917) (lf 132507057823917)) (lf 3342711))) (node (node (node (lf 95118293082253) (lf 11544059948) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174817457) (lf 8855301933377975222302) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 1130504673351368752) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 9445624779629170049080) (lf 16577650871) (lf 16577650871))) (node (node (lf 17044108140563) (lf 1080949682140479516) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526453) (lf 9371900848231422787630) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 1153059508886437992) (lf 15101304989) (lf 15101304989)) (lf 3260685)) (node (node (lf 855771350710796430) (lf 1144030863249358932) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575929) (lf 123158993305676) (lf 4362575929) (lf 4362575929)) (node (lf 2007269) (lf 6789140490831622602772) (lf 2007269) (lf 2007269)) (lf 3375433)) (node (node (lf 1417261) (lf 9371846792941266337816) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 137998642118676) (lf 14027432077) (lf 14027432077)) (node (lf 16040943791) (lf 7674674287159932289060) (lf 16040943791) (lf 16040943791)) (lf 89620667826204))))))
set_option maxRecDepth 524288 in
private def p26555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c1d450118b1e0eca807c52d097d1ede33785648a9f1f943db854ea01b1eb43ee400380060252805c46507553db62ca8f6c9e2f054c78b500987020baa803c2311bd9401624c8da6a007067c2cb81c6a00308bc0e24fff8ef63fbc0e24ffd8ece1df47b34593873a164c23e83b49ff70ddc7fcc5251e713fde7ed81c49feb1a2c7144fdb9fb61cc27f9cf411fa1084e10c821306693fc60cf8143057e04247e181c69fdf1eb43974fed8abe181a7f5c21d0806022a7f4c5690b693f9e2da8fe396921ee27f0c2d11c5125ae11881c48e8b07740eb8e211bda184c3a28f3089470f441d544a18942136425147079c3e08ac01c80570b560f0428d847b03ae37b402882df027a16b47f084bd0f421e7c3e487e30f7e1c1c3878f311c4a10642088d5d1fc625aa7f2c6470afe15924b5cc451886056424c849109d625ac239869a9fc704f40a88da7021600940bc800b01253f860eb8ded00ae11941d585670af6388c30c85b90e8b1ef43ec83810e8a097a7eccfd71fb2043a7efc09b01913f761638fd09fb71d9c3e185b09fb33f043bc4fd78b26120c1da4fd58b4e0b7601c83c085b70b6c19082dc9fa702dc7c8410b804a05e40854f45833a3d127e8c19f1f8d3f3e09a80a300b13f360cf82c1038e3d542db4fcb8e563f263ec87049f8f163401581c69f8b067c066813f057e071c0878fc38e5a3f063e48710856f11147a342b3856e0c641594fbf8a360ee424d4fbd89f63eee28985369f73047428f849e9f6f03bc28184789f6b145429d4ef18a4217dc35d413986ea3bc209ac139002204d27d9c3df083d1f4606780f4889f113c36a853c8bd713ec29b45e9802a01f476745538bd6154c2f447378fa21cda3b8c16f019e3b3a39dc7710e753ec62c585b49f5f1a0c7154fad8b0606ea557c20b155d3eae23784ea9f53171c3034fa780be021a0c2c31d062e14640c24fa58152006a7c4c05f1f12022a0e9c36f06e6074a7d1c36d05a93e8606781329f3f15442a986069f3b1b6429e49b382f226ca7cdc57b080617aa7c7c14f0a5627644f182e113dd3b0e11c86a31d851cd67c787348fd315ec3f44f998dc21ee20d9c19d003e082c0d94f97819e03e27cac05f01693e4e28d84ea9f23017c0454f8f8fce1fb276cc1611db213aa7bfc0eb1efd3e360d28f8b8b52074a7c4c4fd1e8d3e1e28a853709a610727c2cf4709f613f41d6453f86160e620c1c523030514f629f84cf0a793e0e27f8f468ecb1fd418a87710ec93e0616587ef0e9f1f843a74f7f8a063ac2779c3731de53d767ae87b89efb11f41ce85890b6a1ee43f18773076d05ce0af81729ef70c2c1c846b98d720d9c3034f798a3214da7bbc4030bc93dd602f80889ee705940af80889ee3117432847d38fca1f4a7b7c1a703ea006a7b6c2c1038d1b863708f6b8ee60eca7b4c0130ac93d9e2cb83b3873a0eca7b2c39d005e0ed27b1c7230fab1f243ea4f61834a16942b24f5f875e107a7aec6e10ee60eca7adc7d90e893d662d98f57838a3d5676287b88f1f1eb43c74f538fc61d023c5cb490f15301e656829f180d3d46019841e8f2b1f843ca464d8aca1a9c32684ea9e9f0d4c1c44f4d873a0ec25a4c7e30ee52a1e5a48a87031e27ea51dc19d0365286e51d8a1b031e26627a5c0330072107a7a4c8e511ba041c46a46498d4e19227a3c5150a6d192632484ea9e8b0a7c2b6802103693d0e0cf802b057e07147a0c2e91e7f1c9c3f187549e7b033c07b4f3b8a4a0ddc35f4ecb86de3b2a79cc16103053cd628b8f349e6f13bc25985309e6b1a94369836b0d7d0e6e5b38b8f0d8a2e421ccc39b062e0e62372c461081a1272371c00d0dca1b8a1fac06107ea022a799ceb90f5d3cc630985870b6d3cbe2b681b29e5b11b4795c47309d51f5e2c3860f0b6d1bae3aa87590dc21bac3eb87bf1e5319b42a285b49e4f0a4c19a4f258a021012791c6630d353c862ce83c09e3f0a2c16b4f1d8e3e1d5a78dc7e30f713c6637587a109793c060af8f009e2f033c09b4f158f921d62789c1a300353c4623284bc9e1f15ec20083ac9e1b14042754f0b9e1216d2385c7e50e152fa65f58be909d53c2638f87ba9e0f160c1d4471f8fca1c7a782c0d10669019e0b280669e071f243d04f0189d60c7c0ba4eff881a102c1254efd834a074a77dc0cf02613ace27f8eb29df30d340b84ef781d6006a77ac0e7003505c628181709de7148c0b080b303093bae0af8eea9de31a9429086050d7d3bbe0d285ab03a53bb61a383968dfb1f6437e4ee982be3ba2386c7c90e191e5e3f587968f3b1f9c39a479b8f6a1e72378c6f10f353bae2828ee9868e05ca042c50501091fa62e385e68f9f099c77347cd8c4e1fa43f587cc8de71bcc3e74ee786120e42772c3011d693b8e194824e9dc3069c0d483349dbf07cc1124921924225c2766c3511d993b760db8349043d3b6e19d8ac89db3035c0c14ed79032006a76ac4590911248612c89209da7118c2754ed1869603b47584ecf82e605bc1a580f89d9b0a1c1654ecb82c2046c0c14ec98afe0eaa763c71d1d8b1f8c393476f8fea0e2437ac6f50edd3b0e35987f10e7f1f4439f473d8fd61cf2760c0cf00353afe0b081849d7b116c23c4ebb8fe61c6e3da871a9d731fac3f44eb785fe3ad61a18390810b057c0428eb3869a05ca0b8c15f01de05c2758c15f02e1) (q (ReplayFast.packedGroup 6 0x4a41e4847d0b261dec3b987ad0fc61f043cf8f1120191dc670f8dff1b0604a42c58f5d1bb61dc46d3847f1f891dc670f81290b16360c1e48dff1eba376c80f8e291ed61f8c3cf87b90b6a3cfc2b38e270ee21194260852d1f5d1dc63b883aa9ed704a42c58f6a9ebb04a46ff83c91b06162c1ce81a5006e3f6471485a91eba369c23f83b50ef61de43d687c90f821c4421282b91f16075c82d8dec9ebb360c6ff8fd91c5216a40d281290792162c1ce905f03ae37b47ae905aa0e3191c7f285fd0d013f6609483c908fa164c3bd87730f5a1f8c3e0879f097a11942338e270afe0eac8388da7019a3f62838c4650ee304a42c58c4300aa40347f48d311c4605a4787877111a541be7aa85b49fb30e747ec506d8b160b0c24186eb05d541ae0d281d302fd1dd637187748e1f1c3c3dc5065834a073c0e49064a053360c6218d3102d240a2834c51b093d17a628285e88f271f9c3c950678dba38aa826c56b1c521a1c7134f9b873a413210ec21d1f3541967ca81d303053eae06984ea88eb11d47d547d7825216d47f4856b1c46389c7f285c71c4a1f5c7d747df8b121f7a831c5ab078141860cf81c6a043067c2c690209fff067c80882351ffd417e01f81a505a63e2a806c1290b163ec47f48567201a388a3efc7c30fbe3ca282ec5430b6540263759008a0b704a479885b51c4a15ac2ff8fe51c4d415e3df87c90eb24022826c47f0769188631085b6a08b16ac2d18ddb1c4a25ae0cf896aa00f1634800500580c213aa79fc56b1f61388630c85b2825338840f58128884b03340a0810e8707010424c83c0825338842de904d1bb63cfc71485951bfe4114710859d02520f0c01c83c1200a11ec0cf83830d1e389c321866d0fb61f243968424870741346ed8f3f1c5216546ff90451c42167409483c300720f04802819f1c56415c6c190590706071c0e1802b004e369c6ae81510832016471280bb200d416670f814f1bfd415e715904d1bb63cfc71485951c3e411409483c31c42167401c83c11bfe40140cf814d070610960e381c3004e357420c8e25046210921c1cdff209a376c8228e210b3a04a41e180390782401439387e30eaa0bac1c18424a0ab00ac7e250538a0211e279fce1f208a04a41e18e21201637fc2ce8039078212646d38147209a376c01586891c56401423d819f20a6164471284191aba07a46f6822f0706070479f82eaa0a7051c015819f038e1cc43b387a50a5a12ea828c3ab075211d4827504d83ba3882824d0091bd9411e3d6875aa08b3884707839d2092008c01a80371b4e376c2cb90451bfe1a343498e1f1c52389c23f82c7208d41167108e1f208a1092823c6430cda411c3ed47058e561f64382903ea08b412401b8ddb006a369c8228e0e8f8b1f943e250499c4207ac7078e2103d237b40948e1f1c4215dc1e183ab1bfe07746ed802f0b2e4124714847d05823db439887270ece1f8c3ef87550cda190c713868f08ee38ac6c18383029a0baa824cdff1c4204a470f857707860ea41d58ded03ba376c8228da70a021a24342904908de05440678ded1c560e0c6228c43209a0ae409b8497209f0f7c275504d805e400c39387e30eaa412e0a782eaa09337b46ff8e2b0706389c70f8d8308f20acc15184d90a6a0e642968b12884b07a46f644218842136c21250478f921de41db47038fc61c0a3e3c7d90f8d3d4e7a9825ca04f067c8135045805e0afc0a38ffd20871c9c3f18755201141062f887310ece1f2a81fc179012d40561c0825e8ebb1fac3ae8314825304a401c9014a07b16f42b25035935a40d44e25001833e400281dc105076940d61b9817ea0671f2438881790221409623f9024a0631d9c38a5025873a40927ecc48305863f62812c5971fde3ff615f90029fbf170c02c4f2b805e3ff480141299c4240540f58dff0b3a0f541e085bd03ba07a46ed90052066387c81a8129019e01640a7883b204a3f7c00d4129892237fc28d8c451886360c0a6883b2062277c094801b09460f9c795503582a240ea819c1dd1bfe369c81a894d00a240cc4ef50358cfe0b6a80ace2103d6170c80a48db9b0637fc71382b30546236a80ace0f202a07746ed8dff206a387c0f4901f1c521a240a78ded1bfe38ac1c1839913d1407e017901e9ffb3ff439850359bfe04f40a88e1f1b0607746ed90351c521a24342903d1c5614f471382b300a614b41518944a06b165c017847d058240d42c9503d9b06387c6ff86890d0a38ac29e8e27056614b41518b1ca077360c6ff81e900a237b41c0895907321a3c81cce2705660a8c49f50358ef61dcc3d687e30fba1e7c336900f0c8640d281bc345043d40d6713868f1c5540ce0a38e1ea02b369c70781dd1bb637fc15f8597005a0e7470f847f202a0ed2818cd831bfe389c15982a313a940be0a58d829fc311ec23e8fe1026d40b60a78e1e9fdf3fbc1da502b8a0605ba814c8f912b20d1c0b65027838a097c7a9cf530e4d40966ff8ded0702376c47089e9016e357411789c506ce0e4418d8246a0470d9416a831907211c3e3f1870e8a9315242a09021857e071a806c40307593f5e2a385450a82120c7eb82c30ef64034336501f8b263fbc7b6501d87be108a7b6c19f1ed9401616082bf200a38a20c1c1831f29406e22f84eaa033157400d5017873a0b1c7eb9015a0063fbe7f7877aa027) (ReplayFast.packedGroup 6 0x38a2121cda701f600b41e88e0e81f703ec70f422982f20e0408882eb208e1c4a111c223063608a207dc7a301f635746228c4301ee1c1c12183c300e216ac01b83c10a3604a423987451b4e16b48358179135219fc34d47a381f601c401b870704860f0c3a2812903ae37b46228c4301ee16ac1e0851b08e6389c6ff8da70b5a0ae41618eef1c52123c38887a51b0641442bd87a31aba1d1403880f70b5600dc6d38c4320d626ca3d2c0db08ce0a8c15989d713b611e42fc875b89a6108a07dc071006e1c1c12183c30e8a04a40eb8ded188a310c07b85ab0782146c2398e270ad6016423d81a51b4e1064052809b1c4a3bbc00d85870c260ae406580fb0b611d1670f80f700e216ac01b870704860f0c1e0847b1bfe369c3d287451aba05e408887130f5a1d6c0eb904888e715fc25183a908e611b482747458f4a1c1c12181291bfe03dc03885ab006e0f0c1e0851b1886311420984191c4a161c3a28d8308ea128c2b3857b1c46182c0eb85b120ae37b23d0c1290b5a16ac01b83c30832310c62284130782146c23a84a30af6075c0288e251c46182c24787a10cfe3bba3d2c707048604a407b80710b5600dc1e183c10a3637fc6d385ad1886311415c82c31dde38a402881d7091e37b438887451b0641442bd87a11aba41ac0bc89150f4717e431f47a1878616ac1e0851b20a215ec12284130c7e13ac23a83a709fa2614259897a8e8b1c1c38ac0db02b11c3e6218c450ace1c3c82783a88e23310c0948c450c32184c7118e250af610442518f0d07511c3e09485670ad6128c2398e268e0f076c03840fb8e1e043a038cda71bb603ec0384705817602d2212c02b033e10947e18fc681f700ac07b81290b1a067c0f28ded01f6357420c8e250c2608c40e287310ece1f0c3e586218be2150c2d840fb825200ac2c6819f045e1c140e240719b4e376c01580f7007204a42c68dff04860afc1e18fd10e521cc4393872d0fca1d9c3f187c90df61e943aa87111c3e051c17582e9053218847e28111021e360c06580050016064c0c584bb08ca0e9c25180fb07d2155c038801b00fa34c2121ce1f1b4e03dc0948dff028e090c6ed819f0b1a0afc7e387310ece1e943e185b50ace0f442518465097a188623d84811faa38a2121c1d701ee16ac70f8da71bfe051c09480391bda090c31083c108f61bac714858905864022375c5ab00720f040948dff0cfe1c1c777462180ae090e0948dff1c3e369c0a382430b12120416186eb0fbe0ba43b382990e2a10940878d83019603e423284bd0f421e8c3e487ad0f7e1f7479442439bfe03dc2d58e1f1b4e051c01c8e290c420f04249867f1dde08ac02c80a504861d1471242439aba369c6218243030e05e44d6462187a203de3108e1f205e3e646d381290c4204f462180cf1c56159c2b585691c4e388c23b80f7075a3c3c2018ece9c573e646d380cf006a04a47078e1f079238ac310813d1e353ebe2678f5d89a6107a78dc58b1eba3c6c7d84f998252383c70f83c91c5618840a38763202e41346ff4f6b8af6404a3b1c19f0b160e747d887b90fc61c9c3b9903b038d1c5e38b83150f6a1d8a715cddb03b6416431047d7819e3e623cfc29901f11dc63b387308c431dc40948e0f0b160e7470f83c90c42055c0a88dff1b4e11fc1da877b0f5a1cbc3cf90211bb51e7e3b886211c3e383c0a88da708fe04a41e4858b073a0ed43b987e30f3e12fc2968e2b0ef61eb43e081571bfe075c6f6812907920e0479f906d1c4e1a0c71446218fae04a47078e1f0792162c1ce8faf1fae369c23f83b50ef61eb439787c11ed604a43108fdd1fea38aa7ebcfaf0252383c70f83c90ee2162c1ce8035019e3f841da87730fc61e7c25e8465060a03e27d7c7d70252383c70f83c90b160e746ff8faf1b4e11fc7f790209f5f383c70f812907921f5c3b8858b188600d40678faf1bda3d743f187b91e7e3fa42db8e271c46182410e84771e1e3b3c79e4f5d833e0e7439387731eba071a7d7c1290fae06f42d6825103d93d761da82b908f604da3ebcddb03b6383c70f87711bfe3ebc6d38f5d0252162c1ce83c908fe0ed43bd87ad0f8206947988fb11c4a3f5c2d287d71c513ebe70f8e0f019e3ebc3bd87ad0f823d7409483c90b163ec479f8fe91e62159c7138e231c4a11dc2e380f90cba3d827d7c03702520f242c5839d076a164c23d8e291f330b4c09b4f8b806a01640678f3d0036020428283e308093d760eb8dec9eaf067c79882311ead3d660b480708ee3383c70f87711b063d64714868b0d0e38ac71384671eba3dae0f28dec9ebb04a41e4858b0c421efc3e487a10a5a13027acc129079211f42c987730fc61e7c25e84671c4e1a448078e2a9eab0f7c2024f11833e08c43098f5894973d542d947719c1e3c446ed8771025237fc70f83c9203e38a46c1805100ae40e4094858b1c3e0f242bf83ab1496404c7118f5d1fd1292e70f8d83188634c481581690d0638ac29e852d14953d7609483c90b163e62788ce0f0ee204a470f83c91b06162c1ce8f111b4e11fc1da87730fc61e7c25e846508ce389c2bf805707553c4670781290b16360c70f83c91bfe1dc40d2839d188a075c02880571bda0e048148f111c5216a482f82d320b61ee43df87e30f921dcc3ac83b505da11ec1518e270afe3f9483883a920260f840fd85cc9e23))) (q (q (ReplayFast.packedGroup 6 0x1a3c344860e871b01c4295838d03ba1f0e83187d912de1ece1e583c51c250e36038852b05be07b479084210fb226044b784a9078a25e41c685bd08f214041d4438d9ab637ac6ec822f12aa24d416087b31c350e2e0eb81e9022a044c06a816300a201c43e183af038e10843eb87d90fbe38b46ee8c470b160f1c16086511c661df4486896f0b421dc40c9852f038a256471a822b04fe0e341c586b7066a172c30347df878a1f76295896e8faf01c43eb8e2d078e25323ebc3c512991f0e01a87c30fb61f5c6ee8e1105820e0c71947d780e214ac1e587d68fb7377c70982c1070638f23ebc7d712de1f667a385151eb91f5e01a83c10aa20ea425185011e8e25ba3e1c0710f8638b46ee8e111abe009c2c683c120c2168c3958ec51c621f1c3dc87c98c2208d431047c380e214ac4a683cb1c260f044aa85511f0908a601282288f6b05447c547b38b4241c23d6c58d1fe11eae01d8fce8f5316347e647a782be3b3a3d2c58d1e211e8e2b48e208f4316347ab458f8b1e3ffa3c6c02f20491e1e1e48f3e8a9300ac2a44783805e405a3bdc02f1ff91dce0ce8f2e836306740d841af833a06ba0dac19d036905ae0ad816a8ecf0b84766417b82ba05ea0e0c19f03810ed61ce83b4838b067c0e241c3833e070a357c6a30d5d1ad635186b48d631a8c35846ad8d461ab21dbc39d076d1ace35186b28ec31ed43d9475f8f6a1e1a377c7670ddd1bb63d686ec8eb31eb43bd47098f5a1c22380c7ad0e0100c63f080308def1f9c37b46e98fce1ba23a5c7e70f051c9e3f587268e931fac3a547458f921f6a398c7d90f190a263f282888df71f9437d46df8fc61b7a266c7ab09991c9e3d384cc8def1ea426643158ec20c52374c75f06290a263a4828880631bdc018400d8dd20032373c6e700191b7e36f800c8ddb1bb400646ef8dde0032389c55f0bcd1c460af902a8e1f00a4808470b89fe3de2383c02f2005074e0d281d28d7f068c7d646bd8d4e3dc20d9c56f03651aee3528ef08ca300bc7b3464782be3aca06cc16301b1183e353865083fb069c0fe45cd8d4a1aea239c6a50d7911b635286be82db057c0b6416f82be05ba0bac15f02e906ee0d181ba882b1aa42e6429783520a5a0c0c1610301061e0b0818682ff05840bf43838b4e0e0a1d8c6a51e750b3e0218eee838f00a40178d5482530ffc1d440f786520c8c16b4071859e0f0c2398e0f073a04a42c5807108f60ec43bd87ad0f82146c07b802f1bb606940148d5d1886075c6f6848f0b6e3fa479885670ad618247118e251c4e169420a85c70bca1594200864880e3387c16784731c1e03dc0178ddb00e2076c6ff81d71bda01540e38035029e0e0447288df08fa0e6471487d70d06236a167c2cf0a3611b470f448f8b160e747f383b088db11ec03884731c1e03dc0148d5d005e376c0eb8ded0252162c1ce83c907621dec3d687c11f623cc42b38e25048a0eac82f845b09350b3e0e384731c1e03dc0148d5d00e200d47e78e1f00e211cc70780f7005e376c1698e29059e37fc0e38129079211f40a789f68837044c00d41c780ae11cc70780f7005e376c03881551bfe05446c1813d188631140eb8ded0702106c3e4875905da0a8c713857f07520eac1ef850108da13ac28d81c6883711cc70780f7005e376c03881291c3e0f240148d5d0b160e743bc87bf07623cc423e8e251c52091482f41c780e205546ff838108e6383c07b802f1bb604a470f83c902a2360c09e80291aba162c1ce85210836389479887b90f7e1f8c3e487730eb20ec417582ed08fa0ae41518e291c4e16a40e3447388e6123c0ed9058891f0f446ed860f1bfe387c239848f082e104c09e8071006a310c62280590146052c6c180cf1df611d417880f8891f01c46ae86470922125424746479aba009c094858d00e200d41e081e50c8e168c6f685431c4a08bc30990412089183e81684738c1e0f4403885ab070600d41e0849503b604a42d68c43188a11cc34d46eb8132006a307cddb07a201c43078491092a1bac6ff87071aba10647128c451886104c275807102aa0f4401a81290b5a01640f280a51bda1c4411889cb0c7e15ec20083a88e0f0f44247c027091e04a42c6819f03ca37b411787111fed1bae03884950932310c622847305be04a42d6869a8c8f01c401a83c10b463894094858d1aba07940138ded0c263f6c822460f87a201c401a83c10b4638942a88fd51c5204a46ed858d07520f7c3238d5d0846009c11a85150a42148c3758dff05823db439887270ece1f8c3e187cb0eaa0bac1bd86210c12183c83346eb82aa0bec09a464780e200d41e0855107520f7c25185010aba3f5409485ad1886311420b847309d6035c00d809b00b2055434d448f988604a4622856b08e6389a121c50301f1071e323868081f716340cf906f038d01c66d387071bfe050c3838dff1b4e03ec0168e0f00e200946ae85ab03ae37b412180370782146c20c8e25091e04a43098587188631142398e270ad6415c2d8448f9b4e03ec0168e0f00e200dc12180251aba0ae477780a500b204a43838dff1b4e03ec0168e0f00e216ac01b824307820b0c7148e1f091e00946ae81d71bda106471286130b0e146c00480011886311437587a11b0611cc3878e270b62119c15187bb0e160382375c7071bfe369c07d802d1c1e01c412182c30dd6) (ReplayFast.packedGroup 6 0x204a4aacd8707963612409c027145e204c6d182c71c1523d616d8a0d15ea27fc4aa818d11e92bd60bc8d9e945f009c4ff8812941b05e46d149ff857e0b046d94813833e204c3f5d0610dda1cba3edc02701263f2439590610e0e1634709424d9c26356c6ec8deb0fb616343ee8ec50f7216cc2b48f6b1c29003601a824d1e42003403881e903ba07ac6eb8d591bd237f401387d70ddf0f1470041c79baa071c79587eb05723c5a0e3c1c7073a355c6ea8d2b033e1944795805d003a1df415c86ef019604da4fcc9cb059a27c4013822f038a1cac7e4809500ba275669a83cb1a6526663c586508fbb009c803478f8f1e1f023e1c5a307810936006824d13aa1f0a3e4c58b0c460ecc3c5c78b08691f0e3ec807101be00d43ee87c9019e01c44fc899903b638043e18d7e93f301c470887c31b01266603880df13321fac3e1c52b02961f0a3eec15500a21f7470049d5849a00343ec807101be00d40f281d71c02375c6fe852b1e5625bc15c8051026e1f0c067814b1afd0936006803500e20f0483185850b4603dc4d981550f92079406789ff141a275412647a1804e1e82126ca2f049a357c4fc8d50945f37744fc8d7a941b37bc6be89f98a56052c4fc49ff939627544f8824d059b357c1e58d60849b009c11789d7204e05dc0c78193026a2724166824c93e337741e58dde93af009c1178097838a3f2c04b49d58c46185471c49cb9bde0f2c6f849b39c0e35647008e031bae184411a852b0796009c4b78af516e61e841378de8933f38440a68d809333071c6af8def0fae37724c2c0290fad25ee1c5865092f315ec1d448db805218962c586230c491f16311861d1c6d175606787c88a971364270841e870b152c0e383c51bde357c6ee83851c5d152e6f58dd91ab638541c0822f004e1874813825f0a9615043a187c50ba91f7e3ef89fa907301d400d483392b225bc36c83988fd7071c6be8d510fae35ea3f3c5191d7d1f96366853c8fc713fc0b747b3812a3f2c0e240df8f66037a3ebc6510b2e1dd6117838b8efa1dc40e243858b2e0e04117861d204d03de7a385150eb5003601a807101ee01643e4801901aa033c06b838b001a03243ba81dd20c60e140a48d7d1aa2361c6c080290c46162c1e3862587662d243dc85b6870b00d483184210b4a07743e480cf05be01c43eb86250bf23bf409289ad070a1f7e4f486b98dae0e621c2c3850702064c6fd86d513f1189616f89fb0fbe0e0431186250c3a27a46c38e3f1c6e171c35c83911d6e0d144ea85e7054615e471d47df9be2185c7b58df28fb737ac3118e128faf037c038477585be1f5c1c08dee801b03dc01a805907161f2406780cb00e2094414081e903ae09a413980c104fa1f6c21085ed01be00340a48d7b1aa2361c6c08d25004e1634328805d0eee1df47e48771012641840bb82b90269003641e883913f627144dc89e906a60e1419d800d1b0e35846ef8e131a6a009c328801d00ba1dd2006c1f1107220f430b820f0e663ae439e82370472009c2c6800d0ca21df43b890611eda0ae4357813513fe0a7629183771d7d00366c08c3b187e34bc3ae8169003a017414e800c81bf38b41e38e10801b037c386800c8fb71f2406780cb00e20ebc1e083830b0a15442ac85a30fb61f7c3f181491af635446c68d8b004e18443d447e393f6185c30885e71c811f6e6c38d611bbe1f6c69a8e390292067c0139061003a017411a872910661b8a3efc0cf00e21f7c0a48d7b1aa2362c1d58611046a1c44517819515dd1f7e3ef81350a461f8a3efc071019e035416f812505ae0c5c0b687df0fc214543f1c42307be0ea23f0c9ef1362062c4cf47df886226840cc89f087170b7c01a80710a56053c1c580c90fbe07b483187c28fbf01c479087d913f20f146f585c11ed6283430e8e148717053c038852b006a1f240f481d704d2030413e838b0f851f26099813706de148c75f47c380e21f643d989f88717033c06a814f05be01c41e083830b460e2c09a85231d7e108c18b84d3055a3d1c7c7438b819e035409282d7062e05b41c583cb133226b40c589e88717361c6b08ddf1a6a38e40b48235132103de16f803500e20544028838b01ee1f0c6af8def07021f240ee90631c5a10847088623078e00a42c58971076625645a483990f7218b43d18e2e8f9337bc0f68ddd1e4208bc0138e110b2e409c0e2861d0e5638bc7e4809500ba3dac69947c380e20b7c29587c90f8607b23e4c0710a560b7c79087d9103e26044b7801b09520f141f389791bd6107c1c084d9099e258423c860d8d1e0e6207bc38b00a200d403881e903ae03dc6af8e2d1bba009c2c6860d20c23db415c8e3302763f542918e11083e0f1c1f38ed68c1b1634013872f0eb2183470883c70765183676287b90e561f1c2c683c10b461f2471840f780e203dc3ec87df0c1903de1e0855d0b46006c1f384230a4603dc09d460d80e214ac3ec8e13079625ba07bc2b900e20b7c1e083830b0a15742d180f700360f9c03384230a2a14ac7b5896f079635846ef8e391c6e009c83082350c1a1714820438d8f8e17c21c5c05102a20b7c01a80710032035406b811507160e346f783810fae07748318e2d0842384431185a5078e25c42fc8efc8faf37bc6af807103da3774790822f004e108470885990b2e409c312861d1c6a38bc2b985c70aca)) (q (ReplayFast.packedGroup 6 0x171c7f245f18ffa23943fc86e3004e1ecc21985f1019e04dc15c80fb20c215ac3968e191e2a11dc3cf82e88dc73764014847d0b160ecc0848de51692379c3dc86830f0e378a2f8c05d004e1ecc2198d81003a17c415c82c1026e386c06586ed0f8216dc2da861f0ad638743418e188be300743d9802700ba418439486e3019604cc0bb87da8867009c02e86511e561ddc15c8fc9026a05dc049424d87a20032084c61f0a52037e21a878f0b6d003621980710212037c126800d1aa607740ed81d71ac2355c3118d571ab2050c2a1c3810fbd10ce12681dd00e2003408480df049a10cc01b906303b6075c2f885428f1715ac2da45f180e200942f8878b02861894701478b82f2272a2f8cde902f217c22a1cdeb1bfa05e40a18381135a26cc4f44433806e418c6d2802903ae36821c6c6230b6d0936006838d049a349406f81091aa610cc2a181451abd150e6ad89f709061a346b344339ab6354c6ac814313ee11fc6af438d849a0e34006810901be07ac2198d7b0a8607ac6eb8af50be3050c4e5454380521f5c6c58de8886707ac6928dd91bd637f41178c3d1b4a05e40a19034871b07a4126c24d1aaa17c46b08d5700e2003406f81090c4616346a98813008e0e346ad86510eee2d2439887b908650e362c6802b1faa1f0c6b38d631fba08c43d2872b0a860e322f8c24d1ac2003406f80711aa635542f88d5b03ca381a2f8c02b00723f543e18d671ac618443d481e51ab109362f880df021200344d4824c886710cc2d983e91bd909360388ddb004a204c0648179049a272c47a81ed150604147958a6f1bbe375417a858b0c4629dc1d9819b0f15272e47a89ac935317c406f8109001a01c40f289a913aa2dc406088f5135a2a0c08289cb0286375a4e5cf2b0fb6017469749a983ca36946d58d9f1b4600a42c786511e56165c6d787770efa27fc2d087310ee2071411589a9050209f447a8a870c3e185c6da8dad0d6e3ea24d4cd7d11c2063c0c8895912de10d436c861f1b69253630f8dfa8f4325b4082894c8be3003406f80390f860f042c28fd5021217c40f287a0902723844b68105020637fa3d0c0f711ea1e844d68a83150a12bc6ee89d71bdd17c603885f103da03dc47a8d8704fa05e453b89ad03362a122f8cdab1b3e36bc01382350c2207143958ec50f8e1ee482e85f08f9715dc1d447b38b1a165c70946ef91ba040c4a94385845e1eca166c03900b1037e03880df070a0b3206fc03720c6077406f4385870a01c400686ef03d6037a377c0391e420f0451789f10b0a07944e5817913ad0e16038800d02121f2c06f857707520fa43778c4302f2204c4d480c91ed60e124d4c07103d2037a409cc430286037c46a81e902fe204c1b4838111bd1f2e01c8fd51e420b6c51789f10f960afc47a814302f226a2703cd8b1ab137fe4868db312992dc60bc8d7c941b0d1c75849b386d205fa084c9b3141a356c0068d531abe11fc0848b709af700a46bd8d9e9bdb159c1d44da19b5618946d04a0d9366042400680511419376e6cf80271b4a35ee3eb8da0941b01c43ec8d7a93ab283457a82bf13a936ce1b7817e93ab275457a858d004e418439787590ca205e46d24d8b857e3caa6c3c90d05b6283457a89ff129934ae14680d8936700340848d2b00721f0c8318f211faa01c407b88f5061e26ca3d0c1791b56367c6d787a11b4126ce16d89b31b162dcc6c68ddc9a57361c6af410980e20424166cd2b00723c8416648139bde0f146f547cb9c060f2c700410982121f2c0ab881292ab069400d4813902601c406f857707520fa43778f6b03d207741c247cb82120034038815901be15dc1d583a90a02152c34984788213204c7b5800d00e200e47ea8f2120c61f0c1e088f50b0a15441d483f9084614540848157188a1a6a084c13d12aa28bc4f880cd02f204247168e3d0a56120454a4109804a0f2c7178e331c62185c2e282c7046a17c408490310f95369e23f84811c35363615f80511299362e6d48db31b3e14ac1608b3296e705e42958a84902700345b9881300e2357c6c58d611abe00346a98d251ab611fc5b8c0710a561f645b84d8b9aa604f46c38d5b005a11fc2c583b50ef23c0c29584be9b0f354c01c8fd520c6359c6aa82c709022cc46c2c2fd05b52dce5b9881300e2349400687d903d203246bd4d7f87520e9c2bf84788b731ee42dbc5b90a8216da5b9cb730fb235fa6c1c519030135fe0388813001a01446bdc96f1af635f647a890c9af705e42958da89abb36947098dfd1bb2386401282bf0ad603ea698c57b1ea9311623b8ec896e7003401c8fd5078215441d5830f16e5204e0388813188a3494695cd5b078a357a692c0391e41311602588130aee0ea41d5800d00a201c47908c430a0205e421083df1f661f6420285230c56244c21889148ddf1bbc6fe4c439b520f146d2481380e2204c01c80de987f0f8c0334c3b987a31042754b7382b227e623b869a93ab05e46d548f58a460602409c0711026037c1e090630b0a27e2409c07101be0f043e1855107520f7c16684230a4601c400683c11faa1f0c2c2855d0aa20eac1d4850107be108c290851503ae079402888130036019c18d88f513a928be6d483cb1b5523d60b988f493ab0b6c4888909123219ac70589ff1bc9204e0f281d700a2032c07382db13e225544ea805d003a) (ReplayFast.packedGroup 6 0x3a9c72c8e450ada3c6a219c0051ba205443b88e93018e3a741e28e93043235cc06380c11a96075c72c84330a96146c24d4771806a08646b987ad018e030474e8d4b07a207a40eb81e503be09f47538e591d0a39141e580270b1a053c2b6801f0ee227a407d87bb05c21c7c0da47ad87a20162376c0fd075e128423f8e591d0a0b6c0a382bf13c100164c080051d2611fc07e84a1043235cc0bc814507921bb447a8057135d1bb647a8a82800b1bb474e82191ae605e401283d303d2075c0f281df1d4e39647428e4520421eb42b68729000a1c7c0da87d78542311475646ed930205141e586ed01fa075c0f2805100aa396416d8e85057e277a376c3cb0a5608646b98179028a03f437681571d0a075c02b88db1cb11df6295842902f203f41d7877c843307a4753894d03ae396410c83c307a23a4c2e487708433077c72281e91d4e08646a5801f0ada079474281d71cb202ec01980590fae366c62281511d5a3744150802b036a3b1c81047d783ca3a140f48ea71d42077c722894d1e8a1c7c3dd877107960f243eb8e9c930307a4753494d8b1a1f0246dc2db1b19086605d82191d3a1ecc0eb81e503be396472288db07963a8246dc56d0b1a3a1401985b30f761ee43df871f0a523c547a28e931b360f4462280591d5a04f40a882a105d20afc6e8481381da0d2c3fcc5051d61086602f80bb00660f6409483ff0aae3f4c7ba83a7003608647bf47d7881a3a4a3e0c1d71cb11ece3118e750c223aa40eb8e5908323a4c1e386510eb21f042c6877183be39142b685b48dd7106475446258bc218fa122c2450b4a3bf22eac0cf0dd63e822dcc14705d509363b88f4c81af00b47cd400d8b72035c0068071049a356c2ea8d53005a0f0c0ee81d71ac218946ab45d58b721f5c12680d7006e00341e1807103ba076c0eb8d611ab2355c31183810b6e1ef43df8f5b1e2a097c11584210b4a3bf415c82eb029217546a842f785ee0e423c3c28b05591e0e0fd85648e63036400d45af8f7616ba30fc477075916e630f85b9005201c406b800d078607740eb87308eef096c04a81ff00b6022a398cdef0c4a38b230fc5b9075e035c006861f00e207740ed805500ae380c295814f0fb2239a2acc5590bc9187e03885b9005200341e1858b07662d243dc83af01ae075c02a85b70f0e187c398847d0a561e0a2dcc00d0eee035c2dc87b300e214ac3fc81dd1c251fe606b800d07aa076c02a80571c06053c1c088e71f3a237a2dcc0710f6616e400647db804a40fa2dcc623078616e23ebc05700191ece06b800d03ae0f446f5479f86d20e5a3c7c52b1331037e31180de8f071f644c0410b819a042a3bec8f50fb2244a3bbc3d11c211dc678187788ddb239c6c188d48c2f0c6c0b941c780564082084c2c70902109206bc00d0b86003406b8109078635846ef8df1130a185a084c0d703da003403881c707860f443768025021237543128dd8821304246f587830ca21dc45a487b90d1625342db41c781ae00340e380708ee3009c70d87d71bf11cc63118df91bee1a0c6fd41c783da013c02b83c307a2071c376cd551aae356c2c7c6230b9216da0e3cddb038e375446d8dd8838f009c2c681091bd619442c781c7169237d43dc85b70b6a3fa430485671be6171c7bb45b98b6e10d63de87310a5610d2084c7dd0c463b142dc40d7801a0f0c0f280d70212377c7018d8b0c2f0f44709410981ae079400681091aaa3564015858d20421cbc3ac83c307a2357c7cd8d5a8213035c0f2800d00e2042430b8dd68be3051c16185f08c2f015c02a83d11bb2377423f814711c917c624089e08213079402b805507860f440848dfd1c021e0c3288e0b16921ee43c38e090d0616dc30f8e0c8213009407e9021057e1cbc76287590f7219447088d5d028e16dc30f8e1d11ba1a0c16d40d7801a01c406b8d551ac207946ac83d11ab60f0c6af81090b931ee4294cb490ca1042680f8d670b6e1e1c30f8d650d0635a206bc1e5001a01c406b8d9f1b460f441e18da50ca22d243dc8f2b13fe36ac6d48787021236c43418db4843b149475f40d7849a17c40f2800d009e015c02a83c3043a312c6248e131bbe380c7168029203e19442c787b31e5638f43be8e39057216843b88137026a071400a80d501ae08ac7d785231f6613ac04585c904ea084c1bb8606843b0794027805700aa0f0c038821d1bfa375c2c586511e562d2415c87b9026e00547f586171c0908761e185291bb200a42c583b316921ee42db8fe90c1208746f04529809e015c02a83c300e21ecc2948e110ca23cac5a482b90f7204dc00a8feb1c5e185e2b486170b6514a6027805700aa0f0c37682b9026e005406785291fd6267c0a68d890ca23f8c7f446ed804e41843768ec50f7216dc304821c8a53015c02a83c3002a3fac37682b9058204d403885290f7216d42db8fe90ad6187c7228e430d06391a294c02700e23b145a481c50ca208d470a8e170c2e23a413a8633010e3874385852911cd1bb601380fb20c215a43978e150eb219422f8c1e5001a015c1e18071049a17c43bb46e396921ee47d845f18786015c371804f00aa1bb40a785f08eef37f46eb84331a591bb67088ddd086634ca371ce131bbe10cc69a45f18be234bc6948029203e162c328858f1e5634f45a48d39057216843dc81370f0e3fa400c8d3b1a6e)))) (q (q (ReplayFast.packedGroup 6 0x14ac6b98f8912dd07060708ea71c8a097c0708ea71c8a001473a8299082204f40a881551b363a140108381038206d2208c0351fbd0b36294871c84bf0f6c49f8245806a0f6c02c81eb02a23a1414f8d9a81c339142c583c90ada038474285b50f761ee438f8b491e8a366c0a880cf048a0a6415080f908ee3ab2122c1b500020eca070c155006a01640ed8e5907920382114c05b1d26032c75081e31d4e08a40f08e84845308a40ea8e5884530f2401a82291b360544070805884530b7c1e480051cea036c2c180e107560e041228e9d0252352c388816911f103860028e7507b2163c74e405b81963a8402d8d7307a208a472c8035000a39d402c813d02a205546cd8e8507020b3475381e3081a391474e8419053e3aa4118861504be03843a342cd800a39d401a805902aa3a141c082cd048b0f2c29588328453001473a83d1081a077474e8ea70832188c1e5863f12e1016e06583d1006a001473a8059027a05440aa8d9b1d0a0e0402d8ea70216043c72c81d51c8a080614f8f4503833c74176410f804e08bc2c690268217188c309854b1d39016e0028e75006a01640aa8e85070205446cd813d1a1a34240ee8f2103c6396424884951c8a009c117829f0042042c80085410b2206d4754871d0e4210443818f5b09d6025402d805d1a95016e12d81ff012a016c3bb8505010d042e39680e19e2a0bb2065c0051cea37440658d73004a0804749803901c23a9c1ea81dd1e42016472c847b027a07ac1178e85057e0704819872c81c308047498ea1000a39d407085871d52102c74e8623079608a42db40e184023a4c6e880cb1ae60094085810f1cb20f440704229800a39d43118434821f11ec01c8d73000a39d411783d1038a1f0c3958ec51d521f1c3dc86130c41042e1008e93007237440658d73004a001473a810f1cb208bc0e2872d1f820f4402c813d021604f40028e7502ae3a1415f8228821f08047498dd11d42038402b81db1d0a051c1dc88e481c308047498039019635cc0708d4b1ba23a8483181db0a363a1424f845b048a1ee43df87031e2a043c15c82cf04561f6a122c1d51c8a15b42da83cb074e0ffc74e42019ba2032c6b9802501c2352c750847f0402091472c81dd1d4e07542c583c91c8a0ed42b686e2848b11fc01280051cea08bc2cb84131d4e1dd4122410b8216366a122c2451d3a15dc09444138b2e0f241c583b4840308041ec8e9c840337443be8d72819703846a58dd11d42032c72282010786104c72c81dd1d4e15b41e88e93005a11fc2c586e30769104e02b83c308260f447494413805606f40658e45000a39d42cb86ed0a5207ac3dc8ea70ada1e942d98ea90f66103c74e42019d4237440708d4b019639140028e7504023a140ed81eb1cb23a9c015856d08263a4c25083c9082f11fc4b6441388261e94375441387960b362068e9c848b11fc1e283b4840300cc02c8dd1019639140028e7504021d5478a8ec50f7e104c1228ea703ba396401581c10e0e08c43758e92848b0b7c7228033000a39d468485ad0ada07b48328245059a3aa2209c033000a39d415c82bf1cb207741228ea71d5215b4166c6130b0e16c2100c10f0572080415f8ea70577077472c420185be04f47228033000a39d42d6856d03da091475486130b0e16c43dd871f1e8a366c1c087d705d9043e00282cd1ce9032e02f80331a1a34240f081d503c63a1472c8ea7028e00ac81082bf0e5a3f042c18f130196043c23f8e9307a2128c20984171e0e140480d40e19ba23a840028e75040235cc15d80e103c207540f18e851cb23a9c0159021057e1cb478a82cd870216e2070c03300d2001473a8e450446007c101805901c20c3c74240e1827a39140028e7501c23114756838105420bb478e81ae81c30b7c7228d9b019a0a7c48e81af05661c8c2bf870d0756119407042bb9d42015c1e18dd1000a39d415d8e59059a3a140f081eb1c8a3a9c00f82030ada16343b9871d0e3e14a43dd8e930b660f4c3118e9c859b0b7c0a382bf05b6237215dc069000a39d40ed81d51d0a391411181470406235a100c20100ae08046e88ea107a23a4c250847f028a2392100c08f00d23a8410082cd0576374421986e711ca3d2423f8e930072418c17d82da8dcf051c2588e8512220bec08086ee886725b4470810312190b366e88ea105760b3447081470f420bec74242cd800a39d40bf831706460dcc1b48225059a12c4492895f04a624ca166c8d911be094c46b42bb859a1282100c0051cea023c0348dd11d4210cc6cd81571d0a0e040bc877112160e643608201068a0e44103c323044908060028e751ba205e41c0890b0e2a39140478d071a161b9c103820105763b9435f42bb869e0d9c1b2836b120e242448c823305761d94357477182fe06046c183690a3e25644b084ad12bd1c5604780690356080c11186e7923e26cc4824433800a39d402e8dd1004a01a4066801d0e2a05a40f08e4504460674101880900de1bf43734005800a1f0210cc0d708fe3c643bc400583ca3a1410c80051b3607a40ef8ea71c8a16347a2856d1e1508662198e9d043235cc01380051b363a840f48ea70792163474981e503be3a147228f450e3a3b140e282350a97102c75444339d420f2c4c040059d4208646b980051ba200d40a880cf0ee23a4c014843300b20f0c0f481d703be) (q (ReplayFast.packedGroup 6 0x1b6c4cf46b993be1d1c5b7430986121ae25b7c3090d722dda57ac46101b11ae613f86b88f9f0d9c3e749cb861a272a3a3c74712e52b1e1a1830107292b1612a81f10ba601b41084ac38706418c16b4a878bde28be1b185110d651f6e28b85388e8f277c5448747143628bc3ed830d068e2a0c57c4a8587ce019a541c36704da0e42517c5d50d9e28ba53bc0ed02d928be3ed89c516f20d7c2888a2f159129be2178770945f2dd45b786c30ba610bc3d64a1b8db21f024fdc55b1fd927de1b2839093e313fc15b43b783e20eda3d6c2550f59278675d817a93bf2a244ef86d913fa06445ba49df8baa25ca3dac4ff0f69275e18183948bab0c2c2ea49d58dae1c5236fc4fb0dbd13161f884c50a611ade18d83170632072412486b705ad272e1a38394938b020477549bb83e2095410849b98a2e1b3429c49b389fe23824a6c3e71299177e0e88fa28bb3177c2ec8564935b0d5c35849a98daa267e221853c85ef0d9417b4999814a091a3bbc6d70eed1d1e3a38a88930316cc244496f85ea0e42302c44b09fa14da125c1f304ca02943028375049525b60c58a4c92d706dc156495f8bde1aca03bc0770035253604d8066924b15ec1d5490d83262dd20e6c1cd05a9114e36a8452921303c423c48f189fe191c758807b01c6006a472c57f0751238628a84430a6d236e1a688da91bb117c06c445388a614f246dc4ff0b5d20ce27f87a08e8f1d1c0288972901303b415847df88b612723edcb75031a29323ebc2790f9b1b5c3e4c30d07311f06222853c8f6b11147da47b381e20ac23d6c5ef0ee11e9627f86d90f43145429c47478e8e27f23bec6d7072d1de63b085308e8f04f40c481910e8e25cc5ba87790b5e29323bcc4ff14991dde18183988eeb0dac3b9c6cf072d1dc63e686b28e8f0d141a68a1b0e8e06540c589ac8e8f27a40c48a768e4b146476546ef8d4619ac14386ee8e2b0d9417c83948c970dcc325470d86460882380c0f31d611be62d986b48ddf1d9435a46ed84da0d9c1cb46eb89fe2832373c66b0d611b8e36c86148dbf144c29c416b867a13d403680dd02d5192e05087e68c2b13ec29c45d584fa0e622e5c0a1049516ce3cd87f28b5f01fc0b9458f843e152e0fb85e48a8f0d941778eb48a870724123454189fe3ba2266c4ff02e512860a88fa0892b0f54692449180763b0223bc597038910d60688296882716342b686230b6510463bd82bf1e810f5e2c685b4876f1d74399821085db102c20242cd8b060eaa15dc51f1d7d097e325829684b71e6424242458ada052a0fec5cb03f908a6069846283ff15dc1eb8128838316444b541af854215c40da419d8c460f1c2d940e1804e03820a5c01f040628ea087c47b076d042e01582bf20c1038602e838481bf1e5426640cd827a016e1c082ec804b045c06c4005819a0094722805b1d42001473a81d503c2078c72c8e851d4e042c06f83cb1d3a02f46b98381021d037e0028e75019a016c02a80251c8a078c753810b1d42078474281d51cb201442db87b91d8a1f746b980bd083218fc0a789fa819b0094722805b1d42001473a8e93019a037c0ff80e11d4e162c1e4805103aa078472c8e85029635cc05e8e9d0c46053c2a1414b805e001473a9001045e1cac7ad838104b5038601281e31c89037e0668e93004a391402d8ea1000a39d402881e103c63a14753814f07020f244dc89e90fbe1a6c12a8581138a06ec1b38eb6819b015402d402580b63a840028e750356009405e80b71d3a352c111801f0406033474983c501be0f6c753856d0c461dcc2c5871f0b5d037e750805b004a02f474e80b7000a06ac1118e751a96080c0668e93078a14ac019819d10f22b146e8805101c2052c6cd85d51f7a1ed41d340cd800a0f4420c80df0aee1f2c06683aa81bf39d474e8ea90c2a3a9c31f83cb158d009602d80051cea35cc0128e9d0186352c00f820301be3a4c0d78ea702161dcc38e87211d8a3d6c3ee82611cb20e0411441af87b210f43e540df9ae6016c0128e9d0186352c02e80051cea080c00f83d91d4200a406f8ea70f960fa403986f90e023b143928a3b0a82400415d40df8ada1dcc1e4871f0f763ec2012c0251ba235cc750852b1d42001473a81af004e39640ee80df1d4d06be0d78035048a070475342459d42001473a80df8796037a114c1db1d09070675080051cea343468485770f960eac28083df01963c8474983c5130a0aea065c45b1f2500966b9805b1d4203f401280cb1d3a14ac0d781c11d4e15dc3e583ab0a0208a41e28e931a4a116c834422981fa23d415b8b728383016c6b9802501963a74750852b035e05e40a280fd079601444e541af800a39d41e183d107b63a4c3e48ea6833b03f47508e93094211fc1e28ac281c33a744dc83cb078a3a9c74985770f96128c066c5011ea9032e07e8d730356016c75080051cea030c1ec8d4b0446080c0a2817900a2269c4dc81811b06147c4de84ad137501be02e8203003e00940ce80cd02d201bc37c87010dbe1c942a38a3a80b73a84065805b1d2608a40708ea71c8a00d40028e75035e0f0c1e280591d3a05442bb83ab1b3604a46a582230e22080c0b488f0835f3a84065805b1d2608a40708ea71c8a001473a81c10ace15c475683db048a31140ee8d9b1cb2008412f82cd035d097e75081ff0406352c0948e9d130a) (ReplayFast.packedGroup 6 0x2722425c84b03d233d41e58ce690970f444aa423f82c605940d28043003500f601e8429109632443828bb9017200cc27484df02ca058405a823f083900f63828bb91096324405c883b02ca058401e82630169212e3b1870517720cbc18e8251044202dc41dc15f02ca021a3b1c16302ca1d8c789482f806a308a3b1c039085213a426f8f508e0b20bc5f3842909d2135c034840509be00cc38282ed047e1d8c20e482f811e10a427484d700d2101426f841f0ec700e43b183d118991c160b2816100661c14176476d906a062443347378e6e1db237dc4b1020630722e4c2311ea60702209c2c715b90e1e0bc890684c312740bc847f1221048e2ab801a80d70bb403580ff8af60f6464a406b9a7601aa04ac123174501ae197832502ca05840358261012a092405a816302be05940b0801b10c2213402881891061025603582ed01fe212c6a9831d065e087c20986fb012909860358413063a0cbc6a9821f109603fc17683870df601ac07f8d53063a0cbc10f816102ca08ac13080b4870f05840b2822b016a0254130c38704c230c41188c5084c3080c1304387973e08c45de42618ec60144417409589d2137c26b84e508322ea461d8cbd0406091431187211eb609841c38ccb0ec618b443e406b863a0cbc6a9821f01fe17240358095040621fc3b1470997c608bc6354095986208bc5e6406b81fe1724192832f048e0c746a9821f05da13a40af84df0ec6155c2b08873109a080c0358c31179a009c21180950e121cbc61a8c310fba31222e4c16302ca006c192832f048e03fc5cf8b97045e0324405441389d2137c1d7841f075e0c741978d53043e212c07f82ed082620ec37d816302ca006c2e48955126e080c6a8493782ca0584624862300aa02d42fc88208b930f1c1e28ce288270ebc27484df173e2e6c2098bb518ba1072209c3c70b92104a42fc4190491212e49b816302ca3c4c5d680ff065e058c18e8165043e01c41018051003620be0af816110be212c0c4882e926f058c0b28f13175a03fc1978163063a059410f80710406201c00d491b8406246a37dc2ed065e058c18e8165126e3172039c6fb00e531762b985c7186b18ac2f34ba38cfe0b6249bcf13043d214e429892790d2247c12a896290d3094c12b892690a7246c49b825912590e160138384907713a426f841c8fef171c7b040ff98e603fc3b187eb834606940f6476382c6059400d40ff861e32246398c8d05da058c0b080ff026604c416884e502c234dc7df86b881ff058c0b280ff0036069462e40ff982600ac6398c8d0b1a0bb46448d3717460cbc0b1831d02ca3c4c00d821f186a007c2b680ff0fd60f443b18c808fd701543fd40ff8056067c0af816110761fdc429887910d201ac07f81010fd534de1e183cb190a335e2bd8c94996b16242da4c9587fa0ea2639c16302ca006c17681a3063a0cbc10f85610ae617042f34be990da062c4534bd582c6059480c4bd18c1616c24aac1610d7121ee02e80728dc33c240d945dda0820712176c16302ca3c4c176831d065e08940b1832502ca1b845ea85dd12aa09222eec5dd02c6059469b8be910f63404118895518dd21ee69b887b02c605941f58bd118e6335c118895518c92f460b1816512aa2f42639c16302ca058405a8441003631362ab83a897d334dc0b18165177a08c44aa8b9e8bbb2fa42ee8bb897ab1b84176831d065e08942748163064a135c0b28405003606941248bd517a234dc5f48cb517712fa6101820918992f465e88233045e31ca5e8c4e909be135c2728bd104622fa25eac16502c234f2370c2ed063a0cbc11284e902c60c9426b816502c232445d18c95186a1b841058405003606941248c5d1a6e08d45ea8d3d887a02d2176c31d065e0894274816309ae05941768c911746354c61a820b0dc2101469e801a8dc330d4105816302ca21ec1f58c850036155c1ec83a885db058c0b28f13064a0c7419782251a761b841238d4b02c6059465a82ed003532d65cf8b97173608bc1028d3685db0c7419782251a9608241768d3d0412155c403844107510bb6370855709d2137c176841e8dc3352c18e832f044a34ec27484d7081e101420c840f02c605946aa820910f60fac7898c65196a006c0388597005e155c0d983a90e3a0f0c3704d55881e058c0b28161175a18746a98b9b040a006c2ab887d075217e402a80b49aa7058c0b28f1290f7058c0b2887b0035352e18e832f044a058c0b2801b1772068c62682030aae352c1d48d5180aa201a6a5cbb90346313410184e909ae101469ec43d100d0bb627484d707a20bb41d44d3b82c605944aa4d398e3e1eec2d84d3782c60594439801a8bbb08145cd45d78bae17742b24d35834e069412340658a06019402f84eb063e05ca699c1990336234a697c127025a006a696c5090d46056c27986f69a530dbc28f812f1e712d96283850916c934961b7811b02fd343628f811d0301342e28f811d1e71342603e801a95130dbc095817e93c310ec80e496d91ee0634485490d86c6278235cc6b9151225b44868b4a9a0f15e42f3855f0cc9310e33b851d08e530f628d8117093d2dce077871094ef0d2c53b4b718d9619dc35d4b6f81fa023c0bd4ac789fe3b424cfc7ef0d6125b635c8a8912da13fc4cf49df810205ba4cfc2b712e525b64b68b4a8e8f0dac3698ac68db7))) (q (q (ReplayFast.packedGroup 6 0xb8c6074d3783ba1a7269ac34706d20e56185839496ff2dfc56985d3171d3406291815f1dc214141ef8ed9179933d617d82d699cf005c00980b485970b8c16549f7868a09c43ba429385260b5a3adc4cf0eb525be1ae81110cd604147c040b386e602cc69a42958d4e0a5419a428f86ca25ba088c50d051d043617d834504e227da004c1110012043221dc43b0c49338e1738b6699af0da47734cd384e20da41a28f7a9983041432c423986ca0bd41c9421d843a08e2377c27f0d8214fa120c27f0dae14fa031c24100c51af617a83988cb70d642f7850d0ddd19661ae866b1f021b9a32ac65b0d79180e22d8fb88a8b19642a28654841f0cec10745fd8bfa180a65ec00f01152a56082810115291ad60fc8a84851f19ac35a412b8256049400d41fd8d4e0a3a031c06303f92f362918bcc8bd319cc0af8505102617a45cb89369973068c0d482ae825f0dbc0974bdd8a462f720e6c36f03991c061458700992b07b401b8efc87e31d7c1f849558d822552162c3610e7a0b12503c36b140d32461b085ef047132361b48ebe8ee32e2c3b88b409913148c7654a9d86be0d8454e4a078da2281a642c11911e9320623084a48bbf047c2ef4c7386d20e522d2c5a50c0d31be5cf88f498d70a2c16a4c658a46317679c803b1d7d314675c86e6989b0ee4624c51b083911b629085c7086611b21f2c5231e720f9475f4c3d806a04da61ac2711d6d30c60f680371f19073609581cc984719e43154c1d8a1a24ba609c4ab1da904be33f812f05b1303e08082ca81e7140c0794be78a0a3d525f1c137051a033c1564bdd86420a345e6cb9f1d7d03c633180f105652f262d0868087cb044c5cf41fb83f60f925dec323044d2ee63528b90940f17dc50349e18a4227825dac1c905ad2ec60d48b9a975b1aa40fb8334858b0b1411b441b8232106a10ec377011e08725d4c11311b92e7e0578fa4940f1484236478388b63eda056c0ad173d0cbe194831b065e1e0a4d8ca07020e26c25d1c32906360aba5cfc0a7003529ce072801a882b278c59f810314e50f961f2841497370a3400d4b9781d2006a525c08b02e51e0e77087830669257e1a9895e93933e440b9497b8d9617ea4afc35115bd0a3e147833482eb005409b40f381e605d2301c6030ac9236628188d892ab19e435d470186de0cd2339c34b0e0117d6339867d0ac917ce2f985f50ac924de1a58eb09267146c21147ad86c21eb233ac6c50ce901960af8064833b162c0ce492f86c2257a37dc5070df50f662b883d8924b118461e480986962022144c027200106860d0828890c3144443046e786ba1b9a425c51510951d7628a875c8b8f14842e34477805e11da250c035094116be1a685ae8e03140c380491186d21f9a153c34702e1034615380d08c3f15fc30f47cb87b61f2a484c04320c5241e1b48d0a91e3146429c48d99d6205cc02f8ef690c30d8c35846e78a1a1b9a425c3df0872108a41dc3730166061a417c34d11e1202e0408b728f6f2ecc5d884ea8ee304bc6d9475d89fa10e429a42c59d721acc35784c7058a1d72384c5230e0b028c75f46fb894e3b522a1c36d0a8519d61ab85ef04ae1dc2315c52506ee11ca307c6631211046e08d836f05a917ee2fb83b08bc33afc35c45c78c0219d42e644e986460c5c13a85e10449139623a892489bf14140b944338bf61592200c6750f6d0fde0748f6e84bf0fdc20084ea83a7074c79c40d181a2097a1eac4950a360f542bb84a30f96140422d904e819714041ef80ca882f00d40678151026d100e0c4819111f90f6615281b4879f292c0e241cb886e3eca0b2c2bf01f5013e01d813a807b00f40278165008e0f620b2c04f00aa2552027c03d009e01ac2018f72809f013c01e832f09be0c9427283cf00d600e401b8033006a091c24e81cb09d210cc6468c81182632240b2841688670f3c0358325006e0cbc019824709d2072c01c84df09ca00d424e803d02c21c240b285c7009610ca2e3cc0f045e2f220b2c0ff02ca0f1c1e58cb889d300e426f84e5006a12740b0892f1266241c02586fb11b1072e1e7806b007200f40e5803909d1166604185e4847f00bc11f416582ca3212274c4e909be00cc21343d987863dac03543cf9ed600f20e5c0130ae60cbc19285c70c5616642b283d90c0e0f3c20781ca87b3137c192832b09ca19bc239868f0c1d0f3e27484df0c0e02c420f438b8332064c4c642ed831a265a11fc59712f5072e0e5824684770f3c66b416598ca08bc5ee412382c60594091403d847600f41ec8cd2847708ec11f803317cd08fe11d882f047608fc0bc804b02c223540a28ce6847f011c11dc83b0e0a33d401e8cd302c6059400d823b19ce08fc2058cc107923b5a11fcbe7034a31bc19783251a02093c11a880a847708fc176883b0e0a33d40b2816300360694637858d007a334c2068cc1005e08ec1e48ce6847705940b080b5045608ec1d9838b18dd20ee11f82ed007a031c6694763887a0ea211fc03d19a60cbc0b1831d02be05943b180c51e2608fa3b1c03d19a60ffc7b94705807a334c197831d02be05940f181e900d608fe11080c3010d00f627484df085200f420f8705177200f45f3876308520cbc0b1831d02be0c940b28161047e00e41e88c6f00362f541e085570756212c1108c91048e20ec117884d10c23ef40288189031a) (ReplayFast.packedGroup 6 0x5f61e283c31c3a3a5c150857105661c8c78a817d1b2e053402d417d87863874150857105660eac232817d049d0ace0d8814b040a351c7b58e9482fb1c743918ec50faa195c2a6810b051237246b7817d0941093e1e183ab08de41440d5ccdf19960f14678401d80d61a1434481ab003a093c0f18c58849f01ac1ea4219857e0ba43aa82191d8a15220d5cd1d07a90076344806b07860e0c0d5801d063a0f5210cc7570eaa1f4c7628b92835730b41ea401d8d12166c342868d0b7a0f0c03581bd035604dc00e824f057e0862127c2b31ab60abc63583ab075211bc195864f0a0215941f084eb092611b43404219892a04dc150806b00121704344867f09262c341ea84d719be14d42188b0a803b06ac1c181a900260f041d583a90cfe032c18e8d1d185a0abc150801c80d700241e181370b7a1a34342859b0d120c7c35386a919e6347c6708565078a068c0d28cb9199a316c63e849507060a8433f8c2f003b0afc4474009878616f42cd868903fe0024206801d00d60c9c18f86a706621aa45f7840b0aca0ea468c81a3034a0ff41138c5b18fa093c689820b046a21ca035c00903fe08640f4803900d508661ea8008803b00240ff8689178e2f141ea400983fe170409b868d0d0a1a240ee81e303d203fc11180091a9e351c69f8d431a9a350415085710b2e08140d8871d1d8a11dc1448d23017a0e64434891e801316f41e183ab0f960fa40ff80ff03c607a411186890d0a04dc0ee80091cba393c6f38e5b0542007c10181b30e421bf443d8d6b006602f402c80f1123900263e583e903fe03fc0f181e9044604dc3468689001200740a78e72803b0e040a783991d223a8c71a85970416007c2dc891f017a35c2004c5bd07860eac23281ff01fe078c0f48223026e1a343448545003e007410c8e351c8e37ec6c78209001236d40a88399070226da2a2c5bd07860eac3e583e903fe03fc0f181e904461a2434281370b821a3464e85451d2e3abc73d8597041606cc2dc871d1aee3b1405e84770732249a2a2c4650a8932762de83c3075611943e583fb07d207fc07f81e303d2088c09b86850d1208647248e351c8e37ec2cb82090b7200246b48db5006602f402c80f102a2363c0b782a302d228822dcc28910f61bf439544bb9e821c1a004c47f0ef60afc3968fc11e2a3c0c00485b9032612ea4c2c29f0542367249fce6b193a327c1ea421998b631641ea8e1c828b082c0f18e34826f04dc34686891d0632c465983d503c607a40ee8e7f1c1a399472883c5005e165c74080ff03fe3a1c6a281b30e3a3b1414481c11ada103c74441378d1a1a143448e8b196232cc2de87cb07b60f541d58e7f028a371c01a81e303d207747068e651ca215c410c8059026e033c49f8d4502961c747628b490e0e361c15c847b187924fe6598cb107aa39fc05b89851ad904de2808e8b1b2a414c75e83d908be04dc38e82b91d8a1c1a10cce0d00a205440788d95054a24fa0a2c6890d1a32cc65883d51cfe16f474183db201607747288597028a08626c4c03300b1361e2cb8f649727195c2a6810a8c37186c30e8e728a8b0a842a281ae952b1b1c5c94975868e2a524b8c971085625d24b4c43112d1360e0388e9f05423a022a2cf630a89360627d8ebc99830a1c6604d7d887e3d1a6bdc259071135ce170838897531a8c0f88765125d1ad61b1817a8bff039c5d443d980420f62055c0ab0d6907ee2ff81fa9acf00bc78d46218b0e1882561c04115852ec61a58b9717620ad26b2c35d15ad0a560b1829498d73c7c1c18c6a9ac731141564d59833620b250cc1931ab126ae4d58a1881e30c1c078402581ca00926b0c5090a1624626afc4dd09ce108a26cc51b0939109e26c84269abb16ac2b244e189c2134c23c4d5b86420c5c1574015802a022a477c1a311dd2e1e23e848e96af1374273841c81e70d2c079428d8a4e0a324f5cfa708091c060b0870091df069c11048d5902625b201ec5cf00790096230802491a7234c4f584af16ad234e25a84a713d9100e2018a05095e2e1a201c4b5094e282a146c28d11aa065c477428d8806063446941d38b52417c0e94025851a00924acc4f112ed23e64ac819911f12866433818d109d26ae0c98199108d0e2e0c68a4685db0e2c176838b1356065c50c438b83360e2a176c19105d91cc60ab81550e6134ce0728b9e91ef34cc47b819711bd25b64b68199032623ba5cdcee117360cd226fc08109bd35660c8883496f713c42778b7a921735640c8819b1215356646a819311bd109e27084269aaf141c2424175801e05d26aac5030b5d354e0518d0c9aa3028c692473587be020c21e8f24853726ec39a892e841f0d4c28886c50d46096419c81f1125e1fb43fa879d1a761bd4107829b0711352e1b7870894bf028c14e49bd94be06244de406380c61e7a639c30b18e5339e29183690e0931ce1cc827d130d10561438d3a81ab035420a4a958a0605ca4d8cce70ac9013e05a804e85a30d1c1b5839481ab2a544d840638c560d1c63983770a4a3ce41688c5d053a0ec40af86a501aa0cd4031821302da310c78b4d3d82aa3ce205ac015002202d206ac0d50c9e0a5a3b7c76f0dcd1ece33187b28cb707c432d411186ba04422ecc6710cf61762642cb9f190a006a326c5a70c9934ee0f8833d0dd11e7e1a3879e8a7f09fc29f4c0f850e)) (q (ReplayFast.packedGroup 6 0x31b4018c231006100b60f1802d0256013c65f412b805a078c11f81d50a5231b2027c1e303aa077c0f0802d063a323a018c38d19f100b611f8b491d8a07840ef81d503c60c9c19683fd00620b54016858d0fba013c015810b03822f646558ca501ae1064650404f8d4e137435284e3182e2f2c0278c2b079e306424e802f0d0207042d08c26809f307c160901f038630641188419184d00b60ea8031047e2d24608804f072e318c01683b2809f00c40ea8c1103c23184196832705aa137427183e10b4e31e4634849f09020b0c2f88057166100c6018858507c100c60f181d503be078411f83fd04761efc7818ec50d4e1a94018804f0fba418415c812b037e169c24c8680837f2d2476281c120c20ae40df87dd0d4e1a9411686810b421944662422d88f60ed465d8bdb198a053c20784bf0a5632da0dfc6a70d4a32ac2d0868108f612641da8ca0825708fc76281c103c204ac5ec8cab083214a4650412b847e3b140e08b491eda2fb468b8419016b1944664404f8062075411f8b49009e0ecc631404f83aa07840ef8331064e0cb40d183cf05ae0f842d1824907a21374193804f0bc100c601883cf0062078c0ea81df03c208fc1fe80b5005e04ac0df823107f233120dfc02f037e0c7c1938391070208b4119412b86620c9c09540b583aa078401881e303be08fc1fe8b4906620c9c0d180b502570fe412440b5877a318c0148bd3006a0f4c05a86b900b2026409540b587a600a45e9803500aa10ec05a837d026510ee0148bd3024a2e7a1decc63037e0c7c193839107020ef41e989e900aa237a1e9c32700ae0af61f286b884672b9402b89c28063078c0ea81df03c208fc1fe823b0f7e3c545a48031037e0cb419382d7063e137435284e307220e041198c6318f20af41de83d300ae27d4335849b13d90f4e35c8b4d13d219ac08e8b46877b05245fa841706fb11ec7a642bd85d6053c6344233805e332416082eb045b053c65d41bf994200bc6304031864e07540f080fd03c6077c11f83fd063e1a841d783bd0466023c20c840d087606fc1ac8c61172a31e40188c7507a60af4116831506fa0e445a5443b864e0cc4124840d08762be41e9cc6918c2319c18f84dd064e13541e9443b881a10ec57c8ca51946137426a80550a6e14ac49a443b863e137419384d5058233bc66e8af907a701541c885370a560e044b04233877a078c0ea81df03c208fc1fe823b0f7a3d6c762823307a61f745f682c117b10f4e26e832718c210ec63383d30bc110ee3119014846706fc11943bd865a0c9c0ea81e105ae078c0ef823f07fa3b1419883bd048e10ec11987dd046211bc5f5423397a608cc63a846f8b460f8221dcad900aa24aa1dec32d064e07540f082d703be08fc7628331077a070c630885f15b231a426e84d500ae0f4c63385370a56053c4f143bd87a2078c0ea81e104560cb419382d70d521a9c0d1869b0b021594027c3bd0f5601441f2804e87fb3b14193832d18be31fc2c683fd05ae326c1608f6d0e0e070c0138c8317ae1a942c183d1094610641d48b39192e17bc7918b35087606ea1fecb490ca2320c1e7c5a707c108fe0f081df03aa078c0d187b9047e323c62f8c7f079e326c2c6878b19321aa42db8fe91fca324c2d080ff192e184464343cf8b1a16dc7f48c9307c203fc6458c87203e184464185a3192d08fe3dc81e103aa078c11d8ca718da0f3c65f823f203e339211fc1e303aa07843dc823b079e32fc1fe823f18d90ff60f18cfd03aa31b41188cf907f316841f0c6a90d4e068c2c18564879f078c0ea81e103be0c721c6c22f08322f9218ecc6d194e1aa419884e70d4e0ccc26e832709aa0cb40d1858307a219342b28cfd05ae168c160824919f208c456c423b8d521a9c0d1831d0b0615942c285a30f4616dc79886231a0608ec66c431d871a0c721cbc58b0b1a318a1c6c6a90d4e068c2c185650b0a16841c687a318e216dc07f862318cd0e361c683970f4616dc31183cf203e0f5666180ff196d0f3e00280ff19b90e5e6578cb50ad216dc31182b2871b32ec0178ca50f46097c67786230f510c7618e8f3119890c762c58f310f46340c07f838d19b10ace65480ff1945097e67480ff199d093e6348c8b0fba2f820a2c027045e05120d5c57f1b0105f64c485d312ed052e1a3816c828b16341e740cd868a09e41cb406b9e721ae202dc51906d23ce200ec3df1e190026344800900d6007402d81dd1cad016e02d83c5019a077472940cd83ba31ec1ea405b83ba395200ec06b00120f0c09b85bd0d1a1a14344801d03c607a43e583ab08ca06ac0668e9b1d3e01c46c18e8d1cda016c0a58dcd019605120a5c1470431051620b82b9029e12ea02dce9f1d3636640a683d90e463c5402d40cd8d12002400e81ab0f9616f41e183ab0a0207a40f1806b026e1a140be8ea51d2238d473982a10ae2052c38e87231d8a3c54383877b0572373c0a284791d7a117c0668c3c828b051420b414b8362052c1028d491ed63a8a0a2c6890d0a3a940f18e35026e0a840f484650b8216f42cd8671028a125c6e781430431051623787cb08ea097c1fc83e11d46352411185650c36051443e417d80121a2400e87cb0b7a0f0c1d5850108ca07a40f1806b026e1a141e28e97127e3874150857105661c743918ec50faa195c2a6810b1b9205f424b824f1d79) (ReplayFast.packedGroup 6 0x70c6178393199a1dec3c687290e3e0f121c9cc2f19660afc193832d037a0b5435486a70726169c2cb80090b7a226c2b24597837a0f8601681ec872706f401684dd09c6127c79081ec838706f46798cb30ce2327c18f832707260cb40e1872d0e8a0f841c18d2105ae1654160869d0d521a9c790859d08f619b43218d1f0aea15941c0889687c332cc3388c9f19e6070c39787590e5a3c54394871f037a0c7c1938393066233341f085971a32092411883c507022b921e2c02d18b60f141e48ce119fe07fc07f8bc70366344a33ec02d15b2002461843e1837a33cc659802d18b61374193832d09c6348416b849b0582105c605829f07c1165e0178597193e0a2415c838120950a262d086a70d4a1a0423d83b50792002467f41c38d521a940e18ccd0b2e00bc23b828903823db41158bef1a3234842d086070c12103c67083c50f1d070e1c18d210b2a070c1448d1908322fba338ccb3005a316c33880c70cfa075c63e81e919fe16343428cf30792333420580ff1a32016468980310f761ee438f8ec51e8a071c6058151185d1a160f48cff0cfa00e466683c919e519f633e8671018e1a140f48cfe8d0b32cc0168c5b0ada16342da87bb0f721c7c7628f45038e302c617867b806a054402c4671996619c40f48cff0d3a19ec33ec1d718f919ee0168c5b0ada16342da87bb0f721c7c7628f45038e302c61780cf006a0e0c0a88d67199919c667081e919fe0f2c67940d381a63b6418b8eb089cb1394202465786520c6c156407980f2006a07ac07501e9193e4698b5916be12ac4f7464d8c9a285c0cb89a68c9b06340c8898e8c8307cc2e546358f2a1e122e5c3730b9518962188623892624ba21dc51f087518861a2827119ad186e284892e8c230d143e745f186d203322dcc07f043d16de13385488b4b0d845d4459b8b82190217bc34705ed160e2e987ac8b0300b40388205190d088619882208ae31b042ea443b814210ea2a6c6cd0a75088601682208a930d1c1c844bf86d612fa2a2c971085e25a225fc6cf139512ee1bb8c4289430a0c3bb42b186860ac224cc3771a150bbe28289de85630a2c17782b0892f0da44eb44939e6614c2237c4fd08723d1a1fec3fd1ccd0aee1b482ba88930a0c3e6443b86e63afa1fece71090636f21fcc191031a26820e1c2c10462070a1f0c14d05d10f4e2d38fe4879f14dc36e43bd89ce13747a8423d8c6a1aa4352823d0b490ece38486b8871b242c4738961031e244a1bec8f711ce25840ca88fc863b0f2c1e28cbe859b32ec67283c704bd08fe7ed87dc847715f43fb4217881634520f0c6a90d4e35720eac6230c22325a095c6a70d4a16a4169868082532184288890c8173085c05c8f90821f10345f240318ad22f42016c1d503be07840168031021e04a41e7832d064e0b541e183310d4e137435284e3072e127434085830752168412481bf0256320c6318c19198a32ec15f861304620f2c5708add196e11242568ade82570f241e38c69191633ac12f812b0c2615a47ed41bf994a0f24650412b805e1dec60a81c1184d04a60878031005a07840ef81d503c604a41cb83c3037e32ec1668ca118c63064664848120aa27e45fd412983aa07840878031005a0f0c0ef84dd09c600e424f87c30782154419383c3063e13741c88f390256103418f84d5075204a4425843d046705cc116412b863e0c9c1c88331064e092419682d504660f2c6348c8b194a33bc0958cea8467306c6438c671946071c15f8143208508b64b6891312c2062c47e41bb85da1f840dd818f0312290a0ddca7d032a2872095c2c1046204aa087c1d503c200b41e1810f070600c40ef83e10b0a168c0dd8c69191632946778ceb0582184c11881c30e563b143e387b90c4106ee19881df03aa043c1f085a3005a0f0c2c183a9094607841c1803103c60c7c1e5822d01fe04a411281ba845b0cc41938249065a0b5c66e8c8718ce328c66c82c10c2608c4570862503773c8c0dd410f83be07540f0802d0062043c1f084dd09c619ec24d410f821e0cb419382d7072e0f0c198831f0b0606fc6508c8318c6332465d82c1079632dc07f81290722330c1128bab0702082455a41bf87920f1c6348c8b194a33bc12f802f1eda15a430c8fda821f0f840878c830792322a087c3c306620c7c26a84e30aa216840878cbb079619f465b84170459043e198832704920f0c18f83c9078e31a46528ccf19d608c407f812904be0e441128bb307020824551404f99b603fc6824031805a07840ef81d503c6329c6368c8f006232fc0178597009e06fc15c82c119fa0f842a885a119f207043978759021e105c1e18331063e13542718ce5078a3344116c2cd01fe04a423c82250cc61afa0dfcca718da32fc383872d1e2a323c1c082eb029e3392027c1e303aa31b40188cbf03be07846538c210ef60afc3968f15191e329c1c0814305d500c60ef81e3191e075463681e1009e00c46368ca718420afc196832705aa0cc41168419049206fa116cc6d194e308415f832d064e0b541988232809f078c0ea8c6d03c2329c01683c303be0cc4193832d070633f416b82c1009e08b4119c247037f323c653831f064e06fa116c04f03c6075463681e1194e00b41e1838319fa0b04196832705ae077c6478331063e106412481bf872204ae1c08ad6809f077c0f18c8f03aa))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4128831f005a087c01c814508161eec3dc871f1d8a3f7407f8037047e08c41228a3b177e00040e04231833e00b46298c550462171432188750a9d093e01c830f038508fe0168c25189e055412281c3177501ce09881db04a2000c00c807304421a440a28397085200b407f823f1882318c66186190b621eec3dc871f1d8a09143ee8bab17b6030c1ff8f90847f0e5c128802d09ce137426a84e30792311c634825f0c3216c43dd87b90e3e3b141228477049e1edc1158033051102d60168c47040a097a039c13103b6000c00c86910d16051403987b9169208fc05a8c78847f00b403987bb0f721c7c76282b91882318c12287dd1fba2eac5ed8c19018600cc11f42b996920ae42948c68857300b423e85931b0e008c1878c33038609761228ba0833b0cc41938eff0571054e26e83270bc104c6001801903ca04c40ed8c5e826304c40a9858d033a16d43dc8b4909ba0c9c2f08651081a320a0cec58d19160f246418039081603fc64b8c9300621eec38f81b3174a0ffc0e18157005d054e01681e5186d04c634881448007054c00c80fb0006076c098819c847f055402c415381f6000c0a981e5191d054e00181e502a6321a098c23f191e321c09881538796322a098c23f191e00b461b856d18be163426e83270d221a2c2da8c9919361eec3dc871f1d8a0f647ee8bf7182a033c0a9803505f6359c0988c8308323afa11fc4dd09aa1a941c78633079d0516016856d0ad63152039c3d70b6a162463c400381f6006435482510442000c2bd8f6b12f2179c1f486090c5a08fc0ed84e709ba13542718073176e2ebc1e587b680e709441988327049200b41de807300e205146254073803e080c1e98c6d0462172412e800700e61d0a1e9c1d5040608c455543bd805a33e46298c750ada0ece122858d1a7108fe00180190d520944110857b0bce18b40cec19d00722d5a0cec30f00b20c9c1d94003877a000c26e83271a7a1c1402c40038d72139c26e8f4b003203ec001830b09aa137429b830f00b20c7c19384e30d160bec24d819d082e3ce40dd84df02e601d41d483a70aae3bda0cec4d509ba14dc273831f064e00bc7588405037602dc75f402f89aa138c6bf4003805e09441108331064e076c0ce8cd119ee31b4102861d0006106431f8cf904920f4a001ccd119ee18742b7820518da2f94117802704ba1d0c3a0871f0e06000c51d419d83b606740eacc67079631a20cec02f0ada076c12882210d520cc419386a5033a091c6af85a30c0e18240ea8bdf07962f820eac58d047d06761288331064e106431f8249051206740ea861919a90a2626e8327016e0a220cec4e709aa101401b8acb155208c46818cd907d62efa017c251044200b40388c4b005e05161e58c46805f138c273802d09ba1354625819d1876313c2b480710f8a0944198832703b630cc0a28bcf0832109431f802f049208c457b419d805a01c41e38c4f0ad206743dc81db0a5230ca212c033005a313c03884e709aa21e42128405173a0fac56044838b02335201bc02d090600dc6274483840a080c5dd42b9808616ac15c4221805a0cc418f821f1ed60882212c32d09c602dc02f873100b10ef601c83bc85730bec77e428980b234f47ca40fb8d2a006201bc209173900be0168c53040a340a00cc01919fe07ac01b4019803233340168c5b0ada33cc1e4802f170e3482017c02f1a3200646668cf3006e0f242c5802d18b615b434385b51a3e1eec3dc871f16920f6406b870f181630bc5f78153019e00ec6b380fa805f00646668cf3006e00bc07dc1db18f900be1e4802d18b615b401780fb1efa348207dc02f005a316c1e4858b0ada0f5c07d87b905722d2414443d384622aa200cc01919e5079e2bf81e08387030c02c401987a600642a885ab0b3a33fc0e1804103ce0f4c00c85ab0b3a070c0168c5b19fe15b42418d2083cf00dc1e58ce102aa1d8c02c41c39a4233fc63e8c2f09020b1c21281c30d2d00661e98d21005a316c26e84e3003233fc2b681e7196a1ee476284a5185e127c7ee890918f912961e98d21003233fc0168c5b0ada079c241ccb50f723b143dd871f008200dc0168c5b03b6055463e81e500b2327c3ee824517de02dc5e341e787a6348400c8cff0b1200dc1e58ce1081603fc2068d191a262fbc01881db0f7231f47628235004e071200cc3d3006e1aa435384dd09c615dc7b4856507520f043ae849f0756120c00c84d50d263af40a981e705f604c20f3c4a50972079c2e0830b193e02cc46288a704ae221a252c1e70b820c2c64f80b3108220d412b88308907006401b81e7193e0c3c17d85c1061604c445988a30166095c44243d3806e0b7c1e9813719fd0f4e1c18c2f006e33cc0ed8c7d0b1a00ac1c983cb19c2102c07f840d1a32344c5f785c50c1608d42ee439387060f120e1cc45181500de659833109ba0c9c19684e30ce2327c0e18033006e00e401a8bef048e31f46668c2f05aa08bc15f867d1a4212942418adc8387070c63e83d30d3a0e4c0d2857503c10f4e0e18c7d0b2e00240e18c7d0726069435483d30d3d165e19384dd00d606941c981e107061a742bac5750d310e4e0d286a90d4e13742718393093616a42b281dd0afe1a7a1c9ccf3199a0e4c1e2812b1a6d0f1626e832700d50e4e0d286a90d4e0f2467f859f2079070e6798cb30ce2) (q (ReplayFast.packedGroup 6 0x594394872d07961c7c78a8f4505d60dec36e8c45005e10e45fe4007805a30cc2c68c39188e139c26e84d50d4a138c0858c0d02862fcc0a6802f07d21a0c62b82c101c21cb43df86ff0e0e418461d8001000e009c5e7841918a600c46278f6b1eb22e72070cf1501c20baa085c58d005a31145f990550d06120462b406b806e000c00c802d09ce137426a86a509c605140358c39188e30cc2c6810b02aa050c606802b038e059476283cb07921ee40388c3b0b62102c07f8c530c16313a085c02d187230cc623810b181a051c15f8ff2821700b462a8c47065a0c7c15785ad09ce137426a86a509c6050c23c8bf308ce2c641e4869b070630ea035c003006e16b400c84dd09aa1a94035814302aa1a6c1c1810a8287054407d410b806e000c00c806b021600b4196831f055e2c7c016832d063e0abc19884dd09aa1a9427183cb079232dc66380fb01fe05446618479005e2fec1ff84671756089c557410b89ba13543528ca501f604f40a8802f17fe0804070c37b08de1b72035c003006e00640bc832709ba01ac01c84dd064e038421480c708163ce40a1810b18c232ac60b82b30b1a00ac01887bb0f721c7c76281b3038a2e9c11582351f2a2f62085c32d005a0c7c157810b18ee31d415080ff18e2182c593410b805a0cb418f82af021630a461382a101fe30943058946821716340a382bf02161cb47628f150f720ba415080ff1a2a00c46824143864e0cb416a802d063e0abc3528ca518d2307c0b48ceb0b1a050c15f8f43161e17bc58640e180721aa426a86a501c2168c30387c304ce3eec36e40bd82d20f2c05e40e1807200b4196831f055e16b435484e70d4e137419384d50d4a3ce429b86dd0d36169c7ea8933017609c41338f95136234c42bd818701c22dfc0b4852b0179061e67483cb19a905e6001803709ba0c9c035814f89ba138c24e8327065a0b54016831f055e06fc037814f18d232ec60f81430821053e1e4814f198e318c60c8219057e12a4584406f82d20f240ab403780de07a401b4169994a0a846764157998e0a8465040e196462acc2e98b26817b328c1508cda806f01bc0018019005a0c7c19680370d1e0aba01bc01900de00dc01a868f063e135427185770f960eac23c815100b2137c3e840378032000c05e8327063e0e4426e84d50d4a1a240ab86dd0a6e07fc11087cb01fe00dc225891c817b0a643478155063e1a2405e803502a21f4402c84df0f9502f63478327063e0e4426e84d50d4a138c24f849502ae1b7429b81dd09c6137424f832d064e0b640b4831f072200b405e8179188e30346198da7070227fc59540bd89c6137424f832d064e0b646528c1718c232bc07082c7090202f44a9417989c6137424f82a119da30a463b8d1b07020afc2408b2a82d300b463f8c37054232620abc4e309ba127c24a84e70c5e18e420e4155805a055461c8c5505462fca0aacc0705420a945fc4037805a00dc61b8ba50416324a0a4c2c318f104c60168c57053e3022070c331064e091c6578bd9194a31fc6308481045e104a037c00300de03840988c01005a0cb418f82ad191e329c1938391070205244e98051127904c6070802d1896329c647831f064e0e441c0815500a2055c0988c8f0702088448f4157991e00b46258331063e2edc10f8203123d05566478ca707020c9c18f8391005a312c1968221188a0abc55681550263081409840e181c2329a0aacc8f070200b46258331063e13545db821f02e6080c3e889b702863082070c02d01c2312a087c57f0d3501ce00d805f0bc101be00c806f00e6137426a86a501f700d402c80c7050209f41e74073805a000c18f832d01f600b46258003194e01cc070c2a1053e33ec6228c0080e701bc00181d71842329c193832d05aa31b415f814313a101be001806f19a200b46258ca7063e137419384d5065a01cc0a882ad1802339429b829f0a562c7418e838319fa075c63682d705822c2a039c32709ba3ce4610800300de33440168c4b194e0c7c26a832d19ca14dc0ac852b188a0abc67d82a114d205e45f280bb128901be016831f065a01bc070807301f7358c15740e1805a312c65384dd064e0cb414f8c0102a2075c6108f3905aa31b415f8a7502f2043a039c0c7063e135407081511d6201ca070cca7064e0cb461081d705aa31b415f893a80df00b46258ca7063e1354196806f02a20ab46008eb1053e01ce600802d18960cc418f80ff005e33dc1ff8bb7044e05a41058a2080df339465f802d1896329c18f84dd064e0cb42718c21093a056423f81d705aa31b462282bf055e33ec1508b08800703ec001807301c20794037830f017a3622037cc8f005a312c198831f09ba0c9c26a8be5030e030c5db821f02e63afc101806f088a08c2037c02d189605540ab8c2100de30020c3cbe5197e137419384e3030e055469e8c2104c233920c3cc8f17ca00b46258331063e0c9c0ed8c6d048e08bc0c3803503862edc10f891a830f2f9426e83271842061c1c340e183ca01cc07d8003081a2f942058cf9033a31b41278c8f0b2203845db41319ed633da039c1db0262000c00c81c100e508c632689bd144d0706205802d0d221a2c0a2824f046207045e18c790766315a0e0c40b046205141288331064e092401685890b621eec0e0871f04ba30ca118c6130c3203fc68141c18b12) (ReplayFast.packedGroup 6 0x16da038c461024e127a037c05b00422442035c3b909b1013e0f982471dbe08ec10f404d860e0562021c40b093500fe28b86d306d611ca01bc51d0b9900c628c87e709223ce2017c4ff0fb500b6300843280570b0c15f8e4c805337041608db68047013400d402180be124200fcebf00330c5c0b9400d8c923cb4332400786ae143437c848c800b00e41e883c10946032c1d4400384ce09ac36e4001800a069401b85ad000600040f0857f0d3600040038392800300340038005034a00dc2d68003005a1aa427386a709ba135427180011876162c00c801f053200842d485651fca159c0aa8fb10f722d2406b83b5181a008c014905f05a6033c0a88bcf015a3bea010c4e309ce00b426e84d51876006461c86a70d3615fc622866517e611940a6824d0979007e002800d0002138c273802d09ba135461d8019000600dc00385ad063e0cb400f866709362c6c6b1869a803f0014006800109c6139c01684dd09aa30ec00c8037000e069435486a718ae16a42b28567091d0066016847b08fa11fc62b812b181900060018037000a001c0d2802d0d521a9c18f84dd0d4a0cb4271856d000215fc6228565055a16142d485b509361eec38f801916422c6c0da81cf00422c1c3358c08803300dc2b68003000a001c35386a9034a00042bf8565188a16a40068019170e328414f8bfa803304c46574001806e000c00281a50b5a1aa435380010af615942d4869a8003000c01b856d000a003400385ad003232a46618d050b163ec415087bb0f721c7c5a4869b036a035c0008c25076a11ec0954019805a0cb418f8003055e00dc2b68005001a001c0d284dd064e00640ab81550b163ec43dd87b90e3e2d240d980d7003e2e9c60b803f019e01ca00fc1a505422f04614803f019e054400d80f500b10066016832d063e000c1578007163d00360038005006e000c01684e709ba13542718c47194a15b40068cbb1f621eec38f8f4517fe31146768169035e06c400f87b703ae3dac645820519d100360168c470006001c00281a5063e0cb40f0857f055e05a458f40078032000c01b8005001a194c016832d063e0abc2b581a5000e311c0b4802b03c215ec67481d7191608841028ab2805716b465d858b078e0b34667802b0e3e1eec2d880310c3233ac11e8c8a805732ec1e3802d188e06c405a802a800f0034329802d065a0c7c157856b07920f2c0038c4100de32dc07f8cc3005e33142c380310f761c7c0d8820503ae320a017c02d188208f43188c830442081430c8ab0800f0f2c0068653005a0cb418f82af034a16b40f089090af600bc027800703ae120c0388c8719b202f411086190d362ac433f85f9059d001e02189090b5600b4196831f06620c9c3528006809f340c2058186805f06940f0857b008624242d5802d065a0c7c2d68331064e1a940178187000f075c003402f8796182c2f681a503c215ec0068653005a0cb418f82af0b5a075c0358221090601c431f80bd1561001e77f8007005e3252006c1a5001a06fc0f38cac801b069400683c90796038404a804f0afe07841ea40e187960f240d280e103c215fc10b8cda81c31aa43538cc7198a15fc7b04095801a0f240168587012a331c6208c4517f600c47848f44812b00341e581a503c201ac2bf8cda80d700b419881d7121206940f085ab0b5a0c9c77f8c950cfe043a017c09500b1001e2238006801b0034676402b83ae322a006c02d188e15b40d285ad0d521a9c2bf8c4503c23d842b28bff059a33ac2c28f450c1634e2002c4d509ce0064002802b0c7609d4140802f000600dc006806b01c2138c26e8f0104fe14dc47c8b7481c30c7c26a8eb11f4d01ae26e84d50d4a050c1e2402f8032000c01b80050056054c006c28104fe09d4135863b0c6e0c7c26e832709aa1a9429b802f1d7e08b40b98eb102863114006805902e2038c1d583a70aae3422017c4d509ba14dc199831f064e1a94019802f02863ce40c18232805f139c18f84d51d6227ac017400d805a13742718039006612740a7800c805700dc2d6800307c1001601b85ad000600b400281ec800f0e4422286dc800b00dc001801909ba1354352806b000e15b4015814301c21a0c0028c7918c22fd42c48f45029a1c7c10087bb06f600bc2da86dd08720752002c4d50d4a137401581430d06001c070858d000a32bc017857f01f60eac09e8109079606fc65182b308160ffc6558ba70dc200c2084c4650ada137419383d70bc21efc78184c1097a14ac23e8ca3081a3282002c32d064e135435284dd0056050c016831f0d060b5c00380e106620014084802f01f6042c1e583c917fa2fec07f840b07fe300c60282271732182c1058ab682170c9c44d82bc82130b043418c08800b16342b68f45029a0a7c391871f1e2a1eec17483d705820f2c1e486831992337407f840b000a00c468b40e1805a0cb418f86a509aa13740a182ad194a31a45ff8f45053e1c7476280e105821a0c67740e198d21634193832d0e0e418465d802707062f8416b80bb127500ae003802b194a31a460f81c70e521c7c7a28c4517fd00ae003802b18c230440a380e1188a2fd2070cf45053e1c8c78a82e90d060522015c0070056305c6228bf90d060424657402b805603846228bf081c33d140a6829f0e463c541748683058230aa015c56d0d4a051c15f802b038e))) (q (q (ReplayFast.packedGroup 6 0xc5cf40c780061002061c0030be902ee0018d2e8167000c77a40978006175a03bc0031ded00f600180768037000c417401780061592009c003003500262678f38800b05040a68db8800700140d3803d034600240e18013002e000c52f8527000a06bc09b4009812e00f400980030a4e002407881b4812f00f400188ac80570d847614013802e00f446384ff000600140d481a302a606fc1a58ac7055e004c0598183038a00ac7bc40098006001409880970011005e01e8017018602ec222803d021e02ec27f80ce8177005c01e80030175030e00180c2802f00f4001800500a203c4098801702a605e2061c8150ff6063c401402b818600aa05dc0c7017500ae2ab8561000a04c42f38109089613340b48317005639da087c03d021e00140988003021204de00488ac821f00f4001800501660c3c456886f031e210a001c0050006067409840f1800a03c201ec145115a0c2c0a2803d115a0014001834507320e441b486d9103e200c0c687fe807b00f409b80050382000a01ec005021e06941b4803d09ba02dc64641a5800a069c0d190370005031e063886d017628640c7883e82af0d2c26f415583e23242002c82505020014412815504fa1b0429e809682ab00144128445047e025e11888c6800b001404b8825047e08cc2b0855704e609a42f382450eba10f42ae856302aa055c6a98d510146297c340823c8237020428285230146007a04bc23f115a209411980050236025c3da823a812f15842ae8557034a069c0d1817701463bcc52f87090c0e0c5c2f2809702d201fc11340979cb635d475580270b2208d404b411b847e001411988250ac215742ab81a50236028c52f870906e6181c13985e702d2072c72d8d75046a3aaa08dc23f0235091621e808117cd090e121816c823722b408d8156818f28646ac40bb90ce28644534005846615842ab82450bca08fc4128247047e209405d80c7046600147d985210a2a1b72002c55d0aae00141e88000848b209406080bb018e15742ab82451eaa135426b80051f5d091e0b0815f026d0916412855700aa0ea209bc051026d08fe13e8824847b15842ae85230c56181c80e423b90de064c463423385022092118c8ad0d92232a0d7c1af118d08be2fb89e0802f0d2c076801714ed06be0d788ac8247048c23a42218d8e262a00ec45d003900660c0817f099e006210cc6c713e501ce1b38072842f0d0c24b420f85c63302105c6c30c35067613f819c80e3147c03842058a221ad20ebc32303ad080e35182c48403057410741ff867a196a045c175011507a633983a683cf0c1c3d941e586b6303a0f0c27f0ef9076e0d48bdc83af0cc419741d581fa01aa0e7c36b0d9e310a056cff9015a0a720dac1b51029072e42688830332046c44341c7862e1c220e0c345033a07020e1c34d0b71042608488ac838315842ab81a70346087c2cc88ee837f0c140a94137837e04dc423818f105506fe3b6884e82ab070c0aa8834807b00f400141799006207c0c98814828b046c463819910b104de0ca818b105900ae0d281a704a200ac4cc81788257028c22280f682370dec0a240f1861e02ca004c5570346070418787eb0b86002407883aa8013000c0e0830f00a21fac2e081790b8606940d48145001204ac3478e4f1cca207c73e81930582046c401400980122062095c00303820c3c02887eb0b8205e40d2812b02a20b6c01488108257000c0a281c1061e01443f585c102f2170c09b86dd037e071c095880e838f068c7308d911bd20a944494137826e1a6208dc11b1021071634786910fd5070e0aa882b033220fa0e0c003028a210c0cd88c6837f06940d4837119e906d640f819b1085060e0b081828367142435941b18d4607c42f782c4835f1b1c46741838d4a0ddc7704179902a201c12c8820826f000c0d18137001222444518985124237ea015c02b10e6220c12c8888805700ac43b825710f900ae12982551151000e0d481a300060c5c0c18303055e18340bc4029835e00ac0148db880570b1c0158e4a835f398c0158dc0833b0c2c05941878dae17520c1c00306d221bc001836b119e000c1b3888b03061a8c0ae800306ca0d3c449887f082a227a0c1c7ed0a22054c0c188430322231a0c1c7c90f9a1b0449788ca82d71c5c0b5417985fe1faa0b4c16910fd000e185887f00060e420b4c8cb0ba622ea001c33706860d1c1cc88930fd6170442c88cb02b61b040d281a90db21b3c34488c7119e33d4284889f050e16944458003031a21ba0b2c0a1048d00f60d381a9068a23bc01e833482af26ac5f4885682ab05540cd8197109d055642b8195114d054e0a285570ac6054c33286d906160e640f4869e82a705140a7c5150dc505262288f9c828b043c27f82b71049043e08788ad032a21620a1c4ff1af9042608488ce821f043c42141318ac2155c042834d0bca23ba095c2e1113d043e02888248217144c30241098d8a232a009c0131fbe1faa07fc66b01fd02ce2e087ea810f145421f85348007000c0594017802e021c3fc808a81ff0a1c165403b807601047d740fb82fa24a207ac51b0772072a021cf0701e100de36685170cee00dc4dc853d09a2010a070c0a311e9035e1b98030819f145c2a640bd84a63d3a05ac36704ce3ada056c099092101be1a384ff099a01bc75840959d7e317446c40738616) (ReplayFast.packedGroup 6 0x2ec00983bb0381037e28f845b0a06057c0c08ebf003e02ec1939004805707c401540d38152034a06ec51f02920604119801e8007037c00180f7108a064406e40df800603dc457819b1089000e07b823100061b0c11e88af119a11244134003847a08c407b885b0006230c12380e301be21c408e814481bf091c07780db0a121a8c0ae80df1181091e28486a307420e7c4578907141a21c426984ed0a0a05741b188bd0dee1fb43d886b30a6217b4214842b189a22d211ec0f710b6000c0c988c310e204746858d0d06420c5c11e8eb1104e134406c8148847b038c067402180423ce2119c075017500fe1b586d1007d08c600188d10462230c0e788ae846300bc4648193046506d636b82790f3d00c6230812701d234aa001c85b104e00c400182a702e22dcc18c831700ea030401788c9046a21c2060c5ff0292054c0bf40038062000c060802f036a2dec46441b5805e0e841ce823101b6038c43888c9118205240da846b053a22843c888d10f2e19ac6ab401982920062118c871047a01d4118423d838e05b2118c15301c10306018800307420e741cf815d0a1e03dc123823d118222f4126814b00d2030424382310f3223443a583ef085e093a060c14b020e228406082f6849b036c06f86a3097e2342123c4ef09e222e211ec23501ed000e018802f0a0a209c40589c5010205cc1778319062e232411a8002829302740a441b59a4a070c0a4c0990025000e28380db07420e7443888c1115e000c277846b11a206d43c886a302921e5c333866b090e228407e82fd05b108d60c988ae835f0da408440df87420e7c27780de806300c4422414f83860dbc281817f1d7e049426d81a7035e053a0e1c09d1511052628383a1073a355c0a486f10626267a0dac6c711a1053e03b8710812b0d1c1b4809481ef00bc4644031805e2324018819b01ed037606e887082571b5c10b40f790e222bc06ecce7104d016e10b8062807f0a0c7764031805e0644464402f81ba00fc02d823504b600c40a7802f10ba13fc2a08a0d00d2036c12383a1073e08f2017c03f046a00bc42d40dd807e016c11a814f0256097425488b7005e215201fc0f71186016c0da824d11a2143c0a784f7006211941d0839d007e199c24287990f26070c422846b0e8e037444a424d82ee053c09584a90d7106d6438805b11a200c448885191e6a103c11a814f08ca04ac29d84fd074d016e018814f07421a8c12e850d04be056c27b824d0f2209840da84a904620524235846901fa19ac06d80dd0ca6016c43282b110c506d628686a3036a1e64018814f025621ac02d80fd0462072c255889d0e4a20f2130c12b02ee1ae412f825d029e13dc0ad824d0efe096c1ce84a90799097e11a875d04be097412d8031073e22f442d854100de01a443883ef02ba09343c0425f846a13b43d0425d81ee230a12dc0310db210a429e424f940e2332126c3a1073e1a8c2868726848f1d7445f414987420e740a4414f8062053c460423f88963de2118c6a30a1a08c211ec4f507de18d4235423b8f2211aa07bc51301ee13fc29c82358db200c601888ae81ef00c445780f7046a234436987c0846b073c41440f781ee08d436d8a1b104508d601888ab08a6205a07bc46f046a00c411d88af01ee08f46738870847b144c4028911120e3bcc3fe880d0bde04ac40d839d0db21b8c29e881d081e103425b8e8e81ef1a8c28881b50fda1c6441383630a22144c22282b70a7a134436086b1145e199c2f6849f16de03da11dc15b02ba20044288ce7109108d642d84f9117908c61d0839d0461080e00084ea838b0ddc0844031806211bc45e4031935200c44664149836a096a06fc0df08d500c6018814909fe0adc41340d781c605a2038c9bb04061cca018c23510b621c4018823b098604ac45a842d00e2220446d882680e33bcc44685d30cea0714468403190e208d442d84ff0a321e043c48eb90e7600c444085d3067601c400f80a3104d01c6440806913763bcc446403189fe0d34323807b1d62035c018888d069e0ddc46886c50bde307435788c30cce02ec0388144847704ac45a842d073e0fb41f785d300d2191c440423590e2071446888271de606546a580e101fa223442285ef023a08ec461423390e207161bb8709104d05260c5885a825707144388233104e08d40a480e11a9603f409585ed11a208ee1d0839d000e19ac4504233904e230c22880a3046508d641384510fc908ce1dc87d8825f0a2c0974231836a1e6424341cb87420e74335848c838b14540e281498786149c0a440878d9a19dc7df84d1010d07160c5885b104e13fc22885368387063c3c983a1118222bc235818901b61bac42d4149904e232445a8149115d070628f87de837f0a2c17881cd002503e61f98fab01f106d61cf83a10ded06be0d3861700cd069619d8d7a81a7148c1ef8505019e034c193831f1e72069475840d382be034c27541a9869a05ca056c3211dc5000e00180ac8043000c01040238006008a016c0030059035e00180d68063000c018409580060252037c00300dd069e001883880f3000c03c41a5800612420d1c003176106760018d328307000c539417980062e5a0b4c0031909054e001841a829b000c2ec4145800631ba0a0c0030bf904de00185e88263000c2f9410f800611b2084c00307c903c60018bcc819f)) (q (ReplayFast.packedGroup 6 0xe0e3618b8085130e5c56a403180623bcc144432784de0c9a144c383051226d21c1c193051227cc018828900e60e0a1cec9190d8624521cbc6c7157d0c9e2fc859a8577064415d428983360a2210fc34d00fe099476f85e5069a07cc03f821e8513064414442bb95021b1c5504289950200c4039838084d7064413841f586322ed2018c031039e07d2130c42f07421ce44dd41f583ea25dc0188ce704c207d4500426183ea064454641f583ea24e40188ce703ea27340fa825d832229920fac327006209840fa82bb011e285467380231422082c3f8873f02aa26fa0fac261142a098419382890a120984193825d0046235c1cb81f484bb0984135842f041617bc3f886f3017626fc135842f04c20e741938d5500aa0972135c32714220986018832704d60984673898a84c30ecc673826087671424673802301f6262421787ad125109ae135839e874313c43b0875f09890e7e0c88aa084d70644193826b0322245c2848191073a13c41cf842f041617bc3f887f30de61d8405d8531096a29846aa8a92873f06441938a9e873b00c41c983870737339c4754397885e160a1c9c19707020e3e6738900846b0a0c11a4327864e23ac018838f06d20c9c0cb81e112010e3e19388eb064e03321c3c9b5070706344d1438183220d960cb8a1e86bf0d1c4ea435b885625ca198c3610d461052197c345065b09dc1474327830e00c20f0c34703c10b1e2f6859a858b0b1c162431d8ba626fa189c27d1d6d0c363648b80849f0d34127415584aa055200ec6a7003903fe1ae80fe85ff06741cd4231868608c207fc10501fd037605180e105aa049c06e42eb89e613c4515416b83e205aa05dc5d305d500c6018819b032626d417f8031033623ac051870901c20c8c093812d034e2a1405d425d8a1228144fe8a1104ba3cda17fc031033606644d142f381763ce205ec33b017900c601882f193e609fe0c88a80806309fc38480e10646049c0968031034e253405d4031858227ca00cc51f0062006403a81490176060200cc51f0062006405d8149022d05ae1a0815b050e05aa175c2550c4d0ba60c88a78822f3afc1918117003d01ee03d806a85ab0ee47d742d393b6064453542c78af20b1a166c5510ab10b2e0b18f04858f163c11142c5836e2e8c76e42c389e22802112c40909d504fe6c98e5f027e36f210fc2250afa087a0fbc9fb0c0e0ad40fb42c1832e291a15fc9650d9226220cec19d0d922a520cecb6d0d862da2026c11d1a1a067402642bd8d9612ea0fbc1f7044904be179812e857323943c142b58bc6176c00b42ad856a1a1c15642b3975a1792158c35706c23592033c12d01763dbc033411789a6019a03dc121022d018e03d80128047008c03182af831a2402152c6b908623cda053c45b0a02183a011c02303aa018a011c0230c22029a031c063122d0a8e0c98964822f045c009402380c6053401180a70fae073c1504271954209ae3618a9e83eb24540c888e883ab0644475402380c6008c0a6417b91c60644487414d91d603360c889168047029c153897d1272029c186814d00c6073c3eb89171ac202141af898902f61c6c06680230a8905ee3f98a87131503360a680a700c61c6c3b08f370d72008e066807b0045053608b80e302b103360a581a901c61344269802303ea019c04781d502f5029e0318965012b064c48b40638a3e018c1b98ebf1e72029c05d4063829a09ac1b480950d82033413880630543262c130c6c31311025604a805b131506d610f82230ae6152a04ac51f010a02545bd8509054224e44be8977096a06d413089888543241c475429f942a0a263618a1084e309c415d426b84d609fe4b28275833623aa138c031019d0886110896484d70534133cd0b0642343408e80a902d2035c57a4261841610bc249414d9de6334c47b849900ae23e40a6814504c20664479890311fe23ec363825f8a12097a130c92d12ce258c4ae85090d86097e10584311e663cda0a2cd0b064204742ff8144829b170413a8d0d023a147c054816908c22494372849d029a106431f425d9e66082a12dcef315d5093e17881b705161c0432b81cd07ed09362aa8712848f01ec268816902a6036203ec5230a0a034c47a807d003d08f63538f268007000c2a741318cba1984098413798ca04da11ac6d70f3d08c61b586cf13ad016e367805a839713fc4dc40ed868e1dca004ced114ee03b4268807b02a6002419080d902d1071e1b282f50a91043e29084730cde043a0e0c6d90eb905be36a88f080fb01f40a940f78b7e3c82001c827000603dc0cb819907420e7c0b781c1038e20dc45885091a5a1e6407080a31a4a354c07e88a5039622620e3cce70383000c07b818d10e105be00180f7031a297c438415d8a46028c21e901c81d70ee41ef8437189100be282815f07be146c07a84eb0136027c230801280430da428f80210575000e01780031191003608f80ea8007216c00680031182209c25a84b3108a014c45a40eb80fa004a060c3bf09b10036001800d10e203040c888448183003443882a70469003600688c3095e21140b88b7306320c5c0608826801b003445a84b9108a05c418b8d0a818301d40604065838e05c2030c02514ee01140d3400d8a3e19cc281815f00ca3af4758816f0cbe0c5c18f800d1e72018405d40658a3e116c07580df00ca) (ReplayFast.packedGroup 6 0x1dba096c29d1ff6027404c81130025049e028803c80e3062c52b40678672095c7a7876b15a610545a0403d91d600f450d8a0e807b00f4475403b81c2028c01d875b0f863eba01eca0f08a628044f988eb141e01c416888db00ce268427c88db1342056c28c8a5f01c2028c2228d4b007a284c07e85eb13ca09ac50486a31406143433586e708b21fb43f786f70de20f747af848c80cf01c450782d114be019c507864b1399019e46d82d10a3211146a585eb13ce00f41358709062e0c840708a1505a6282a01ec445014603847dd812d024e134c01e806685a703f460e866b0fde1fd479e874f0dea1d9c169831106fe1962169c2571e9e0b4c4ee42d191d627cc46d89b50316268a160c6cd076101c650782c1142223ac50089f30c9626fc4e6831d067609640f88a5f142a17bc6a5870913ce0c5c168826b00e10b46034806d099a268a149c29313750b064758a0f13e626d40c589f113450a4e39b80bc8513147c179427f93ce19ac50540c386da072417d80c3052507e618d81f9149503a61a5893701d2069c0b9426f85c22652135ca1514221b144f9423b861a2d4a0f7c52506ee3fec62e8be2820707bc02081030336256a081c17f019a016c01881ef130612bc11d80cd008204d408186cf1b9d07be0f78a5f0199040e082810314e108ee02089771a9607ba11ac19b05d103360208b830a12033402080310706066c0cb8191046a2d4453c8a3d12b6352c59486e7041e041433587ef16221bc43398c13169d08d60f7804119ce25da0f7c19100822a320f0c6e7020a0e7a066c0cd00822e0a066c0cd02fe010436381910d822d4c546897705061e7a066c19b008203345c1417b8fde1bc460940cd82fe05ec0208191019a2a320bdc041006206440f7817b03c22c4411a894083c3083c0f08b29046a253a0bdc031008206440f78a7914ce05ec1a38283041e0a3c53841ef93062d4411a8a8a83c30d7c5a9417f8082065c52740cd82562d4a020c19b008102ee7798b04808305fc06680410176149c17f8a5f057d05fe06680bb02fe1b0469a417f871e03361c080cd04fe02ec36082d082eb0d1c1ca40db868e1bb2066c04104d602ea020c0bb0d8201042fd80cd1216281c02040cd8082036c01f80bb00620ed44aa8135019a14bc25784471b95036e0208a0705d90336082810314d9010605d823b019a07841108031047603340f080db04de2db45b1867316ba2cbc082866b0df61bc43f781110bda028c22380e10eb610840ba8937008205e206dc23b019a078405d80db044103fe082866b1825036e16080db047603340f080bb00622d941448b63162e2db419e84af0d462cbc08282e301fe0a1c1ae866b0e9a1d4c3a7896f0f3617b424484c906620c5457881ef02fd0b0605d823b019a0784110826f9a96033211dc381071e0b020bfc26f0b95036e05d86c1019a17c429681970062291c1108b63069a01fc6aa817f02da2d7458b80db16da116427883bd047505fe1a6807f065a05b42d780e9099e05240bf43bd8e9203fc1d040cd81760aec36085d5019902ee0cd80ba849f095c4c440ed8d4a093a05dc0ed077a02ec02d838f832e0e3a076c19101da2a0401880bb07820e040c88a070aa629841a38191153e174c3678715026a29d40828dd28783064454c43bf8d9e1752076c0ed077b06444b280bb0727297c54040ed817606441c980ed00b6245a1cbc3450ee903b61b5827701d908e61a282770d9e08e2196c07f069a06a40b681c309aa03a47b7870085a70b7c4b540bb833602ec4b280bb131602ec16980311306033419680cd025600c44c18397041e25221d9c7af1d721b9c4ab439f8cd62602196c4af0a1213c41cf85311de60cb21cfc42f13110cb63d78eb9065a24e20f0c36903c10e5e1af8956865b082c4c442d38176096e0cb8900817702ec5b68ce7073d02ee1cb83b309e200c428482d3077a0cb41e0842f017612bc29887af1d72082c37383be8177096c217850909e2149c10585ef0fe21fcc3798761017614c455d8d550c9d0f065a18b610dce19ac10781050fde2c54378867318262d6a196c50909e20cb421783b5095e06442988a6d18a21eba1dec2d31a9609fa1dac19114f50cb60c88a7e85a70e5c1d98191065a339c28484f100620b4c21783b5095e14c43d78eb907790ed601882d3076a01cc53143b5885e1424278820b0bde1fc43f986f30ec202ec2988a5d096a355454742d396862a5c373866b041e04143f782d30de219cc37d8a90865b06441cb83b30062339c19683470a1213c454f842f078212bc29887af1d72082c1da8a64878310bc1a3850914ba174c3d683b514c50ef63738a74838f09f40e3432d868e0cb21cbc381072e339c5b64397877a12bc2838381076613c46738197148a10bc29887af1d721b9c1cb43bf9de62b5a1dec0310776065c52043bb99ce0e021dac26d051d0ece0c38b6d076a00c40c383b316c612bc5b280a3088e352c779870901c20ac418b80fd0776105c75843bb8eb63ebc2f683af0d661fbc3788b2f0cd6122a0bfc4170301053e1b78ebf02fe133c0a743b5830e09fa1d9c031030e2d940cb8a49032e290425782ed0a46028c2238d4b01c228dc07e86e70cd6083c3f78a330de2122c37d83af147e107c331841709c1053e0e1814f024a069c3d343a19a962cba1cbcd4b146d)))) (q (q (ReplayFast.packedGroup 6 0x5dc14c830301a60274541828c81a70144157407982c6117c03c40cb820e047a046c08d0155028652d86c7148d027e10c8a14809f02841b9816104ca07cc1a48641010607f4027409d804a034c00480cb01d6128404f818d013a268c23d86730806032c04e80eb04620a7c07a80f7138a141c1618531085e284207bc231053e1ebc75c80f7183a284207bc231142903d64e28a0081d7027447540cb813a027c053c19313e5027e4da809d832204dc04e8231019a06444e28916813b066c0c885271216022c0208a788137027c0d140798d4a14848274067801226d2030c09d13e5012654f86c9150100960128009153206444c18051141501160338422804b03dc0698009004a01141f4803100a201240e789890542008c1f480fb0a1610bc49487ad131501261a183e900620c04024806104ee0e44190836b03ce01e2030c049039e2984030834f062501861388a9f01722a82024c023039e0e7448a842f1ac224142c18918808b0fa41848030804b0094022818d0092293c03089768093014440982ae808b009407b80d30012075402284a10322073c14f40458942064401889c5031a01144cd80cb064a0c4a022c191006227140c681cf134a0fe454387f30ec21c6c3f8873f0a160d0c15280310a3627141fc8191031a269407a80eb0772023c04d8155040a193407e8277010607dc2d08c810091009607b80d30012057448b8a8d060200941a18045039e029c03cc0530d7209c454f8aa104be2a4a022c28307220c8c022801300f225320aec0f7001200c448b89c5026f0d944da40f7801205e409b800901ee064c018817300c2245a07bc15d1501025e365844d07be08bc2fb85210d76171c04f841d0cde03dc04b863c826f0024293813700a2022a0d1c09b002505e654c819316c505ce0cc8a1e82bb00c40c6896500c2291a09bc8d5121503b61a085d300da0982069c0d300a224e2069c9cd00120972045c1570375008628386c30042124c3734021885e06045734009801200840458ce715e1022e49c80218042339c045402180422522045c02100122c5a026c52301a63232010c04d038a0082026c02114be008411880210a4a0ddc352816111ee0a747fd8c5d06963404054803102f205b402680ed03b62e6c10a81ef03460ab4348862a809b022c00a81be80430084028804c82570d845228a23147a046636180b984aa0762026c021035e00244b24021801204640108ce7017227d410c80b9009a27d205cc0cd02ae291a010c11900120084360821700120464110802192ca0d0c18181371346008409583690a920d0c2918c8d1e7231740548179029602e43c38be2826f0da40818137120104ae1b48136804300c42828a0d004205ca08cc1190012065c67389f28233059c2918119032e23dc47688e906d2082c75f87f1011e1cfc0aa8c3511ad032e06583a3000104660b3812b11ed01d62f6815c801300240dc8075033228d4089c0a30a4603840898119034e045c0b441b98372297c00441b980ea075c0dc41d98a1217bc2e98a6e83af066403a8009023628d20dcc0cd13b901d60048a5f00e902763648a1080eb00240cd8199013a1b1c52d807514290276028809c8303354c051852301c204640c0409d833628540cc819b009b268c00c8673140a282c6a580e113ce09fc07e804c80eb3b4453b80750139060621e8fb3203a014c3e141318372325208fc66b009b1b9c2d986fa801309d402689490012049a026c94904ea0134093881314ee3b44267811f1fa63afa08fc3771315013613a837b0a4e1aac28486c7023e01344c181271da2133c76583b302620a1442986dd0aa603ec73b41319da229dc1a581711306256418381810262075c29884a712f9075e2148fd30eb506060ed8808824f0664480411f8332204c480410f92fe1b9c4a84077888e0c9a038c1d7049100be13e802f16cd007639a801d0569019e1ef87e91e4900be5928281005e0b845a08d4b04e62b4c1348b0305ce283c1708b4105be2e3c0338a9b00e22e4410085cf048a0b42038c27300ce0dc433c818b14ae0204282880b024e137c08a811f06320c6c0098cf507c630fc0ec80bf0d36341c202402f84e600bc779802f00ce046c19c810f04a22c0c7a787690e7a3ae43b58ad3005e0a045c78a5702b6297c5c88155066230740478770805f09cc128810f06722a6c1aa83890ed23ae4140806700e20604282815f171e2a1c5c88bb9087a0f7c1228521049a13ac3f4901d013e026c1778077005e08a2038c071153506061348b02824f0bf416c831909bd043e592828105fe1b04128827304d2043c7fd83b10c56308c07e85ed0cce257c5698b03168207c43b387510e7e0872087c28105fe1b040338a9b0316295c040850509be0c5c21e8d31021d0446282802e80cf09f4592826905f60a0417f86dd024e09cc0888b7f1a22343c67182ff024e06045c88b8f16ce2c0c1ab8d4b00cd0bee52f82fb0d9e31cc17dc181024d08de25b84b1170906065b3818f153501260248012822309cc140855281ff03fc2d9811081b3095c11b409d82a613442678f3903020c8404e81490306036207fc50d01fd039e14880e711b9079643087ef0e9e0792179c3310fd90ba61a08ac485a709541db42d186f605dc02881ba805f146c040815f07be10f401784e485270cec149426b86ae) (q (ReplayFast.packedGroup 6 0xa82030c6ef008a0074110404f80c2038c06b804f001e018a030c10906420d340b682471d61013e29180e301ae033c08b4045809e011400e82be809f0184027805b003a2404033c19711d501860d7804f803a012607684bf029900d601a8132808b281c00e897b12ca064c00e89168083137c0dd401d8ae2007201fc073070d007601f801d0082149c17f818d14be0122020ca470d92296201fc571007e00740508051032e027a01fc03f008205dc00e82ec8083022c00e803f0d8203042fd89b4807f00fc0c9801d071600fe096815d003b149c01f80410102271417f804f003a0112027c051007e01044e280610a4e0bfc027809d00ce064402440679ff63e5c177404180a200fc02080cd053d010601f805100821b041b5827d1dd9010611d804100c100fe01f805100ce271404f811b0575019e028803f019a061c04f403f811600fc0288a5f00ce26d40c9805114be00fc03389f2809f1b0409c804e80cf010411a404f8d82036c03b819c80130144033800913ba0096016804f0049019e52f802d0236339c063805106f606646a580e101fa019a039c191026d019e4cb89a500fa2652018c9f3032626d2016c0a7077e014401880eb1416029c04d807300a203ac500811501d601440338a15005a03ac0288363139a26fc08c8a1080cf026c08a80a7005a03ac028832f1aaa041c50a80eb01e2142c0658c1d085e1fcc0338778813700b40c6809a822b061c05340cb93ca032c5014107939e270406589c6818f01444f9409b80a2026a053c05101d6029c016409b81d6268a033c031080500b602880eb136a339c04d8ef314be0144075806701d600c40708d4b01fa00b204dc051020d01e64db8199131d00b64f38a1513e601f4505401d8a42020c21e85010e6a01e469885db0136031c80e8601005a0074195865480f7118403d40d986a60362089c50d03c1043e0308a0e81770ce405d4103897208da061c5550185037622080dc80f3140403c40f9868e2a0a078c2c30079027614c809c819b04f406640eb827a040a020c3e90081030609e817e81730fec07c40218172008415380f0808b14841ef8501087a01e404d804480430084028897c8043015c01080eb01720c2406040fb922e262c06589568183008405c80f1097e0144277898b13120304039893881e3014401080ed855e245a075c4b30d71039e12a81b08183142431286b88173014405c896481770d446b940b980a2008404a4097822a039a045cb71012d019609080c0804307140458065004205144c1407d850e0b8432c406d9f6e197c1d4406580ca022c0b883190bfe0c5c078406580ca0c2401089650042049a032c06500da008403e8989004224a4010808b01f62dcc0348171066e0a9c283829b1de632240048853125a0584495407d8042262a036c07d00cb0194644802112ad0196779800900ca00840d7819902b6047c4b1891f03fe24b2032c9010043297c6a8802115720604010806d00ca35440cc8ef316762b8c1b080b9168611245974065811601946a88a3880db00846a88b4480430084036810f0332022c0328d53144901b60c0802100da1424075835d011602ec0ad81991de6044c19887ed0d62199c30180ec8227354c58040bb8042022c0328d5314a501b6010806d1aa62b42036c08b0042044c09580bb00da11245b6412b811600840cc811380ca354c52a4021811601940108a290332339c55f402182261b9c3f686a301160194010822b00120a1c1ac833d1a76058c0ad812b0892291a095c08b00ca00841ac822b00120a1c08986e70fda1a8c69d815b067a058c0c08ce70255044e56a808b00ca0084089806d089206645b6406d8456002419e828706b206040cc8ce709e6056c5aa8b6b00da174c21782e905a61ce426583f08227019452d40219de606041758a31033200842248af0804306647798ce700a60082087cacf120e2afa07bc33902c100865798aef15ca12b4010408b8226022c087849901ee260c253805b1de601f44bd8853050a154c07d8e6e821f043c089c0f712f9043e07b8113021e05ac4c18267011505ae644816b12ee015c1ad416b894e142427783b30a61044e07b898a821f01f404540f78226022a076cb63021e2df2045c05112fa03dc24c805101163bcc0b981991306129c4b2893912ee24a40768a07131103de028802502d6248c528815b0332250c4ae890713063bcc07b416b80a2022c0b98ef3191200240b5890713060cfc0ad89571272262c494835d050e1b9c0f886a30ec905ae0cc8025023e247c49e895b0d46148c7798ecb125a252c158816a82e70144480416384a60586170826a821f2c045678361089202e45c6408b8302022c0cc81af12c903de4988c8912fe2544179810e81eb06644b2408b83022402012c29901ee03d404e80251de6242a012c0f50116040c01289b501ea0a64779809c81170a6407a809d01ee149c779808a82bb05cc540411f920606644b340f7853203d404e8ef3053203d404e834301ee0c0c5414107820626d207bc025122d03d614c80eb004a014448b40eb9de60022069c05112c900960c98191004a27cc0128051054500960c8829906860c0c012809d150623aa012c0d31026009402981e8804b034c40983090aa605dc14c852701f603ac01280570d72151422a84ad1d3103ae03980d38686) (ReplayFast.packedGroup 6 0x25a00cc01900f6008c0158ce70012012c22380610146038411980c88033008c673801900c201ee187811d1a1a056405480af016605a403d80c708de0e9a063cd53004500ae77980bd0146339c058804d0056008430486ab0d8a17bc36e8e7913f6031c0658d5319ce0084304802b01621b1435586dd009a17bc73c8f9f13f6028c06380cb00c2028c06f811b01ba0e92065c0890d5601f45e4866b1cf9031e6738d25029e0182015c0bd19ce00841ab86c504e6009419d825104d20134015808903621da40d280c385ca0306028806e805709a402685ef00120c1467380210d8a09cc0128251025e0dbc145805100fa0734286802b00c2023c75f84cf01d102f652f803081770c5c5de40b78206005204ec21b056501b636685170c290116022806d04ae0272058c02104ae0132030c02101360654037404584aa0964030403b94be005401d80b1008a00f2058c0b701622de43628015015a352c1a982571db602ec1c48769166e06c456440bb8162352c1728b36816f005446d8a4d032a02c66738b4a8077354c00a8445007502b667380510c9602b40588a5f01762bfc4e38ae915f602dc6a58ada816f1b141ab82e50dce1fd437a8195034a02dc51640bb8a3211142f540b791b62a92058c0ad0c9611147de8afc815b014405680b1016e042c01e40b780a6192c4f88195146102c63258b00815b297c02980510c96273425584590c962c1436281130c96352c571403b80760ada04cc50d02f626b2033c099031e019a04acce70045021e04a84b7010d00be1ed83aa80130024017403d801200f2055c00901a9029e0048b7e8143002454e409f80122cfa04ec009154d026e0048a56813300244b0409780122c2a04ac0091665022e0048b2c811300245a0408780122cf2042c009171102060048acc80fb00245c54079801227ba03bc00913b101d60048b1280e700244f1406f8012283a036c0091579019e00488e680c3002457640118022090c0d4405f80be02dc044405b92ca014e0048b67088a00245b385150a6e014c0308b4a801f003c1f3812280a700245b3805308a201b47dd405396c6014c02d839280a72db4029805b1501014e004805313e6019c5b48b6708a2146432585eb15e22d742f780ff074101b600484d116ce114416a808700d63efc04780a316da14f407e866715021b0409440678012113c5b3406180122d9c27e84fb07860e9a02dc00916ce114402989f303123e0c52340178d4e1aa400b404f862e081a026c0091605012e0048b8e808b13f411f403f80122a6a018c009172100960048ad2802b00245ba4013849e24e2006c02309fe2384011846f061e008c006802508f6006c0098ef3074e03bc5b98cbd0fc6056400a813a8037008c025801a8027050c011400d804620cc17e802506da008c39284ff08f61b04018850d002603bc0068ef902e22dcc0ac81f9063203f47e9814300da2b0c22b84271e8e07242a185ed08520b5c12886670d5a1fbc3f886f10de6123424486b9079218a44c4401380461b040a18001002500c601181cb1315004e012802305fa004c23784ff1e8e145423d80310aa607ec01f40138fc6133405580e3002500fe01184ff004a11ec0af801507ea030c76940318a2a0db427f815f069a07cc00d823d066a00440e880b108c60894056401380260c642ef402580462b1c0128948805b002459240259272009401184ff02de00b401184ff004a1c9447881cb12ae093c36080f7131500b6012802300de2592006c0ef0fc60bf404b800d02b1009601189b31272009401189171312072c4c5804b003624a4100846f02f900964b287a5004700244c3402180122d9a00ecc730013007401081990326066c01f8045005a00c41ab804d131a00243b48eb900ea06ca004c021033201340cd803f032626340228009133a10ec4c88025132634a40428995003a00b41bd80bd017601e412b80231341013600e8045005a046c022801d005a137c18f82ef001200fc010819b032601ca018c03f0042066c03b4009803a0114010819b06f600240184045804209d401fc02100a20664480804f0042014404a4023889a020c13d84e901920264144402180460084033803f19ce008c0cb802113e500fe0b3803e8043008c069801d0042188402240499912255a022c05102ce03b2011c04d00b6022c02280230092018403e88ea80c306bc011c0450092007448b819111d60084153802304f225f44c182f701f50136030804d00b72404523805119ce00fa026c0490116011402d88eb019a0644026891680b701144c48509003a008402d82a70102008c4ac897712fa24e44c1842f094e188a045c01d12ca0144016811b05e10186024808b00c1009600e8051004a0272045cb6d008a296a042c2e704dd020600e8611004101f602680cc80ef012450a406193160126030804900ee0ddc03e870911ed01f6024805100c203d4480407780c20124293806383760144116406180c6297c030819b00c601240184073822226ba018c0510061018e0308063009e09d2031c09500c3018452f806100a20124178406180922592027c01d009e008202dc01d010a0082024c01d00c203ac02489c507750126024806100b6096a030c9f7003a00841cd86cf00c1011600e804480c30dac0ba801d004200fa022c9c5005900760308045003a))) (q (q (ReplayFast.packedGroup 6 0x214001405980b2000a039c7e5000501b6036800280e30b04001406f8c0a000a034cd810005019e371800280c73e740014061899a000a02ac6df0005014e3d08002809b1f8c001404b8fb2000a023cf79000501162f580028083144c001403f8a2a000a01ac4fb000500c636a8002805f1464001402d887e000a014c6cd0005009629e8002804714e4001402189fe000a00ec4fd000500662378002802f114c001400b8006138c26a84dd0666139c00540158886000a008c4450005002e29c8d7d001100166be80038046024c00a800500f20d140018367011e02040af807f138a00740a54003809a01e40058005002a005c09e809300ee012c00c80230006028401f802d00622a1c3f787f30e9e1c6c0c4832f01360224062807f02960a1c0f282e3040a004416486670cd2024477d81bd070a0c2c014401d815a087a005c0150016008c11c8052801700540118003072e0054011824b0042024c02580b1002e04f400c81350156024c025807d0046000c6de8015002e002c6aa80b6801701540114005860a005401181b7005e01fc03083030046000c2a380931d6e009400e8015000a06dc0058c94805f009400a83490126008c00182c50445009600a80230006020c76e83231d6e005c09e801506920064020401d816a01e200ac079002a008c0478017027a007407c80be803b0c2c03c4015803a016c00b8019002a033c04d4015809a00540118003068e0a3c04480230006024c4e280a700ee154c025802504aa39dc3678347051e005c00280d3020236fc01a8303005e154409840358126012c12a81f1002e04f403a806904220cf4016402f8046271433983ac803b018c00bc06700dd005600c803e800b077401181e3000a024c00a8079068a000c0618051017d00560868078800b01e400e8023010200144e287ca800b07ac3448081006a008c02885bb0b7a024c025801900061b740108495026a005c022807106ea001400a40178046000c0148027013d00563448655005d001600c81eb0d12020401a802300a2024c36e8021026a02ac355808b02be011c2dd85c30b7a0c641948005034e005c12681fd00e600546e240178126012c011800300e20a5c02280f30052021c6de400586520c6400b80930096008c00182cb052a00140388044806b008c028809300320b6c0e386dd06e2008416b82910069020604d802300a2024c025801900fa033c05440158046000c6dc8d270412370c2e180150101024e120807880c7006404c40618032018a029c0530032018203cc0190046018402940198032008a03ac14b12ea3e5a02ec02b05720e9a01dc471045100de11385790139009e06080bc803305dc6a5801880170b34005401f9202245c0c5805a80170c5c38640098d8214cc10140038016000c13e818f00b5000e00f800313e20022001c003143d007e01d81950017002423780510079000e00484530006002c0288a108017002c0ca803a80170024237800300160a0452c80090a32007c2f583a680170024227800908a2000c3858a588007297c03a800900a211bc01e8d4b006e00ec0bb827304a214f438586c1032a28a451c8a5b05ca0cec0f885ef0d460d4c0d287690ed63ae439e80e70f3a1abc497815501b216542638027033e418437487290e5619147e48093001601740d08293041a06b42e8800280eb1114004407380e601d403c40c5807e040404440c3938a01fc0da40bf80de026c0c48019004502b62af8435175902a6054806e812b0fcc23a408b942a01bc366809480eb01cc04582e300e900ae0068982803f002427f8519018a02fc00f400980760dec0158009018602b406640c380760186064803e807709f4029402b805600660638018805709f401580cb001209cc0bb80d500c200ec02580a700a6030c149806900c629dc0c7803c818709f402980c301110356139802481a71ccc75c8a87006100ae028802a80c309a4026402b801201bc015815700c100ae14189c50096026c01580cf831200fa066c05100c1032e1408076815b0dbc0e180e9099e3ce475f8125029100562588014812f12a400a4011869a0042020c041071900be2bb802e806f02b40154021806e00840114073812e01ca064c051019500860e7802100a2032401f80cb831e01ba064c02b057a012a03bc077009503061fe847f08fa370205ecdbb07fa120473440a9838200f2051c0a902a502660c7803e80ef1824011807700a6019c064810e80ef1b0400e407380e60b8403b403b8c12006200ac6b9002a25cc01d8b76812b1d7401e401593520052042c3a903560e9a03ec37d005606ea033c0510045016627f8eb100b200cc0c2401980460304011809500ce00fc09e804b010a0064030828101120264016844700fa0a1c01082e501460a7401882c712dd02660ab805503d100660338019007d021604a8067007e02f43608089004204f400c807d020a083c3358099005a02143398060812b019c04a803e80cf012c065853f019a019a065c0cb019e019e09e8066819f032c066c18f00a5032e36b804a80e30dd40a08070811f09b404786d90d79023e17a81c90196199c1b3826d051e0e64811831b0d821adc07e854302ca00c40478129007d032e17c836d03ea2a0a064c18f0046031e015803e815f2594362898a800b04fc0028d79028e364204bc2e505ce) (ReplayFast.packedGroup 4 0x24001813d12fa00d40ca8901031e004448b4003832a002448080090006063c48b4003807e0084232813d008e002c0028002802300140048024801f00240248916801b002400c8021000a0172004c017002201cc0048023007e01141d683d1009601dc0528f9e8013008c00e800480070e9c0af83ff00c201341a580950171000602b8051003601043608001001a00e4004802b12120b747908fd50ab6154401f80191b0a00a4187869b02b22f5401d800f0cca00d40018044801f0344021801501ca0aac154818303da003c14283791ede084c01b400d803200fc028800d13061f7c1d3400d80a2003400d8043003d006e070801911ea00bc79c8317004e008400d89c8804f23d402f8057002a010c017883b1e7225e403d8983004e0a140ef80ba804f01044bc88f5006600bc41d8f391912010c00a804f10a6014c16781d3004d014e00a804310a611ec0298689092a009a029c30f1e0e07b2020c05300ae00d4020404380c600b400c803f00ce0e9a018c035000a0064021402580b219ec6c488f4802b00540188024808300741d34003880e000a011c03f0022011403783a68007000c011400980ae006403a83a70c3e054402a86c10011003e131808c801301a422d804100ca01ac0598001001e0ea2001c009000501de7c3800280eb)) (q (ReplayFast.packedGroup 2 0x5dc007837b13123bcc0058939015e262c2f786e70a1a19ac3f78001001a1bc407e800709120ebc04b802d0095004600a80090032000c01e800502ee003c1bd8989006201b44a480af131601ec7798983002603da006c0a30001002e14e8071081e01ca002c019000600f40068009120200240c589168007) (ReplayFast.packedGroup 0 0x86016c00a8009002225f400c8003007a001403d898308b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26555 : (runProg 6 (evenMask 217) (s26555,get4 s26555 0) p26555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h68 h80 h84 h98 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3979 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1098,(R (R Z5027 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u98 Z1967 98),Z6212,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u103 Z2830 103),(R Z7515 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z288,(R (R Z4363 u62 62) u126 126),Z288,Z288⟩,⟨(R u84 Z1246 84),(R (R Z5266 u62 62) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2199,Z6458,Z2199,Z2199⟩,⟨Z3051,Z7711,Z3051,Z3051⟩⟩,⟨⟨Z518,(R (R (R Z4766 u8 8) u62 62) u126 126),Z518,Z518⟩,⟨Z1451,(R (R Z5575 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2360 109),Z6674,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3378⟩,⟨⟨(R Z772 u80 80),(R Z4889 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z5812 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2557 113),Z7206,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4034 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1143,Z5089,Z1143,Z1143⟩,⟨(R u103 Z2026 103),Z6272,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2858,Z7540,Z2858,Z2858⟩⟩,⟨⟨Z334,(R (R Z4507 u62 62) u126 126),Z334,Z334⟩,⟨Z1322,(R (R Z5312 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z6500,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3105,(R Z7825 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z547,(R Z4803 u8 8),Z547,Z547⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6712,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4917,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z7308,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z5142,Z1190,Z1190⟩,⟨(R u103 Z2063 103),Z6368,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2891,Z7557,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z391 68),(R (R Z4667 u62 62) u126 126),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1369,Z5464,Z1369,Z1369⟩,⟨(R Z2268 u60 60),Z6582,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3264⟩,⟨⟨Z569,(R Z4829 u8 8),Z569,Z569⟩,⟨(R u29 Z1508 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6970,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3545⟩,⟨⟨(R Z957 u20 20),Z4967,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1815 u97 97),Z6092,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7341,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5220 u62 62) u126 126),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2122 109),Z6408,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z7640,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z483,(R Z4741 u8 8),Z483,Z483⟩,⟨Z1414,Z5528,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6628,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4854 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5739,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z7089,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3593⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4996,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u109 Z1905 109),(R Z6144 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z7496,Z2776,Z2776⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3991 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z5043,Z1111,Z1111⟩,⟨(R u103 Z2006 103),Z6228,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2840,Z7519,Z2840,Z2840⟩⟩,⟨⟨(R Z295 u66 66),Z4406,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1278,(R (R Z5275 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2212,(R Z6466 u108 108),Z2212,Z2212⟩,⟨(R u124 Z3083 124),Z7729,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z533,(R Z4772 u8 8),Z533,Z533⟩,⟨(R u84 Z1456 84),Z5592,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2385 45),Z6682,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3388⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4899 u8 8) u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1628,(R (R Z5845 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2577 49),Z7210,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,(R (R Z5100 u62 62) u126 126),Z1147,Z1147⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨Z2865,Z7544,Z2865,Z2865⟩⟩,⟨⟨(R u103 Z341 103),Z4538,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1352,Z5427,Z1352,Z1352⟩,⟨Z2244,Z6516,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,(R (R (R Z4811 u8 8) u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1493 93),Z5654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2452,Z6946,Z2452,Z2452⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4925,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6066,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2616 113),(R Z7313 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4123,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1196,Z5147,Z1196,Z1196⟩,⟨Z2070,Z6378,Z2070,Z2070⟩,⟨(R u113 Z2927 113),Z7565,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4703 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1381,(R (R Z5471 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u45 Z2308 45),Z6596,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3284⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4836 u8 8) u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1531 93),Z5713,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z7021 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3555⟩,⟨⟨(R u84 Z967 84),Z4974,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1826,Z6106,Z1826,Z1826⟩,⟨(R u113 Z2719 113),Z7369,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u84 Z1233 84),Z5242,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R Z2157 u34 34),(R Z6424 u108 108),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3017,Z7658,Z3017,Z3017⟩⟩,⟨⟨Z491,(R Z4747 u8 8),Z491,Z491⟩,⟨(R (R Z1437 u20 20) u60 60),Z5535,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),(R Z6636 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3323⟩,⟨⟨(R u16 Z682 16),(R Z4859 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1582 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z7094,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z5002,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨(R Z2784 u126 126),Z7501,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R (R Z5052 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u103 Z2015 103),Z6244,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2846,(R Z7532 u108 108),Z2846,Z2846⟩⟩,⟨⟨Z314,Z4430,Z314,Z314⟩,⟨(R u93 Z1292 93),Z5294,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨(R u124 Z3091 124),(R Z7781 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z537,(R Z4778 u8 8),Z537,Z537⟩,⟨(R u29 Z1469 29),Z5599,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z6687,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427⟩,⟨⟨(R u16 Z784 16),Z4907,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1653 u80 80),(R (R Z5868 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2588 49),Z7227,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4066,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1155,(R (R Z5113 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨Z2874,(R Z7548 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u103 Z345 103),Z4551,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,Z5439,Z1356,Z1356⟩,⟨Z2251,Z6530,Z2251,Z2251⟩,Z3234⟩,⟨⟨Z559,(R Z4819 u8 8),Z559,Z559⟩,⟨(R u93 Z1497 93),Z5666,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2456,Z6951,Z2456,Z2456⟩,Z3506⟩,⟨⟨(R Z905 u20 20),Z4932,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1786 u39 39),(R Z6074 u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7317,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4147,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1201,(R (R Z5176 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2074,Z6386,Z2074,Z2074⟩,⟨Z2942,Z7587,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4731 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5498,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3299⟩,⟨⟨(R u68 Z593 68),(R Z4842 u8 8),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1554 29),Z5719,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z7039,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3577⟩,⟨⟨Z979,Z4979,Z979,Z979⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6118,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨Z2738,Z7390,Z2738,Z2738⟩,Z3830⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4247 u62 62) u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1238 84),Z5249,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2172,Z6432,Z2172,Z2172⟩,⟨(R u124 Z3028 124),(R Z7671 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z501,(R Z4753 u8 8),Z501,Z501⟩,⟨(R u84 Z1441 84),(R (R Z5540 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),(R Z6650 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨(R Z720 u80 80),(R Z4864 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),Z5774,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R Z7157 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨(R u29 Z1044 29),Z5008,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6172,Z1948,Z1948⟩,⟨(R Z2810 u39 39),Z7506,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4010 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z5062,Z1135,Z1135⟩,⟨(R u103 Z2022 103),Z6260,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2853,Z7536,Z2853,Z2853⟩⟩,⟨⟨Z328,Z4471,Z328,Z328⟩,⟨Z1307,(R (R Z5301 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2235,Z6484,Z2235,Z2235⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7798 u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z543,(R Z4783 u8 8),Z543,Z543⟩,⟨(R u93 Z1485 93),Z5610,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6700,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨(R u16 Z793 16),Z4911,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1657 u80 80),Z6036,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2602 113),Z7271,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4081,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R (R Z5136 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u103 Z2058 103),Z6360,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2883,Z7553,Z2883,Z2883⟩⟩,⟨⟨Z382,Z4595,Z382,Z382⟩,⟨Z1360,(R (R Z5452 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2260,(R Z6574 u108 108),Z2260,Z2260⟩,Z3246⟩,⟨⟨Z563,(R (R (R Z4824 u8 8) u62 62) u126 126),Z563,Z563⟩,⟨(R u29 Z1501 29),Z5671,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6955,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3533⟩,⟨⟨(R u84 Z924 84),Z4956,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1796 103),Z6082,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7332,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),(R (R Z4182 u62 62) u126 126),(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1216,(R (R Z5188 u62 62) u126 126),Z1216,Z1216⟩,⟨(R u45 Z2084 45),Z6398,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7625,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z455,(R Z4737 u8 8),Z455,Z455⟩,⟨Z1409,Z5522,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4849 u8 8),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1564 29),Z5733,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7084,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩,⟨⟨(R u84 Z1022 84),Z4986,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u98 (R u68 Z1857 68) 98),Z6128,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨Z2764,Z7492,Z2764,Z2764⟩,Z3854⟩⟩,⟨⟨⟨Z277,Z4330,Z277,Z277⟩,⟨Z1242,Z5259,Z1242,Z1242⟩,⟨(R Z2185 u108 108),Z6444,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),Z7684,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4758 u8 8),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u124 Z1446 124),(R (R Z5549 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2338 45),Z6660,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩,⟨⟨(R u16 Z729 16),(R Z4884 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1604,(R (R Z5788 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u113 Z2553 113),Z7176,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3647⟩,⟨⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1957 98),Z6192,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u103 Z2823 103),Z7510,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z3973 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3982 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨(R u98 Z1969 98),Z6216,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2831,Z7516,Z2831,Z2831⟩⟩,⟨⟨Z289,Z4378,Z289,Z289⟩,⟨Z1247,Z5271,Z1247,Z1247⟩,⟨Z2209,Z6460,Z2209,Z2209⟩,⟨(R u124 Z3079 124),(R Z7717 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z519,(R Z4767 u8 8),Z519,Z519⟩,⟨(R u124 Z1452 124),(R (R Z5579 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2362 109),Z6676,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4892 u8 8) u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1624,(R (R Z5816 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7207,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R Z4035 u8 8),Z88,Z88⟩,⟨Z1144,Z5091,Z1144,Z1144⟩,⟨(R u103 Z2027 103),Z6274,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2859,Z7541,Z2859,Z2859⟩⟩,⟨⟨(R u103 Z335 103),Z4514,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,Z5420,Z1323,Z1323⟩,⟨(R Z2240 u108 108),Z6504,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7826 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z548,(R Z4806 u8 8),Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6900,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4919 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1749 98),Z6054,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2613 113),Z7309,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4114 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,Z5143,Z1192,Z1192⟩,⟨(R u103 Z2064 103),Z6370,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2895 49),Z7558,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z4687 u62 62) u126 126),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1370,Z5467,Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3272⟩,⟨⟨(R u16 Z571 16),(R Z4831 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1527 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z6981,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3546⟩,⟨⟨(R Z958 u20 20),Z4968,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7346 u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4203,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1228 84),Z5229,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2133 u97 97),Z6416,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u124 Z2988 124),Z7641,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z486,(R Z4742 u8 8),Z486,Z486⟩,⟨Z1416,(R (R Z5530 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2323 109),(R Z6630 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4855 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z7091,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4997,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u109 Z1906 109),Z6146,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z7498,Z2779,Z2779⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3994 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R (R Z5045 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u103 Z2009 103),Z6232,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,Z7520,Z2841,Z2841⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4414 u62 62) u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u93 Z1281 93),Z5279,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2214,(R Z6468 u108 108),Z2214,Z2214⟩,⟨(R u124 Z3085 124),Z7731,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z534,(R Z4773 u8 8),Z534,Z534⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5593,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3413⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4903 u8 8) u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1641,(R (R Z5855 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u49 Z2578 49),Z7211,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4050,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨Z2041,Z6288,Z2041,Z2041⟩,⟨Z2867,Z7545,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z342 103),Z4539,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1353,(R (R Z5429 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2246,Z6520,Z2246,Z2246⟩,⟨Z3211,Z7845,Z3211,Z3211⟩⟩,⟨⟨Z555,(R Z4814 u8 8),Z555,Z555⟩,⟨(R u93 Z1494 93),Z5657,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2453 16),Z6947,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3501⟩,⟨⟨Z883,Z4926,Z883,Z883⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6068,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2617 113),Z7314,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4130,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1198,Z5152,Z1198,Z1198⟩,⟨Z2071,Z6380,Z2071,Z2071⟩,⟨(R u113 Z2928 113),Z7567,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R Z4714 u62 62) u126 126),Z406,Z406⟩,⟨Z1383,Z5477,Z1383,Z1383⟩,⟨(R u45 Z2309 45),Z6598,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u16 Z578 16),(R Z4838 u8 8),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1532 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2495 49),Z7029,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩,⟨⟨(R u84 Z968 84),Z4975,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,Z6108,Z1835,Z1835⟩,⟨(R u113 Z2720 113),(R Z7370 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩⟩,⟨⟨⟨Z255,Z4215,Z255,Z255⟩,⟨(R u84 Z1234 84),Z5243,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2158 u34 34),Z6426,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3018,Z7659,Z3018,Z3018⟩⟩,⟨⟨Z492,(R (R (R Z4749 u8 8) u62 62) u126 126),Z492,Z492⟩,⟨(R (R Z1438 u20 20) u60 60),Z5536,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),(R Z6640 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3324⟩,⟨⟨Z696,(R Z4861 u8 8),Z696,Z696⟩,⟨(R u93 Z1583 93),Z5749,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z7106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5005,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨(R Z2786 u126 126),Z7503,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4003 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,Z5053,Z1124,Z1124⟩,⟨(R u103 Z2016 103),Z6246,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2847,Z7533,Z2847,Z2847⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4462 u62 62) u126 126),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,Z6476,Z2232,Z2232⟩,⟨(R u124 Z3093 124),Z7789,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z539,(R Z4779 u8 8),Z539,Z539⟩,⟨(R u29 Z1475 29),Z5603,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2409 109),Z6688,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3428⟩,⟨⟨(R u16 Z787 16),Z4908,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1654,(R (R Z5871 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u49 Z2589 49),(R Z7231 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4067,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5116,Z1158,Z1158⟩,⟨(R (R Z2053 u8 8) u39 39),Z6352,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2875,(R Z7550 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u103 Z346 103),Z4574,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,(R (R Z5441 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2253,Z6532,Z2253,Z2253⟩,Z3235⟩,⟨⟨Z560,(R Z4820 u8 8),Z560,Z560⟩,⟨(R u93 Z1498 93),Z5667,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2475,(R Z6952 u108 108),Z2475,Z2475⟩,Z3527⟩,⟨⟨(R Z906 u20 20),Z4933,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6076 u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2651 u20 20),Z7318,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4150,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1203,(R (R Z5181 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2076,Z6388,Z2076,Z2076⟩,⟨Z2946,Z7604,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5501 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z6610,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3300⟩,⟨⟨Z594,(R Z4843 u8 8),Z594,Z594⟩,⟨(R u29 Z1555 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7054,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩,⟨⟨Z988,Z4980,Z988,Z988⟩,⟨(R u68 Z1851 68),Z6120,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2750,Z7391,Z2750,Z2750⟩,Z3843⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4314,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1239 84),Z5253,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u98 Z2179 98),Z6434,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u124 Z3029 124),(R Z7672 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z504,(R Z4754 u8 8),Z504,Z504⟩,⟨(R u124 Z1443 124),Z5541,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),(R Z6652 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3335⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4866 u8 8) u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5779,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩,⟨⟨(R u93 Z1070 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1951 98),Z6180,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u103 Z2816 103),Z7507,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4011 u8 8),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1136,Z5063,Z1136,Z1136⟩,⟨(R u103 Z2023 103),Z6264,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2854,Z7537,Z2854,Z2854⟩⟩,⟨⟨(R u103 Z330 103),Z4474,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1309,(R (R Z5305 u62 62) u126 126),Z1309,Z1309⟩,⟨(R Z2236 u108 108),Z6488,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7802 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z544,(R Z4799 u8 8),Z544,Z544⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6704,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3465⟩,⟨⟨(R u16 Z796 16),Z4914,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1658 u80 80),Z6046,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2603 113),Z7285,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z5138,Z1180,Z1180⟩,⟨(R u103 Z2059 103),Z6365,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2886,Z7554,Z2886,Z2886⟩⟩,⟨⟨(R u68 Z385 68),(R (R Z4614 u62 62) u126 126),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1363,Z5458,Z1363,Z1363⟩,⟨(R Z2265 u60 60),(R Z6576 u108 108),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3258⟩,⟨⟨Z564,(R Z4826 u8 8),Z564,Z564⟩,⟨(R u29 Z1502 29),(R (R Z5678 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2485 u80 80),Z6956,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3534⟩,⟨⟨(R Z934 u66 66),Z4960,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1800,Z6084,Z1800,Z1800⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7334,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3794⟩⟩,⟨⟨⟨Z194,(R (R Z4183 u62 62) u126 126),Z194,Z194⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5192 u62 62) u126 126),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2110 109),Z6400,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z7626,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,(R Z4738 u8 8),Z459,Z459⟩,⟨Z1410,Z5525,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6620,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3310⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4850 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),Z5734,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z7086,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3586⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4987,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u98 (R u68 Z1860 68) 98),Z6136,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨Z2770,Z7493,Z2770,Z2770⟩,Z3855⟩⟩,⟨⟨⟨Z281,Z4334,Z281,Z281⟩,⟨Z1243,Z5262,Z1243,Z1243⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z7686,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4761 u8 8),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5566,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩,⟨⟨Z750,(R Z4885 u8 8),Z750,Z750⟩,⟨Z1606,(R (R Z5800 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7202,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3649⟩,⟨⟨(R u93 Z1083 93),Z5017,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1961 98),Z6200,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u103 Z2827 103),Z7511,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z3974 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3983 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z5040 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1974,Z6220,Z1974,Z1974⟩,⟨(R u103 Z2833 103),Z7517,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z293,Z4382,Z293,Z293⟩,⟨Z1251,Z5272,Z1251,Z1251⟩,⟨Z2210,Z6462,Z2210,Z2210⟩,⟨(R u124 Z3080 124),Z7725,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z522,(R Z4769 u8 8),Z522,Z522⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5586 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2364 109),Z6680,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3385⟩,⟨⟨(R Z774 u80 80),(R Z4894 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1625 16),Z5838,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2575,(R Z7208 u108 108),Z2575,Z2575⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,Z5096,Z1145,Z1145⟩,⟨(R u103 Z2028 103),Z6276,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2860,Z7542,Z2860,Z2860⟩⟩,⟨⟨(R u103 Z336 103),Z4531,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,Z5424,Z1327,Z1327⟩,⟨Z2241,(R Z6508 u108 108),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7831 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,(R Z4807 u8 8),Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6903,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4920,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6056,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2614 113),Z7311,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4115 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1193,Z5144,Z1193,Z1193⟩,⟨(R u103 Z2065 103),Z6372,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u49 Z2908 49),Z7559,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z395,Z4694,Z395,Z395⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨(R u45 Z2303 45),Z6588,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3273⟩,⟨⟨(R u16 Z572 16),(R Z4833 u8 8),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1528 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z6991,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3547⟩,⟨⟨(R Z959 u20 20),Z4969,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1823,Z6098,Z1823,Z1823⟩,⟨(R u49 Z2682 49),Z7348,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4207,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1230,(R (R Z5233 u62 62) u126 126),Z1230,Z1230⟩,⟨Z2136,Z6418,Z2136,Z2136⟩,⟨(R Z2997 u126 126),Z7642,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,(R Z4745 u8 8),Z488,Z488⟩,⟨Z1419,Z5532,Z1419,Z1419⟩,⟨(R u109 Z2324 109),(R Z6632 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5742,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7092,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3596⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z4998,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6148,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2781 u126 126),Z7499,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3995 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z5047,Z1116,Z1116⟩,⟨(R u103 Z2010 103),Z6240,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2843,Z7521,Z2843,Z2843⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z4415 u62 62) u126 126),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u93 Z1286 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,Z6470,Z2215,Z2215⟩,⟨(R u124 Z3087 124),Z7775,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z535,(R Z4774 u8 8),Z535,Z535⟩,⟨(R u124 Z1458 124),Z5594,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2394 45),Z6684,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3417⟩,⟨⟨(R u16 Z781 16),Z4904,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1647,(R (R Z5858 u62 62) u126 126),Z1647,Z1647⟩,⟨(R u49 Z2579 49),Z7213,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1152,Z5108,Z1152,Z1152⟩,⟨Z2042,Z6290,Z2042,Z2042⟩,⟨Z2868,(R Z7546 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z343,(R (R Z4546 u62 62) u126 126),Z343,Z343⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2247,Z6524,Z2247,Z2247⟩,⟨Z3232,Z7846,Z3232,Z3232⟩⟩,⟨⟨Z556,(R Z4815 u8 8),Z556,Z556⟩,⟨(R u93 Z1495 93),Z5658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u16 Z2454 16),Z6948,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3503⟩,⟨⟨Z901,Z4927,Z901,Z901⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6070,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2628,Z7315,Z2628,Z2628⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4134,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1199,(R (R Z5155 u62 62) u126 126),Z1199,Z1199⟩,⟨Z2072,Z6382,Z2072,Z2072⟩,⟨(R u113 Z2933 113),Z7576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4715 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z5494,Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z6600,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z581,(R Z4839 u8 8),Z581,Z581⟩,⟨(R u93 Z1534 93),Z5716,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),Z7030,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3574⟩,⟨⟨(R u84 Z970 84),(R (R Z4977 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1840 u4 4) u34 34),Z6114,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨Z2731,Z7376,Z2731,Z2731⟩,Z3826⟩⟩,⟨⟨⟨Z267,Z4234,Z267,Z267⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨(R u98 Z2170 98),Z6428,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3023 u60 60),Z7666,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z497,(R Z4750 u8 8),Z497,Z497⟩,⟨(R (R Z1439 u20 20) u60 60),Z5537,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2329,(R Z6644 u108 108),Z2329,Z2329⟩,Z3325⟩,⟨⟨(R Z718 u80 80),(R Z4862 u8 8),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z7127,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3617⟩,⟨⟨(R u84 Z1037 84),Z5006,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1945 u34 34),Z6164,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2787,Z7504,Z2787,Z2787⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R (R Z5056 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u103 Z2019 103),Z6248,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2850,Z7534,Z2850,Z2850⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4463 u62 62) u126 126),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1299 93),Z5298,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6478,Z2233,Z2233⟩,⟨(R u124 Z3096 124),Z7790,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z541,(R Z4780 u8 8),Z541,Z541⟩,⟨(R u29 Z1483 29),Z5604,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6692,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3430⟩,⟨⟨(R u16 Z789 16),Z4909,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1655 u80 80),Z5902,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2590 49),Z7247,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4078,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R (R Z5125 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R Z2055 u8 8) u39 39),Z6354,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2876,(R Z7551 u108 108),Z2876,Z2876⟩⟩,⟨⟨Z347,(R (R Z4583 u62 62) u126 126),Z347,Z347⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨Z2255,Z6570,Z2255,Z2255⟩,Z3237⟩,⟨⟨Z561,(R Z4821 u8 8),Z561,Z561⟩,⟨(R u93 Z1499 93),Z5668,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u108 108),Z6953,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3528⟩,⟨⟨(R Z907 u20 20),(R (R Z4935 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),Z7319,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4151,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1205,Z5182,Z1205,Z1205⟩,⟨Z2082,Z6392,Z2082,Z2082⟩,⟨(R (R Z2969 u60 60) u62 62),Z7611,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4734 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R Z5508 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z6612,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u68 Z599 68),(R Z4844 u8 8),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1556 29),Z5724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z7082,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z4981,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u68 Z1854 68),Z6122,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2755 u62 62),Z7489,(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3847⟩⟩,⟨⟨⟨Z275,Z4315,Z275,Z275⟩,⟨(R u84 Z1240 84),(R (R Z5256 u62 62) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u98 Z2180 98),Z6436,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u124 Z3030 124),Z7680,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4756 u8 8),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u84 Z1444 84),Z5546,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),Z6654,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3339⟩,⟨⟨Z722,(R Z4872 u8 8),Z722,Z722⟩,⟨(R u93 Z1594 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z7166,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩,⟨⟨(R u93 Z1076 93),Z5011,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,Z6184,Z1954,Z1954⟩,⟨(R u103 Z2819 103),Z7508,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4023 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1137,Z5068,Z1137,Z1137⟩,⟨(R u103 Z2024 103),(R Z6266 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2856,Z7538,Z2856,Z2856⟩⟩,⟨⟨Z331,Z4475,Z331,Z331⟩,⟨Z1310,Z5306,Z1310,Z1310⟩,⟨(R Z2237 u108 108),Z6490,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7810,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z545,(R Z4800 u8 8),Z545,Z545⟩,⟨(R u93 Z1487 93),Z5612,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6706,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4915,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6048,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z7291,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5139,Z1181,Z1181⟩,⟨(R u103 Z2060 103),Z6366,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2887,Z7555,Z2887,Z2887⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4615 u62 62) u126 126),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1364,Z5459,Z1364,Z1364⟩,⟨(R Z2266 u60 60),Z6578,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3260⟩,⟨⟨Z565,(R Z4827 u8 8),Z565,Z565⟩,⟨(R u29 Z1505 29),Z5688,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6957,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3536⟩,⟨⟨Z936,Z4961,Z936,Z936⟩,⟨(R u103 Z1808 103),Z6086,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7336 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4187,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5216,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),Z6402,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z7631,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,(R Z4739 u8 8),Z478,Z478⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4852 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z7087,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z4989 u62 62) u126 126),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨Z2772,(R Z7494 u108 108),Z2772,Z2772⟩,Z3856⟩⟩,⟨⟨⟨Z282,Z4354,Z282,Z282⟩,⟨(R u84 Z1244 84),Z5263,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2197,Z6448,Z2197,Z2197⟩,⟨(R u124 Z3034 124),Z7687,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,(R Z4763 u8 8),Z512,Z512⟩,⟨(R u124 Z1449 124),(R (R Z5570 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3375⟩,⟨⟨Z768,(R (R (R Z4887 u8 8) u62 62) u126 126),Z768,Z768⟩,⟨Z1617,(R (R Z5805 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2555 113),Z7203,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨Z1091,(R (R Z5019 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u98 Z1962 98),Z6204,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2828,Z7513,Z2828,Z2828⟩,(R Z3975 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3990 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1109,Z5042,Z1109,Z1109⟩,⟨(R u103 Z2004 103),Z6224,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2835,Z7518,Z2835,Z2835⟩⟩,⟨⟨(R Z294 u66 66),Z4402,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u29 Z1255 29),Z5273,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z6464,Z2211,Z2211⟩,⟨(R u124 Z3082 124),Z7726,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z531,(R Z4770 u8 8),Z531,Z531⟩,⟨(R u124 Z1455 124),Z5588,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3386⟩,⟨⟨Z776,(R (R (R Z4896 u8 8) u62 62) u126 126),Z776,Z776⟩,⟨(R u16 Z1626 16),(R (R Z5841 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2576 49),Z7209,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z6280,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2864,Z7543,Z2864,Z2864⟩⟩,⟨⟨Z340,Z4534,Z340,Z340⟩,⟨Z1343,Z5426,Z1343,Z1343⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7835,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,(R Z4809 u8 8),Z551,Z551⟩,⟨(R u93 Z1492 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6921,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4922,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6060,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2615 113),Z7312,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4122,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1195,(R (R Z5146 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 Z2066 103),(R Z6376 u108 108),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u113 Z2921 113),Z7560,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u68 Z398 68),(R (R Z4702 u62 62) u126 126),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1380,Z5469,Z1380,Z1380⟩,⟨(R u45 Z2305 45),Z6592,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3274⟩,⟨⟨Z575,(R Z4834 u8 8),Z575,Z575⟩,⟨(R u93 Z1529 93),Z5711,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),Z7008,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3548⟩,⟨⟨(R Z960 u20 20),Z4972,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1824,Z6100,Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z7352,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩⟩,⟨⟨⟨Z244,Z4210,Z244,Z244⟩,⟨(R u84 Z1232 84),Z5238,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2152,Z6420,Z2152,Z2152⟩,⟨Z2999,(R Z7653 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z489,(R Z4746 u8 8),Z489,Z489⟩,⟨Z1425,Z5533,Z1425,Z1425⟩,⟨(R u109 Z2325 109),(R Z6634 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3321⟩,⟨⟨Z671,(R Z4858 u8 8),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7093,Z2522,Z2522⟩,Z3613⟩,⟨⟨(R u84 Z1033 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6150,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2782 u126 126),Z7500,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1117,(R (R Z5049 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2845,Z7531,Z2845,Z2845⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5292,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,Z6472,Z2229,Z2229⟩,⟨(R u124 Z3089 124),(R Z7778 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z536,(R Z4775 u8 8),Z536,Z536⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5597,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2395 45),Z6685,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3422⟩,⟨⟨(R u16 Z783 16),Z4906,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1650,(R (R Z5864 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u49 Z2587 49),Z7214,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5111,Z1154,Z1154⟩,⟨Z2044,Z6292,Z2044,Z2044⟩,⟨Z2871,(R Z7547 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4547 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨Z2249,Z6528,Z2249,Z2249⟩,⟨Z3233,Z7847,Z3233,Z3233⟩⟩,⟨⟨Z557,(R Z4816 u8 8),Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2455 16),Z6950,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3505⟩,⟨⟨(R Z904 u20 20),Z4931,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R Z2649 u60 60),Z7316,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3758⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4146,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1200,(R (R Z5163 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2073,Z6384,Z2073,Z2073⟩,⟨(R u113 Z2934 113),Z7577,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4730 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5497 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R Z6604 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u16 Z584 16),(R Z4840 u8 8),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1553,Z5718,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7035,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨(R u84 Z971 84),Z4978,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u98 Z1845 98),Z6116,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2734,(R Z7382 u108 108),Z2734,Z2734⟩,Z3829⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4246 u62 62) u126 126),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1237,Z5248,Z1237,Z1237⟩,⟨(R u98 Z2171 98),Z6430,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z3026 124),(R Z7668 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z498,(R Z4751 u8 8),Z498,Z498⟩,⟨Z1440,Z5538,Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z6648 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3327⟩,⟨⟨(R Z719 u80 80),(R Z4863 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z7144,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩,⟨⟨Z1042,Z5007,Z1042,Z1042⟩,⟨(R Z1946 u34 34),Z6168,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2796,(R Z7505 u108 108),Z2796,Z2796⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4007 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨(R u103 Z2021 103),Z6252,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2852,Z7535,Z2852,Z2852⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4470,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1304,Z5299,Z1304,Z1304⟩,⟨Z2234,Z6480,Z2234,Z2234⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7795,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z542,(R (R (R Z4782 u8 8) u62 62) u126 126),Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6696,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3456⟩,⟨⟨(R u16 Z790 16),Z4910,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1656 u80 80),Z6030,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2591 49),Z7264,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4079,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1170,Z5127,Z1170,Z1170⟩,⟨(R u103 Z2057 103),Z6356,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2881,Z7552,Z2881,Z2881⟩⟩,⟨⟨(R u68 Z380 68),Z4587,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1359,Z5450,Z1359,Z1359⟩,⟨Z2257,Z6572,Z2257,Z2257⟩,Z3242⟩,⟨⟨Z562,(R Z4822 u8 8),Z562,Z562⟩,⟨Z1500,(R (R Z5670 u62 62) u126 126),Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u108 108),Z6954,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3531⟩,⟨⟨(R u84 Z920 84),Z4955,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1791 u39 39),Z6080,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7320,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4170,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1210,(R (R Z5185 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2083,Z6396,Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R Z7617 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4736 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5521,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z6614,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u68 Z605 68),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1557 29),Z5732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z7083,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4984,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u98 Z1856 98),Z6124,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2763,Z7490,Z2763,Z2763⟩,Z3850⟩⟩,⟨⟨⟨Z276,Z4326,Z276,Z276⟩,⟨Z1241,Z5258,Z1241,Z1241⟩,⟨(R u98 Z2182 98),Z6440,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 Z3031 124),Z7681,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4757 u8 8),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1445,Z5547,Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3343⟩,⟨⟨Z724,(R (R (R Z4874 u8 8) u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1595 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7171,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3645⟩,⟨⟨(R u93 Z1077 93),Z5015,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1956 98),Z6188,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u103 Z2821 103),Z7509,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4030 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R (R Z5071 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u103 Z2025 103),(R Z6268 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2857,(R Z7539 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4506 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,(R (R Z5308 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6492,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7816,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z546,(R Z4802 u8 8),Z546,Z546⟩,⟨(R u93 Z1488 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6708,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4916,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6050,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z7307,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z5141,Z1184,Z1184⟩,⟨(R u103 Z2061 103),Z6367,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2889,Z7556,Z2889,Z2889⟩⟩,⟨⟨Z389,Z4619,Z389,Z389⟩,⟨Z1368,(R (R Z5462 u62 62) u126 126),Z1368,Z1368⟩,⟨(R Z2267 u60 60),Z6580,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3261⟩,⟨⟨Z568,(R Z4828 u8 8),Z568,Z568⟩,⟨(R u29 Z1506 29),Z5693,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6958,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3540⟩,⟨⟨Z953,(R (R Z4964 u62 62) u126 126),Z953,Z953⟩,⟨(R u103 Z1809 103),Z6088,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2671 124),Z7338,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5217,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),Z6404,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),(R Z7636 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z480,(R Z4740 u8 8),Z480,Z480⟩,⟨Z1413,Z5527,Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6626,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4853 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5738,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z7088 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4992,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6140,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z7495,Z2773,Z2773⟩,Z3857⟩⟩,⟨⟨⟨Z287,(R (R Z4362 u62 62) u126 126),Z287,Z287⟩,⟨(R u84 Z1245 84),Z5264,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2198,Z6452,Z2198,Z2198⟩,⟨(R u124 Z3035 124),Z7704,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z513,(R Z4764 u8 8),Z513,Z513⟩,⟨(R u84 Z1450 84),Z5571,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2359 109),Z6672,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3376⟩,⟨⟨(R Z771 u80 80),(R Z4888 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1618 16),(R (R Z5809 u62 62) u126 126),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7204,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3652⟩,⟨⟨Z1095,Z5020,Z1095,Z1095⟩,⟨(R u98 Z1963 98),(R Z6208 u108 108),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u103 Z2829 103),Z7514,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z3978 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26555 ok26555)
