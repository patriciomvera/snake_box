import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s36327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 1071971070926241872) (lf 57349)) (node (lf 1026919682161262724) (lf 117653516083244) (lf 9445561718239270469668) (lf 1026919682161262724)) (node (lf 119311039013063) (lf 7527091322972686172188) (lf 119311039013063) (lf 119311039013063)) (node (lf 1153045214564942040) (lf 963882476215304256) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3178821) (lf 972858889278226440) (lf 1006739467)) (node (lf 64325255864341) (lf 13423108168) (lf 8707800052675719594040) (lf 64325255864341)) (node (lf 6510223437) (lf 10603724830) (lf 6510223437) (lf 6510223437)) (node (lf 16577847527) (lf 129752774959212) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3211631) (lf 1099005860212703240) (lf 117110136316053)) (node (lf 31339638497305) (lf 6715326495137909162008) (lf 9445840980998586548332) (lf 31339638497305)) (node (lf 103367511432038939215151126) (lf 1135030259721961512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1908945) (lf 1130533258372415502) (lf 1908945) (lf 1908945))) (node (node (lf 101165338640532) (lf 89620667023388) (lf 7231952417295469838350) (lf 101165338640532)) (node (lf 1597507) (lf 7822338305145354944536) (lf 1597507) (lf 1597507)) (node (lf 1827019) (lf 963882476215304238) (lf 1827019) (lf 1827019)) (node (lf 70926889558125) (lf 1130522264866586662) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3326245) (lf 1153059507812696152) (lf 1204363)) (node (lf 57727112241189) (lf 1597486) (lf 9076734923155465437220) (lf 57727112241189)) (node (lf 15772262603) (lf 9298059818845317169180) (lf 15772262603) (lf 15772262603)) (node (lf 1876131) (lf 1144037459110920256) (lf 1876131) (lf 1876131))) (node (node (lf 13758472325) (lf 3490125) (lf 936838887815544840) (lf 13758472325)) (node (lf 9002857885867424759972) (lf 1135019269370642508) (lf 9445624786226239815748) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 4295327784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1925227) (lf 107762541953032) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984211) (lf 3219847) (lf 7231862344203410636812) (lf 47832446984211)) (node (lf 516123) (lf 10200875032) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 12214255660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936101522781798484) (lf 1044920335634071572) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663780156267462668) (lf 86865915248670) (lf 7674674278363839266836) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 139648178307096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820701) (lf 9371765743541136310324) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227967) (lf 1044936279022436408) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 1153059509154873452) (lf 11074117765)) (node (lf 59926403915789) (lf 918834390481076278) (lf 9445561719338782097446) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 123155772080156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047258149) (lf 9372081006510169096264) (lf 7047258149) (lf 7047258149))) (node (node (lf 13959807116) (lf 3359063) (lf 936849882931986440) (lf 13959807116)) (node (lf 93696104730989123407855654) (lf 15033172035) (lf 8707800060372300988486) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 12080021544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980484331) (lf 138005219033096) (lf 16980484331) (lf 16980484331))) (node (node (lf 118208171532435) (lf 878287699444989976) (lf 8707691942095406694412) (lf 118208171532435)) (node (lf 1548349) (lf 954846689523777560) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 1135019264605519916) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298262528114529304756) (lf 1130537656955863062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999903581552459926) (lf 10940039198) (lf 9445840932620074926100) (lf 999903581552459926)) (node (lf 118210990497927) (lf 963856087935942684) (lf 118210990497927) (lf 118210990497927)) (node (lf 794719) (lf 117659824472116) (lf 794719) (lf 794719)) (node (lf 70926889394241) (lf 972885279906660420) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 1044912086343319560) (lf 10134610055)) (node (lf 1466419) (lf 117653516083264) (lf 9445777892120896274470) (lf 1466419)) (node (lf 5436432455) (lf 10603560990) (lf 5436432455) (lf 5436432455)) (node (lf 15369543845) (lf 138552693194836) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3408225) (lf 1044943972181000200) (lf 46732801187861)) (node (lf 135801968320663) (lf 702645107438092312) (lf 8707908152260916215888) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 954873077803057192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040960233) (lf 1130531059214909452) (lf 16040960233) (lf 16040960233))) (node (node (lf 5972893719) (lf 918841536568459288) (lf 9445795892225754628108) (lf 5972893719)) (node (lf 4362592311) (lf 100065759117336) (lf 4362592311) (lf 4362592311)) (node (lf 778333) (lf 12080021550) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1044925283906158628) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 548904) (lf 9076861016248450646038) (lf 303139)) (node (lf 48933166964745) (lf 819740897712652316) (lf 48933166964745) (lf 48933166964745)) (node (lf 1843297) (lf 109963377180726) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1130522267014070342) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 1130537660848177232) (lf 548871)) (node (lf 88858040197222780681601030) (lf 1335340) (lf 8707745998485074772004) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 100066027552796) (lf 128107132035269) (lf 128107132035269)) (node (lf 843877) (lf 1144026463994478656) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3293509) (lf 747680004065902600) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 1135017070347386952) (lf 8560262128882793775160) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 8265060166213724373022) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781927) (lf 85221546491912) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 3482023) (lf 1108015258624950280) (lf 117110136283269)) (node (lf 11511056563710483300376) (lf 7895918115857467949080) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122610110881991) (lf 1144052852273938472) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913395) (lf 1153059502846640142) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605084308) (lf 900827138327379996) (lf 7674737325460087685134) (lf 118759605084308)) (node (lf 680003) (lf 9371864807339775852568) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 1144026463994478638) (lf 2056403) (lf 2056403)) (node (lf 114852675792889672121417788) (lf 1130533259983028262) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 1130537662458789992) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 98966985769012) (lf 8707908128071660404772) (lf 31338833158153)) (node (lf 44535388921925) (lf 8265060165114212745244) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892515) (lf 7822338331533634011208) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3440975) (lf 1098968476816801800) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1008922871206674499) (lf 9002947964452679057476) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 123151745122344) (lf 14430134419) (lf 14430134419)) (node (lf 15906726059) (lf 114359611817992) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546404981246148614) (lf 3441021) (lf 8707601870102859120652) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 83567179038744) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 116553870213164) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101521842143284) (lf 1130534358286712852) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 990878240020267148) (lf 86865915412510) (lf 7305793440084505690132) (lf 990878240020267148)) (node (lf 125908377247941) (lf 6641539521041959993372) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 12080119860) (lf 15101305045) (lf 15101305045)) (node (lf 115457138711704186097745982) (lf 1130534360702631992) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 1153059509289091182) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 1008906378532118582) (lf 8781541983078813581350) (lf 11068532865973856059404)) (node (lf 112713566560397) (lf 139648446742556) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564549) (lf 9371900864724097204300) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3490135) (lf 1071957873766367240) (lf 10134659219)) (node (lf 101717107957927) (lf 1135030264486920288) (lf 8560262136579375169606) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 1008906378532012072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906676941) (lf 738675560435449868) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145159) (lf 89620398538776) (lf 9445615748240659480588) (lf 118209782145159)) (node (lf 8389140541) (lf 1134990677302951960) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 1144030862041055276) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975260727) (lf 1130494776941264932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 4362330141) (lf 1134993975838007326) (lf 7231871356900223533078) (lf 4362330141)) (node (lf 1035937878814244998) (lf 1144000075715117084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523604055) (lf 9371954894725486215220) (lf 8523604055) (lf 8523604055)) (node (lf 17249050849) (lf 1062957274601717828) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 747675606019325960) (lf 13355901063)) (node (lf 12148170899) (lf 524323) (lf 7305793459875714990136) (lf 12148170899)) (node (lf 5436399631) (lf 1144001175226794014) (lf 5436399631) (lf 5436399631)) (node (lf 7047274567) (lf 9371954913417183887446) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371656237060) (lf 3162467) (lf 972891874627551240) (lf 83418980840616371656237060)) (node (lf 9076626847213796245654) (lf 6715317487938654404632) (lf 9076870055333542608976) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 1144024264971190312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1958121) (lf 1107962482402443276) (lf 1958121) (lf 1958121))) (node (node (lf 3825410069) (lf 1008895936929988632) (lf 6789140487533087719438) (lf 3825410069)) (node (lf 4228309039) (lf 918817891968090136) (lf 4228309039) (lf 4228309039)) (node (lf 778323) (lf 1008906378532012078) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 1130534359360454692) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351843) (lf 4496670764) (lf 7969741127546529169444) (lf 1351843)) (node (lf 44535120437257) (lf 954848888547033116) (lf 44535120437257) (lf 44535120437257)) (node (lf 8657838173) (lf 9298077847537477845046) (lf 8657838173) (lf 8657838173)) (node (lf 3260681) (lf 1130533262130511942) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1153059507275825232) (lf 1138821)) (node (lf 127005875298439) (lf 139646432993324) (lf 8707755005684329529380) (lf 127005875298439)) (node (lf 1044949476249747652) (lf 918820090991345692) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 843843) (lf 1135023662652096576) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3260743) (lf 972859988789870600) (lf 1155085)) (node (lf 103916265447573) (lf 963882476215304259) (lf 9076843020541638803512) (lf 103916265447573)) (node (lf 15101206733) (lf 117658348077086) (lf 15101206733) (lf 15101206733)) (node (lf 1621353597059760200) (lf 137998641561608) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230218758660702340) (lf 3162487) (lf 1153056753127964680) (lf 7822230218758660702340)) (node (lf 101717040857240) (lf 83565971046424) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 376876) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1130504671472320532) (lf 16577880275) (lf 16577880275))) (node (node (lf 221203) (lf 963856087936163868) (lf 9076861011850404134926) (lf 221203)) (node (lf 1728707) (lf 9371900836136794882072) (lf 1728707) (lf 1728707)) (node (lf 9224371956932425629850) (lf 1144031961552699438) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 1130537658029604902) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 1071986464089030764) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 963869282075697204) (lf 9003074047650059616292) (lf 10920724715757726105608)) (node (lf 44535388872717) (lf 7896161312436369653788) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990851) (lf 9371864833728054919240) (lf 1990851) (lf 1990851))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 936839987327189000) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1135023662652096579) (lf 9445705851019532632132) (lf 65424767508519)) (node (lf 46734814781461) (lf 123151745138728) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941613) (lf 127553751547912) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 3359103) (lf 7231871351402665394188) (lf 118207768879251)) (node (lf 1564851) (lf 963853888912719896) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 138546787123244) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461525) (lf 1130504671606538262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 918821190502998046) (lf 7674737328758622568468) (lf 1302559)) (node (lf 7822338331541218279556) (lf 86871887822876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 9371846808334429126708) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 891820483057057819) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 1153059509691744372) (lf 1543577607)) (node (lf 34637770711055) (lf 1135007172595253302) (lf 8781587019075087368230) (lf 34637770711055)) (node (lf 130306960629957) (lf 86865713889310) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443580645) (lf 9371954907919625748556) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 3359067) (lf 891820483057057800) (lf 14161207443)) (node (lf 105015777091735) (lf 16912449603) (lf 9076861042636729712710) (lf 105015777091735)) (node (lf 121510599237829) (lf 112155286831144) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523735147) (lf 882790748511567884) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026205551422750854) (lf 83567380381720) (lf 9445624755439914237964) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 7379508360984463310872) (lf 4094009373) (lf 4094009373)) (node (lf 119311307448473) (lf 1135030259721961516) (lf 119311307448473) (lf 119311307448473)) (node (lf 69826975031351) (lf 1130504672546062372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092319) (lf 109955994943523) (lf 7969822184643240591382) (lf 6510092319)) (node (lf 44535120453701) (lf 85766202294300) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523603999) (lf 900819985864589366) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 1130537660042870852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 1152999578522468360) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 138549404860480) (lf 8707746009480191049784) (lf 8929043885775664726162)) (node (lf 7449698319) (lf 98966650126366) (lf 7449698319) (lf 7449698319)) (node (lf 7449927719) (lf 138553498501216) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 3342691) (lf 1098992666072973320) (lf 99516339626131)) (node (lf 35737953558581) (lf 8264843990133075312664) (lf 9003074076237361938520) (lf 35737953558581)) (node (lf 65426915254295) (lf 1135019264605519912) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248919785) (lf 1130494775464869902) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825410057) (lf 13087473688) (lf 8707601871202370748430) (lf 3825410057)) (node (lf 8523341871) (lf 10201071640) (lf 8523341871) (lf 8523341871)) (node (lf 1007699) (lf 116553870213166) (lf 1007699) (lf 1007699)) (node (lf 2056315) (lf 1153059504323035172) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 13086752812) (lf 9445480653445977653284) (lf 29140078370853)) (node (lf 57730333810761) (lf 1134992876326207516) (lf 57730333810761) (lf 57730333810761)) (node (lf 8657838161) (lf 123157516910646) (lf 8657838161) (lf 8657838161)) (node (lf 3162383) (lf 1153030366660919366) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1130534362850115672) (lf 1138823)) (node (lf 1035927981061849222) (lf 116553870237742) (lf 8560226089090658467876) (lf 1035927981061849222)) (node (lf 1663051) (lf 10469507100) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 1135024762163740736) (lf 1892581) (lf 1892581))) (node (node (lf 10537246859) (lf 3375437) (lf 1107967979624251400) (lf 10537246859)) (node (lf 134702591025301) (lf 13691543628) (lf 7674737355146901635140) (lf 134702591025301)) (node (lf 1712329) (lf 9371954882630858309662) (lf 1712329) (lf 1712329)) (node (lf 1621353597059530792) (lf 91269867290632) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 47830836387863) (lf 3309943) (lf 9445399575458545303564) (lf 47830836387863)) (node (lf 516157) (lf 918817891967893528) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 1135006070465789996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 936830094608564244) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269907) (lf 10469531676) (lf 8559964871516177481748) (lf 1269907)) (node (lf 46734412128261) (lf 123155503644696) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389402717) (lf 16912449582) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 1130511270958104632) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 1108015258624950299) (lf 2483200005)) (node (lf 7181033515) (lf 13087703092) (lf 9445804912619148918820) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 9371900838335818137628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069))) (node (node (lf 1171597) (lf 3391829) (lf 1098969576328445960) (lf 1171597)) (node (lf 34638307581975) (lf 14362001475) (lf 9445795923012080205892) (lf 34638307581975)) (node (lf 64327403610133) (lf 900818886352863272) (lf 64327403610133) (lf 64327403610133)) (node (lf 68726792429613) (lf 138004682096648) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615582834823) (lf 3473791) (lf 9076545758776975998988) (lf 100615582834823)) (node (lf 2056371) (lf 1143997876691894296) (lf 2056371) (lf 2056371)) (node (lf 103971162662587912732344344) (lf 13422362668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135041812513980628) (lf 1062934734277804054) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 105014031999119) (lf 963857187447791646) (lf 9076734914359372414996) (lf 105014031999119)) (node (lf 1630279) (lf 819740897712603164) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 9371864822732938641460) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 936856480001851419) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 675616911396012040) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 112161125400640) (lf 8560262118987189125158) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 10603528222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676933) (lf 117661971955796) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801122323) (lf 3490139) (lf 1098986069003108360) (lf 46732801122323)) (node (lf 135802102669463) (lf 17047249022) (lf 8560262142076933308496) (lf 135802102669463)) (node (lf 134704738771093) (lf 524328) (lf 134704738771093) (lf 134704738771093)) (node (lf 13503584176538450182190) (lf 1130517865075179532) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 31337759301653) (lf 900803493190197272) (lf 9076734909961325903884) (lf 31337759301653)) (node (lf 16980091061) (lf 7379517368183718068248) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638552) (lf 1144052852273938476) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13798732086115580952630) (lf 1130512369127571492) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 6510092313) (lf 112163272884264) (lf 9076680872263355498518) (lf 6510092313)) (node (lf 48933703852103) (lf 1008892084880769052) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114587351) (lf 1008906378532094006) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1153029267149291588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 828743699054886920) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 139646432993344) (lf 8781541992974418231352) (lf 29140480991253)) (node (lf 12322920488879407054862) (lf 918821190502973470) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040927463) (lf 16844546056) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3309929) (lf 1062968266563715080) (lf 99516339658901)) (node (lf 35737953558553) (lf 711652306692849688) (lf 9003074085033454960744) (lf 35737953558553)) (node (lf 52232641372183) (lf 1135023662652096552) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 936826796073680910) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 734173611149213724) (lf 7674593210272011567118) (lf 101715094462613)) (node (lf 17114325151) (lf 7896107267041817853976) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 138546787123246) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1130511269750145062) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 112155286855724) (lf 8707691955289546227748) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 7527082315773431414812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141302345474265) (lf 918844280247222336) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326231) (lf 1044949473161969744) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 1130534362313244752) (lf 155653)) (node (lf 1026919682161262724) (lf 123156241842220) (lf 7305793448880598712356) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 7822239228152575868956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214564942032) (lf 1008918473160097856) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885804043) (lf 3195205) (lf 1044916484389896200) (lf 2885804043)) (node (lf 64324987297813) (lf 13422362691) (lf 8781587028970692018232) (lf 64324987297813)) (node (lf 6510223433) (lf 1134993975837982750) (lf 6510223433) (lf 6510223433)) (node (lf 16040911047) (lf 138004682096667) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3285391) (lf 1108013059601661960) (lf 99516339626117)) (node (lf 35737953443865) (lf 711652308303462424) (lf 9445831974898843418734) (lf 35737953443865)) (node (lf 103367511432038939215052822) (lf 1144037459110920232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105553) (lf 1098956382659313678) (lf 2105553) (lf 2105553))) (node (node (lf 118757524684948) (lf 89620667170844) (lf 7305739393590442262542) (lf 118757524684948)) (node (lf 565315) (lf 7896125281440327368728) (lf 565315) (lf 565315)) (node (lf 2056415) (lf 1008918473160097838) (lf 2056415) (lf 2056415)) (node (lf 68727329366109) (lf 1044926383417786406) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1062977065811017832) (lf 1335435)) (node (lf 31338833174537) (lf 138549404860462) (lf 9445669804630327558180) (lf 31338833174537)) (node (lf 13758980235) (lf 9371846795140289593372) (lf 13758980235) (lf 13758980235)) (node (lf 1925351) (lf 16912449600) (lf 1925351) (lf 1925351))) (node (node (lf 13758603405) (lf 3539277) (lf 972867685371379720) (lf 13758603405)) (node (lf 9002857885867424759956) (lf 1144026466477916236) (lf 7969930296323065118788) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 109955994976296) (lf 14430150867) (lf 14430150867)) (node (lf 7449976939) (lf 138001863180296) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3375485) (lf 7305649320498383061004) (lf 47832447049751)) (node (lf 417835) (lf 1143997876691861528) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1144014369366392876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 1130531059751780372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 103914386137229) (lf 107212987269150) (lf 7969822183543728963604) (lf 103914386137229)) (node (lf 117111747322053) (lf 9372080980121890029592) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 918833285130879028) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747998) (lf 1130531062167699512) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 1130537662861443182) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 918834384642531382) (lf 7674728331454972461094) (lf 11068316684945203691532)) (node (lf 100344827939109294114897932) (lf 9298167905236374257692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852630117) (lf 8265096220299510841420) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3408215) (lf 972878680487821320) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 15033983072) (lf 9002947965552190685254) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 100059853537320) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15906726093) (lf 140747891277832) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615985488007) (lf 734173610880778264) (lf 7674728317161321299980) (lf 100615985488007)) (node (lf 4362575925) (lf 963853888912736280) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 1144026463994478636) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041811574325428) (lf 1130538756467507222) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 999903581552459918) (lf 10603749406) (lf 6789140491931134230550) (lf 999903581552459918)) (node (lf 127008023044231) (lf 1008892084880736284) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523620447) (lf 9371909858729212428340) (lf 8523620447) (lf 8523620447)) (node (lf 17249067261) (lf 1130522266879852612) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 1107962482066030600) (lf 11208351879)) (node (lf 3691421747) (lf 123156241842240) (lf 9076861025044543668262) (lf 3691421747)) (node (lf 5436432399) (lf 918821190502826014) (lf 5436432399) (lf 5436432399)) (node (lf 1892455) (lf 139652204838996) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 1062958370958917640) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 702645107706527768) (lf 9445777915210640457808) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 963880277192015912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1958125) (lf 1062934733606715404) (lf 1958125) (lf 1958125))) (node (node (lf 31337759301641) (lf 954846689523949592) (lf 9445840928222028414988) (lf 31337759301641)) (node (lf 4362592303) (lf 9297978751853001097240) (lf 4362592303) (lf 4362592303)) (node (lf 761939) (lf 100059853537326) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 1130531060825522212) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 1597480) (lf 9003083047152732979222) (lf 319523)) (node (lf 57729259986953) (lf 85766202310684) (lf 57729259986953) (lf 57729259986953)) (node (lf 6510338137) (lf 7822338321638029361206) (lf 6510338137) (lf 6510338137)) (node (lf 3178761) (lf 1044943975603830854) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 1107999865461932059) (lf 286739)) (node (lf 88859811084653856798556166) (lf 548908) (lf 9445615761434799013924) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 9297978754052024352796) (lf 128107668906181) (lf 128107668906181)) (node (lf 942181) (lf 963886874261880896) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3342661) (lf 828744798566531080) (lf 11476787339)) (node (lf 101716973740197) (lf 1144024264971190339) (lf 9002983986652628320312) (lf 101716973740197)) (node (lf 14027432137) (lf 112160789856286) (lf 14027432137) (lf 14027432137)) (node (lf 15503777959) (lf 137998104625160) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 3195253) (lf 1153051255569743880) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 86871619387416) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 4295344172) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679251) (lf 1130485979774369812) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 918841536836894748) (lf 9445669792535699652622) (lf 1269787)) (node (lf 1614019) (lf 7896161310237346398232) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 14227767342) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 1071947981182058534) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1130538761970434152) (lf 1089541)) (node (lf 57728185999397) (lf 98960543318068) (lf 9003056033251550101540) (lf 57728185999397)) (node (lf 59928551710789) (lf 112160655638556) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990891) (lf 8265060189303468556360) (lf 1990891) (lf 1990891))) (node (node (lf 25840603750411) (lf 3457359) (lf 1153011673150554120) (lf 25840603750411)) (node (lf 1499191) (lf 1008922877850550356) (lf 9076734940747651481668) (lf 1499191)) (node (lf 8929188018558074372242) (lf 360488) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040943819) (lf 138002668584968) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546408279848181766) (lf 3473789) (lf 8781388846397831544844) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 900803493190008856) (lf 1548459) (lf 1548459)) (node (lf 48934106603545) (lf 117653516058668) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664576213) (lf 1130537656821645332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 990895282651873428) (lf 107212987432990) (lf 7674728321559367811092) (lf 990895282651873428)) (node (lf 117111747289221) (lf 711654507326717980) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 1135006070465888308) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 1130537659237564472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 882795696851353733) (lf 3391797) (lf 1130538762775740532) (lf 882795696851353733)) (node (lf 90673421238057828838834188) (lf 12215148598) (lf 9076689888258703278118) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 9372080982320913285148) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564517) (lf 117661435084876) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3178841) (lf 1098979471933243400) (lf 12013707411)) (node (lf 101717107957911) (lf 1144037461594194016) (lf 9445705852119044259910) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 12214255656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980484301) (lf 747682759690207244) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026205551489900690) (lf 89620398571544) (lf 7674737324360576057356) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 1143997876691910680) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 1008923970718318636) (lf 119311441666201) (lf 119311441666201)) (node (lf 65428660084791) (lf 828752495148040219) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6509813789) (lf 1135014319085289502) (lf 7305658333195195957270) (lf 6509813789)) (node (lf 8486466154191170060422) (lf 85764994334748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376054815) (lf 138550545711156) (lf 6376054815) (lf 6376054815)) (node (lf 141304291885280) (lf 1130533261996294212) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 828740400519954440) (lf 13356032135)) (node (lf 16308936883) (lf 1335360) (lf 7674728341350577111096) (lf 16308936883)) (node (lf 7449747471) (lf 810734798640676894) (lf 7449747471) (lf 7449747471)) (node (lf 7047274535) (lf 138552827412566) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 3195235) (lf 1044949469739221000) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 702645109048705048) (lf 9445804936808404729936) (lf 9076653869361651826838)) (node (lf 1761367) (lf 954875276826345512) (lf 1761367) (lf 1761367)) (node (lf 17248936145) (lf 1130538755796418572) (lf 17248936145) (lf 17248936145))) (node (node (lf 5972893717) (lf 1008913529116033048) (lf 7305649321597894688782) (lf 5972893717)) (node (lf 4228309023) (lf 954846689523925016) (lf 4228309023) (lf 4228309023)) (node (lf 778315) (lf 12214255662) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 1130537657895387172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 98960543219756) (lf 8560036937906308562980) (lf 1368227)) (node (lf 57730333745221) (lf 963856087935991836) (lf 57730333745221) (lf 57730333745221)) (node (lf 70925010280529) (lf 116560447045686) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293449) (lf 1130534361642156102) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1130531064315183192) (lf 1204357)) (node (lf 100066766635142) (lf 10939269166) (lf 9002902910864219226148) (lf 100066766635142)) (node (lf 1044953874296258756) (lf 954848888547180572) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 843811) (lf 1144030862041055296) (lf 843811) (lf 843811))) (node (node (lf 42333143932939) (lf 3293511) (lf 1044917583901540360) (lf 42333143932939)) (node (lf 134702859493557) (lf 1008918477656555596) (lf 9445777902016500924472) (lf 134702859493557)) (node (lf 1712333) (lf 9371909846634584522782) (lf 1712333) (lf 1712333)) (node (lf 1621353597059760168) (lf 137998775795720) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7822230220957683957892) (lf 3211639) (lf 5534689831825006821388) (lf 7822230220957683957892)) (node (lf 101717040857240) (lf 810731499300388888) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116164759) (lf 98960341893164) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 1130511268542185492) (lf 16577880243) (lf 16577880243))) (node (node (lf 221195) (lf 1008895937198424092) (lf 9076897040647423164430) (lf 221195)) (node (lf 1613893) (lf 117657945423896) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 15033172014) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 1130538757541249062) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 1130534364192292972) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 1008905279020490804) (lf 9076861023945032040484) (lf 10920940896786378440740)) (node (lf 59929625501773) (lf 8265096193911231774748) (lf 59929625501773) (lf 59929625501773)) (node (lf 1990819) (lf 116561655005256) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3342673) (lf 972868784883023880) (lf 10671480971)) (node (lf 65424767508503) (lf 1135023667417153620) (lf 8707908145663846449220) (lf 65424767508503)) (node (lf 64327135158293) (lf 376872) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792478797) (lf 138004279394312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87421443301511) (lf 3383707) (lf 7305658327697637818380) (lf 87421443301511)) (node (lf 1564843) (lf 1008889885857513496) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 139646432968748) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664461493) (lf 1130511268676403222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563215) (lf 918841536971112478) (lf 8560181044298291658772) (lf 2080563215)) (node (lf 8412634141899923931268) (lf 9297870667660967264284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353237) (lf 8265060178308352278580) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 891820488761327684) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 1153056753127964699) (lf 2617319431)) (node (lf 61026049777679) (lf 1135007169977540662) (lf 9002947947960004640806) (lf 61026049777679)) (node (lf 130305886822541) (lf 900806791724859422) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241477) (lf 138552156323916) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 936856480001851400) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 16913031292) (lf 9076870049835984470086) (lf 135802505339063)) (node (lf 121510599237781) (lf 116553870213160) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826438324271) (lf 1130511268005314572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 89620398735384) (lf 8560226075896518934540) (lf 1253401)) (node (lf 8389107757) (lf 8264952076524132401176) (lf 8389107757) (lf 8389107757)) (node (lf 123709622395033) (lf 1144037459110920236) (lf 123709622395033) (lf 123709622395033)) (node (lf 13798732086116386390102) (lf 882795697320525860) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4362313753) (lf 109955995164712) (lf 8781478923887937257494) (lf 4362313753)) (node (lf 48933166964805) (lf 918820090991181852) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321431) (lf 918834384642506806) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 1107993268392067099) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 675621309442588680) (lf 9740061028098481635332)) (node (lf 1482805) (lf 138546787147840) (lf 9076680890955053170744) (lf 1482805)) (node (lf 7449665551) (lf 819741997895434270) (lf 7449665551) (lf 7449665551)) (node (lf 7986798663) (lf 139653010145376) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 3178857) (lf 1107999865461932040) (lf 117108525670547)) (node (lf 31339772813353) (lf 85772107743256) (lf 9076861052532334362712) (lf 31339772813353)) (node (lf 47834326425623) (lf 963886874261880872) (lf 47834326425623) (lf 47834326425623)) (node (lf 15906709713) (lf 882783600545136654) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893705) (lf 1134996726496591896) (lf 8781388847497343172622) (lf 5972893705)) (node (lf 8523341855) (lf 1134990677303099416) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608356753915930) (lf 117653516058670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 828753601303609382) (lf 1024123) (lf 1024123))) (node (node (lf 24741763391493) (lf 109955995164716) (lf 7305739405685070168100) (lf 24741763391493)) (node (lf 48933703852041) (lf 1144000075715166236) (lf 48933703852041) (lf 48933703852041)) (node (lf 106390194929471084095537232) (lf 9371954895824997842998) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195157) (lf 1153059506604736582) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1130537661385048152) (lf 1204359)) (node (lf 1035927981061849222) (lf 123156241842222) (lf 8707800041680603316260) (lf 1035927981061849222)) (node (lf 630859) (lf 1134992876326354972) (lf 630859) (lf 630859)) (node (lf 1925349) (lf 1144031961552699456) (lf 1925349) (lf 1925349))) (node (node (lf 13758472331) (lf 3391821) (lf 1153003976569045000) (lf 13758472331)) (node (lf 134702859460757) (lf 13690830915) (lf 7969885260326791331908) (lf 134702859460757)) (node (lf 1843409) (lf 138549069316126) (lf 1843409) (lf 1843409)) (node (lf 1621353596925313064) (lf 137999849668616) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 47832447000599) (lf 3342711) (lf 7674521151578461880332) (lf 47832447000599)) (node (lf 499755) (lf 954846689523728408) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 1144013269854748716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 64329148440629) (lf 1130517865612050452) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269899) (lf 13087506460) (lf 8707538824106122330132) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 9298167903037351002136) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321693) (lf 17046683694) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 1130512370469748792) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 1108015261108060268) (lf 4630683653)) (node (lf 128654337392778) (lf 1144013269854871604) (lf 7674674288259443916838) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 117658213859356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315726437) (lf 9298167929425630068808) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026924173) (lf 3424597) (lf 1153012772662198280) (lf 14026924173)) (node (lf 65425170161703) (lf 14362894422) (lf 9445840959008353992772) (lf 65425170161703)) (node (lf 51132995510293) (lf 954862082686615592) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792233005) (lf 134150821412872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118207768879239) (lf 3506559) (lf 9445480640251838119948) (lf 118207768879239)) (node (lf 1400987) (lf 819738698689396760) (lf 1400987) (lf 1400987)) (node (lf 12691760790363645214744) (lf 954875276826345516) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1135041812513980596) (lf 1130533258909286422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 122608365592727) (lf 1008895937332641822) (lf 9445669795834234535956) (lf 122608365592727)) (node (lf 5839069255) (lf 85766202261532) (lf 5839069255) (lf 5839069255)) (node (lf 16980353181) (lf 116560312827956) (lf 16980353181) (lf 16980353181)) (node (lf 70927023841377) (lf 936856485035114564) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 738667307118723080) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 112155286855744) (lf 9445705834526858215462) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1134993975837786142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676901) (lf 9298122900026426048596) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3539291) (lf 1153029265336860680) (lf 29139004497941)) (node (lf 100617327796375) (lf 1144052854756982908) (lf 8707836094666878156880) (lf 100617327796375)) (node (lf 121510330671253) (lf 138546787123240) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718443) (lf 972862741059141644) (lf 17114718443) (lf 17114718443))) (node (node (lf 48929945346069) (lf 900827138058944536) (lf 9445669791436188024844) (lf 48929945346069)) (node (lf 16980091037) (lf 7527091320773662916632) (lf 16980091037) (lf 16980091037)) (node (lf 977398781112287384) (lf 98960341893166) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140204310421719) (lf 936838892849070116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1297071879068287000) (lf 116561319460904) (lf 8707800033984021921814) (lf 1297071879068287000)) (node (lf 57729796874311) (lf 10469343260) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967038111) (lf 12214337590) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 1153059506470518852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083657170950) (lf 3506497) (lf 882786895388639240) (lf 9740205152083657170950)) (node (lf 64324987412517) (lf 918844288233209928) (lf 9076689898154307928120) (lf 64324987412517)) (node (lf 12322920488879407022094) (lf 954849988058808350) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577798375) (lf 137998775836694) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 3342697) (lf 1153040260453302280) (lf 117108525703317)) (node (lf 31339772715033) (lf 711652306961285144) (lf 9076861061328427384936) (lf 31339772715033)) (node (lf 65426780905495) (lf 1008923970718318632) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941713) (lf 1130517865209397262) (lf 1941713) (lf 1941713))) (node (node (lf 119307280507029) (lf 878288799225069596) (lf 8560036925811680657422) (lf 119307280507029)) (node (lf 8657575999) (lf 109961363914776) (lf 8657575999) (lf 8657575999)) (node (lf 2056413) (lf 139646432968750) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1130512369261789222) (lf 2056435) (lf 2056435))) (node (node (lf 98967120789636) (lf 112163272884268) (lf 8781478931584518651940) (lf 98967120789636)) (node (lf 114912455614661) (lf 98966515908636) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345441489) (lf 954873077803057216) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375389) (lf 1130531063778312272) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 1098992666072973339) (lf 286725)) (node (lf 1368103) (lf 123151745310764) (lf 7674728330355460833316) (lf 1368103)) (node (lf 128107668906183) (lf 7896026204447548293148) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153045214564909264) (lf 13690830912) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9597722763) (lf 3227973) (lf 1062930883167813640) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 13423370312) (lf 9002947957855609290808) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 109961766567966) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911015) (lf 138005084799003) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3309935) (lf 1153049056546455560) (lf 117108525670533)) (node (lf 11511025036863824265240) (lf 7526983234382605828120) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441748167) (lf 16912449576) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153052362330144976) (lf 1130537656418992142) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 972878684850667668) (lf 85766403784732) (lf 8560117990604973473806) (lf 972878684850667668)) (node (lf 581699) (lf 112160387203096) (lf 581699) (lf 581699)) (node (lf 1826971) (lf 13690830894) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658419772) (lf 1130531060959739942) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1130533264412213352) (lf 1597579)) (node (lf 57728185999399) (lf 138546787147822) (lf 8560262117887677497380) (lf 57728185999399)) (node (lf 1053954476615417994) (lf 7822338307344378200092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1990887) (lf 17046683712) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3359055) (lf 1044925280483049480) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 1144026463994478659) (lf 8560226106682844512324) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 112155286667304) (lf 16309199059) (lf 16309199059)) (node (lf 16040960235) (lf 108862053597192) (lf 16040960235) (lf 16040960235))) (node (node (lf 84022336846697872777953286) (lf 3391869) (lf 7674584201973245181964) (lf 84022336846697872777953286)) (node (lf 94905178124558540946620442) (lf 83565971079192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 109955995140140) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781667380) (lf 1062934734143586324) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 121506572181645) (lf 810734798842003486) (lf 8707691946493453205524) (lf 121506572181645)) (node (lf 112713432342661) (lf 711654505716105244) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241755165) (lf 954862082686713908) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747966) (lf 1062950677531951160) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 1130538762373087342) (lf 11074183301)) (node (lf 11068532865973856059428) (lf 954863182198366262) (lf 8707745999584586399782) (lf 11068532865973856059428)) (node (lf 114912724082885) (lf 9371954881531346681884) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693637) (lf 116561923440716) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3424599) (lf 1044936275599491080) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1135030262339436640) (lf 9076734941847163109446) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 900819985864507432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127639757) (lf 140754333728776) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 711652308504789016) (lf 8560172032700990390284) (lf 118208171532423)) (node (lf 4362575917) (lf 1008889885857529880) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764505) (lf 1008922871206674476) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023543) (lf 1153059503383511062) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 7674584207470803320854) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 10469310492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6510338079) (lf 123157382692916) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002337) (lf 1044942876092203076) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3309881) (lf 1152998479010824200) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 123151745310784) (lf 9445795906519405789222) (lf 92487031301390908245950482)) (node (lf 6376005703) (lf 1008893184392413214) (lf 6376005703) (lf 6376005703)) (node (lf 7449944167) (lf 9372081013107238862932) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 1098987168514752520) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 702645107840745496) (lf 9003074071839315427408) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 13422362664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248936169) (lf 1130533258238197772) (lf 17248936169) (lf 17248936169))) (node (node (lf 48929945346057) (lf 954870333587488792) (lf 9002686725987477143566) (lf 48929945346057)) (node (lf 4362592287) (lf 9371765728147973521432) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 918834384642424878) (lf 761931) (lf 761931)) (node (lf 1144050111280365782) (lf 1062939682415673380) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 352291) (lf 138551552344104) (lf 6789149506826970382372) (lf 352291)) (node (lf 48933703852101) (lf 900805692213280796) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338129) (lf 8265060179407863906358) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 1130531063107223622) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 1130538760359821392) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 138549404860460) (lf 7674737337554715590692) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 9371765730346996776988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 827459) (lf 1008922871206674496) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3162439) (lf 891795194289242120) (lf 13624270987)) (node (lf 101716973740181) (lf 954875276826345539) (lf 9076770962947600744504) (lf 101716973740181)) (node (lf 14027432137) (lf 9371864810638310735902) (lf 14027432137) (lf 14027432137)) (node (lf 9076870068535266164902) (lf 137998238859272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822122132367603810436) (lf 3277173) (lf 1153052355081388040) (lf 7822122132367603810436)) (node (lf 101717040857240) (lf 9297870665461944008728) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441649815) (lf 117653515911212) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 1130493676355878932) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 954848888547205148) (lf 9002983963562884136974) (lf 237595)) (node (lf 1630403) (lf 116558433779736) (lf 1630403) (lf 1630403)) (node (lf 2056395) (lf 14362001454) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1130534359494672422) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3457321) (lf 1153049058358591592) (lf 872488965)) (node (lf 57727112224777) (lf 918833285130903604) (lf 9445777891021384646692) (lf 57727112224777)) (node (lf 51132727140421) (lf 9298077833243826683932) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925315) (lf 112163608428616) (lf 1925315) (lf 1925315))) (node (node (lf 2080497675) (lf 3539279) (lf 828753594659684360) (lf 2080497675)) (node (lf 31339772796967) (lf 14227767363) (lf 9445669822222513602628) (lf 31339772796967)) (node (lf 1744981) (lf 4295344168) (lf 1744981) (lf 1744981)) (node (lf 16040943787) (lf 118757658394632) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301523) (lf 3506557) (lf 9076536751577721241612) (lf 87421443301523)) (node (lf 1548443) (lf 918817891967926296) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 123151745286188) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 1130538756333289492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 990895282651873420) (lf 900806791725080606) (lf 8560172037099036901396) (lf 990895282651873420)) (node (lf 125907840311429) (lf 7526983236581629083676) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980386013) (lf 1144013269854847028) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 1130538758749208632) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1153055653616320539) (lf 1105927)) (node (lf 11068532865973856010252) (lf 12214362166) (lf 8560226090190170095654) (lf 11068532865973856010252)) (node (lf 121510062301381) (lf 86864371712030) (lf 121510062301381) (lf 121510062301381)) (node (lf 6778560549) (lf 123158993305676) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3277145) (lf 1107986671322202120) (lf 14161191059)) (node (lf 135802102669491) (lf 1144037459110920259) (lf 8707908146763358076998) (lf 135802102669491)) (node (lf 119311307530389) (lf 1144014369366392872) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135037413930598604) (lf 1130494775330652172) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026202252887867526) (lf 83567380365336) (lf 8560181039900245147660) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 6715425574329711493144) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 14362001452) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975162455) (lf 828752501791981604) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 4362330137) (lf 2953117731) (lf 8707610882799672016918) (lf 4362330137)) (node (lf 1035945575395639430) (lf 810733698323677212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1040479) (lf 139650057355316) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 891803995751956615) (lf 3473723) (lf 1044913185854963720) (lf 891803995751956615)) (node (lf 12282388627) (lf 548928) (lf 7969876246530466807864) (lf 12282388627)) (node (lf 7449698375) (lf 7527082316872943042590) (lf 7449698375) (lf 7449698375)) (node (lf 7986864231) (lf 139652339056726) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190675) (lf 3260771) (lf 1062963868517138440) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 7526974227183351070744) (lf 9445831958406169002064) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 1008918473160097832) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105583) (lf 1153006726154289164) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 10939990040) (lf 7674584203072756809742) (lf 31337759285257)) (node (lf 8523341879) (lf 963853888912883736) (lf 8523341879) (lf 8523341879)) (node (lf 778267) (lf 1144014369366392878) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 1107975676205760539) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1400995) (lf 10939269164) (lf 8707610890496253411364) (lf 1400995)) (node (lf 48933166948361) (lf 1008892084880785436) (lf 48933166948361) (lf 48933166948361)) (node (lf 6510288977) (lf 9371900852629469298742) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 1130537660177088582) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1062968269717995608) (lf 1335429)) (node (lf 126456052375714) (lf 112161125400622) (lf 9445624768634053771300) (lf 126456052375714)) (node (lf 1044953874766045382) (lf 963856087936139292) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 942187) (lf 1008923970718318656) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3342663) (lf 1062931982679457800) (lf 42334217805837)) (node (lf 101716973625493) (lf 1008918473160097859) (lf 9076861034940148318264) (lf 101716973625493)) (node (lf 15101206729) (lf 123155906297886) (lf 15101206729) (lf 15101206729)) (node (lf 13282128667113555558440) (lf 90170355646472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 8559955859918876213260) (lf 7822230220957885309060)) (node (lf 12416630936) (lf 819738698689347608) (lf 12416630936) (lf 12416630936)) (node (lf 122609976533143) (lf 1008905279020367916) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056519836713138) (lf 1130512368053829652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 6789077440436839301140) (lf 1286299)) (node (lf 46734412161093) (lf 9298122867041077215256) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 1135030259721961518) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 1153012774474874918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1099008061853302892) (lf 2483134469)) (node (lf 3154485291) (lf 12080930868) (lf 9445795905419894161444) (lf 3154485291)) (node (lf 59928820162573) (lf 116558702215196) (lf 59928820162573) (lf 59928820162573)) (node (lf 1597603) (lf 9298113886230101524552) (lf 1597603) (lf 1597603))) (node (node (lf 10671480967) (lf 3162451) (lf 1044926379994693640) (lf 10671480967)) (node (lf 30239992635415) (lf 1144030862041055299) (lf 9445777908613570691140) (lf 30239992635415)) (node (lf 64327403610181) (lf 819754091852234792) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792478765) (lf 129752774836232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985504407) (lf 3408255) (lf 7674593209172499939340) (lf 100615985504407)) (node (lf 2056383) (lf 10200907800) (lf 2056383) (lf 2056383)) (node (lf 48933972287513) (lf 918844280247222316) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664330421) (lf 1130522263792844822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4228112399) (lf 954849988058832926) (lf 7969930269934786052116) (lf 4228112399)) (node (lf 8412670170696942895236) (lf 85764994301980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 112162266251316) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099197104318) (lf 891820486613844036) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 1153059509825962102) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 109955995164736) (lf 9076734924254977064998) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 918821190502776862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241445) (lf 139651667968076) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3440987) (lf 972885277557686280) (lf 1220629)) (node (lf 101717107859607) (lf 17046986878) (lf 9445831952908610863174) (lf 101717107859607)) (node (lf 134704738771141) (lf 117653516058664) (lf 134704738771141) (lf 134704738771141)) (node (lf 7449960495) (lf 1130512367516958732) (lf 7449960495) (lf 7449960495))) (node (node (lf 1677910037) (lf 83567380529176) (lf 8707800028486463782924) (lf 1677910037)) (node (lf 8389107741) (lf 98966247473176) (lf 8389107741) (lf 8389107741)) (node (lf 1008925627905638600) (lf 16912449580) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798732086116386258998) (lf 1130511269615927332) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6509797401) (lf 109964249595944) (lf 9002839852772854530070) (lf 6509797401)) (node (lf 57729259987013) (lf 954848888547016732) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114603743) (lf 954863182198341686) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 1130538759554515012) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 738671705165299720) (lf 9740205143286557491204)) (node (lf 31339638579237) (lf 138551552344128) (lf 7674737348549831868472) (lf 31339638579237)) (node (lf 12322920488879407054918) (lf 8264961087021922041886) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7986798631) (lf 9372081019704308629600) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283283) (lf 3211625) (lf 1153035862406725640) (lf 117110136283283)) (node (lf 31339772813337) (lf 9297861658262689251352) (lf 9445831962804215513176) (lf 31339772813337)) (node (lf 65426781003799) (lf 1008922871206674472) (lf 65426781003799) (lf 65426781003799)) (node (lf 1941737) (lf 1130511268139532302) (lf 1941737) (lf 1941737))) (node (node (lf 5973155865) (lf 1134990677303123992) (lf 9002749776382260445198) (lf 5973155865)) (node (lf 12819292319) (lf 1143997876692058136) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 123151745286190) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1130504672680280102) (lf 1040507) (lf 1040507))) (node (node (lf 55528357437477) (lf 109964249595948) (lf 7674674287159932289060) (lf 55528357437477)) (node (lf 57729796874249) (lf 6715425576528734748700) (lf 57729796874249) (lf 57729796874249)) (node (lf 141302345490649) (lf 138550679928886) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162391) (lf 972891879123910736) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1130538760896692312) (lf 1335431)) (node (lf 31338833174565) (lf 123151745310766) (lf 8781587017975575740452) (lf 31338833174565)) (node (lf 876619) (lf 1144000075715313692) (lf 876619) (lf 876619)) (node (lf 1990885) (lf 15033172032) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 3440973) (lf 747687700647411720) (lf 112710479093899)) (node (lf 134702322458773) (lf 13691805772) (lf 8560181070686570725444) (lf 134702322458773)) (node (lf 1728595) (lf 139648580960286) (lf 1728595) (lf 1728595)) (node (lf 15638257865) (lf 101165472088072) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238650327059) (lf 3449251) (lf 6125057699778824273932) (lf 30238650327059)) (node (lf 516147) (lf 963853888912687128) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 918834384642424876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329300565) (lf 972858889278283796) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 9445408587055846572052) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 9371954879332323426328) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 8264961099116549947444) (lf 6241820749) (lf 6241820749)) (node (lf 70927023792239) (lf 1130517868027969592) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 1108015258960576620) (lf 4630814725)) (node (lf 24741897609229) (lf 100066497396790) (lf 8560118003799113007142) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 9298122869240100470812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7852597349) (lf 138551887888456) (lf 7852597349) (lf 7852597349))) (node (node (lf 1712271) (lf 3473749) (lf 882806686598234120) (lf 1712271)) (node (lf 65424633159703) (lf 1135024762163740739) (lf 7969930297422576746566) (lf 65424633159703)) (node (lf 64327672045589) (lf 963869282075574312) (lf 64327672045589) (lf 64327672045589)) (node (lf 13429788191944845590604) (lf 138005084798984) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 118209782161559) (lf 3539327) (lf 7231952416195958210572) (lf 118209782161559)) (node (lf 2056347) (lf 83567179055128) (lf 2056347) (lf 2056347)) (node (lf 12691792317210438467608) (lf 1008918473160097836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1135041812513849524) (lf 1130534358420930582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 855771350710796430) (lf 1008893184392585246) (lf 9076861015148939018260) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 918820090991149084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826911) (lf 9371900851529957670964) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 1130517868833275972) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 891789696731021320) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 112163272884288) (lf 8707908129171172032550) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 86865713922078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547845) (lf 123159530176596) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 3318163) (lf 936857579513495560) (lf 46731190542357)) (node (lf 135801968418967) (lf 1144052852273938499) (lf 9002983999846767853648) (lf 135801968418967)) (node (lf 134704470204565) (lf 139646432968744) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718439) (lf 1130522263121756172) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910025) (lf 918823944382414872) (lf 8707908114877520871436) (lf 1677910025)) (node (lf 138551150149788) (lf 7896026202248525037592) (lf 138551150149788) (lf 138551150149788)) (node (lf 1008925627905540248) (lf 900818886352863278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310421687) (lf 1130517866685792292) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1297089471254331416) (lf 123156241842216) (lf 9002947939163911618582) (lf 1297089471254331416)) (node (lf 44535120453641) (lf 1134992876326191132) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587295) (lf 1144014369366474806) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 936857584546742342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083657170948) (lf 3522881) (lf 891794094777597960) (lf 9740205152083657170948)) (node (lf 31339638464533) (lf 963880282359513160) (lf 7969930289725995352120) (lf 31339638464533)) (node (lf 1712209) (lf 963857187447767070) (lf 1712209) (lf 1712209)) (node (lf 15638257863) (lf 137999849668635) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3195245) (lf 1062977062656868360) (lf 99516071190661)) (node (lf 35737953542185) (lf 711652307095502872) (lf 9076870070726705397868) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 14362001448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248886993) (lf 1130531059349127182) (lf 17248886993) (lf 17248886993))) (node (node (lf 119309428007063) (lf 107212853018652) (lf 8781397854696597929998) (lf 119309428007063)) (node (lf 8657575993) (lf 9298059816646293913624) (lf 8657575993) (lf 8657575993)) (node (lf 1810587) (lf 13422362670) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 936839992360697894) (lf 2056427) (lf 2056427))) (node (node (lf 125356406513826) (lf 116553870237740) (lf 9002839860469435924516) (lf 125356406513826)) (node (lf 119310502125765) (lf 9371756723147742019612) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005191888) (lf 13422362688) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391773) (lf 1062963871671484496) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 1098992666543030352) (lf 548869)) (node (lf 30239724216359) (lf 123158389325868) (lf 8560172045895129923620) (lf 30239724216359)) (node (lf 119311039013061) (lf 8264961085922410414108) (lf 119311039013061) (lf 119311039013061)) (node (lf 1153045214430691536) (lf 1135019264605519936) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11476770955) (lf 3260741) (lf 1153002877057400840) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 1135017065582231619) (lf 9076734934150581715000) (lf 93091568025198314593337364)) (node (lf 1513262256791060552) (lf 7822338308443889827870) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577781959) (lf 140754333728795) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3342703) (lf 1099008059235991560) (lf 117110136348821)) (node (lf 11511056563710617518104) (lf 7822131139562495524888) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 119311441748119) (lf 17046683688) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 1130538755930636302) (lf 1990771) (lf 1990771))) (node (node (lf 118759605084310) (lf 107212853215260) (lf 7674728318260832927758) (lf 118759605084310)) (node (lf 614467) (lf 9298077831044803428376) (lf 614467) (lf 614467)) (node (lf 1728715) (lf 1135019264605519918) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672658288700) (lf 1062940781927301158) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1130534363923857512) (lf 1597587)) (node (lf 57727112241161) (lf 139648916504622) (lf 9445705833427346587684) (lf 57727112241161)) (node (lf 1679437) (lf 7896125283639350624284) (lf 1679437) (lf 1679437)) (node (lf 1892547) (lf 1144052852273938496) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 3408207) (lf 1062939679260966920) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 963886874261880899) (lf 8707800059272789360708) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 116553870049320) (lf 14295916691) (lf 14295916691)) (node (lf 15906726091) (lf 138001997414408) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 8560027917512914272268) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 819738698689380376) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 112155286831148) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 1130533258775068692) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 89620801388574) (lf 9002839851673342902292) (lf 846763051944411276)) (node (lf 117111478853765) (lf 711654505984540700) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369885) (lf 1008905279020466228) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1130533261190987832) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 1153052356893474926) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 1008906383028650038) (lf 8707755006783841157158) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 138548935098396) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693605) (lf 9298113888429124780108) (lf 7315693605) (lf 7315693605))) (node (node (lf 5570224147) (lf 3473751) (lf 1062950674377408520) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 1135030259721961539) (lf 9445669823322025230406) (lf 93696104730989123407757334)) (node (lf 102762974708232082422267924) (lf 963870381587218472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980484325) (lf 1130484879725854732) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782210711) (lf 878288798956634136) (lf 8707745985290935238668) (lf 118209782210711)) (node (lf 4362575901) (lf 10200924184) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509769) (lf 14227767340) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260759) (lf 747687708499165220) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 2080612377) (lf 1134996726899245086) (lf 9002749780780306956310) (lf 2080612377)) (node (lf 963880284776317062) (lf 1134992876326158364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 778327) (lf 9298167918430513791028) (lf 778327) (lf 778327)) (node (lf 17249067233) (lf 1130531062973005892) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 738668406630367240) (lf 11208417415)) (node (lf 12282405043) (lf 123158389325888) (lf 9445804913718660546598) (lf 12282405043)) (node (lf 7449747527) (lf 10603577374) (lf 7449747527) (lf 7449747527)) (node (lf 7986815079) (lf 123159664394326) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840614172431630340) (lf 3539297) (lf 1153030364848504840) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 6641530511643681980440) (lf 9076861048134287851600) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1135017065582231592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040927441) (lf 1130537656284774412) (lf 16040927441) (lf 16040927441))) (node (node (lf 1677893641) (lf 963877532842246168) (lf 6125057700878335901710) (lf 1677893641)) (node (lf 8523358271) (lf 900803493190172696) (lf 8523358271) (lf 8523358271)) (node (lf 761883) (lf 963870381587218478) (lf 761883) (lf 761883)) (node (lf 1144050111280365750) (lf 1130533259848810532) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 417827) (lf 10939121708) (lf 7674593222366639472676) (lf 417827)) (node (lf 57729796874309) (lf 918820090991198236) (lf 57729796874309) (lf 57729796874309)) (node (lf 8657838175) (lf 112162400469046) (lf 8657838175) (lf 8657838175)) (node (lf 3227913) (lf 1062958374113345606) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1153035864219058256) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 139648916504620) (lf 8560181053094384680996) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 900805692213428252) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 942183) (lf 14227767360) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 936831191234035720) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 954875284275494988) (lf 8707908139066776682552) (lf 103916265447589)) (node (lf 15101206733) (lf 116558836432926) (lf 15101206733) (lf 15101206733)) (node (lf 1908841) (lf 85222083428360) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309074) (lf 3309941) (lf 1108019656671526920) (lf 7822230220957885309074)) (node (lf 12416630964) (lf 9371657641756916432920) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415255) (lf 123151745138732) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 1130494775867523092) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 954870333855924252) (lf 9003056021156922195982) (lf 253979)) (node (lf 1663171) (lf 9298113859841822457880) (lf 1663171) (lf 1663171)) (node (lf 1663131) (lf 1135024762163740718) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 1098969578946330662) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1153059508886437992) (lf 1409359877)) (node (lf 57728185999369) (lf 954870335466537012) (lf 8781713118765142343716) (lf 57728185999369)) (node (lf 59928820162629) (lf 9371864809538799108124) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925283) (lf 9298077857433082495048) (lf 1925283) (lf 1925283))) (node (node (lf 3154370575) (lf 3178833) (lf 891803990382395400) (lf 3154370575)) (node (lf 31339772698647) (lf 14228676692) (lf 8560262135479863541828) (lf 31339772698647)) (node (lf 64327135158341) (lf 109955994992680) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224444023324234301610) (lf 138003205521416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834835) (lf 3539325) (lf 9445471633052583362572) (lf 100615582834835)) (node (lf 2056381) (lf 954846689523761176) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 524332) (lf 53332287348761) (lf 53332287348761)) (node (lf 134706483601589) (lf 1153059503249293332) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 9445615752638705991700) (lf 8117414155484147122316)) (node (lf 8412670172896167502018) (lf 8264852999531353325596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 109963242962996) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106334) (lf 1153059505665212472) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1153055653616377972) (lf 1006706695)) (node (lf 25841409253391) (lf 13087719478) (lf 8707800042780114944038) (lf 25841409253391)) (node (lf 114912724033677) (lf 86864505929758) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709733) (lf 9298167931624653324364) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3342681) (lf 1153022668266995720) (lf 12013723795)) (node (lf 105015777091751) (lf 16912769148) (lf 9445777909713082318918) (lf 105015777091751)) (node (lf 117112149942421) (lf 109955995140136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1957999) (lf 1130504670935449612) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900678) (lf 107212584615960) (lf 8707754992490189996044) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 810731500105793560) (lf 8389107765) (lf 8389107765)) (node (lf 123709622493337) (lf 15033172012) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826975162423) (lf 828752499644497956) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6509813785) (lf 13086588968) (lf 7674674279463350894614) (lf 6509813785)) (node (lf 1646665) (lf 819740897712635932) (lf 1646665) (lf 1646665)) (node (lf 778271) (lf 9372080995515052818484) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 1098986069003108379) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209159) (lf 3506491) (lf 1098956382188716040) (lf 40133852209159)) (node (lf 16308953267) (lf 1597504) (lf 8560172056890246201400) (lf 16308953267)) (node (lf 5033746447) (lf 8264952079822667284510) (lf 5033746447) (lf 5033746447)) (node (lf 7449927751) (lf 9372081014206750490710) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 3309923) (lf 1071971067906097160) (lf 117108257235091)) (node (lf 1515577) (lf 7895909108658213191704) (lf 9445840965605423759440) (lf 1515577)) (node (lf 48934106488855) (lf 13690830888) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958097) (lf 1153059502712422412) (lf 1958097) (lf 1958097))) (node (node (lf 48929945329673) (lf 10201096216) (lf 8560027918612425900046) (lf 48929945329673)) (node (lf 4228243487) (lf 1008889885857677336) (lf 4228243487) (lf 4228243487)) (node (lf 680011) (lf 112155286831150) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 1130538757407031332) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 4496818220) (lf 9002758795676143108132) (lf 1466531)) (node (lf 57729259970569) (lf 10469359644) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657838169) (lf 117659958689846) (lf 8657838169) (lf 8657838169)) (node (lf 3195149) (lf 1130538759688732742) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1130533263338471512) (lf 1597573)) (node (lf 126455045701766) (lf 112155286855726) (lf 7969930278730879074340) (lf 126455045701766)) (node (lf 1044953874766045380) (lf 1008892084880932892) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 106994141370981130044981282) (lf 14362001472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887797112474035109892) (lf 3424585) (lf 1071939182068416520) (lf 9887797112474035109892)) (node (lf 134702591025317) (lf 1008918479804039244) (lf 9445840952411284226104) (lf 134702591025317)) (node (lf 15101206729) (lf 9298167906335885885470) (lf 15101206729) (lf 15101206729)) (node (lf 13282128667113555558440) (lf 137999715434504) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1237015) (lf 3277175) (lf 9076464693983683182604) (lf 1237015)) (node (lf 12416614552) (lf 83567179005976) (lf 12416614552) (lf 12416614552)) (node (lf 135804116066455) (lf 12080021548) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 936833944576983060) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 10940022812) (lf 7969669061156398088212) (lf 1302683)) (node (lf 55531042086981) (lf 9371909843336049639448) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321741) (lf 1144037459110920238) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 1153059504457252902) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 1130537662727225452) (lf 4630618117)) (node (lf 3154468875) (lf 12080144436) (lf 9003083054849314373668) (lf 3154468875)) (node (lf 59928551661581) (lf 9298113862040845713436) (lf 59928551661581) (lf 59928551661581)) (node (lf 8929278100447367282850) (lf 117661166649416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86871016292486) (lf 3375445) (lf 1062940778772611080) (lf 86871016292486)) (node (lf 65424633258023) (lf 14362632278) (lf 9076861041537218084932) (lf 65424633258023)) (node (lf 48933972254741) (lf 98960341893160) (lf 48933972254741) (lf 48933972254741)) (node (lf 59930564993069) (lf 138004547862536) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118208171548823) (lf 3441023) (lf 8707610877302113878028) (lf 118208171548823)) (node (lf 1466523) (lf 1134990677302935576) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 1008916274136809516) (lf 53332287234073) (lf 53332287234073)) (node (lf 134705544077493) (lf 1130531059885998102) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86441664369572064459407374) (lf 954870333990141982) (lf 8560226080294565445652) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 810733698323644444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353229) (lf 9298077846437966217268) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 1130512371275055172) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 666609712007053320) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 109964249595968) (lf 9445669805729839185958) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 1008893184392364062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443613413) (lf 9372081008709192351820) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944596496403) (lf 3473755) (lf 1044942872669356040) (lf 15944596496403)) (node (lf 135802102669479) (lf 17046683715) (lf 9445840960107865620550) (lf 135802102669479)) (node (lf 119311307415701) (lf 123151745286184) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735087) (lf 936833944040112140) (lf 8523735087) (lf 8523735087))) (node (node (lf 13745439023113) (lf 107212584779800) (lf 9002947933666353479692) (lf 13745439023113)) (node (lf 12685058205) (lf 9371756720948718764056) (lf 12685058205) (lf 12685058205)) (node (lf 8265118743802991411352) (lf 17046683692) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13798700558169410289718) (lf 891802896575283236) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6510092317) (lf 112155286634531) (lf 7674728322658879438870) (lf 6510092317)) (node (lf 40136939708425) (lf 963856087935975452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321375) (lf 963870381587300406) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 1153029265336860699) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 747678904554258440) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 139648916504640) (lf 8560181064089500958776) (lf 31339638579221)) (node (lf 12322848423588385046542) (lf 100066161770526) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 6912794663) (lf 139654889193596) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3260777) (lf 1044953867785797640) (lf 86321931657349)) (node (lf 35737953558569) (lf 9371648634557661675544) (lf 9445840970003470270552) (lf 35737953558569)) (node (lf 65427317907527) (lf 14227767336) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248919761) (lf 1130512367651176462) (lf 17248919761) (lf 17248919761))) (node (node (lf 48932092846089) (lf 1135014318682636312) (lf 9445471634152094990350) (lf 48932092846089)) (node (lf 17114325175) (lf 7822320290746845429784) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 524334) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 882796796832153638) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 112161125400620) (lf 8560118002699601379364) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 810733699129049116) (lf 57730333745161) (lf 57730333745161)) (node (lf 123709890961617) (lf 139650191573046) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 1130522267685158992) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1153040262265569368) (lf 1597575)) (node (lf 22542605918217) (lf 548910) (lf 9002947946860493013028) (lf 22542605918217)) (node (lf 614411) (lf 109961632350236) (lf 614411) (lf 614411)) (node (lf 1876163) (lf 1135030259721961536) (lf 1876163) (lf 1876163))) (node (node (lf 10537246853) (lf 3457357) (lf 828752495148040200) (lf 10537246853)) (node (lf 6936804533563976614036) (lf 1135019264605519939) (lf 9002902928456405270596) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 98959536521256) (lf 5839167571) (lf 5839167571)) (node (lf 128108541542600) (lf 138001057775624) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47830836371475) (lf 3187075) (lf 6789140486433576091660) (lf 47830836371475)) (node (lf 516139) (lf 1008889885857480728) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 954863182198259756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329169461) (lf 1130522263658627092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 89620801224734) (lf 7674584206371291693076) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 138548666662936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369941) (lf 100067638165556) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227999) (lf 1130522266074546232) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 1130538762238869612) (lf 10000375941)) (node (lf 33538124849165) (lf 900819991971561526) (lf 8707691956389057855526) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 9371909845535072895004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047258181) (lf 139651399532616) (lf 7047258181) (lf 7047258181))) (node (node (lf 1712269) (lf 3539285) (lf 891813885987192840) (lf 1712269)) (node (lf 93694038668630720082395158) (lf 15033720928) (lf 8560226107782356140102) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1008905279020367912) (lf 64327135043605) (lf 64327135043605)) (node (lf 13429720636300764741676) (lf 135247849283592) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 734172511369134104) (lf 7674674273965792755724) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 918817891967942680) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691792317210304249880) (lf 13690830892) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1103514964915290292) (lf 1098960780705824790) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 9445795896623801139220) (lf 999886538786652302)) (node (lf 127008023060679) (lf 954848888546983964) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338135) (lf 8265105214304626065460) (lf 6510338135) (lf 6510338135)) (node (lf 70927023611969) (lf 972885277557686299) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 936825693675814920) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 116553870237760) (lf 9003056034351061729318) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1008893184392396830) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547813) (lf 9371954912317672259668) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 3375457) (lf 972886377069330440) (lf 46732801155093)) (node (lf 105015642742935) (lf 5829873772398985314328) (lf 9076770976141740277840) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 918844280247222312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654017663206) (lf 1044920335097200652) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3825410071) (lf 918817891968114712) (lf 9076861010750892507148) (lf 3825410071)) (node (lf 1564735) (lf 8264961083723387158552) (lf 1564735) (lf 1564735)) (node (lf 1008925627771322520) (lf 1008905279020367918) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140204310323415) (lf 1130522264732368932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1297089473536032792) (lf 1335336) (lf 9002983967960930648086) (lf 1297089473536032792)) (node (lf 57730333745223) (lf 1144000075715149852) (lf 57730333745223) (lf 57730333745223)) (node (lf 1144037465621446814) (lf 7896107283534492270646) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3514795) (lf 1130517868967493702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3547567) (lf 936830091722391560) (lf 1138699)) (node (lf 64325255864357) (lf 13422362659) (lf 8560226100085774745656) (lf 64325255864357)) (node (lf 5436448841) (lf 1008893184392560670) (lf 5436448841) (lf 5436448841)) (node (lf 15638257831) (lf 138003205521435) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3244397) (lf 1071984262045827080) (lf 117108257235077)) (node (lf 35737953542169) (lf 6641539518842936737816) (lf 9076897092324469669996) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 15033172008) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105577) (lf 1062934733740933134) (lf 2105577) (lf 2105577))) (node (node (lf 119309428007061) (lf 107212853051420) (lf 9445480641351349747726) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 9371846792941266337816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827027) (lf 954875276826345518) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1130517866820010022) (lf 2072701) (lf 2072701))) (node (node (lf 125355399856260) (lf 116561319460908) (lf 9076626836764408348708) (lf 125355399856260)) (node (lf 128106595147973) (lf 819740898383806492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 954875276826345536) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 1130533262801600592) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b490e92210d021dbc31586de81a3032426b8111051a4f1c0d181a5003a00641c58f5d1eb6028c1db861d0c3603440dd823b067d06ee00c8f5d1eb606eca03546991ba23e2a33c17300f5519631587388a430e0c32484b50741147e28f857f0a414dbe035936ea8c7128c28e54618e1a197431b545f896e0e82991c38b264551760288129000601e2a2dc2bd288d51661e783fd0d2e18fc9025457806200b48925443870a0ef409394431121515633984fb0779514ea12805528a323e4a27c07905d723743f542e985d20cc4175405780ae06cc093544d8ca21a7a9e6c1e12799511e0f19446a8974fac34c54498a1a0f2aa23c66b00b60832a22c38d0789510e48187f6855301941e442a585520ca415254418b5250fe2e985fea6ab01ac9aa543d826e176c28e543b81f616d427154398a160f12a1bc6170ea623ac49089129b5750d46d583531a2550d61a48343068a3462684d4350f821efc68454359a021ef4681414f8af615d41bb87b28297053c00d814aa8670bf4a17543183d201040fd542f96aa0c0c6d447438b5215342ff473d8e86187439e409d80420274996542d8b5a1254a15c7c90c0550a61249427925620d64848834907321fc41c54258cd21a5aa11c23504b5080e3308202a843133c2c8492584b62494493883ca83f1c3439d541d8e1a506e32e873aa8330cb419385d703850b4e16982cd067d505e1ba821a96032c0c57f82f116014c7612d8775263946860ba816b2341505643988fa83ef078401a824103ed504e0648110a8231de43bb87ca8edb1c3439f47698ed218943b653dd864a4f744915339832e4ce42c8540981e65022303c38b0b5216ac1db46058c0e15d4302540f927a21c6192887f10e15036161893710b3247442c540b871619741db85b509ba4c1aa04c5b5260d501e2128590a80b1d9c3b282e10a3506b60ca81aca807175c2ff5401894a1c52485c92112154ffe158820ca7fb007431b53fb87160ecc0088424a7f30e1402f83bc903b2074486c90312194fde1538316a7eb011c08653f383c6057415e807327e30834283d3210fc50346068850709554fbe03b881990324fb649087e4a7d74c8447953e9911a247c3f153e787ea0f6c75353e59f5609f479553e389824f8649488bb923a22ea9efc6370ef61c442c853dd9266219a9edc36306fd1e161a48784a7b30e0c1cf53d7923e22329eac2b119894f4e0f081f68f0b1dcc3c2519582ce05740b89194a79f1dec9e753d1870618fc1f3839ea79f1c3c2c853cd84fa190401c81f8a79718fc1f5869690bf0c14411891f10bd4f2639a8794a78f032408653c58836165c21d53c38bba0de43da532586ea4c929e0c5b10746115a9dfc7790bb21d8c3d953bd8e621cac31b456586a61aec3c4444391c6239443d41c1832e070221ec43d0aca110a9ddc5950a6217ca3cbc5b70f2d04563bb87950f2e1c3432b8636821f043c0098114a773011c1d847d3801a1f4c3e853b78d5610929d9c06927654ed649888dea7670e3428b868707994ec632983aea75f19040fb53ad83d64eb25bbc38d16ed4eb616a8218a7570ddc9a553a989b215629d3c50b07954e960f5867f042d4e8e1709380a743199434c539f8eae182c34b426f84de0cfa9cec5b108b54e6e13382e4a733011c0885397808e13740884861a70621829cac91f11e54e4e3ce8ba0a72303240a647b78ef21eda431c90310c54dee1c6937aa71f0e2c0f4804900514e362518590a7170ffc9bb44518cb211441db490f92421fca3ebc7d7121d4e269c188f4a70f198402483b2a70b23744445383924220629c0c70d0ed54dfe1398310a6fb0bc4589537b8a1a10041e3537988064dde33e937296ef143420083ca904312dc5bb47d98fb22082047c19b011d233648188cca6eb0e341e35373871a0f229b7c38d26dd4c6e010815091574c6c45553718ef2086c34286890f6d4dbe34583c8a6db1a2410c536b83d6086a9b4c4890bfd2296452893311bd4d9e08280f3005103fe07780ff005106ae2da81aaa6cb16c42705363871a0f329b0c38d0d160f329afc933114923fe48a88fea6bb16b42d78c2ca6b71c3439c48538b56115a3f0c7e110a54d663bb8796a6af248444153558d160862460c93311811f763ee88aa9063249c4185353918224cc49148c991ca23223edc7db11894d4646488e510b94d160ca9344a69f222446e881ea69b04dc0c353458b764d129a5c7790f614d2634b93479106248447a534586b606b29a1c84d123a24a29a0c6190ecd4cfe4988922a67b07b40f7833ea6530d8499447fd924e1ff299dd33106fd4ce606881c0a66f21dc425c92710954cd61c783910b214cce24f850098430d241a38c20a6634c4443b532f86ae03e4983532d835a06a41ab8110a657096c19182c2a653098c161532782020622992c197026a0702991c65d07694c8648f8822a63f24f4474c37f10fb1f8443e48458fc221123e7c7cf11d2185a98ed3170f514c6e4848938a633096c98bc93910832424420483b926620ea98ac0c900514c4e0cb81c2a623249c49248079266201a987c93b101f23944074931926624c2986c931126621d23efc7df10054c2e315861b06b616ec98381ab0f3203e439f41ab832a03ec0d553098c56188c0cb81c1026e04d43b55307832a06aa982c42108a90cee357833b0b21) (ReplayFast.packedGroup 6 0x23ac3f1861700ea1c24019802f243e48148cf84dd05321cfa3a5d2210cee078c02a8385290201d43f287ed124221cc4758883112a185c1de94550e961d1c27591c502fa2d845d094850f8e4eaa03fd21b00fe485c0b9947f23ce19dc02a9393244251d4276889311ba241448c86ff0dd2488c90e86a30f3a1d5410386d8a72751fc8f386770f62078c02a939300ea515c374921d08e6524a9c9c3850fca1fb4490887311d62254383947b07791ec60b982ab00aa0b448e282d9244251d4446891f0fc601d4017919f02f21bfc3749223243a4eac9c942d180aa0e1427783bd111a224448f89030fc61fdca47407fa43601fc0a98315243601fca40947f23ce19dc0f18055070a5244910949f0ca61944902921f0e120b4444488dd11de1ec2168d221243e1c2415591e70cee078c1c2921b073e10dc89282d10c2e23ac490949929410b46168921aa9431ba490e549fa43651fc8f3807f29224884155867703c601541c2869f0dfe1ba4205922327564874902879d293e222444188dd124223bca4c8707224a10dc56c8ad51caa18dc2108458a93f486c374921d0d4651fc8f3807f2922488434f840b240a0aaca40867703c601541c2839f074210dc25691252932248447586170e1251e490f8299293b059c8cf54998cee078c412820f04a6524e05c916ca9230b640ae91c480ff5204a3f91e70cee078c02a838500ea1f943f687e30fce2484439891f122a23ac44187d1112a1fd440a83bd09d601fc383876b244251548e2947782fa0c52383c7070f63185c168c6e928ed01fe0f182ab00fe47140be82d905a248847ae86ff0dd2488c3d89393243901fe275807f0186031408f919f02fe521ca42855b0bc2102c902839f086e449401f810d033a0772a3fc055070a07ac33f93ad0432471415582d72442515427d888d1122247c48187e30fee51fc90b8165291f01d40018128a8ff0154a40815d00e94ffe111947e80fb078c029807b8cea4ffa000c07b000201f2a41c2d704314e461c18033074121960bc9390860f486437a83068f1b0e2ca4146a18e1a1e3439c44498ed60b848e24307a432486c350948d242e524c8f38053060e47d422487e51242220c432937707fe48141c1803307420e7c29084b70eb212b421b921f233e48848928299057a00fc8e2817928251d661c18758889319f41c68f5d1eb601ec03b816502de00ac0199457238a467c90283ff0ca60ed41d983cb0946136c22485150b21219602981e30fca1fac49088dd110620a410686110cea48849bb83ff240a1d6601983a10a4212dca48921f0532467a183c759291a485c029817700f61f9449088830fd623744148865060e4714a4782b12442145ca4e548f82ee014c0f1820d149a0c146f0867504e60ffc910949124090c1ea46921700a605dc03d87e51242220c3f588dd0fc6247c3fa88650fda21cc46782af060d1d66a46921700a605dc03d87e51242220c3f588dd105221940f1867d05561d641068305238a184433a827324425264a48948ea927523490b867d03d6524c8fa93ad238a0864028816505560b5c03d92210fda1f8c2788873123e233c3fa812b0a7a074466c5493a43607aca499354a93b19f41c683cb0ed60ffc3869205292a487aa49d48d242e07ac33e838d05561d648e282db05be524c902949b87fe0f22a49c1770066524c03e93eda7da220aa4cc38d0796525e09e8b7aa92705dc7ae8f5b070600cc1d0839f096e01f42568437233e1fac89280c911ba00fc4328029060a021c139833f0346044a3acc2ab291a485c0bb805100f61f943f687eb0fc6248443988dd123e220c46788650fea0c1e183830504e6524a3aac7590c1e1d52a4ac0330a41524e028921702ee0bbca4992050706524491084f10a7a07440955493822e0ffc0c38b7aa92300cc1d08521095a487c328876ca91f0ffc902548d8cfa0e3420283c8a8f31c1c384921f0ca21cfa350d21b243248343509478a90b15642ae84ad08165212a41c0472905522e0f186770419522633f93aca90f12b426b948587424812350c6a128ff4e948f3407f824a00340d8807f015a02dc8b646a180aa520403b87eb11ba20a43f68873112a0e140f1867728fe4884a2a820d238a0aac15886a102fa47d2a40c02b006600bca4246a1a44219dc0f183851eba1f943f687eb124221cc46e88eb112a20a41de820d09d61d2c0a586170d421a8c90e86790dbe1b941bc85dd0f6551fe02a9481238a51fc03d807702ae00ac0199485a33e481426b838b0ca6520e20583b4a7e3078c0b182af27e201eaa40c0550a1e52040be82d9029a03248cf802f28fe01daa40c67703c601548fa948105560834411891f0fc605c403d5481a3ea143ca40815302da0534064919ea903015403d947f8cf619dc0f183850fca1fb43f5892110e6237437488eb112a20a490e947d0d461c1c30b547d870a078c33b820d077a0aaca3dc4eb0ed551e690b86ff244618142f78cfea8cf483490b8055244251d4446891f0fc6519aa3bc6a3243951d61c2867309da0ef2a39c37928e317740e0546f801e007c32e946d89aa0ed2a35c89328d351a434854078b0211520e1c63b0d2d06ee33b83e1070a45b47ad81c302e617740dd428d80ce479c034920d0cee42841f0838500c245b40a2804d06f205cc0ddc07b0fda21cc44a83bd08e6)) (q (ReplayFast.packedGroup 6 0xe3403f83cf0792479a36cc4dd07690f2603583c8801719b435187571226246c490887311d61fe430b800b02510a4e85086d9009a483403f83cf24320f841eb9217240a51bc309921f233e1eb433f867b23ce4884441829323e9220e0b682810fe1217e49088fc8feb192425f87268fe3088c158885f00f51b66906807f0db21fd403f8293240a0f5c8504753923e1fc2149d21900fe0f3c374921d0dea486c351866f0dfe488c1c28f5d0716194c34f86250cfe19ec3a991e72442487c0f1879d0526190c1dd943690cf008405b46d9a41a01fc36c87f5a42e0f8485046d9a142483403f921907ae481430986d88fa313542ad46138ca6184a36cd20d0db2479c90c91f50446520402f919f02da1eb433d92210f1a01ea3d6d20d243201fc1eb92050ca60f3c34f478d9046247c3f180728eb31f1c2ea86028db34e9490c461389ae1e3229fc93310ce0c92072c7f712061fa203fd21900fe039429f806522da428403491c500d6479c33e804d003e184c90b8905240a1eb41e086d924420af427886ff0dd2488c90e879d1bde4eac73646d987061bd490d86450eb22224441892111ba209448088ef0db11eb67ae869f289a193c37f921f2436488c3c084b51c7a38cc2d987908c2719f420286ff0dd2488c90e943924420af43ce8de1275638fa29fc06900d6428402691e723ea4714168867129410b4611193f081cb486403f80e500c21f42072d0a1238a057407241278cee0e143f687eb10e6237444a8829077a046ca4540e58c2647148f3804d01ca483433b8385242e13bc1de888d123e232c3fa40e5a1425204309806d238a0b4490691e70cee0e14026800f00363d6c03a87e50fda248443988830fe62254a2a83bd244213ac072919f024e04342ac85af01724cb21cfc70d0ec90b460a9920d0c26479c33b90a1291a0e1402682d100c205f409d813902f245b490b919f005e01d43f68873112a233ca3a8473077a488490e947d0ed2487c3d684b9244617bc29f42d1a41a184c8f390a1291a01348e2806d05a20e7a3fad2170dfe223c911439fa142483433b8385242e13bc1de888d123e1f8c0a980750172515a168c153290201d40bf919f238a054c1c287e50fda248443988830fe62254a2a922101cb19ec0629481070a02e4892819f01ca0b4434f840b0dea481490d84370c8a0e7a168c6530ca20b4490247d1a9224832056c02f018a02b403a430984e60c22309d4932419049e48c9486815b1f8c48f87f50fda21cc44a87e512421f441c283bd024e184c056800ca91b4834a46806129215236906804d23ea42848e2948d23ce524e0319491a2da11cca50548f8f0238f2a46c2230cee4fc2a42c2af291551fe446891f119614ea03fc07f214113a60f5935489cb13942bb84e8a8fb13ac27692210cf64e02a3dc38b076951e62da81a8a8cf247c3fa53ff855e08329d3c453076d0c1e1c58043060d246626b84d928ce4812383c29909b21cfa03dc1e300f51b660f186e9243a19c412986a30e0e083c36c82ab0f361d9a483c67d071a1014a24460d8c4e18a4014430788a60eca168c4bf243d08661c6867b080a4e9a03fd21900fe0864482947a84330b44183821923ce088c8fa920d0dea1832447c5ef0a791ec6045823a8c1b488402986390c1618247ae921b0c86191490f92050c1a18943a9921728ea13b4449888d11ba247c48c87e30eae488402982ab057a223c8e28075005e467c14c817906251d4e1c5840b09aa1cfc9d887390dfe0d643cb460d8d3e1bfc374840b2446487490b879d28ea13b444989070ea50b46183821923ce088c8fa80530c721834304867b0dea1a7c90d86430c8a487c902840b07fe485c90687b1270213ac1de830f062a223414c8153123e467c3f1802f00e90866183863903d619fc10c869f055651e491093ff23ea4eb48e282d128f7481432286f524350b4620583ff242e0b4490654798cfe07ac183821905ae4ffc8fa54678c92487a223c4470b21112602a9474860f1bd490d8645240a0e2c183867d29350c1e90d8645240a0e2c321921f0c723d6c90683070c4a19eca33840b09aa1e341da93b10e721cfc8cf80430b6e0d6489281af033e307a183c055243619149028643243e18e43068609060e485c9c987ed10e62254a3a92210e1a11229c9c1730001112630686090fda1fac43988dd112a20a41de947d09d613bc22491e6860f01541c594810816135403b83b527621fb40218873112a0ef427585550b56116c2c086ff0c0501fe90c807f060d0b460b2867305a101fe37a807e922324844758616920f237448c47d78fae22223a5c91f122101fe03f874b120a4814a3c939323ce51ec11191f5244219d402980330706486c37f86e924464874447879d0d4601d43f287ed124221cc4418907073e1b6421b825329264492a3dd221242e1bfc3749223275648743ce86050bde39ca9c9d39300fd51e648292050066485c9c991e700a6088c8fa8759110624843f2817300e94e4e33e8754920b19f41ff86530d3d1d560f582168e97523403fd20d24364ffc8fa947f23ce01fc31286190cf219ec90e86a30e961d54447c15306290a4e384921f1eba102c26a94790e724ec437f82930f2d1d5633c921d0cf6488434e86ff24464eac3ce8e3e8e97488433b81e300aa0e143a5921728ea223c4468921123e) (q (ReplayFast.packedGroup 6 0x25243629204851b4284068921702ee4e82072d1f50376034490b90a100fe049c8cf947d0fda21cc47d80e50a2e4884333869881cb049c27580d1242e42848fa807f233e51f43f588dd105206ec8e287ad273e039491091e7055607ac035936c8377034490b90a102ee01fc09384eb0d1e483420a83850cd201541de89491126223490288dd123e23e43f18697038601e431c921b060e515a093c0d1242e428403f8127079a06ec9108667051a05e4064889500d2488c43291e70556078c029820d105621cc47d9396912b01fc0dd922101a2485c347920d082a13b471b428d837648841e6812701a2485c850919f051a483491191e700a642840689217037648848cf807f0cce0f26a46947c851b0154a3a93e928f906ee1e6812701a2485c85082d90792467c0bc886502960134034806700c20a3490681bb23cd0f2609383cd05b2034490b90a100fe2254906868700d24e049d6921f23ce18f433580530d2e0f24a3e489580aa5244a3e43cda38a4284068921702ca049c028889523ce000403f866b0fda1fac43988dd11f620a434b945b0c7a48841e6921e912b034490b812700fe1a3ca40920d082a13bc67143cd80fe0f348f3866b0fda1fac43988dd112a20a4a2382ab27021a1c90688eb870a50da1e6c68905ae4e02093c0d1242e428403f91f502ee0f341c6921d23ce19ac02988eb024e48843439360824f428402980d1242e05dc03d812710454d8603f9217129248149b093a191f223743f58000a6c3277c3624949806651449e548eba14248748f3805300fe19ac1e6838d01a2485c8fa8177233e51f43f687eb10e6237447d8829279601ec90292210d0e23ac0c489488f5b13c43d6521d879a246e035936091d71fb443988fb00fe1a5c0e1863d2436487ca3086a5274248723fcc4db28411b16023807f0d2e070c31c863d2436487c38684dd28c20edc3628738879b034490b90a123ea05dca4c920c81a3428403f80d1079a13ac285850d2442471448c86a110e61fb43fc88ea92330aac15e84e923cd23ae0ae945c8f5b0acc0b186a110e6520a350c66712350f3606890a1079a4cb41e680d1214201fc35091c50f5a512c910866711d601a40be807f10ca0aac16a91e703c60834415887311f61a5ca2c89190ab5512e3d680d10d42471403483cd21420b64a4e949a8f5b034435091c500d20f340be838d00fe1fb43f587ad10e623748f388fb1052078c335820d05560534009869728b218e431e863f243e51b490253ff897e0e861c183a08d43428435080d100fe1fb43f5887311ba23ec41487ad23ce19aca2d944724420aac3439381243e4d5631e86968f5b1fb443988fb079a03441c6807f03d601ac34583cb26aa0b5c3d643cda3ea527c068838d214201fc3f683cd10e60134029805111f6479c8e2868b07960b843d643cd81a20e3403f87ed0fd621cc46e88fb10520f3403493ff2442199c03d945923ce1a2c1e553ff80fe1a1c44194590cd60b848f353a783c608321e6c7eb11ba20a43f6887311f603441c6807f238a4e7c8f3806b0d160f341e587ad8f5a48829cfc1e30cd64ffa1e6c3cd01a3428403f920d070a19a402a80d109d60ef4449888d11ba247c47c87e3284a18f431f921f240a13549cf93a68f631aa43d84127923e1f8c00040d1a41a428402a8127238a529c8f394a92896521c0be814b214201549d38077005600cc0179205233e0344432539f80864e7aa25c07f0cd20aaca25948aa953524490654a7a41a521c09391c5294b07ac47ec2d500ce084a093c12724424834a4390a100aa0e14a2a84fb111a247c3f1815d00f22c74017817f233d049e90688fd024d5276432949c91fb521c3f9c2d928ed049e906948721424714a5191e7024e1a860ae949a824f428402a807f0cd20e143f287ed0fd6049c490887311ba1fcc44a88fb10520ef4a2382ab0242048c3508681270223f4a1246a1a90e1da403f866921423d7434a86390c7a18ec31f921f24364814386870709aa467c350873f278600bc13980e315f2314c2a98c5103ae315aa51c1eb29430b5c3448214a93f42840b8949b80024282a48c07f0cd252363f688732919521e8fa90a1290e5242a4cd491292721cc3f68000a92301fc334948d91f61a62a43c8730fda05c400053a7a8ae01da170c06703d60b849b6539f871601fc3349425038618e49d3921a923723ec48d939e82b701fc1fb81eb26aa488c155815b238a21cc0b294838fda1fe4a2e415b923623ec03f82ab05ae4884333939e81cb0144a3e80e502b54e5e9e58697240a18f490f8299272d488e0f59222a90307ac9aa82d7244213c467e547d805e05bc03c43cd8d0e0e341e6543789de0ef2a0ac069078d4fc626b817f0ab54cb6029932d03d6479a1e6c06b07992316462891d11a94cb6029805123ce4714911c2d526a948660448590a24b01949b149078c7a5092480c689290523f631e921e91d7467c017816700f1233e9a394248f5b199ca2c464f8fda505434a43c9a82a1fb2149d3ed00f1056e062815b025101fe85083c903c64864149867d071a01fc1e7944d120a1a7c90f92050c72193c37486ff07060fb490d921d2446485c33886a328724884384879d0f5a50da465c82b0c2e21cc478488f80d2241a266c4cd0b21220e1c680690a2e0f2a3d6c4eb07890f2690c82930cfa) (ReplayFast.packedGroup 6 0x12049e2478b8ee61e2a0fcc1e103f106860c681a087370e0c1cd439d87060e7243fc2f1265106de0c781b6841f078c107420983c608221dec3850779082e0f1820a8f4b1dd43d247ab8eea1eaa3d3c7750f4d1e8e3ba87a28f0f1dcc3c347898ee61e223d4c7750f51145e1f58516902321fc408480590fe2012435c8e510d5228647288e290e7239445047ed90e61fb23eac8dd0fa9224e46e8892913f242444f482d921220b244bc91d112d213648e884c90d3249c43447cd924e1f3244dc927113521b6499886c90ab24cc42a42659206099246bc903122d22c648a88b0902b245440a47ef92421fba250c91f0941003648f800c8c2f23c430b48d591de185a469c8ed0c2d15ce46d857291a323542b948b591ae15ca436c8d10ae521ae46c857290d3234c2b944a1916a1282192c86b0649211e43683248f9b21a41924265908e0992006c7cd00191f563ea800c92930654a3c49198d065112480c5af280523f62a0944091f7017ca45444987c21122154c38d055123160f59416840707a410148b98ef650020fbc64703ed22561c793b68f2f1ddc3cb489184564f32446c38b27712226034937a91070e2c9d8486f80ce4eb2432c06916ed20ae2d5935c81a7066406947158ef61c5211dc1ed04751ebe3bc87ae8f671de43d947b58ef21ed210ac1eb042910961c78424834f06540d341a9832a06a20d7c195035d08060f4820083fb07a40fe41ff83d207fa109c1eb04250ec61c583b0876f0e2c1db46af8efa1aba3cac7770f291e4e3bb87928f231ddc3c843cb871a0f2a138c1ef04e112ae1c884aa83f707a40fd41bf832e06fa0e2c197038906f60cb81bc8f331ddc3cc43b387160eca1d7c38b075d209e34388829047019ca4447b183da1ec2401c06327491fde1bb93be8fd71de49e147ad87164e1a3c6c44f07651b6609680288d8b0fac146420d8cd6078c068820c888f15cc192844711b1086e1f5821a8d431a1c9b945178076086a28ac68326e50f1633483c5272a5092183c659060d144647a869088a3200c192844791ca21ba1e6c27302210f26439882a878f08949cf43c583c60e14411888d041a0ef415584eb02990ed6211845a85930b2419f4291a8d22222146c03b27964d1c10d42178ae6231428041c3844a01ec068d3eb0d2d01fe31f9424800701fc85080d1045e47d40018055265a4832094c68b0ea9030e148817f062d000e850807f01a2089c8f38003015b07ac035868b042d000e03f90a101a2089c8f381eb045e47d400188fd2389000e850815d00fe4834334838521420f8c05684eb077a224448187f7111a247c3f180d1044e479c061806322da01d40018056818701fc9068669070a42841f180ad09d60ef444889030fee034411391e703d6030c00181290556084a061d20d00fe19a41c290a107c602b427581bb077902b603f90a101a2089c8f381eb045e47d447e807f214248341f18669070a034411391e7238a030c031916d015a485c0b284ef077a223448f81b30fc6510c0018074815b42848e2815d00fe4714056919f2142034411791f502fe483411391e72946488427d8b928187471403f90a1241a0f8c068822723ce08bc8fa868f02b6488427d80c3082a38da061d0a102ba428403f80d1045e47d4056919f02fe48341c283e3044e479c0ad922128aa224448187f709f607ac3478f5b12ce2de420884d7008e085c109861905560edc09480c30052043404ec5b9013902b690681c3015a0a3491040ad80fe4284068822723ce018c8b6815707c613ec056428d80fe4284068822723ce07ac11794a123e9070e8508157005e01fc90683e3070a034411391e7045e47d40ad922128aa06ee446891f0fc601d20adc1eb12010346850807f01a20f3c1f783e307ee481490692170716056c026805300a2479c8e2868b2891056e850807f01a20fbc902838b07ee485c1f1920d079e056c26b8047076a18e430c865d243e0f14275850b0a1a48848e2866712321c243ab8917120623dc349415ba14201fc06883ef240a0fdc90b83e3241a0f3c0ad850d071650520add0a1233e00bc03f80d107ee485c1f1920d079e4714062815702b613ac2859221123204a43fb8903104e511c9b791e682b701fc85080d107ee485c1f1920d07de48141e7815b244206ec03591e70f1a516a0ddc07f214203441f1920d079e0fbc902838b078d056e1c581278d0e50e2072c9271171034685080e523ce014c03f80e523ce19ac0dd838d024e034490b90a102b6467c14691c50a2214541e49205038623e446e87eb27250f2603f817312910a3607291e700fe19ac34c90a101a2485c0b293a082b74284068921701ca479c03f866b079103960dd80e5024e13ac068921702b6428210dc3830c7e517a0ddc12709d6034490b90a100fe1a3c9068415070a19a402a83bd1126223446e891f11f21f8c483947d243e467ca1293cb0c7248141c580470db1039609384eb01a2485c850807f23ea05dc0dd80e5009a014c02891e7238a07ac34585172442086c15594930d4103968fa81bb071a034490b90a102ee01fc09380e5051a144428b85152442199c4a492052742070e023807f1eba3d6c34b81c30c7218f490d921f09ba0edc2288446851b01fc068921723ea06ec85091c50f5a48844ef868701ca0e340bb828d079a182434d43cd80fe)))) (q (q (ReplayFast.packedGroup 6 0x55c03993750fc64c8428453fb88064bec88483f525ce0f8c96883f711124bca268c39d22be4424016812900a213440ae807289a3442420192fb07de4adc1fb92f307c64b441fa92e7079e0e748af802d025240fc81d87e50fc64e0c99081f90a1253042688505088a4dcc30c862327f5134622684d1075e223432e91bd05064bfa284c40325f64bf4884806b00ca1422a60d10908064bec1f192d1079e4dd2284d26329764642282c5090a0a1642a5fc64f00f152f60b39108a977094ca0054b982ee0002a5bc4d7111952d63298409296152ce0239216a963010c3c6538ba7164adaa1cd10907e60fa4a1c92f2a95f1954a56c2950401521e13f9486a92301a49bb548b8c9a4f62a2ac67d2921100e97e870125ce52bc1ce87010252100c4829454a90f192c0fc5455a5ce457c88492b708b20fa4a434403a8aa48cc20183cf22120e748af802d295a04a497e80770fca4d5c90294b1256d4816326920488074b9c20192d129164bf2a58c3ff295f119c968549d88421abaa2ac65525fa07fc007949d28aa498aa4ec65503fe01148de8049256e07f4884839d22be00b4a568129295e4a54a4e829725fe192425f83a111161fb403b54afa5fa19c48de92b7073a457ca56812922120bbc0b694af0fc64c84a41820b23c2094c8c880bd25ce1164233843125a22c644478188a95f4424016807290c3218418254ada212014c0279263100646421cec0bf073952ae0b992f2a953194ca53c40b0d3d52861578cc4873b4b9c97e846b0739141e2d69358873b02e48c8428b8ce2014c12980770a0e082a094d2fd22120a2c015812925f652741ce915f0086010401f92b7246646f410f82290c9a498c94a867f1006208c8c891e1009e0a3c03a84730fca4b449ab83a128a612fc97992ff080a5132a4fc3ed25e50e7609492fb0056003c884945524c6087c9198049008a4adc8de839d25a2527c23392e6a93f5154931839d29164b42a48c40305510e769bc910900a60e7403a54898cfa101434f5379a212055c0b791e1111e4bca1cec7e526ae4de49bb92e7080a10c41ce92f2a8ab200c8c8847328aa4b42094c00f0252524496853ffa7fe4bfa145d2fd22120a2c8af9489293a4bec11383e324c602b4968549da212527438092d107ba4b9aa4ed109120a1c0495b83e925cd524e88483dd0e024b9aa44d1092926522497d945f2466087c1149263252a208c0ae91e0a93744240b18157252a0a548de5489a212089c11692632466526c03580632911526e3aa861903fd524e884949125a2524c8c8949b25f6089c0569262a9374424a2f9233043e498c035945588d65152a4cc3ff0765524e884802d29264bec4019263043e014c111923300ea4a5432a87e504024d5c14b92ff0cfa1a7c4828405256e1484979549380ca04a688482270252498aa48c46725ce522e23980bd23210a2e884828b2466087c931822d25f6200c8c892fd017e11ac9735489a5a211cc8c8428f82ba4422145d10929124a541459263044e0a3aa44d109045e0a3ea2f92fa851740fc81d828f03fe50c430c861b05161d5400c821504760b3c19f428f851e07eaa43c43119bd4d269a493d8a90b00ec13e81f8a907016c15793a6a9031314a3cc8bb11a151b632f8200a8bb00f41ea945d03f15086a1088f4a8d318649b954618262034aa2fc65503fd51769c188f5284951662bf85fea8af00f4326945304fa222c3ec81f8a8ab4de49735453896e0e82a25c44f25cd13be27783d907795126a0787a4a88719840ff5441a86e4b42a1cc613256d50de23492e6a8434e0c0fc541788d24b42a0ac0f906ae16e498354058c821a5a1e6c03d074207e425683cca80319ac113820aa7e71f943f19383264207e49e9820b274e0d2c13c823506d21f3442b82c288bf014c113947c88b311642bc845e873b00ec1ce48cf8c7e233c8cf5203a406467a269c37505cd133626984cc824b03140ac8124a74718fc9cb48eb80ba23aa8b5c6892745235e38485210eae235c4434921924245aa354c6a9010d4fae41a8846a79b03249cc53c984ce0a7a9e2c75711ae23da9e1d3470d31137626e83b6a77f1ab4043c08704754ee62568558a76f10bc9e8439d896e0e729d8c377067d4ebe2d68790a75b0cac0d653a18c761a429cfc659076d4e5e148919e85970b2c0a6539580b60f1a9c3c37927031774989537b8b56115207ac0f501a5467e01b919ea6e319241d0536d89ae51ea9b0c32705d94d7633d869ea65b09a4069439f8cf60e7a994c26d01a54c2e27092218b0e115a90fc5810bfd22c645888848d3723342f6853c8d331a6c3048698a43b175c0df521b91e61a4290bc4dd2645483e2ee81c4a41b3d5c7ac8590a40f06cc8e1520588624f62901d347238945ce8b9920f07ce480a8fad1c50c7e00ec47a93570741479e23491f2a38b18fc34a519f88624f428b9c3db07a2481a8b6c6590765428638a86369ebb1bfc3024f5b813200a25bbc5d72625259e2d78357035924ce155876e924f16bc0d4492188d2119c8b9491f8d0a1d5248ec68b0795245e33e83ca815702ac3e949158d125012484c05127e5240e1f19452838719ac0e147f180a61fc2478c1eb26e10cee3be833a91df1df4985478d87161e32476c38b28c123961c2945491c7017ca4248dd83c24eba2b2c7730ac9236e3bb93c891b3) (ReplayFast.packedGroup 6 0x2d462941dfa6ae014c0f180330c7e1f4c1d093d9083e167423c87dd116904ae055910905d6224c03c88eb006600b497992b722be198420394b0824b04a402b80e924c619dc8f0910900a60b4494a40ab80ae04a407480ab24c503a6031891e815704a488482272991015e88494c124c6015c055821f024a011491940aba21202ac95b803300ae53049319191009e04a407480770fca4d5c09581df02fe4bcc29092ff0806532417588f9053b19ac34b41df81d244248c8804f01564adc019807705d623e40ef829d238a4bea14ed4c124c644248c8804f01d202ac95b803300ee1f8c99081df274e0aac09587e52706015ca7092330626193413981f883bf5304931866b061104ae94a91092982498c095817103be0a748f082af16290a768c88129295604ac884929502e2077c02b80c901d2464402780ab256e00cc03b87e9119a01a40a684eb0a1a4bcc226853c83bf44240749191009e02ac95b803300ee1f8c99094c124c604a415593a70cd65322095d29501d244248c8804f01564adc01980770fc6519c99094c124c6077c8f088e3055e0b441e392d10cc64bec0a981b3030e04ac20284eb2889077e0a9929501d244248c8804f01564adc01980770fce20543f2935700ae04a4064817b25e6148497f8403053a527c226844503be0df43769300888b015c0ce84450225113609485ed0bde4b9c3759300853b100c07491092322013c05592b7006601dc3f2938300ae09cc14e4445a21202ac95b803301d2464402780770fca4d5c9ec938300ae011401f923322be02549e9440381564adc02b864d29ba48ca14ec1f9053a48ca074c129221202ac95b83ef25f60fa4a7240ab80ae530493191092322013c81c903d008e02ac8af812501d24bcc30984d725f6100c919803104a201dc1e783f528962232128c641006219ac02787e50fc64e0c99088dd03f250049d382630696093c12884098a7e20bc124440380ae011c09280e925e6135c055915f23221984a69936d089e5102092c0572982498c884821f0446089c9199295295e4bea074c0ab22be015c09292fb296a4b9ca1c80e8824b44241fb80e981d24e4c88440e9a2120bac47c812525f60fdc07441258fd22334055915f00ae011c8c88129221219e432994b525ce50e423492d107fe51ec2569377288a01a427591e102ca14ea055c057008e53049319191221202ac97d82270cd6049490b92ff0c7a100c97983f70899100e05592fb00ae011c092921725fe18f4a6092632212089c8c88081005a013c09484d728f60ec433084272466100c3f2807707ea5232201d109005a1fbc9c18097290e07e40ce929504e605fc0874125a982498c88480ab25f6464411383cf08060bac47c80e9a982498c3359109044e015c02386970c72190431e923329b64bfa055d1910156102409240ab80ae194c0948091008e51ec1d984db0156194c02b8047076603a49689191088a50da074c65300ae184c0948679008e0ffca3d84cf01d216049bb944500d21472074c0570ca6011c1ff947b09b65264094809101571b9c22d4057a982498c8849191009e46f40178057252a088c0b680730fca02ac9ab91e101d2182433b866b25a24bec034888f25e64e2c01783ed28a5117e02081fe81d303a4184d4e325f50496a0b92e681d344248c891bd00ae4a54a6092630446013c017816d00e61f8c99093a70fca4e0c4489233024a4adc07492e707ea1a62074c66100924424017804f02da01cc3f488630fca243c3f780bf22be067c0408097084e0c241db82f101d10496a6092632212015c94a8223237a00bc8c8804f02da01cc17588f908bd02ae3f1946726421f940f19483055e031430882090156049222fc3ef23890c260248309040503a625680e880af46f4a7192fb2982498c02b92f322120fdc22f82eb11f219ac113802f0fca4d5c10d94e680af538c97d94c124c619ac8848227005e4644027805700ee0bac47c91c529cf4adc34b86390c8218f491992ff00925312a61c6612985015e884802f009e04a41e783f507c64b9c968868310ca51148f084eb018a055c03987e328ce015aa72c6e725cd538e3748128a9c30114a5743cd8c9a0f32a4fd109006612b426c949f0741505e1ff9416a9bf4d5c884802d03fa4ffe31c86610cbe4ffc95b54dd808a197ca6dc29d0401536646184fca9af010c1d8536d87fa4db2a6ac63d005e05b448154d38cc201241db489581122252a68c66907c600c4268c64109a1533e11d833ea99b0cfca65c6ad0475532637492faa98f00cc03c54c182521a148c8875500d652ae9688469291b1bbc973469985d623e434c52fd8c56186c39f464f805a01da226c64f080700b40278076873b032414a811082535234a6091e1089a0e748af92fd08064bec33281292212531c026805300aa498c00092d129924b9c90192b7295614341fe891ca9931a2c88488652955531e2269109073a457c016812900ed53062269109073a457c016812900a25304a46c44d25fa100c97d866502525232a62c2970401530e024947aa983057403c53fb91f20bac03b4509805a1994268c64f00ed113620192fb27f6478422692330c821342226d10927f64784028839d22be0f3c20192fb07ea4b9c1f192d107ee4bcc1f792b7005a04a481f903b0cc21eb40248445089a51ec28284d7237a)) (q (ReplayFast.packedGroup 6 0x7c43ac8e3f0f7a0dfc43b88311096540449380d501f60a2438f8e32aa030244051824d0d7638b290bd217190953fe05181a8a9fb126ca7dc5d30a9217faa7cc6d726321eaaa7bc83b04a953d63448214a9e71c7c143530f8ba20dcc3a8930ea9e3018c10954ef846a081c12b54ed904e247417254eba81e24a2a74c13d05cd539e1b985d10f51539613a853ea9c7213414254df81f2069aa6dc65b03fd133e12d84cf08f153261a885050e3e20144979466a9831c44255530f82461eac98781b6a9370244a4d54bf8a7e20bc12254bd80ce084a8c8c65b03f9211e1b5818f064a211c42c8841232152e64078842a96b081c12a54af84f20682a55c48f0b561d62a4fc43f0ad617caa4dc0d5034d52662928188a92720dc3ef81a0a91b197c32d8798a8fb08d412454678d76168c3c5545586b64d62a25c5a30ac9511e1ad81aaa8831c7c41c543986fe0c74143543781aa130aa0bc5d30c05503e45d84c4a7ff0d9c3d353e985fa4f6a9c9c34f0e3e1e1a25ec4bd0a014e2e24885ab0bfd4de62c0845aa6ef03541445371885213029a7c45726871964a3d531590d624b2980d33b0f0d4bfe1bf93310f114bee2598438a5e7106c21c52e78f8e472a41cc34f10721e1a968c65d07654ade3428214a52b485c6fe5263894e034a919c8bf0fc20a2290bc1c9183d47863e491cb893618128dece3903a237f28c8c2bf036609528afc5cf015e06da884c6b10f1142be251851a8583081c160508d883611e2844d21f08b540fe08082a2a07b24b481dc8a10be540e62eb932498a7509c12245eb8eea1d4413185ea919b1a1ca22488f815e173c3ba86d708f2229c45687dd10d2204449c81b709ea1eaa433c5cd08361fa2430c6d70f5120e69a182868fd31ea445584788dcf106c21f46e5872603542704107820e4c1a34dc83904911a66439893a8c2721ac49d4609917613022f5d40f0f5514f62e683bb0ea214a424f84fc8a771d443d3453984c614fa282c34b0b3a025427cc0e1034113ce99f87a689b719fc10a44cf908a22b225ec8c9127512ce439892c88cb197c0fe444d884a1642222c4d90e79107e02281fa88071aec8b043fb8caa07f21e3c1fd03f618640078754878b16bc0d6430980d24dd202dc30900b6017c02e908880b70c24857805b21190c26028805300aa472a168c05307c219dc03c93e907790a4ea43827f10c10a3e40c8000847f00f4a43934f0a4108f60309314846f19dc10541a585d623e49aa412980c2219c0a840e78c8200c43f287e327064c8446e81f928020d2c11a80ab8cd6014ca008237274d015e0558057015204a43679109207240f4074926300a6039c9198031034a01dc3f287e327064c8405c915f29c64bec335864111ba50049d381f9047e08f411bc26306d2077e3e6883d04b5069602b812922120f3c09292d107c6524c97d412580ca1452073c1292212039c09283cf0a2a4b441f183dd29ca4bea092c0e7221204a402b80e924c6014c055812525a21a0c28a936303be46f4a6e92ff046e4bec31e828f07fa1004286854b0a864adc97391e100660694440888b26421fb4a2383c700f20aac94a949b0625069688480330a1a4784335812900a640fc81d919f27b2457c213889505a2141494a81a5052a043a147c1df237a537497f91090252015c074926300a6049496880e70a2a08dc97d863d0cd6011405592f30d2e23d447c935705d6525495b866104020a54a5c9294846f0114055910907fe1014a5792b725e64a5410dc03302ee0a4c29041df81ce049496881290d06015c9b184eb0a2a4424074926300a602ac01781df256e086c97d9455080a4de497392f300f212dc3f488cd0a7217ac372930084374424017812900ae03a49318053015619ac31f821b25e614348f08157297d086e017947d27da086a0efc0e7024a4b44094868300ae4d8c2758515221203a4931805301560fec1fe92e725e605bca3e869b0fd104960948125299104ae25f9370824b4424055812b024a077c8de804529ba0a5497f82010c7a08da0efc125025604a402b80e924c6442402980ab005e01e43f281df052e4bfc31e890283bf4424017935727fe080402094df22bd0496095812900ae03a4931910900a602ac09281df237a00bc03c87e526ae4ffc147863f256e01240ff428f81564424095812503be46f4017890283bf039c05580572212537406492ff0c7a240c019802d256e457c042938e825744240958171252904ae884812b052a059c8de412b82a60a3c8f0812b297a46f2095c0e7221204a402b80e924c6014c05580450192080431c83c481cf442402b806123c2057402b806100ca4b4488494e325f60f8c092812901d2498c33b91e100a602ac09592e706120a548de802f00f21f8c990820b018a23ec1b4910907c602ac0298295237a00bc03c84650fca243c14b92ff04e6039c25981de8613442402b806525a2538c97d800f0156080431c82378cc24adc019890283bf44241f18677070a014c0f180ab00ae02a409486cf207240f41398295052e46f497f802f00f21f943f1890f0fa64c84073820b097a08dc230825b108a15ca095d10900ae019496894e325f60f8c09480e924c619dc1c2806123c2014c05580a90d9e40e481e847d025620a447d80010fca1f8c9eb88eb077a4bcc27c84f30242048c0ef92b7080e) (q (ReplayFast.packedGroup 6 0x116c1e783e90f5a3f2208eceb500a608141048eff0242088c7658fa5066e01947f3846702390cde07394e11e4a195475a802d0332066c9c78fc902ce01d43f293570256552481a412181ce07a475a82091dfe11f42c7857d0122116c0cc8195033604849c78fc9086227645de8029008a3b7a090c02d00a601dc3f193d726421f940f1858f0afa024422d8195032e01940308fe71e720e1433b88fb077a048c0908c55174a024c3e940e79d6a00b41048e8103163d9419b902307ea08b4320833b1f0e014c28480e700ed0cee1048c331dfd0cde1048eff066e200c7c343379eca3bb47e483371d6a087c20543378ca60e2c75a847d0b1e15f4048845b0b0a0cdc2c583cf07ba0fcc3a983b311063f9c80a833b001e005433e821909aa4282205ceb500a600b41048eff032e01dc3f1932127ae13cc0cb83ff08163f9c80a867711f613bc1de82ab1e7213ac0944eed9d6a00b41048eff07d2481444588030fda3e1c029821f00ed3b7e0cf8f2482b7208c33f85850b1601ac0ad937326c6101428e475387ea18463749022841302a4048847d0181047637490308163078c3a99321041608240588611023a003276bc60d26e53b2e7c3822720453aee00780b69d5b065c758956709e522c645893d89d1f072c63c4e898c76089c34a4c338336065c4a1410b8336065caba810b1287018c05b410b8afa161437d86f92aea180c37a86e3021606540cb8c331dae40047fc900f1efa55e4016866500a655f42f78ff51d12196474780651286011c78b819f177607445d2494387fa0e2c0cc819b005218349a1956312853a3e0cd81971fba02dca68800f03fe000a744d5672ac23eea619c58f032a15f46198edf205a3e0c2f8957d043e3d8432d81ff0092011422b8fc51e4210c40cf8c289867065c1fa84f318663bb48238f950cca480cabe84671fb217b47f883fd203d30ce1fa85f12afa089c1168f8b1d963d1c332865b2a9207fc7c780490c7a4e5c7bb410b8afa161430181950b163aa47588ec31d323a242f88ead2afa088474a865b2a9207fc0858ebb0092553474784bf09ce067c619557d832a065cabdccd71786072462b4ead9d623aa40cd81971d5a0fc4279841500ca02da7cad02d044e3e52abccff9044e3df2abbc5a706aa1e22abac6fb0181250e0ca81971286260c49f81d91325250e4a189a792a6071c4d3494383a6250aab9c83510f155c69a39354aadf12d45574a678396299aa8cc0df2a313b464b58995038e26fa764c19903363b249c78ed0aacb05b413e8b50821706640ca8045052a05fc0854407880e5592768c02d00663b42ab6cd2d17a2072c62e4ec9806200b4764556b802e18daab4d3d709d6557aab3d56707de0fd47dd55679d520f9c750556589aa0ebaab1c545079555869fd91c4a9a30154a68555f80aa0ef2aaec6670d2d06960d28076aab301541149558aab7088caacc17700f118360cc819b0c1938c63ce8e30aaaf188c36647d98fb2185aaaacdcb0f7a3732aa9c2b119690b4627682d090332064039428f851e07daaa8c19709e53a961e88ea4aa9f10dc1f793d8aa9b3a840248e94aa97142c173547f8f560adc12b48db8b660d6446d547589da51fca3a5549852e07f2aa3c6c30d9218daaa2c6590cae137aaa1c6ab0b2155062da808d010a164419781acaa7f4d1401f9502aa7b122c1d28416aa7705040a28028877f122c36585b70946150c1d183bf09be4c149de553987160e3c22a46e78b2e1b9aa9bc6c70d8218da396c72d0e6618daa9ac3750bb6051c0e055338b7e170c70d55318c4a186439f552f882e103c33e9362aa5b0dd409a81bcaa57176c09b81beaa5311dc3ee88c6aa4f176c09b81c0aa4b0dc436b931ca8f70dd40a181bc877f1a741df840c86371974a59947b014a06ba126c5870b021472123c24d0636091aa91c5451501548695290eb07ae4afaa8fc1d1128d250e4a181d112d154761f483e72209546e95690db07ea4ad2279cc851bfa07342798b7aa81f503c44e55198b3e1c7c3c593e12379545e1ad8794a37b127c29584c489e7321427991bca8ab16eca2a55038b76540aa8ac34528f9544e8539229044e47b2a82c5bb2a09544607d8948a9bf0d5ca6f45658b2e40f42b2550f8d961152279c4f31bf953a624f886ca52b4f3c25544f3990a4a542798e3f262b126c2d78758a42f1d8ca745207896a38ca540c0fb09c113ce2d784f329fa38da279cc85242e13cc71980fb0a9e543a279d50d1b5e17441b2818f093e13cc3a287511bc22a04716849101464d141e28e3d06520c9c3de859f27260b9c4918117100e06dc05480c095032a045428d392a1a36bc2e885af031e544498a8e3d268a540c04c809f01d605ec01482e900c607ec67282fd240d4c562ce85d10eea063c98a55118b3a1dd48f08e3d262b106c3de9315272513cea868daf0b5e13cc71e835b268a540c8f080a301aa38b4292859d093e1dd4a8887a70f721e5438b841b2901544649a841b10d113ce3de859f09e64e4a903c1f1240e45a2a87c189242f321490b92952a1b16bc997550b926e1e9aa82c0f92a05485e6429505242d54260519344aa0b126c6fe81c92a09541e2d685d50f8a180aa82c5ad0f9218140bf8c1f2a070d6c9835501815e096e36b825aa42f37f41779435242e38f469c85af190a0d946d78ce50936) (ReplayFast.packedGroup 6 0xb12a2ec145037d23c62ee837911e1514e13480c9053d4cae2ee87eb14ce070498986cf0e8a045c054932aa89f0d243c354438ec61edaa00cb99060633fa9fec6c329394fbe3678704a7a71ac41244115a66a04523cbc6cb0f2d4e5e36787451f1d21862e68860a72705f40e0538f83de3fd29c0c2f7148d44269889108a6ff10dc93553798aea4de215bc2b704ad1b6609986d8a6db08d4122534386f202a49c05217825a498a907c545094650ea902ccff05ee37c2901c0670ea945ae2ee9324a143399c2958e5ca08f1ce4151503581e2040c01450319be20be45cc502d8b623e92811c49f137d405625f91f498cb0d8c1b28c6491e323c40319380a01f03b4014471583824ce40a6426b84d61c5219dc33b0255400615082a31ffb01140ff4ff98b46169c6144ff584d200a27b9c5b107463dcc26f4f8b8ec23e2a7f3c043082d3f8e020945e9fbb0d8c1b08d689f9309ac19f4fc58c3a18643b54fbb80860eda7d9c02102991c4638886369f4b0e8c22a4fa1811608ea7cac3a30aa213927c7c5dd06f21eda7c5c75d0c6d3a662da8e98950315445404f8781524c4a7c1c6cf0fd53df641a95149eef20444df410786ae041a7b9c58708a91c6638c89109ecb21cc41b44d384ce134a7b0c357260d0b1e1ea82c68c230fdc30843b387da0eca744c66b1d113d5e0ca95409ea7014caad4f4d87c255627a3c64d28b9233e1ed88ce813b004404e431b8cba0c6a740c5bf1d013ce633293a09e4b18f4aae460d8c961832790c377242d3c5e1a795189dff128ca9146e789021b9a776c22d29a13b8e02994ba806b00d49024edf8076514a165c0cf059512861c484a084cb079c132453b86da14ea76ec03d291508de02f82369db7197caa44ed78b3e4e4a765c3ed292904ae01d812a9d930d4ca3341078b6a041a75ac50f22d53ac6023936c824f0e3409348e580ba239226ec65d09b9012602494429d5b16eca8b491d80d62472101c04904053a762eb854f0c013a6698381ad010a4d9a29dc5c90a7517f62d5848f0bf90c6e1d785b906351e9605195108adb3b7476d8590856f24c43d487a50ada0adc29f4e9586ae06aa740c5272665299e2ee83790f6526fe20d859d0ae5242609a837505c5231698984f28ff3011c3fc9342904316e40d647f586f2483a3f7c2ad04a90b1e019863f120619a431f9425006623d4479935727ae0e84295955e858b0b1c18e82c48faf23140e047d38b8e127ca9484fe8f1b00c432089028ea7014ca0046118c7e0a44a4a43cda6ae4e0c1e644dd808e1372306c28303f11796139873c81a30344105420d855e08322c7c061016d162e0e48e028b0b00f432693d28a13007c9fe4337866e05b4a27881e89df075c0e88ade8817072c5754407880e0f5c1f48fdc880f3ecc1ee8fba876705bc41043378c9a5212128c15326fd082631f93d883370104a6d418b808a536a090c1210101056e48687268243066c37a815b186604820adc18b1d623a641128e9c82431bec09094db00820302090c19b02423a740ad86f51d6104860cd81210dea0cda090c6f50241066e37d81950336094400794db0dea042c0da8209014e114c035841084a30944a6d80410215094637a8250860f02dc06042518df606d43aa80ad0c1a06d461980c10412010c2084209860e08220dac251036a3ac2104c2091d590cee3eb87f48413065c2798209045a0fbc7a94209832e13cc1288fc526de0f5c7f1822d1ead062e0c58208866f3e841168f4c824308bc090425184a23e0c10f8f6084a3089c1168f4684133e841138f72836b3a641108e94831708bc1118f8282b708ac1178e9482433ac41148f60823b04740e481d1132904765338986816326ac4bd81d7137d020e55f899703962702040c081010612647fe40978cbe5312040c0831ffa025caa880811dfe01940584081aaa2025c0418ffd01023ce403480b19d6a3f9c1f1811c810304847e48097001e020c7fe80811d6a00c40168f651dc619843c640819d6a056c0418ffd01021c04765408182b63e1c04b804d01063ff405f8ee302ba020403987e30162094c377903082b755440908fc9012e01ac7f38eb507c60f8481190150ca619fca534121832e13cc0418ffd1d6a0fbc08ec7012045036633a8908812f047477180d92046020c7fe81990336065c05e8eb51dfe3b242798081009e0f8c1f783f71fce3f2480a938f1eca19041168ed7008e3c940b3819f00e61f943f79383012e07e42138283206a1974203411d810602fc7fe40d981061c047fe408382423ad404180d907ea0fcc811901501cf19f4a5440d981060e2c0738ee30086048406c8f871d6a056c19b8eff009e04747b280311d02062c03b828b04a218448184121866e082206cc199033607ac035802881070cdc77f8121023a3d947e4864d007a0e0c23e857d0b1e115419b8eff03c2039c7718e81031606540cd8eb507d2013c0ad807706761f943f3935727062054053948b074207e401f842d08520d2c79284b104f2037c07080d90fa6020c2048249036a20bc0ee85e510d9056e08e8f65043e08b41148f872046056c7d2433b8c9a00f49f793d2866f039c05c8ee2823b039c771847d0239082677f812188d23f9a08ec0410b1e06542be819b014e510c22a40e784123bfc073811d18663e1a073c0e71d6a11f42c7857d0122))))) (q (q (q (ReplayFast.packedGroup 6 0x18da229c4531f754936116821f249942fe85e83d5217d49be93783d724ed594643b837eac7f4354b1f90f6ac9f0cc4989564d86620c9c150564b8b761e62b24c5510829129e1aa8d3081eb129c07a564787de4a8ab22d035260d590e1c886310c4e1d9c291563dac7a4abc1eb92c8ac8358f486a963f87aa437ab1ec3e307de4a6ab1dc5970b2a37fab1cc65b0d9951862549460ac6f1eb41d7888d0cba0a92a32c65728ca1b32800d0010c4a1ce2b1ac6510caa0a82a68c35929a158ce2cc85951c2158c602382a4ac5f1d4470b562d868e0d145ed562bac562dac2978e0aac5714cc2938b6c9cb758ac5c7852f1cb558ae2998527172958a62cd85970b2a3092b13cc8f0a4e3242b12c5970b2a2a3ab11ce6d0a4e398ab10c2b11995587e0ca87cb282216ec2c847d78d120b843eb4269814200a207ac26901e958761b78caca8c309a4a3055578c32555ab0dd6172c33072c0e88c18ac2f3204ac4c1d7176122e619888b8a763562429785371c6d4dfe7c78379104e0702277c4ef03a2075c5d25259a6fe4a02277c4ef18a1403e01f900ea47b4af496c83e321d13a3e91e8e8f182148f60e881d7175913be0e58bba881713bc20584ef160607545d544ef83b213ba205c1cf0815489632c83ae9f7719647dd51eb86620c9c1534d35886e34d2859c347068a0d245ee50a58ef2099c9d8509da14a47a48598221045a42728f4d0a5045e089484e50b3a13e089c8f250a5a14a42cc10e8229213942ce91e821f218942968fb91eb04464292851d2252146088411690b2a147428c11391e8a44b489487b821f24b15856b008b930a4e2e32b01d6031c2d584e13480ed01a528361a28349141958462428564ac1f0d5c0ca8ff5a67a3fd419f560d8c4a186439c482181462082b05d311289518ae1ab81950c563e847e456099c1e14c46fe560796e214cc70749a39366268ca2589ca85830da416056058b32165c2ca8e46ac07149c7075589972614b45bd5047ab12411ab00c52f0a663962affc5bf09f957f62978e169f6700647d955fb8c62189c3b555f98b96048c0db55f78c62187c39f55f586ce0d9464c55f39882071c5cc55f190620912af7c23504ad57b602491912bd750c422c55e98b664ef43ca55e7a67e1e22af2c2632b89578e32f873a9dff16d477f433780660cdaaf0c0cf067d5336010826d2999577e1bc81950ef20d6c99e811485bb03dc0d340cf85ba033aadbc5d90f691c4699a87110b2155ae10e8002aa5354a411795b6a30b45a48c2822d2a51025e04b865f2ad5577623291910f21576e0f88d4e84e34c9418b40cf819e1c4c13844f9869a168427c55d983e233faaebc18d031e2ebaaeac0a92a59574e32b8740814b16e407b80a4aba34c7c29d533186920bc476b8277a6624f6a12cd31704b109d60c6827504ee0682ae7c2fd1c39573611090ea8f570db43d555cb8bb6518aae4c09126890a1e1a18286814b02940d455c786921e229efc68727bd46f606f91bcab8b08d41a587cc8f170d3c3c555c390621f3413d8244ab830eac025453986d214e2adfc2632885559e70e95671be11c963928df090731c7c2cf80df10711eae2e487aaab5f56bc6e355bd855a095a484c11b121156ee33593a6ab731b2c3c8556785e23712a71c36106ce37caa21d4e3064950363868766a7d70ddca2150ad8cfa18da400c49f09850c8e1ba956684ef09f413b93eb048509d61a5827484f309e412142758ff6200429f8835064609d4121490986da1d44a06853a84bb54b409a90ad1211096612e831f04b156de114916ea9e70384a7955b58dd21faaad9c5a701c25102ad8c6190e7556be6d387bd1b9156b6328873aa8db0104a3655ab808200fc14f55a98b024c4aad3cdf10e5339cc392c7511ccd182e394860b0e49569649893feab4719040fc55a1868a0922a13d3c7284d567e21e84b32895567611290baab373af43c08eb6ab3311cc93a559788d61ea2acac6550ca20a92ac9c04908b156463de8d52ab1f18ac311876aa6cb0e8c9b25427853e56240ff424ba84e092a3d5c7510f55563625185430b620e8c26f4143828604fc0144fc98ef63f229c6c5b12719556eaad8eaca997022ca6546a5ab1a39c208ac5bb032a515408a86a50fd5563673987bd1c394d0638693410e7112f62e487510a7614ac24f811b0979562eac4845f053d562614f865f0545561e20d84ceab0b0d4c1249583a84e1e2aa7cc5cd29f156062db86cb0f310ade1b8883b056d55fe11a8242aafb171c9af88c12af311e42b78500aaeb1dac7c755678bb6051c0e255638d0e1d9aa8cc6890ecd1fbe404880d0f9a21043f750adaa320b9a84ed0ad213a08ac85a53fd8db64ff2270c5890af61382ab0c5dd2669552633c9548aab70a64a8154d18b76540c14c87988fd317343f45031a062534466b41158eee299c3f585dd0d020452a00d4011c395346a688df0aab30f5486e555183820184989554d924624c429d55498cf61edaaa0c6d71a05093e156824ea90b521485d5529a0ce41ac115906caa473ebc817822f1d895466344951780c61d52a24c67b0ecd093e1b482b1049e5122a68c2fb1731531692090bb045247c2a5dc8590589529e95b94f526955276358845aa66714ac999474f8e921d3c3e7921aa91753d4274821300ce147aa42d0ab04424412a33c11b0ea2) (ReplayFast.packedGroup 6 0x3b3ab6fc22f0dde3ae423980bd1d195b6e33983c3238a23e417596db1d3e01540198076adb71de4683863f2db61e7438189031d895b6e31f96db2dba1bac4818eb8adbb1bbc82456db87861ddcb6d8ce70f7a333ab6dc7770ef2125468496d999ae1eec66d54ad8e021c0c7ed94ad0f3a5a8e3778fcca95b3f1c7cc94ad0ef2341aa56c22f1d4519d631f863b0ce9525602294aca7cf3e9c1178eb6a7bf1bec8124903845e00cc0b8890280fb088c03e48cb8ef61ddca6e88caa78b10dc2b64ccd9fb64084a4a90509197138439c43c3879e33343d683c311961c046b6cd6d07ba0f5c7de4d6d9d560f4475143c3879e33343d683c311963a9c7db83e90e023f7a666c0491196244c2c6857b0df63f8c22e49138b1a15ec22b819b08a9232e46583c300925a12465c3c300921afeb518ea707aa3a8a30bd3e71d560f8c7ef43c38c2e1afcb6a83c300923f1a35fc3c3079e0fd41fb833d044e01249b78f7882b71c240ad433d80920cf228ac6a30d7d0cf67de8fc3067a3f444898f7909d201ac48e82ab0a2a13ac2858fcd1faa199446587092789244e3358053119623cc99093a705562224b528f33057a3f52465d6a10ce90cf61c683b90efa163419e8583066a15ec19c81e90cbe39f47dd93df2d5a0b947cc96211ef119d637d8fca8c2f0f0c0248ea287870e343be858d0ef60cf42c183350af61de419c81e9070619d431f83ef0c2e3eec9ef86370cc61a0c489804d00d201941e18e9305da3a3474d8ec11d720af412981e31ace35b410786d10e8e232a489c67507de07a430b8fbb079e0fac1f38e9b03c61dec3be838d0c6e1a0c75c85830af6163419e93df1d823aac75786630c7e0e0c19a833911124dd474982ed09d60af466682251d3e39f475e87090eae244c48886a32daf1bec75b4ccd8ef233343ce94698e063b1230bc67507ce0fac1f783cf1d560f2632f865b0c3218fc1c182a928d20134034806b1d263a6c7578eb71d7a3a3433586ef1d721a8c12983c92d663b021e4c1e30e120af430b83c9041d19d6b6a86751d655b560f48655032519d61f683e907060f3c7fd90132daa39f4b5990292056192438488891e6e0144b6b84e91f0a0af433a86ef017a3bf47c281e30ef2409c129820f1ada20943688910adaf5acc19a833926de0bb2b6ac3cf11125b4e7d1833506723cdcaa58f8505c60abc1118ccaad4b1dec3bc86872d49552e274954b12395b460288163298d5b3e9a3812aad9b105c9b956cb80664eda7ddc77d0ef60e347dd485f90be1c6435e56c99d7a137c90356c78d66001448856c58a1e5af2b61c41b0b8e51e2b60d6812d7f4d1cb4756bd8ef61de43448764873b01141ce56b38ef61de4b5956bba7863b2ab5cc50d26e9558e3bd87792ac55ade1ea812aad6b3aac1f88eaead671a1cb58c50b0ec95a3e31f83ef2721578e1f78fbca15b1df43bc968e9cfb1dec3bb82972bc51f5605e8ffa83271df43bd838d215906460c881931cfa078c3ea56af819205ec0a656ad8efa163419e85830af63f547db838d27bd5aae3bd87770e71535682194d51e515aa62339042aa9f00b431d954ead4f10dc9ec568989aa1ce20e1c0530385531e1f794c6841b014c1c6877d0ef61de40f496890c6e18e432f96a72d5208343b7850b2d5508361068f42ad571dec2c187790b121d9c28e56a9ad4e1dec3bc8f3720563f1c81481630ede00cc03c850b0fca404c9ab8ecaad4f1dec3bc96a720563f1c3b783ed0a16404ab53c77b0ef20fdc1f78fd51f865a96285876ead470f8c1f78fb6ad4318ec349569fa0260f8c757569d9fb60f5c762569b85620af47985699ad323abc7f083d71f855a66b4c8ea307c23edab4cc3d307da3a9aa24c77b0ef25122b4bc4d90e712ebe5d781cd038e305a5d7cc7f03a62ebaaf9c40b2be63252b4ac50d06115a4e32f8738ad2317fca08568f8d061b7ab46c6190ec95a2e34086dead131df43bd81e90716198431b56878c8612d4217839aad0b3f947e383d71d655a0e31f863d1fa122c621786451162121a9ffc7bf27fd5a0631f83d5284959fe25a86490e4d48862d8922109cd59f614a943081a319ac068567b838213cab3cc0330c8a0e82a36c04103fe186490152cb852e51b2958d2b12596439aa62d4c50446087485552cba5420fb496552b1acf243ec1eb92b0acf30f4c1f090daa703028c22c49dd93ba4e0453153f98cee4fe240ec81d03f159de10e90b0aceb42ac3c090a8ace759cc85390c7043a42dab39d6730452088c8f65673a3f2087c91f56718b62137a484c263121140fe133830b207d59be36587c30f2159b6178837eacd707c400155f98cfa5112a75ced70e3e53aaa94c373036d4616a949184822b0d6c08a4a818b6a2a023c6c22d0f193d360188f4c813b065404e44a7868e129a1b5c36b2bf1485e07792169ff316647fc486186e2218274ec5a91d39183601c860ca7e700c400145eb80724fca055c22701550db61b685ea911f0dcc44754ed80d253b2b34c36d1ac5599eb33897b03aa251ab33c1cb039e2502b32c36706e232b293bc50d24ed598e1b3836306c235b2b30c1cf1355597eb1e923d2cbb43541f390f6acb70d4c3c3565985460c9c17344a786a2129ab2bc019001e029aa30c0ed28c159560eb8c809927170c2e285bf1925594e32e83b6a4ef01a41e54fbb8d16)) (q (ReplayFast.packedGroup 6 0x1de40ac8703063217ec0c8846d1f5d064631e86690eee1de49aa8d071a0a23d447988f926ae4f5c1de905503223f6a2fdc7770ef23b14236cd071a0a0ef63dd849519fd0c663818159005e017431e8669073a1c041e187772a461bec9f387810d2223d424593571ca60c647518437017e3a2a18cc05d073a08bc7cc954f017e3b3a151c46d10d906ee68496d88323015417583850ee25b4410b80331cf65b140c8415980ba00bc189847d07861dc43bb877902b217ec71c8e3f1c7a1ee431e8669070a16642e185f311be238449893110f4e1e8c18c83210f121a8c79c88f308da21b43858a7f0f9d056602e802f073a0f0c0dd86fb02b106ee1e187770ef2339471f8e3d1bfa08bc3de8ec482b31ddc7d7948f1f4d017618987012056404c7e3839d0ef61de40ac86190eca13ac2878f371d660174377902680bb3e8c0b1803300ba0f0c33781bb07790566189870120560e740178ffd1f463f1c38b877d0ef60cbc2bd83390b1207a415184e71e46080414084bf002e32ec31b8eb30d12088c7c2402f873a0c4c380802f20263e8c814902b29ba3c8c33a81591f0a05b61118eb282b31ddc32f877b0e720f0c3be81e90d125af40ac86370a8a150c0b6895a8ceb00bc38090290cbe1bec8128fc70b1a15ec22f8ee108ba12c621b8cee805f19d41ce831307861dc437588f511e623e49ab93d705d652b40178fab1d0a3f442588ebd042f19a401993912da2557c9ec849f0b8e106c2ce8216805f0e741e194dd0e423cac7cc8f131d4601540178f2d82da01e24ead3210efa1dec3bc89d519d218dc34486811ef23f3436b82369e57537432f83c30ef61ddc39c84ad07425a3c01d8e909d6b16342c1857b0b121bec9e246eba95a19a41ce83c30dd61a5c390d4dd0cbe19a41ce831307861dec3bb87211f5a3e64788803b0e7212b41d0888127ae3cac75a96bd1e6213ac02e83bc9e573dd41138e9e8e4308bc1128e9b02b3537432f83c30efa1dec3bb81e91d823a4475a86890e725af474986370a8615140ac895a8dd70f0c7d58697096308bc75e439d86261c041e18e7d073a40a482586692d063c2c7c886eb11e612c434a46eb9e163e4402f86690ef24c849eb83bd09d61da415588fb0963089c75e439d896239f4189870107861bac8158fd50cd25a0c760869111ea4d5cb5b93911e5a12b40bf839d09325b8a375ce7d0e020f0c39086eb09ee3c8a375cfc71e163e1402f86770af61de42c480d5097e04ac273888126424f5c37593f90d0213ac81387690556083c36b8e628e433c2c73e83c30cd25a0c3908f7909ee5b1c7874f0b8ef61de434482d70ecd1c8673e96830cd20f0c3bc84f71e164fe4275876905561c8447d82271d223a8c14896b69e175a0c334946a8e435a0c33483c32642486a375c77b0ef21d943b384eb05ae4fe47c244b18e02404c3348e7d20363f0c80983c3096213dc78f44bb99ce338438f8cb8896318fcb6343138e020ee42588413096251b43398701070a0f0c73e831309763acc75e863f0d2223d4479935727ae5adc4728e911d2652540bf839d095a1c8225dd46d097613de14a841e897751b425883131cfa12543398701078615ec2c484e7097640a4791812b11024f5c472955f1e6e13ac0be8558897700cc02a8e7d0ce60f0c31f96e511ea23cc47c935727ae0bac47280770786089c25d812b1e8252947c844bb844e3c2ca528f0e862739f424a86730e020f0c7e38ea32d061a4447993d711ca557c79984eb02fa4ee41e18e7d0e023f1cb4186730d2223cc9eb88e51e6605f4751955f09d64c8447a890b1fa21c2424a857b0b121c9c139831309ce1562189c17d292a186443783131ef20aac11388fa896351b43398701078615ec2c496df1cfa12c47e396830d2223cc9eb88e51e663a8caaf84bb09ce525430c886f1ef2089c67244bb89d605f42ad44b19cfa19cc1e196e302fa1bac31f9569095a0e74b738ebd1e5600cc25d84b12dca23d4479935727ae13dc10456e587861a4227bce850ce611f43b88583066a1de4aaf84eb09ee106c2ab88690bf6229c82888c502ce02a4b728b7eadcf12b431f8673097e1a4447993d71d22557c27596e8adcb1e7423c55698dd618fcb71817d1cfa19cc1c283c30af61624390949509ce55a475e8e912d8f0a440955569a7225ba4ab488808e4318fc1e186190cb621bc3908ebd206e3e449c893471d111c8631f87090d2223d49ab890b2d1e0e841cd87212d8e3ada375c7012dc605f473e8673070a0f0c2bd858920523acc32487092dca220444393d7121a557c27596e72dd2139ca4a86190cb621bc8128f8503c61f3c35190270dd640bc3c08720add3126c2ab56e7895a12fc1ce8f22adcb19241e1812b27223c8c256839cadc70f0cb70c583066a59eab6fc6730e020f0c8098fc30c7e5b7c79a946b11c95b7e7e18701202651b475780330c7e0f0cb7096df27b21bec3779357202e406447a8f38adc3160c1dc87450b1214643398779238a33a467188f30ea24c8447d8cc505aa3e02b6fc58d0b0615ec2c482271f0221bc37d8619278b405c22f93c4adb708bc75754ada036232e32f88caa8db51b4a5656d9adb23372a56c7010dde409c3808473017a3bf2a36d4ad0ce60f0c31f96db2dbe1a4447a88f326ae4f5c4728f311d3e00cc11386fb04123dd47d3843728da) (q (ReplayFast.packedGroup 6 0xf0c0f4803b1db206147ff803726ae23d403f90090cbe3eec7bf8e891d5501fe7de8777086e394c7de863f006e4d5c47a8f3920061e043769010807700bc7ef96d51ff63ef41e18041286207fc139865f201201fc14a803b1e3501fe0178fdf2daa3fec02081ff0cbe402430c819b1ffe3ef431f838312260f0c3bb839d00fe34143bd877906765ac4806433b9e4a1c2433388f302db05b465289cd0d661f3a0b6c6b50d76275c3e7407fa0123ef42bd87770b123fdc26f84b519d6329c35d8cf8807718fc095833b26ae183c288402f805e00ec03f816d07323fec31f83b320120ee476c9431073a0a5478d96b726ae23d433496e4877300bc489807f02da0e647fd81851ffe19a41e1863f052200da1d9cedb073b3e741178eaa873300bc48981850caa05b403f802f12260f0c3be877b03d23ffc37490030cde1a8c0b786370cf619fc8068f7f07323f8c76c439983c619141c28779086e00dc44093d70f9e4fe43a38e5482df005ca2f416d82de1ba40b64319885e2a720b6c07f02da10bc218802f1226061477280b908d23c020b6c16d02de00ec3be8779072e0c64234839901723b341138e8a87333bc41138e8c86333b8405c84691df905b60b7803b005e244c1dc83c30efa1ddc3bc83190dda0e5c1cc9025205e05b473e902908221e04717416d9f0a05b47d1439980fe0f0c0c543978d0a1b7a18cc02f060b244c0c2416f805e244c3be877708ce05bcb1c9032831719a49d1416f88ce01fc1e18645085e3ae401993d926ae23d40b7803307861bfc82485f1116105be8138669274101fe0178fbd00fe05bc3748fc6830b1df43bb963882df00bc7de803b08ce11a47e68ef501d23de41138ea280bb1b7c7e6403b805e00ec489877d0eee0174b1c8fca80bb00bc48983c30eee0e5c02e818480ff119c7e6405d8caa0f0c0f4818a807700bc489816f077a01fc32a816f0c8a017401d802f078607a418296ab095a0e8473e888b1f3a1fb475580551e590c1606a877d0ef615ec2c484e72012339425f89db073901fe0b7805d007603540178913078615ec2c483050cbe139c18c866900fe4054804407fa76e4d1c03f43199ff640a421784bf19d50c160b7805d007600bc48983c308be0c141de8ffa860b1914334869511ea4d5c9db80371db105be02e802f07861dec3bb81e902de3ffc32d818b1ff619a48fa84ad097e1ce4804418b8efa1dec18c8ce482df05bc465805d01aa05bc270802f07720f0c0c5868f081a338425b84bf2035062e02e80d502de1384017891307720f0c1d98413097e33844ed840d08da0e620b7c05d005e244c1e1816f03160c141d98413097e33844ed846d07324092236c77d0ef607a40cd865b073a3b821d9c43119d612fc81b96a90dc240a2182c05d02de062c1e188cf2d025b3c209418b8ef61ddcb49416f805e244c67783c3090233942a68cfe80bb00bc489818b00ba10c4677405d831601740b7802f12260ef4a6e8413060a12b41d98eb72d8240921d9c3c303363a2c1d98ee0882740dc0cd8ee6860b011418283bd885e33ba0c5c05d008a00bc48983c303d2062c7fd865529b63ffc1de843708be3b621dec77d0ef6337c4ec839d8d3a18da0c5c05d29ba00bc80483c30cd2062c7ff83bd073a3b621dec6492ae200da1d9d6bf120d05be02e802f122605bc1d98ed9008a536c2588ffe876700bc0cd839d1ffd0c6634e8318873b00bc48983b907861ddc22f865508220e5e6738cdf03231aec6514037806e5a9a0b7c05d02de10bc218839703210e6632a845f1dc90e5e02283058caa117c182431993c618da182d4db1dc90646218842f078613dc0c28ce1072e0e640c88ee11d1601549fd96808323066c7d3902512063ada0c2c02f077210420b7c02f02b101760178f1b00ba05664898cee80bb10bc2188f2703363b1a017c02f0a4a232c0ac866900ba00bc292870107720f0c3bd857b0eee1de42c481e909be5a0c0c28fd10d2e23cc47b93d710c605bc25c8f1308263a8c25d84492abe09cc14a8fd509d614ac7cc89d5060a1864499416f8a4a16242bd84df078605ba0c2c19102b3017401785250e020ee41e1857b0b123f1c0ac84df205212d40b7c41319c1056601785251195017601785250e020ee41e1877b0eee104c02e8fc71d6601540ac865f29ba13847918741076605bc25b8297030a51d47d1902b04460b847c241598e0201747e3802f0a4a0ee420983c30af6162426f920720510176334802f0786017475182271ef21bbc37d8fcd1f963ce447993d7089223ac7ea82e11e65017602e86690e0200bc29283b908261dec3bb81590322197ca6e829709c21d020c8c6fb005e19a40c890370c223ada0c8c02f0a4a16242bd84df0e020ee420983c30eee1bbc0c88ebd096a38d4189d59b28d1064629285890af6137c1e1819120863ce447a93572a9e11cc10bcee701723c120c8c3c3240d056674f86fb27ce05643088faa82b314941e1858d0af6197ca6e845f09c23c4422e81591d9d0176380802f0a4a0ee420983c30b1a15ec1178ea32dae1bec02e865f29ba117c2708e9108ba3a2c0acc4b7086e38a202ecea30a4a0ee4209857b0b125b22017c3c306260e74017805d02b23f0c7cf96db1f3e39fc31e86690ee24d5447a88f311f24d5c9eb82eb042e3aba0acc05d005e0e7418983c30eee) (ReplayFast.packedGroup 6 0x1423e8913078610bcb65935711ea3a2403e822f1eea39f49d086670cca3e4c7c696b300fd01f61e18005007600dc9e196ca807700bcb6a838d000a0f0c3be877b03d206447e59025006600ec81986830c6e197c81b807d1f1219ac1138053034901f60c8802f007605bc819403b832200bc01d80ad1f1100ee0c8803700763f2c2188ee5005e5b54812800500660f0c113828b01723c0201dc03708fa244c0b6802f2daa00dc23e891302560014019802f2daa00dc23e803b082e4f449ab88f50c7e00bc01b847d12260f0c0c296b300ae199c348403b805e5b54002803708fa244c1e18cdf030a4094113936f1f1100be01b847d122600bc01d81851fd100ee0178fb700763f9401b847d000a104448983c30efa1de421796cb19be4d5c11388f51ef60e5c79c8fea807700bc7db803700763fa4217800500660f0c32293d911024c8432a83830efa1dec0f483fb28be005c31b867b0cfe070c7f78f7b1fda01f414b8f9a807700bcb6a8fb70caa00dc23e891307861df43bd877903d2066c3708ed50de23fac2188ff3153a18dc33d869d1c623fba002c005005e00ea002c02f1d4e00dc23e8913000a061475b4191806e11f4182416d830a3f2a095c185204901fe7c8857b0eee162426f8f81096a391c37687811f2d001603f838d006e11f448983c30efa1dec0f48eb31d723a8c31d8683070610bc31b865f1d7a08247458191274223d4479935712161d2c9db968702560e6c0028eaf1d22217c30a820d1d3650c413982950e463a7c112816c841b1a0c274806b05564d8c275850b0eae3b020c8c1911d65082631d919f26ae23d434881918cd63a6c0b7c06b123d01fe01b83c31d663a8c332816f1d1601fc8cf416f806e02e42358e8c80ff4d5c47a93a0806f00bc0c880371d6600eeb6a8ea6806f064401d807f005e0f0c3be877b0af61ddc2c481e9006e3edc7f283830c8a19540b794e11cfa3c542738fed025612fc44081c30c6e2acc3c086fd1fe5070e33186790cf619fc7f58fef1ef61a8c38481e30f9d05be017833506723e6c0b7867b0cfe3fbc7bd82e5044658820b7c1e90ef61df432a816f0c6d00de0c896d5006e070c7d18223015a3e120e1c03b00fe5b540c881c3204e1a8c7e386451cfa40a410490131d9612d4442888711fe2434381902f0f021af4305843704e650c477042098786160c19a8401111259ea01bc1912daa3f1c01d807f078600dc73e820908023392104d0291f8e15ec3bb85892026137c25a8cf90f021c0c817403780661914b6a83c31f4602b47c280530412404c7a9821b0fca40a49ab865f29ba00dc76f845f22290826b6a83c3066a1de419c84012da633a4286882719c653b481587511989070e377803a832300ec0c896a3032200ec0e186ef1d71070e0c8803b038600bc3778fea8387064401d807f0786070c73e86ef208600cc1c1863b0eee1de41068f8d03c619ac11380531d12184447a88f320324d5c99084012d6608249d38ce719d24114359874e841b13a415582d7208a199c38486910c2223cc80c874b08021d5c275891c8387064401d807f0c76085c37784010d1e0f0c19a83391f5208bc0e188652a960b8c79e8f8d198a0acc1064217832200ec3778fa9045e0e3410b41c38d161a1c7c681c32089085e80c83c30efa1dec0f482170cbe537431b8f290cc60a3210bd0192d76410a0c8c03b073a0a44332807f07861ddc189839926ae0ee410b852508020ecc1178ce7067a00cc0c88208842f01fc31d802f078607a41de822f0d2a23cc47c932105d6085c7e8865f1f765ab403e8f78842f18ec1e18033006e082410b901b0cbe3ad210bc3c3006608bc0bb85171ea6531c027821703d2197ca6e833a877b3e647cf8fab0a2e537478843b9807601fc148839d0cca0c4c1cc935707860ee41de8f991d963e7a1dec777045e341438b93570f021c0c66643b9807601fc148839d0cca0c4c1cc93570d4618ec1e187770a4a10041d9822f067a339c4e889d30e3259e21d9c07f0c760f0c2c183351f3200dc76780b911890e66332863b07861442189c07f0c760f0c2888ea300fe18ec35883c326ae242c01b8e8b08be50c432f839904e63af425a83130c150e76148866500fe18ec1e183b311ea23cc9ab93211cfa0e741dc8ea31d7a00dc0958e8b2cfa3a421dcce7d26ae01fc31d83c307723b8c7bc8f91006e04ac766967d1e1d0ee603f93571cfa199431d83c3077a0f240f1822700a64e9c15583b887933de4778803701723b321dec63b1fa23c1401b80b91dcd0ee633286a32ac64d5c31d83b90e12278448843b99faa3c1c01b80b91dd50ece03f863b2dc90a46332807f0c7600bc1e18fb71d4e0ecc14883c3006e3b5496594311fda0a540958f148767199431d83c31f3608bc8e288f511f24d5c17580371daa02e477b804f02e2531a1cec5830b121a2c274806b24460b5c9b99363080214721ccceaf08020f2219dcfbb1e1d01fe017807f0df63fa203fd6d527be1bbc1e186fb1f9640cc3328eb7006601fc19d840107325acc02b43998ef233a43ce870320810cee7e583c3202e025c4659036812f14849a393ca80ff1bec75b803307861df43bd81e927ce089c7c4868b09d221bc04b82ab05ae3cec81b805700fe100480b84f111ad01fe345886f2dc100ee7de802f1fbe5b547fd863f1226)))) (q (q (ReplayFast.packedGroup 6 0x1a2412089fb086e490c11092a48d1344d411091528d0b27644f286bb139d197e08a865e8cf3045433ac62d0c4e1b7a339c481090629ea337d697053d12d61c5839101f612d232fca6f0f7e2b621ead0db07aa439a31ad5e729cd185630a85990be623849888635134615940e889f08cb716b432d832d26b10f561ea910487333ab426c950280bf0e6402f897a8cb716b40c844f789ee192ea8e951a8c931afcb4246458c8a547c4ab464583b2598231aca5d03a226ca30ac9cb03a229d227bc38d071613dca9083d50c230f8c86944f7871a0e2c94c8217257d11d61dd847484371f04a27411594de18d4305821b0f86045430744df91361b9a10dc60b097e2a7427b821a877b0f3c1de421b94de182c0ca821b09be183a10dca6f0436183e0e889c48437182c20d8481043629ba1dec55f0309086e1bc85b50aea17041de81d9270e07040548971155e4c94a93821b15761b3c2938479114a17ca305ca6f0bf7075c4cd447da64a11f2290c1d903ae250228bc3bb072a4a62288c6cb28a913de2cc8597154113861c685db026e54d4b2144df8ef25582266cead0df21e621cec4930b6e0e7214bc29724de431225fc38f071616e424980a308ad12ee1ad873a835f0d6c0d744b58b6a139a258c20724a911f631386310ed61d9c206c3792a4d100e2dc94fe852f42fc1f183ef24d104361a4930080bb0d3c99d8ed6804f017401385250b5216cc2d8857b0afa0e3c266862d0c3e005c012810d052e100c0cf80a70d9a458420681d5129e1aec4bb440d95921aec5034403932a26744bf83818b820c662408564852f0434316861f052e2674366897f0d7646fa14bc10d002e00941c080a703aa0a5c88c410d952e262c0ea8960804f009c02e405f873226ac0e98946804f017c4cd8027002e043418c897103aa2b0a1c0ca07002e009454b80a7012a446218cc38b235e18b430f85f70b5a16ac8dd86cd063246fa02fc62d0c3e005c0128381033e017c25f896513fe075455585ad0b561b345598a8f014e100a02fc381033e005c1c580252292029c2d5805f03aa25c21c0c62d0c3e0e2c4c7894112fe12fc4c381d9132a16b42d5899d0d9a262c35d92b8852f02544a7428b931229ec04a89f480bf2aac06e896a80bb017c99a829700ba06540cb828b0936180a14bc38b1fb206540cb83910626137c80f84b5136e263c0e58aaa80bb0e2c02f93351fb20e347f88195032e3b0c1eb805d0aa613ca02fc339065e0014206805f070211f40028f7107163f6c1c88f2f09ce0a5a23ec0051ee205fc7d7827f14710e06153817f0541017e1c58fdb000a0cbc19c8027002e017c25684bf1e5e044415083810ef218c4313876520aa00147b8838d1fe62b6455d875109f6293c7a282d513c611b67cb821f1d890e06206846d0a8e056e561897103b229ba02fc40d155e0e2c7ed80051ee219243bc86270c62017c139846d079e150c01d8765110e056c82a405f947200147b881e107163f6c324838d1fe61de431686270702009c00f863104fe3ebc23683cf0a8600ec3b28881270a415499093d70ce61c2447288d51e8a053416a82ab1f2e017c10786d50dbe4122236ca8508bf0e347f9838b2d39104e1168f46881b0e2c7ed839109be55bc81043d38dde1faa1e4d3111dad0f0e2e193fe877b1f0456943b9a76a17ca1d9c805137d0e8656c87bd15a50e761c7838b2a1d0e6e537899b03a625c21ccc39912ae071c4c34399839a07244a0431386260e341c58495081d0a462d68777071e0e44148433d867a11cc2339178867b4944234917c867706542d781908523065c1484313830a2a12167cac30a6e25c2164c5d70b5e1802148c5d70b210a2eb338ed0830b0a2c1c5838d051a1c040c2428dac7a0f841fb83ed25390a2e0c2828b0dfa0b24167428b830a0a441c5838d2d324ac4145828d05921bcc1c78391158614b42988abb155e16cc9ac832d14de16443df85d915b10b261c6838b05920c161e983df21ad0a2e1488ac3071a0e2c9588ad30f8229ba0c2c18505150b3e1c6838b2c7d0a5e25f8283145d0a461c58291052e0f841e9818507be1c0486b42c9a1a20fac87042978522061414b838d07160fdc1f6870125390a5e1c6838b0522061486883eb0e024382148c49b05150a361c6838b2c8243dc380828b871a0e2c14590d521be0f44874428b871a0e2c14583dd07d24a6a145c38d07164a8c1eb92bc8437189c31881372ae908362d59538830b06141c6838b0419085e1f79558841b082486883d921a508261f283d321b906161f68184838717e42fa9334834b120454e41918ef2175499a4185871a0e2c1f983e1253105be16782c882db192c01e881d2cfd056606f80db177d01de65d8bb701ba2c4a027c04f07ea01da095c735207d04760e481d315f102c62d485fe80ff13bcabd407d937602bc50d405d823a02c201dc03d074100de3a88d06805f160c2bd9690800b012401780ad007600bcb6a8005006e0f0c02e8fc71f0a00cc322842f03c6014c9ec888111161fb403b82231f4639f481490ad204e01fc338807c80ff3bf4235902680fb3f1c322838308fa019485690270d461f3c384902b0d0e5accb66405d8076001401b83c30efa1de403e8f79044e3a24479932100fe10d4769845f0172186477a8ee300b901fe01b847d02b101f601b803b005e) (ReplayFast.packedGroup 6 0x190481741499f5e00147b88ec5045200c419a877906720e3c155839104223e5c171814900d23fcc47d882510524e0c17594871e9a4144810839f0676568c8174211871e3b143be877b0b060cd4031806b04223fcc284839d205e0f8c462439d9f5e00147b88ec504520cbc19c86510ca658d4828969d04fe32e21c8c33506720b9403382e6871f3ebc0028f711d8a08a42c18589071e01ac0338ff31e8a0e4482a8523056613ec66343918ef61de4a8c438f871e41541c8839baac63fca1c8c38f20aa3e5c7d780051ee23b14114877d0ef219dc1c88829046e520c7a280611e12094cb45904887233e5c33b838f20aa3ebc0028f711d8a08a4018877b0ef20bac9c28f4d20420e448289487102e4c8411b94831e8a01842878f090ede094c340904887231ddc3bc934128de51242568fdb2d1e40ba1c7cf97009a3ebc0028f711d8a08a4018807b104a20a49c18893290e41441c880691fe60e3c16743919f5e00147b88ec5045200c47cb804d00f620a41758f4502c601ca1c7cec508925a74a379020871700143bd832f0eee0ce41c5438d800a3dc43bd877704e609fcad690508717194433795ac867700147b8877704e609fc13e9051088a3cba189c8f505390b3e19a83390e8a0b949ea42a3800a3dc41518faf04523b12151c017000a3dc43be877b1d8a08b410f902f1f2e07ac411867f0c6e194c148c7011fb6160c19a901107d259ea134cfdb208200147b8858d0af63bbc22e82411a6903360669339064e4c1a00fc01f2ada2f640e48c5e848f07c412341a5802e026c1344191802e027c7ad418ba32a41e40aa908a82b32c8466082ff19b101de0ac8076830b2be458b81c915c1056e0ad818519ea14bc67941858a6614ac67d415b96362c7c2938b1c804f58ac01340819caa1efc70240279c1a38542958b6e804b3a3c644858b1851007e00f81cb03a22f4200fcba703ae317200bc0170c4e18c400f819502b600941898549067616bca8695f70eca009c81c85d70522196c99a86952095009e00f815b004e2aba02fc3bb2589009e012818509e60c4c00b8549003e0e341c58abb097e126c54e818b0a2d009656180250c1e29ba012c65f004a005c23e8ad910c22882012c01708fa13842e0801f02b612fcb12893b11421acc0d285f2803f29bc00f87b90cbe2b0c012899b0742072414889c4804b0c4c00b85490102017a00fc2cf14de005c00f80250c162b0c24d82a308fa1f1ca558191004e02dc8c542a38c162b0c18980170a922b6455d860b15860c4c00b85490c4e18c43b28081059e29bc1c6899b0392271454290390776196c1518a20859f29bc0c285fb158506160c2801685471b5c96941f3a86e540a0e1c8bb113906162a9831282b7041c00b861f0c6206ac25d84b4822b17243ba849f0b2a17cc46f893111821e9c3d184fd06420a8a02fc5d500bd009e040838d258e11cc9754017804e2a1400b8ac30cbe009c0c282cf077a157408a8521030a065425f85b50732117c99a86730b7a176c30a4115804e005c0c2855d158604541c783910736587c2ed8644802f009c189849b002e0e740ad81f3080e070a1cec7c90626126c0ca84bf038607cc316861f0d9a02041c686890d0907ce1c6838b0ce9005e24d80270c4e187c00b81f30b5e180c2eb84f30d3e13da0f9c0170936009c313861f0d3e13dc0adca5712b6074c4c4401789360c4c013801f002e00940ad85d30baa175c2ad81f3073a0e64053830682b7126c00b80250c06056c2d585af086f029c060415b8102007c01286030b5a07cc3f580b6804f056c1c6838b092e104437f84370c0616bc013405f8f6a1ebc1bb95fa804f0c4c013805e886f175c537843712e11b562d683590dea4d62013c0810fd6187c1c686310a9a175c14887390c0616bc0f9802726064b5423392ec8a4314844c381d512ad1afe3dd944a8d7b521410f822d24c11ad629383b88d672abc2938aba88fb02047c785dd08f91a565698a390e3e2aba348d0f5043e495a344ca7b13ea1aec54446859fd240cc2338ffe8cf30f6c1fa90d0880f0e341c584071d523a9475046759ada3f7c75383e91f6d196e5278ad90ea22aea27bc38b09ed123e99f944a8103020433c8ac3067619d221bc1cd13890a2e2cf849f01be53aa106c5d703ff0dd40e040818cf22b0c040848f0dc608320f9c3a114dd02065378675010210da0c8c4f308fe262c0e489b2831711fc54240818cf22b0c3e3861f003e005c1c580250dc61ba448f865b03fe029c0408685031610d4217914522620884890418b802e187c0ff801f123e1ba433c8ac309360e341c589fb031645cc2088a7a831719e41c6838b03e609040c882212262062c89941918cf20e341c59145229a062e1e888b08103005c01280a70c3e07fc33c8ac30f8e196c189838d071602040c885a90d121a444c5869503164acc8ae92cd07a2074c145855312c1062e1c6838b04424914923913707a2062a34ac38d071645cc91492092422062c89446918d221a541109209086244a234ad2b308624572348d245086244da344c017004a029c30f81ff071a0e2c4ec897d13b627944e794c9012a45748a391291e8e453a21bc6791586126c30f801f002e0094a8386e30dd2247c0ff80a7000610dc92792e122aa08844ec897d012a273a21bc0170c3e07fc001838b0d0a)) (q (ReplayFast.packedGroup 6 0x64c05c8ef0857b00147a480310cca134206cc66501a34e9c99088f32809016601780070072064c37680051d363ae474b866b0c820884a0288f52706016474680b9000a3a5c74581f70df23ada02cc25300b20342017c0971ff600e43769027000e00bc2c18335118a59ec03084672d723f92003c097032600141978339000e3d8c7fd8f85057a05e475996b307d2087c018902b1f8e03641058f3702fa14349f893f6857b3fec80983f31d650ac615883f507ce3a8a158d5e31d55001e0c9800704f73dfc1fa8e9a800f00e437680050cd6001c00190030c82088437c86931ffe23d44799383264207dc76c8eab1dc602e477d40078072025ca08827b000e5acc0bc40078072504413d83f5000e3b0213dc5830af617fa003c0390ef21ddc37c83e707ea0bbc002858d0af6001c38b820b08aa3f2c7aa822119b2341c6828cef06ce10cc086420b8ef61ddc32e9688800f00e437c86ed05de0a4475e87090cd6078c00287710eee1de475c8e971cf23adc11086a32d4223d4479938312224c84003800915ae29b456888dd03f2082c3d0834906fe09ec151d5c510ed0a4600286410c7a3daa134d6b507ea0fdc7fb419380721bb404b936f032608667fd902708ce3f920c9c097032600141348003200608641168eaa84331de410c4269812e4dbc0c9829104d10a4e0028f69045a3ae2148c00508ce3da47768eb884d300142c685830af61de42c48ea7241a3fac116821999d21b5c6574211ac1621da0c9d36f02f3185c7fd8eb307ba3f920b6c6692809031e01e938303f24d5c01d81e107061ddc3bc80c70e36390436887ce829312b439e40e783f212b42f240978dfe00e601c80e7012e40bc0a480051ee23b1410f8f9710460a4201cc0e7012e40bc0028f71007205e4a544039802e00e47f98097205e039c329935d20aa00147b8877d0ef6160c2c490210a3213b40b68a7d0c6e05e633f846c82db408404b902f00723fcc1ec817881cf339404b902f00723fcc76283dd02f1031e01e9357270600ec38f81f8812f00e47f98ec507c600147b880970c8250941f18055000a3dc401893fa812f00147b8822d1d8900e615180972042031c01c80e7205d00e606380051ee219040c98f2f00724e0c47a816d20aa199c0028f710c821a4a0c9c0051ee219040638097204216342bd8eb109ae19644469041084e064c777845b048207dc40d88ff0a2a5b720c9c0c7012e408426b888d0326113c80883f51d89064e2c18335032659ea01cc0051ee200e43bd877703f21834139941b20a1064e04b90210326031c0b69055000a3dc493b850d0c321f4475890511e5e3c949c4860c832705242c1833502fa59ea063c0972042064c063821111123d12108c583066a045cb3d40c7a022064c7ed8097204205b482a8e870efa1dc43bb877919ce33a41088cdf085a10bc21490412aae1b3437a8ca324ee195c371902f28963d148289049125a1c24792879f10d623cc06384af09ea1282108c193000a3dc47ed864d007a05b482a858d0af6109c22a86f5205e199c9a441939fb6064c81783ef1d89064e7ed8ec507d205e63809010812f05b482a8583066a0ce42c4852503263f6c04b8f450a3a13c448e8f9705da0af46ef83ed1d89025e0c9816d20aa025ca48902e812f00147b88fdb0c9a00f40a4877b0eee199c1f580970d8a4f2c8288f2f11ea0a64064817926ae0f3401d803f095a574c1344193832619f4817821102da064c345867d1f2e0a4c76241938a4a05b482a80051ee2160c2c48193205e190410c955d11e64c841588f450a3a516c48e8f96856305b40c9821902923b14149886f1f2d0a4e0028f7120aa40bc320955d006223e4175805302e601e210cc193205e08461fb8ec483271df43bd86530a124dca0b6c583066a209cb3d816d205e5acc81086870d421df43bd85091d8a194c1f68fda82db3b144138f4502925acc81080051ee200c4116805102ca0fdc03c87e326423c2cab18f97055656ea0a4cfaf1d8a05240b6902f03260e6c002833b1ee1064e82a816d205e05247628faf000a3dc40c98ff309d23ebc0028f711d8a08a4b108f9683271904114803107c61e34a128de105ea50820b6cfaf000a3dc47628229065e0ce4108902102ee086482a819320a20a8413f87091b5e28d43f8816d07c23e5c7ed8ff30ca63eea0c9c017043241547628faf042240840bb80051ee208a4018877d0ef619441498637032619fc7f982d11f2d0a4e10c90551d8a3ebc108902102ee05240028f7103d63e5c15887f1147e09f41f68f2f29663f6a10cc149289108460a4821128924152108c0171f5e0e340a480050efa1dec197833907160a846d78d9f146a0ac41598f971e8a19fc93b86371fe6194cb4e41499d8a0524817821103d60e3c7f98fbb000a3dc47d7803104520aac10c829320a219747ed83ef123a160c19a94972cf50866108838f1fe61a2c7628faf02c605dc7a292772041052610881eb071e3fcc7dd868b02923ebc0028f711d8a08a401883350672194432990511fb6521c40f93851d96408410c927705cd0e3e00b821103d61df43bd838f205e19fc1ce8636871f00147b88ec51f5e0cee0b8878c84230aac7d780051ee23b141148031066a1de419c8f9705ca0b8c4138ff311f62094414938305d6521c7a6905120420cec28781f9073e) (q (ReplayFast.packedGroup 6 0xce4197829f005e35743bc8db12dc25b140338059123e1b5c1494059800a031c7cd8f591fda3fbc78a80591e49031e1488005284a23d49c180c71d2e3a7c4488e90818f1b5c06c94d51f5101ee0028339065e0a7c3bd8583066a1ddc39d861900f5013e0738007006a00141978583066a1ddc19c804f05421364b06807b8eaa018c462404f806a039c0bb8007001200d407381790eee11149b78291000a16342c1857b0b12013c7a88f5502c64832027c583066a13ccaa887d70522064c03d804f0cd2078c74f8fab1f5a08b479288f511e603640638fa883c70a4413f89031d79064e5a881931f363a7c2098f98832708ac0b88ea71e8e3a8a0bcc583066a135c0bb9399019259ea0bbc583066a05ecb3d40e7807200249b787030c2d03663be8779072d025e24f80558b3e53aa01ac097000e00143bd832f0eee0ce401a80d90ef238fc07380550012001c002877b065e160c19a83390b120a846d7936f122a146471b817905ce05da0bcc7791c7e019c48f82930dae35f20bbcde10ea20bcc7d640798062014403c414983ee248a073c0d919c9025e06c80550012001c01c80e71f864dbc0028f5f007a3e7c11586410ef61ddc7f08f47284a09cc04b88f526ae00ec25687410cae405c9db87031fed039e06c80550012001c01c80e702ee19040a48f991f6e08aca1288f905d63d34751414982923e6c0bc822d1d3d05e61638e9e829319043bd85830ef21624115823f02920b1c7f68179007a19043bd877726ae4e0c01d81f9095a09cc3a086571fd24edc3818fde829319043bb8ea71d7a3d1ca12827311ea4d5c0a4803a82f323d4aae89151fdd05de002858d0b0615ec2c48f55241a18fc0028f5102c7240c74b40e7a6de015206cc00900aa03649b7868f2d3e3f8206cc3f707be4dbc7534059a712224202ac009000e00e4002832f067202ac06c826900b2039c02a81771d2e3abc75e83eb1d461974a5986f729620a7c7488eb702c63a2a0bbc0050b1a0cbc2c1857b067216241fb83ef1ebe406c7e1865d29661bdca58829f1e3e405c2b6816384fa090464f40e79f3e0fdc74f40599d360fdc7c04055800a0ce41978717054202ac19a80551d2e3abc13f83df00b23a9c41382e31d260abc65a4055800a0ce41978717054202ac1fb83e31ebe3f840188097290e015440b882726424e5479a40d98012001c068cce50157001406880ab1ea10346002822b044a3d22055c22b04423dd204bcf9f04fe406a03dcfed04fe3e6a02ac339066a0b947cf8f8100aa407202ccec1000a3a5c74f833506723a6c1728055843a554a004c0970011013e7cc827f1fa100be002802f1ea23dac1408f0c805f4f9413f82831e2100260028f63000e3e8c01c8eb3045200c40048f8500a600bc0278059205601ec4129383290e40a402a83f307d2404c1058fc680b31dec19a87790672209c34382e30ecd00be01c800700123e140028fa31ec63acc114833506720b3c815802f104e3cdc17194a0805f00e438186ed043100262c18335001259ec7598009009e00bc7e383e900ab1c0c7fd402f83d63eec7d18f3702c601440028f63006208a432e90291032521a004c1eb000a3d8c75980311f4608a40f0832f0672019c0048827123a3eec286902b0c72404c01783ed07e63f1c7fd865d0cb21bbc1509029204a409c13f94870e1228dc33686a30fb100be7d19013000a3d8c1978339005e3f1c32e82a1205209fc6d7402f802e05dc0028f630452160c19a9457047e3c8c81480c90cae4094147802e8013019c0f580051ec63acc0188fa304521ddc7f28055009e00240a980790fca4d5c9c19487205201647e3864d01ce4e4202cc0050ef60cbc3bb8339006b52cc32e829f0e7500267d1804f1d6600d4004404f8e0605e201ac0051ec63e8c1978339009e00d4a5982a1205209fc5a88047022205dc26b9012806b00147b18fa3065e0ce414f8034809f00147b18fa3065e514c0648035aaca3c8a004c0171d663f9402a80051ec608a42c183351f8e192419b8f2301920024017cee1007e00a404288c4801300147b1822900121f5401a93ed0c9d00262c183351189001e01c87030072001401780070c8218ec168400780b200e40c986ed000e00bc06c80d10012014c1558005009e0a7447a88f311f24e0c9eb82eb03c602ac7b741e380a600143bc95630ed213ac9fc8f59015700c40fc825100f1013e017803903261bb4003805901b203440048313047202ac017803903261bb4003805901b20344004866b03c64e0c0278910847300e40c986ed000e00bc02c80d901a2002415d866b05de1ddc3bc8a8b150e1a5c52a88f306920dfc99088750ea607de49888608157064c003802f00b203640fb80d0809f00e40c986ed000e00bc02c80d901a200243bc8ce90cd600143b8869711e623e499082eb0ea61b4c11c90031ed23a0c01881f911ba013c1a580aa80130aac06c80051e923e340f08641057a1994a02800900aa23d47bd95631f2607dc48886a3067507de3bc87491c7d03660028227045a3d22068c059005e001c01c81930dda001406c8f691f1a19ac02980d081b3016401780070072001433281f700a64e9c06c932111e63a24168c6f91ecd07de017866500b2001c0c98039000a3d247bf8031280a23d447c938305d6013c1688ecd03ee0cee37c8f8885a3) (ReplayFast.packedGroup 6 0x11ac333d071043e45fa32fc6290c421a7a2beca0903d607a430f87010ca21ac4120846b08ce197c33280b922fe087c2be84d08ccb419410f913a8cbf028c9c083ff22a1196e1ab88208ca307ac0f486910005193e84e864b85b20c3a209ca6b08262afa322d51b0c964b8c1f790f48c8353149209201043e433a30bc21f0c2d18ee0f581e924ca48d410f910a8c2f07ac31d421181221be431080150c66008c0538211063f0a3ca6895030c8203ec39f42118c8a283425d86490422271c4d786170d760c7a108c36503a20dfc5498211158919264cf81d1140512ee50687c709760dfc43b9311159e2a64a258a088c8b284c4f68a7114b208d41a986bb2852512a320c6f90c7918fe0f581e924b6489c10f90fa8c7b534418b463ba4ca495c89d8241086a27da31bc1eb03d2499c91c821f221918c61a9944b0d76314a316c003225e10d491a462783d607a437c86f50c3f1af4a4291f1044e48b230bc9af2896267a2bec1eb03d2521485d90710dd2094c886457b8af615f499e445f88be29aa30ac599207a3b5a164c5af28061c0c164460f8b52175c74e854f0e0617fa19bc929125e213443e943886270cdc1898a6289cb012402284e48c1b4adca7a87ae85bf151ca1f42db85be0b6c19f460b82a60c5a223c49f0b8e106c223416d87c605b22fec5a101c213122b9c5a3083615ca2fdc00f26e9179635d959e851f0d6cb254165837e06f42ba828e80a301440b294512ab90536009800f0299163607080968b1733645e281c918b106166838d050f7a336208ec1850b162e9408e8c508b17071c0e68bba8b13124c9c0439b8b620e6a13dc52704f5085e1f382168b070bd448443058f860c1215dc5db057504ae1ac812a8adf1944a0f444b8ba254a2044c44b011115b61b4932a8a430d2cae1427586a209d2127c253049d147e1b487ee8a3b554438a42b78eea0ada0ccc19929990db62e4836c8a2f063c447421986ae086228ac35529e514261b894f889f717749bf44f785de47a227ac5d905621eca276c7c30f2d005ea388017270d13861b2961c89a3260450981d70676286a236c33b14d507de1a381d706fe07dc43a4433886611b44bc81cd127d10ce4d38982872310cc1c88952850f0bc41318286899b0d6c2dd84cc897f1bd437f945489770d9c1b18a26896b17543da44af89561132230c76505d90cee19d84ae88bf118456a433b896a117c2a485d30c5218cc25d9039026e1d9c28f851d0aee0ceca0144bb88da265a25ac99708be1034236445f932e07244e0845f095e18a431990390ed61282257c96d03a6265a250c7c714cd122e36f870488fb12441c544738bae070222fc99708be11cc0e9896c88e740e4236c1c91381117e22f8a4b05ee277a22fcad508c2117c55b853b1495117e22f84618f7a2b3a22fc93d10fa0d9c4cb834706fd115624a940288a3126ca0144498baa1122227c49b0eb111263e385fc888b151c3024433872224fc0eb8968885b25cc0ec8ac48853098c41c41f7943607dc56544138f7e2b5210dc59904350ef60cb83bc880f16dcb3743cd8b861ea21dfc7c51d590ef63bc837926790c4e1898abe835f16ec0d743a18dae02bc987439f846a4f721cec4510a090e6e2458fa4872f125c3a14391872207640ea89828723264c0e98a62871f0e3c0b5817302ea41e21c7c38f218605a4840438f82e2059c8d1416182c20e3c0ae8167232d0e3e0b0908102aa42420b0c16b02e60584839431f925624bc41a887d2b420c7c1bf438d90c24c349ed438b8b56422219dc629003a12549b9433986720cec8d883e923510cee1eb83dd23550ce683e907b07a241fa19bca6b06271f0456743058d820c143da85750b024d6419586ae860b0c9c19993590af21aba179c0e727550b9e3af82a0851b19f48924209851a597c104830521a10b1e00c800f058d0b963b9859f10d10b4621d856f09850b3e2eb8268858f175c07f80b5037d0af69b8886c802f02cc00b42bb8952050428e42b18ebe1d6c01442af8eea11842338869126a1e8a150c5d90f5d0a762eb8b77002e0702149c3590f29021624b8604807f021401f801685234c4c147c327035900ee326807927da00ea13fc06526e909f622c8203000509ee24f85bf09fd09a62d584910c0509460978139034908fe3b590a50ec908f60218453076e08e632e879881131a9c0448424843b4eac1874017802e08f210cc0172c89082e00b938e83c7005c7fa4193802e583a0bcc0172bd105de00b900e82c7005c81a4143802e050a07fc0170db1039e00b8f8a81b3005c74c40d1802e54ea063c01701fd02ae00b953680f7005c1df4059802e551a027c0170e5900e600b9366806b005c9de4029802e18da004c0170051001e3e4839923c1001601c8007001200d402780590e060012017c4d702f64f32002c6172d2a185c19a833905c65a94002820b005e40341f38fd4805f082c017969b066a0ce417180ab199500be7bf83e71ef1001613d861701560ac40028339065e0a8419a82e32d4a01ec063969b196a00bc26b888d1042043a063c00506720cbc1508fad1e86031c157815f169901ee19c833505c65a940c084d700f5031e0028fad1ede09fc825407b800a0ce419782a10eee33046828ccb19ee5a6c38f904a80b3001c00480d1009f001c02780e7001200d49b7807b000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x734230846d094a2b5c1df89850b42037426143bf839a0e0c1c4819d077e1c5c23e84c0894b172c0e6818f07120e1c3ba8869038e11f62ce8a5b2a122612236c54d155911862a3854d088e2ae42e581cd155a063c1c4838705ca29ca223c5470b9e230c29284471571117e30488d0888f0e241c2811909fd10de2ed90ae8867131c2b184ca88271a9420987c10f7e39da209c6a51c461eec71243ffa52644141119260877b0ef495a83d7259d0ef61f783e325410566a1981588737106c28b4391870e0e2443441ed8746154407d8a8103da129402c869d082d0cf636b87e886770cec17a82f91b510cee5aa82f116e10c7e0c893ad011d0ae60758190846f371472e871f1ce101e60a181c0807719dc3268033007601e43f287e326ae4e0c99093d71dba16140fc88fb046e557c2ce834b046a098c15c8446819b0654066859086271ac43dc945485e7098ca2042c78cae1a9c0144015802a13d200bc015002d00fe00a803e856f005416342b1802a0bca128c01504a10a7600a82b08533005414e4191802a06420d2c0150349086600a821884e300543884179802a05e20bbc01502ed058e00a8162828700540a140ff802a03fa073c01501cd036600a80d881a3005406840c7802a031a055c015015501ee00a807a80b3005402c404f802a013a01cc0150071085600a88ec806b005401a4029802a00a2004c015001108461bb821483ef16ac2ff85810f4a028c9a7847c83db0e6c2c3936483d7069c0d483270aea07020f4c5b72b71078e1b8931c818716bca7d40838b52156a03ec5d7003b16b424d942a802b277c00a801d00fa1be437187eb0826189a03ec6fb0df218bc31082cf0bae180c2d686cc80471bfcada401d802a008c061801d0dfe1ba431d833d0fd6104a011c0c3003a1bfc374863b0fd6117a00ac083018600743808014803b07ac0f481ee802b020c0f189c1003a008c05b80c303d200540f6917100fa02bc0e88a1283db030c04181e3002a07ac0f686ff062618ea00ac01d004602dc0608015014618fc0f480c303d659cc17782110c75005606180150046029c19d94ab056e117c31d408383c6007401180b70c5e188437d86cd0c4e0304051865f0105078e00e8023016e18bc3148621002a078c041843309364784a8387c90aa61b7c34f87050d9610da0f7d51303db07b492e821f21f907b61168221216d078e1ad84cd0c5218840f58015003a18cc0f493452a12540c05f84bf28164274383841726e606e610484f28187030c358862103d618cc0f481b90f721bfc3e487c3036a13dc84e831f0eee00540f6801d00460e4404181ef061e0d640f1835f14d607dc4cb41ef8c5207ac31981ef06ea0ffa0dcc0c30d6218bc31481eb03d251540dc86df0dde1ba4a83909d0722020c1de85dd06b24c9418741b981861ac4a2a81eb03d206e430f8705017a126c0419387082506e635880c3067a1c04a2a86290c4207ac00a801d03d2008c34f827106b21e5c9ac8793014e15ec06080b70fd606e420986370ca219041c882990306101423392150c2e439a138c6290c421a7c35880c3067a1c04a2a8015003a18cc01182710e7e16cc9ac832708c21fac3da80b70b02030481680a688c318a40f5863303de07a420986410722020c18783ffaa4e04d423042718d62030c19e870128aa07ac00a801d03d2008c3c887930aea16dc19380a70f6a030420980b704e2190219ec6290c4218cc8f085ad0d3e4d643c8854d06b21cfa061c6b107fe030c33282b793da284c11a86ff0e061bb43dc801d00460adc9bc8459018202a405b833d0f8e29dc1b888610dae4c6219ec1e903d627b4531833d1042100c1938357038228a401781f1214610b62f68002867b27b450982350c5218cc1c89325147a0da41038255108224e44308a771f1e10343b542b794261c0c376862903d6007405c80a308da0e44041952b2a5a4e1c9b18a3d14ee081c36b833d2491030e1ff86ff0f7207ac0f480c309ee0adc19d80a309750ade05c8a0d09a2028c31681d1085a0adc4f3864927b64e1c43a89310cd10ade50686670d7626bc50a93872a5a4f6c11a8aa3056e2902333ca0d138e288c9c3952d27b608d456d8a51056f21d436b82b6885b18b40ec842d12961aec4ae44d1932e0e44268808303ae54b41b1938713ba07da061c3ff0cce030c50686ff0e061ee40f5801d03d2008c27b80c1015202dc3358997072213440eb932506c64f6c5018a4710ea08d410394f68cd7007401183ff0e06030405b81e90dfe07ac84e866701861f2c1388357077919a64f38861141d09c6138830e81871bfc38181eb03d20cec1e289270b5e17fc061909c8ccf0ffc381801d0046199c33485d7060d19a633383ff0e06007401180c1016e17743e5466787fe1bfc3dc81eb03d213dc84e8667014608442ee85d70f95199e4cb833b09a2020c1b185dd03ed199633389ec87ff0ffc33283128ccf29c435d8a588ccb18fc19d89ed14e21aec52c865fa956117a31fc49b0b5e1d6422f462d958a280c35d8a9287ff07ac0f483ff0c6e15f6374861e87ff1ac4314862103d600740f4861f0e0219442be846b22ee02e43168467242a4dcca4483ff0c7e181422c85ed152515f60f481eb0c3e1c04328865f0afa19a44fb846b086a199c05c86648cd307a40f5861f0e02194412086650172) (ReplayFast.packedGroup 6 0xe241c2856329be18fc46184ff022e07ac4d489a50f8218da31fc3830712039498884c10e3e28b451589eb0f82512a2b1c7730b7e024404f80990a2e03fca39856314b62a944fc8a170f820e4411a86d70ea2078caea8a428ac70e0c2b189ef13d228443e085e591b21a64430456387060e1c35d8441113e24aca2586bf0f8229e228bc383070e26a44d089b10f82145a244c0550c12192424484958b2a165c54644898c120154324856302a6125445b863f07060e24a8180d50986074424444958c92158c2e5818f07120e141c388c110da13fc2f2849503a2296a2f2d3450c7d125624a95030c7d125604880d50572179411e8481092a2ac22f2c383070a1792324c5630b96063c0f6838307120e141c38ac715522a549a29503047a167415c80d5098622dc460886d09fe17967da81b300ca3bca2b1c5cb031e07b41c18389070e1dcc2b1932f29be164c048886d113218ec0e88a050bca2a5231dc383070e27bc2f28a5a8ac7172c0c7863b08bf07b4554845f1465015630481ed0b721e94051932f268a100c05280eb026601544de8ac70b8e2aa4519818f08bd015606a864915a226a43e08054826706b41938651037a0a44099856301fd194605a86508cb354b431786518166002202ac389136a01544d246498b7e18ec31fc1d114e518ee0c781d114be117c51546378b3e18a222fc77307060e241c3859f0e3e117a30bc38307120e1c2ca86168c6703fca3946098c1225ba18fc62f06ea16d40de9313027e16040c8831f0b0918be05a947a872316fc1c483852bfe0e443ed83212a1518b63e087bf15b9188655887bb15691826294860183b229b22f2c6bb0881161601c89488ac7160418f41f7816a07da11ec35b0b7608f40d7804709ba0edc32c828e8a5307b456044fb840e0b1201fd473268a540c01f9386892b0e0c1c4838709290e461c48385072112ee2489402892b1674230c43b0386130a028c3f700a11146210802886370e0c1c385a325f6512a0f6c1ed14d90a669c3812509f507de0598039080507b60f68ad7063652ac54d41ed86362a6c24885ab071207b429281f70146100ca84882101aa2b4419383570f7a28dc02a8585155a041426b852908ae270c211829883ef07b4292877507060e241c283871332063425d85490b0a2ae42d085c911a222ec3ed84c3098213fc27e80d501c21c5c08b87450ea228dc5268267061659620f6c31b153612442d59403138607b42948461014a07da1e2c04326450df619383c486370c6c1be92e68637126c18d837d09290c6e228831b138614a60e6896e8637114418d8ad70c1254440488ad103da0e0c3de8529135a268423f85e48a53168c3ba81ed07060e241c3818f0ba221ac45a892d113e512c21d847f13e511462eb831b06fa126c058433d8a361a1c154431b8636175c1be833d156a14a455887bd0b4611442d7898d031a28643ba8389070e158a228c37d08a114a62d68600867b0c6c1be84510a5216742bb831b067a175c992837d084e07b456b862d0c4118a61c183891dae1c7c9f1452989760c6c1be82c8867b0c6c55681ed15ae2a0c19e81ed0c510cf61b383870a52287c03e952b15a202a43de847f067918b615b943d026e1a8428d431b86362ab40f686090b5e18a424d94fb09e614a62948ab88c532a0c29a896e8c1311844e1431b955a167456b877506fa0e0c1c483871386063c2e8886d116e248c26180d508c216bc18d8ad10f7a3b5c7b08a368c031f24300431b831e07b41c18389070e1f241ad8ead0e2e0c6c2608fc1116e173c436457b8f0213021bec57b15ae4c544cc862d0a9e1f1c2ea8609084e07b41c183850c5e51cc99284a10c5205f47e283af25420df4934462f8392270a316c1ed0c12156c2d4844e8c53049c250439187225362313c5a3021918262bd860915ae4c544cc46098a9218222bdc57b0a92150455685d3097616bc2ce8367003a126c31386030f7225bc4e18ad1141654d41a4944b149a24bc17c88e88c4f1dd41c48387031e17440e6886d12ea253449187bd289515ee3ba8525084e07b41c18389070e2ae42e4857b0ab62ab42ce86212072270c0c781c910da266445b950d0982130c51b80d50e3e540c5684621955a2ae42e4879b0eea07b41c18389070a0e1c3b48a4d0ea213f446180e510d2130c0c68fd301aa2664a6b89268af70d9c2a7896f03a626642bd8107000e2b44a1a8a0b0f7a4ceca254617a8f2130a2c2c54f155907b60f68a6d262a4b9c2a984bb8c1226620f6c4970c2e12ec2eb8743092e29b40f6838307120e1c5688ad7143e2ab43de85cd10c2167c49a80e526220b9476b818d146e16144cc83570a4a16bca1b93068c2f01f425d460983a625ba2c3c26706163c822c2c9c3120226622bdc30313c1158e43085cd0c25145ea2586bb1256227c22044f581ca130a268c5d7098f16bc30144bb83da270a252c6b1051d0efe5489509132107b61df80850f9207b224ac7c90c0912264aa8a5f288e26120f6c1ed039a29b223ec5af0bfd07b653683bf010a173c0f6446d8b564da20f6c7b915a21dcc1df818f07120e1c24a896f03da21b4491944f0e2e11b45568ed7146e5434230446d816215fca1d846183922662223c7b90c0907b656885a70b46167c4cc8a9b155a12240f643bf8aa625bc2a3852507060e2422380e51572)) (q (ReplayFast.packedGroup 6 0x1560f6805515810e0e0a181bc86374cdc14341058092427202ac999020a01545368401063618a4304432186b613b20a2c191268904160828ad100aa04140a28525288e25bc29b8a83039e540c07989c2828b2b4455c852f0bc904160a28104863725bc2998aac86330bc402e4145863616643b9805507120e1c2f181450706248c436818f077e0c640998320877f16641c383890ee601542f1831b0706248c436818f028a12b41df4383828a17bc2cc8383035603ec1a087870e2e483c21b8a5b14c23e542968a54886f0e0c256814503a20efe3d28494870705142f78a6d03a20c64a0a83bf1dae0e0c51d43bf826626d21c1c5271dae28c420689a486332a944d88a8d081a149c54841458bda17bc2f185990ee60e0c1c48387028a10dc1df886d113210ec0488318877f17bc2f68145031e117c4fe8a111342149c2068a008633537c18c83be802f0de400b44378b3205143b9838307120e1c491892b10da227c21d8091142254440c789a106f2549c20043bfaa2227f218dc05506360efa200cab90a4e2ab21dfcab9077e100429387bb0bda10dc0e88495028a27f422fc1ab2a22117c4d04495951a26c4244c1ab2a22117e1948327013e026422f443794b605144f744018a5e25ba1dfcab90a5a149c29780a308020efc0e88a5f2a222552200c821064e028c099896312b207dc24695a9278104ce20180a30b7204ca1dfc3bf2a222512099c0a501d604ca1dfc9b90a4e26d218dc1050f76170c2cc877307120e1c18d81ab2a22483c193834101221c5ca938787124621b40c780a30a2d0c6e0828055155a18a4292838506421eec2e185990ee60e241c3886d06350e1607c946129be064409d81828643063c4e1431b92460c6676b8a36820b18044b740f38bb6128c079810503e63d5c0688009078210da0f9c5db094616d40ca81bf26260a440688335243107ae11a81e2828b1aec18d405580aa26640a2852903e62ae4300832103d62534190840303d6257c3dd85c3063107ae3dd81eb070a16641c383890b861dd40c7886d11be17cc201848115350e1620185990f760e1424481a6870b100c1ab8495134a18dc4da41eb826e549ca9581eb06620c9c31643218f76170c3cd877501aa10040238561077e18dc2618621116e0c840c789310f52185c07c80eb070a269230bc6d712a115862da80f301f61582200c0d508020efc2da8eff01e604142b0c95503a2251426cc5db0ca206fc2b0829088031dfc0f683830c421f2c7eb43bf94be258c0e880f701d626d41c2c6512a5507ce56881f3028a14a44cc83bf14da54243df85c30eea07b41c18389070a0e1c31d86170b2e17cc46f88e110da226c21c86b1051e13747df8fb11f721364200855e8c77120430bc1d912bd0efea81899883e729b40a28529133201540e88617157a511c1df8aa7090207ca30bc5c30eea0e0c31489c92a06511ca8480d5136a08f44d886171f7e07cc242854b09e518a609b95272a560cc4193862903d618b6983809f0aee034c328462981ee03ac328462187120e1c2cf947909870e0c1c4859f098505162948055133205145688ad714da00fc304c1d113851796a23896e8ac71f0ca2a8ead0d8200d4173c6dd05cd07162ec84a306f203447c781c52b96148c2a181248ac30264068414595722b5c294814503a229b20a2c52913861dfc3b9838328e605140a09387032202cc3288585155a17042b080d5008e040c30b8a370e7a1c7c7e745618b32069c53683570f8218a451b44958b6a16640d484898122145a13bc27728950e46254814101e24cb20f9c59707060e1c0f995c9087507ce1c18389113a22ec0f940559332015430481ed0722511c0d5951106520c9c04f809908be122424a8a9f0b2e2b1a24ac1ed0b32168c54a4489812207b41c18389070e12245638a95137a28143b9818f0b961aec4368899088112260488389070e16fc244818f15a21dcc0e8886d113218ea097c12f02720642244c5631391117e90b865101fe06f21c8c60900aa122422f95032a7e03ac24a85610bca26d401f8659156a29143ba8a5f0ea21efc1c845e5aa064d1406a809107060e241c284c3116e22f4460889f2bfe179446c89b08bcb540c0759345012254fc1c1803f0cb217943a888d9148517961c188d915491586a8180eb01aa54fc0f6838307120e1455489bd098600fc32c88b7159a292446085c90ea213f224ac1ed092a2aa42ce8a9488bf07b42f285930ac2159cb02932f08be2b1a2f2c1ed07060e241c285e501aa03dc075862113922b1c55886510cb2130c9c38a53116e2b7446087512bfd18862f280eb01ee03541c183890ee6188426188b7117a22fc460889f0fc2192404881ed0ac618ec3168a948c9303e407580f701aa07b432489bd1466196438f8a49050e2992324c0eb01ee0e1413d81171386059632881648c4307b455489b50ca219649c38a450c422ad43a883908bcb07b41c483850bca2aa455889b5151a16fc2b181eb14be045c3e089fd09fe4d4ca2545e583da17945638a950c9218b4532464983da0e0c1c494df14661c7c502863f89824f84764462d83da0e0c1c38091140a1aec50e84411eca54522f2c3830c7e272454f8a730c92024404f809901fe51cc5128add0c5a1792324c385070e06a40d381eb0aea0c9c08b9313015212043e9463f8b7e) (q (ReplayFast.packedGroup 6 0x23c70b47d98b7e1f0c0f68a670fd61d1434086cf0dbe02a43fa81172666304c3718400857f0da415f47d7a476089c93f47d5ab1e3e3a11fc681047d06be0ec81ae8f771eec68647d19a5e159471142bf85f60afa3e7c5f311be24c43e2c86117dd1eeea258d8e835f389404787a11c2e06bc10047a3ac5e376a0d7d5330a5e06bc3d180cb8eee032a0d7c52f0b2e06bc10c893a8f5f12042f947a38f3e35e41c08d0a8f43075460c479f8b2e1e5624083b88f2712043a881148f1b120408a46958a7621845f04219890240ea065d3450132540c1ad85bb032a0dd431781910072086406586c10d291e2e49886758cea35da3c2c53b18ed1df636b8c66865b16ccaa2832c8ecf0a1c3b386e68ef707445b847578eae1f0462547719aae1efc69744df89be23823b7c56519351d9e43988508ecb372ca258d168eaf306c3dd8c1c8ea732743df8c808e9f0c04a1744b38d7612ca3a5c36929dd1d2605781e28e87165c4508873293d1d0605484ac8e7708d420d87398dae133a39bd61109e51cce44f86e68d9b0dc43ba95e48a331b3428c426b868a09aa256c37109590b7600982dc8ae71dcc2b946df89021b7a092c50d02490a863e182a0851714ac145416d845a05b235fc3430d7d15b61bc856c855f1734157424f8eea093a08ac527022901de0a980768e6302a40f1472d86c60d846b2472786c60d94631472386c60d9463346fd86c60d9c1b28c6884d70d246a0404f8f8607b41ac8707009e15dc3c986c701560a74135408f8dfa023c0ec8b848e431f04729471b86c60d9c6c447198dae3612047c481011d1c5624084831bf11c4612b846b04a91c2e5b381d5181d1c1e1ac804f0f291bce379803f03aa120460846fd811e1bde2408e048de712045b446f18bc2104a375c5970b2a2e0234bc597182119d64308e248cdb0d6439987928abf03746d2453781a20702079c34527b5023e07981d103b2023c58540bb8bb6128c1c88f57016a02ec2c2408f81e6076429b808f2a6a07442af804506762e7c5c28b3504ee2d1a047c5e1007e023c066455f8f7e1f045d08b0b007e2e7a29bc0f303b2144e0eb8af284ef0d2413b43918b6a176c0f9809f0521059611a9586808b176c1c88045013e026432880d1037d01162ed8391020605940688651008913664398842873b0d440c6826307390ee61dc886081e703cca9a844d96e208060e78c8081e717845b88201089a1f2c0e78c810bb207542f08379270e51ccaa880b30282034460c80f303221614081833b0d220c4439e9285251612642af444d84022dc40e781d51902178460c803f011d08065b88201089a073c0ea8c811c4a176c0cb877906f21fac533938728e65544046850f0166050428980d10b2230640c885b52c0e040c348873d0d2d040e1ab8103034d11365b881cf03aa32040668c1884032dc40ea81cf1c0a1e6c2f08c191902023c0668413035e24d49888e23289634ba0d7c5c30cda19d2079c5250a6e581c6fe810701e6126418891a0819b176c3bb94550b764d14a9f8089019a1362047c5db032a1f2ca0885bb06b64d14a81953f09b203c4a0480cd089a022434a4045a6260ccc0478290808308040228041035d1b8685986bf1b551b7e2e0908c8db315d4a0346d38bb24faa368c68728191b36170851a8bcb000c2f290c1043e48ea2f2c2292ced0ffe1ff85e5219e089c92046c58b32165c5c342a183da0a7401486dd05411afe1a7834d18350fae1fb83eb21a51af614e82a089531cdc25446b38946146403494628d5f1d1434946ab86ce0d8c6cd44778b82106c24084768a470aa429146a78b2a30d2333c6671935142e2cd859518250f4e38183d2867b04dc2ed833d2879049628581248d4b143ca3946a39c663b5c6d746a1808e060a34cc619076d1a5e19d8311251504967c781250fe91a5697e828e811b1aac046842486771a5419d8dda8d2b0cec5b082ff1b3d1a4e53386ed1f1d1a466d48e230e3e383a344ceff25a2483a342c26705d917962f283fe8cef115c3fc845a8ceb1ea4339c6d71aed1846a9082170c224a62337c3670cdb0dc4b3443d587aa2d941788b5687ab0be417f8da0877b0ef41ea44a9875259c2047c579011d113601084a9089904460088111035d192609d86488cd716542cb8c868cd31c7c64342bf840e0afa333cc8f0ccb1c7c638465f890a4eea324c13100110f061e0840e8c77052476b46378b82120430a44298e3e2e3217ac2f50851096636b825910c118b600d800f0221032e01080cb299d18863c88717050d09e6418834306c608d413c95c48c2f52ec49b46098aa611b2058c54f016110ee1ca843a89870d9c2614601874a11622f2c22f2b39178e5f58c05040e2f022b3c727121a14ca137c77b04dd15863de8e6c80ab218461f400d80aa0032005c055001514ce02a88d28a534c3443045218b3e1c7c3c54517a9ae223449344e5a6221dccae387850ace1482261c3631b2108fe7e4823e83d71b5c0f544b389661b9a256c6d70902219a232c1fb08ca139216ec19105b912561d3952e88bf16c40d283ab26150efe34383be886f02a4a95432d8bb2128c2d987770f224d643988327065a0054aa187b4880316cc01a879080ab29b429481d700a90efe9b193b300ca1fd21c4c5510746123420b438786ee1d743db43059eca51f20f6c6db0609) (ReplayFast.packedGroup 6 0x9766a7834302560d8c0d6826f046a09742d28095039239cc3ba827904ea21dc07987b90eea02540c682351be23254131839d0812397435885b326b20c9ca938e6706271b5c1b6425d9ce6097418987b9068609cc62095671be216ec1ad93071d5a572406a871704860a1a189c34304e63104ab38df1192a21443148e6684bb39cc3ba823506860d8c0c7825d0f7231046f8934528aa098c04886b1081109760c7825b84e6559c6f880f30d9a21da121c235109e212c41a887704920c4c079412b835a09bc12186a51a9e06341b1823504ba07243ba8c951b8a096c9929535025621142de8e672046397235ec84318dd09766e482670616072464c837504b91a966a785a506c608d404a81c91ce61dd413c883d04b73254a9680a904b509e61a3818d0ffa09e40d04243835a090c62085bb06b654fc98380eb0cb23252121c1ad04de090c0d6832d988254146e242439a9e090c62042e7800610d48fc4243868616ec1ad9307268a035404886a504861ee4a2a8ead0d621c5ca8a8833109a57641444243846a0d0c07988771062090c0f887491a050a8611a83430f721a94079887710625764121426f9b2609bc6a7401583da1f0c00a426f84de0b9c62081c9012a16941a28fdd03da1f0c3bb8c95032e1774206938706f2299c3f580a91f4202347e286cf0dba508c014823f107a1c4c3fe833f03420d640f34015865a0a8400a829d0e5622e2173cfdd03da1f0c2dd803f2a0a0d6ca2a93071d5a4d1435886c701aa1c5c04895672a2a20bc4198807107621341738c6f1b3a02bc1b594230d7a36fa173c345050e0a240f88cc884df1f0c1bb826f22d609c664a81c9188108fe0f687770b663f14138414f832e4e1c1bc8a670fd63e8411f404f8f860b9c02740ab83da1f0c379814f0ec202aa137c195268a511ca82835b28aa3ab4354826f0d8e1cfa431c34905e21394b28485faa22390a398d3252a5a16f439846138eea127c30987aa90a30d9cae84843a64a54b42de882981525492411c2fd00b91fe61a485a325fd1a96ae78cfe8b3b0724621443f846a210a182c305087d03b607680fd00110cb62a284a3065914066968095182d079e6e280e11cb907960f281e70a7d0bb619482ec89431d445b041c3838610ca0d6cb71035a2e121ccc4a10d4a4b9a0d6cb99168e06b41cc807d0bae126c2ce87b90c0a180c2d485010ff22e7a280c5250f720d8c250938728e61fac3a2850f0152045c3678501166a2e4c5c68af32846171c24f818d108a15ca2cec39900fa16744118b350d76512c491892b126220d44309515012a2bda411c36321662e8c57a8b370b9a1b5c430818d046a078c49c893d0152210443e8b7704ae03cc1ba824f16c5174635d8851289516761b1807d0f8e128422792e7270e51cc3f587450b52149405481170a1e1b3c2808b35046a2494a25450186c62cdc5ca8501171d0e665a3807d262a126c26887b91742218449a931107322e7a0d6c829168e208c0d687bd02920e66a258b34835b208c3ba85af093606b43dc86030c0a2cd45858b9f0ba60e640c7934528aa106c5c98b8d01221ac42ce8839105e54520d6c823035a2cdc3a48b0c8897174422541ad90461dd43e4801d268a51542de80910d62218449a88312a2a2bec0c781ac90ab5534a2548519efa24aa421c63129ca248a2b6d3db10ea20ec42a856c9073171ca7448299616209e0e48af28877167420d847f08751d262e8823508971b5c3a442b5856a112a23ac5c7083611fc23a45378bb614da1d9c18d0a0a127c1d946bd8d9e1af2412cb3b0ea22d0a411d3151741207640e82f726f9207658a82fd1699138e2d484e290370bdc5b04819902215ca0d6c7c9000e3ab400e91e12a062cbc38b85d30a4a03542ce841b1662127ca4040f186ae3d84078819103591fe63de8ba08a03171c24f94230a02232442143eda54a4b641f690ea8fe32bac5b580e1169d0446a2a86c70b7607b41ad81950ef20ddc37981108fdf36dc3e08da28e431c84702411b8236299a3f1c7e304751fa63ea84248ed751cc3179387027e0644081c1030ca11bce3e181ed0e0e19b630c876a81cf075437940ab8eba039c055866c8ed71b7415846f3833230aa378c1991c0a179e0e68c8a893b066463c431f83b238140ccc1d903310afe05484ce835f1f040e88c9a83331bc410081af0f72299c3a287eb0d9e17740cb8779011e07542f385ef270e51cc054808d022e385c36f88a90fb63a04280849d0b2230642da8e0e82f3033ca67411b8ed61fac36d8a6706f2065c3bc8713067e08ec7d086f281b3046c06c411185621b740cc8179015609bc9df81110475050e08d87512665036611a8263069607c415f95f110ad00e6317831f016603642c280390652027c0c8814324c51d4e35d947c8de306bc3dc808f0bc21bc43d094551d5a1d4c2f895032752032c3b48e252bfa1e8c37d92de8ea706bc0e787528fcb07c49b647d98e3e46f23e8c0b9268906be0ec81ae894b1c5c25286e68de73ecc3fa41af835e165c04781d504021f44379803f182a16fc29785f311be4d7c46087d88fa306bc100808f0fca1fa4240852f0b7e1f423f4c5dd06f255449c385970bc234ac70c80b30d76512c495841b09020e0444f843f004e02442c247e583aa30545e88c1b0a5e0e0226fc4df0be51f8ea6587d48fc3)))) (q (q (ReplayFast.packedGroup 6 0x18846a88c5f1a5a0d9431341a3837210540c18fe726c6595c07d81a3076e0cfc30d8086824f544c0f8808b1aa234f469685a3069e0d9497f4121861e0ddc18b80291b8a33fca1880bf01721de435886a90dc61be4aab83eb02420b4c3da8211059a0b641ae81a30afe027c04c818301a6353c004806d024e154411b873d0c410fae37186f904390f961f283eb07d90f961f283f107e6435a204d28f218e089c91f43dfa1d648f41ef90dc851b5974874410b8782219c66b408b8812317a012c10b004a022c38083fb0519022e012808b093202f4273820303fa07ec30c800f26e633fc6e295cf052e13ca273ccff1b8a42748c295cf015a13cc19281f1213e47dc1f191f28117022c012810b051b33fc6a78e4d051a3712173d1e700050a36ae781f105ce447a012c10b061e009438086ff07f61ba43fb8cff1b8a03041468e4d1a9e07c400184e7086a44ac233912289cf48bc2339210804b0c3c1bb810b0052009424c87030dde1fdc3da93ab0afe15d416c82d7062e33fc35282031db6107c273855503051a966a78e4d0d4a544c2cec6bb1ce111766ba8e1f02df08d43184025804a022e0fd80638022003c1834025805233fc187810b018200940748d4f1c9a1a942ce4025862e0ddc17787790e0a1ee43928cff004a30cc05694a31286018c3db801101161d542ba816f0c320d74a8881a9076e05fc20b845c8e4b371c68a8db31abe09dc6d34025804a576c2ce40259c9e380c012872700ba217a386c1f1064918860f8923723de45d412dc25304b516760019513086a4474893822720b5160e0088eba89db07c425ec47f00050c4e00f802503e2544c35d859d192d042e189860b0215084610894a32695042e0d683130df21b8c3bc830f043a0ddc3fb87b50aea00a4187810b0df612f4a8880c106ba1ec416944bd80520c3c08586f50df6555c06087b105a60d740d4817f01ee4e7c0dcc417288a06e222ec2091c710f0618083031b4d0c4e01495570dea1bec189432598be02bc687431399fe464484e875500c6030215ac0c927e90a86a7880c084eb02e49c3426fa78e0702126c4990a960f020f3d52b28c219420bbc0ff0aee15d40e081bf066202d4328817701a50336324824c8053387406680292a121172014cd4f1c3a079c137802906b203343cb87b9068a0d9c5cc823f240a0dfc43a893110c2364a137c26f1c39097e1b98775046a1b5c05787cd056a097a137c86f019a00a41ac8821188107ce7108c45039232620f3c02906b203342768e72828717240a1411b8dae09ba066c0cd1c3902ae3e180ab023504ae3e18312819b07cc01482a10256054c0f382752062117446d8e5d0f36054c06687690e4a399c2ac955b0a564a3213ac12b04ea07ca0f3c12b02a600a415081f303ce39cc08dc3590fd6013c36e811a86270d640f6840d029d0a860f980290f721f0c09581d31ce609d46208df1008a041c73384bd1cb909d60e980cb188108fea9681350c5e0c2c05980ed030107ce70e82a1100e06b20f3c029015639ca0afd3170e9503661a58235062500a60148d4e811b1b2c3e1916b02be103453384071f8a1db2014cdc51c3a03640f381f32ace00a4a2382a10d96124c0af830f04e201ec3b494e3011a1c94aec91fe80f71514251807b04b902361a58d971be63114681823504c606340f88f4f04e900560cb87c3002a177453387eb270e1b74046823e8543054c09541f3805203640a981e7026a18bc07782a10b6607ca138c2032bd5096e4408cb083cf079c4378e1c81df09b4077926283cf00a406c9447188100a66e28e1d1b2621ac06c858304e200a4a71834b02a608d4620818d1be239cc12d81e704c61dd43dc812b064a16dc365884d0c4100a60a987c303da103453387eb1f8a1b74014870d080e04aa440c46b2cd521ae06c815310d609c62c182711c3921be0e48c9490d754b499282a10d96124c42bc0b926f104ae0958e4c909f4de422c82150f65160e06c950902a60a86726812b1c39036670e80d910ad07ce36584930679057e3e181ed14ce1fac340840081b3353c020884f10d63714266803f06b620840d69503062240c40af9455019a1ac43b493a901b21c9486681732519057e9a287d1007e0d6c41081ad0122540ca9f83110f721bb437f815f03e60a846ec8e210b063852150c2a11b25057e31694130426057c84e9541196121ae1ad8821035a201c70e484f9c3a215c1ad8821109e06b2433c2ff197d219669b83bb1a950cf60d2833c90af11745cc484f8196201e0e68c9482231f0c08847ab86e25402395ccbf04c63322394c5510311057e394817102be425a394d0c902ba474a389c6cd12691bce6cb8df3040e340a06ccb9d1b2e37cc73480d91a050e0e1ba83828d8f12342a88f728d4b07c46e244cf8b9a1b5c3ba8931107651fc29f445d83a63102204c1f118ad0e76101919108b90db624680c0868f0dfc9ed83671b2d0cf622c845b0756108c004432d86d652e4a11404186b616eca46804085834c7c430426f8f5622ac23a425d867a54aa095cd931a9e06b4095825d04de39cc1968df11b8a481411a836303920b0464a81372a56106c2e686d7015202d405984cf01da11fc0c1854b1c710b061a385a5031a399c2e488510f72236c72e827988361b5c3094275840e1f3441e885704aa0b04054952b0e51) (ReplayFast.packedGroup 6 0xdbca2182631bb20ddc05781bb0d9e508c41e8831109655fc14480d5033e100c60b4127824e07ee0148e708377124c00187050f6a4de436c80b9120a2482093c0250926019c35882710f721e04093837928e609d434980230fd60b8434086db109e068e0d190a9036b48ac11391ee824f019c3c087730d621ee46c98d4f005250d4012849304e207c40da8c95024e1b3c9d58705037615bc8fe4127815e0d8ca1181c9107a049c62041bb86ee0094249827100524eac38287b505ae15bc9bc80b90c4106d611a81f106c600a4a1a8025092609c41878df11e9656fa093c84b26ee100a033d5cf004a019c01481271c3e325c6a88d95286a07c411a8245106621340e681c91736310c20187a501aa08dc1444127804a019c3dc84930ee60d3c0938d2d1aea31fc0f88235031e0dbc12294bf105e098c41d8dd906ee02bca1186cf27561ed43b0875d0aea160402c845b04e207ea093c025024e019e24994730d2608440118067294609c40f741278f72364c0da8d4f004a124c13881f1000606ec1bb8127245e1ed4235937903f702e48b841278dd2049a0ddc025092609c418791f8836b1ee46a7802d804a1b2437186c30562464437a836303e208d40168821064e529c085c30f213900b61a787732bae52fc1318c750392301a012c025005a042c0148ca90376335c65f8cb11a0606d417f82352ace210c0d6410b804a00a4129810b1aa234546968d0f1aa60d3c0dcc2fd02df14a41a3410b805a06c4012802902de357c6e48725046a559c08586bd035905be01481fb004a0bf41a5834710ee4c440b78875126208141a5802903f60bf41a38877262206e40b7420590c239420dcc875126200a4a2588611ce905be6ca944b1b05049e0f780ad01d248442349170805b009401481270dfe1bd41fd802d1a0232a40dd8cbf19da315c65884e1036a1dcc1a7944b0d76063c11a892329ca48d2016c12707f61ba437f8701005a00a412981b902de08a432090f5221a200c235907083731c94aed9200824f094c0128029024e06e46808ca9197e33b462b8cb109c21dcc1a7944b031e10fa0dcc16f045608a43e5910482df0b3417e8dc71a2a36cc0b78d5e824f094c016802500521c940da81fb2bea50d41bf8875126206e4093870307fe0f1c9004127805a009412980290e4a06d40fd95f5286a0dfc43a89310372049c1e387cb07fd06e60f8826a824f42740569201000647cc376846723f500b617780250052049c34787010dfe1bd437483fb048e1c940da81fb2bea50d41bf887710f220c4416830f05560c5c0a98d4f03e2000c8558233040a00b41ee83e9242a2414905402d83e248d4855923923e2096c0298671115e22cc99087ed041e01d4016957e824f0bbc0128029047606e410280ad078e094c39281b503f657d4a1a837f10f220b409384990e0613ccaed823304620f8c90a412780520bbc39281b503f657d4a1a837f10ee20c43e5870501d203040488e4d1a9e049c10441fb9a5a07c416641b98476009412981b9040607f40fd86190c36003c14b84990e064dcc1de84f2859b34b422e8e02852f00a43e5848a851b0f9414641b980520bbc12980250f9606e2135cd0f10c2354a12dc02903e2000c2438435024d094e01282468477009401486f90df6555c11d80ad0eaa003c123825b04a60c5a12dc4f322da1912129c4112c924e7a123c029082508ee01491910df20bbc0128413037108be1949360844b004c0078150843b56446a84209a8fa091c6af41b98c3e06d66808ca919ae33b413b8cb080db431c0b391a480cf01b403392030c3207f20d5d4cb2bc10096012802304221a4c1e9827528e606e41708029043a06d406782e10bba0de40cb87790052041484e81fd03f6107c30d801104760cfc1ae8949276610440d58209052e143cab393250aad08760368cfe84231b8c37c87ea83730094a39864b0d2506d66808ca90d7633b20d5cd371c761aec71541a38346088411690b88347497c10f910080db10240368225045e42da036d25d044643f2033c06700da08a411590fc80db431c116928e80cf47e4914822f214d009601280bf017200a4a18806d19fe3714ae78e4d02421bd437481a3274a019c6a781f123f245a48e186bb0371068eae796731a9e07c435d916923f647941298d94824342748c280ad0e1a0b9a036c025286202fc05c802919fe0c3c726806d0dfe1bd4374821d05ae0482093c34b034504866e28d4f03e216748b891ed04b648ba036c029004a33fc6e28e4d061e0c5ca1880bf0172048403686ed0dba1fdc09380ad0355068e0f886bb1c3e068c6ca41ab835613ccaed84bc824f00a46a78e4d09da07c42799513042209ac11b873d025e0b32036c30f06ee0c5c0148dc519fe0bbca1880910e0a1b4c3dc81b500da049c05681ab09e611fc00181f1064a21948c441ab85aa592411b873d0356353c166c1f10d76471c8ba81b98366325a0d5d2f9246208b488341278052024467f8dc5036a50c409381b904d604bc17681aa84d7007c18986bb1c3d0846b24855126c6595c09c80fb030501b6014809105de33fc6e281b5061e1b4c1bb83170ef20b5c3b082cd05b201b20dacd3d1c0609ac6c181f1034703ccab9957e80db50c40148cff036a37140dc80ef034613cca2284ed00da064400f41a38aa2068a0dcc2370e7a)) (q (ReplayFast.packedGroup 6 0x554420682a317f6370401f81911b96345ca8883810a4e36ea151cdb5052f04cc5fd427d86ba06aa135c1e304d609f2144d5151eca1b9a13ec27d04e2078c0eb85c105120a5c5fd8dcd1b6a3704a2388610b2e120435a8dba852f0a5c43089351b6a4c443b24297851217045fe8db91b86373c2408d1b0aca09dc292852705de36f407d8188851318a4a958bfd0e822fe213ec1e304d609c409981e303ae2f345fe823510c21b5c49c873110822fd43a58bb684f71fac533868106f2124c0f684070d9609d4427427183c607645aa426b8f7e373212dc54503cd08de1ac823683c7078c12d826b02ee091a135cb470332361212dc65b03c6091e0eb8bee84170bbc13b42058ed6058c2ee83792aa251cc0a6820b270e0d5c083862b040a411a0f1c1e3048e04ac055824684a7123405a8651034a1802123c2470f82094c0bb81d7188d094e12387c103b22e7a123c5dd06f2091c0bb93872aa202cc076825303ae311c5ed8c2b04ee0e04177949884a751cc9c380b301fe04b408b90b306f21774aa8840d0bc2124c0d282110d2611643a283ab074a15540c482ef27b621d446081d7186a3a0461d4247848e0c7c04781d7170a2e7c59a8af30702041cb0a423b827e03d2074c37906461b4c3b1814701d21a12118d38728e602cc06880232a7907162ee8779032e4e342118421094612a414e81c50d660aec084845e83c7078c1189505047609463df824a847708c4a82823b0497075c624423b8b8608fca82962d03ae2f6c6048235049630ec1048bc4846308ec3dc87bf06b21e5c118423b8476075c128831f17410946a848c488477075c11d831f011e2cd45798b93068a032c5b08209164108eea8481d915e5015634a805483c707640eb81e30f7e1f043ab81771745078e0eb823b02ee078c624424f846a0d8c17b820701e621d443d883b11421c442f94245816602d407682a5048a0694096818083c708ec0bb81d717b608d40eb823b0b8605dc85983630bc2092c3e58c3b10c21b5c49c893d0e62078c420887d18121da412b93db0ea2414c127424b905254aa11dc1d703b208ec59c8ba315ee0114083865b172e2e445c48527070108ee0eb81d90b8608ec2cc824b15c60114083865b16622cbc59685270f29092e2cc85c303b20d1411a8247011e092c08388610dae24d449b893b127a078c98887db114221f4a2593db17062e041778527093e17cc234827b09fa045c159874509a62d6a125c1d703b22bb40a4c1492895091e0eb81d90cb62bca11dc5c315ea01141ab81071042581472d8795170d05de99794df013e02640bb41e783ce03f411d42458926564a11dc137030508de39a958084671f046e54231863e02ac5d042278f721e5a10ec59b0d4d083e3e08c4684130bdc42842058ef2065c16587e3067d06ae0cb877906f21fac5339387035651ca0b7c5a70ee60d2c04a816f2896248c496853f0fbe52ba093c7610eba016409341fb86de457a0dcc25101de06920b7c6bb012a092ca254121892657b2045d583048901e6a18839c80cf000c8c8827c805b089c8b34025805200b40128da7197e3724ad78d151b56357c11a806700f206c435e8b53078205ba03cc025005a372401495af1a2a357c3a48c6e80cf00946af80291b5600b4ad78dc91b4e559c0b740259c3a00b40149435004a32a410e8d0f0372354a012c029286a00b404580251cea34040dc8d94804b022c0149435024200b4012849300f232c46818363046a019c0f9931109ca3b5c3588cf5036a00e458f81d3178507ce49a886080cf0d8c3b980252ace3324033805d10a2063467a8cfb178606ee0fb839080f300a4a1a802509260bf40f8834710ea21dc498883b10624c4476b8d9306c608d4abf824501221ac413e8861092611649bc8e5f273a0eac21187110de60dd403c41b5a64a215ca964121805a04846968d751c4231fc11a808b089504860168029024232a46588d031a121d2462b4121805250d401682fd01160d1c43a8931024239d44308d94824300b417e8029286a022c1a38875126209ac17e802d2bea022c02e8029286a0d1c43a8931004a364c0da81cd02421d240f987a51cbd06d64308c98824321845ce408b848e00b66e2802d19fd019e66b83632ace1cac15180f2805b0094033802d1c39019e24994730d26084401182e104e2193a016c1fb004a124c016827105fa019c04586ed0242353c1bb802509260bf4014943503e2364c1b180f300ba21dc418957f01224de43db83870ec23974093c459273a0ea422841218dfe0094249830f213a53c4090408b805a0bf403380250116049c6878c5f06c6073402e8b33003e1e946a2412786ee0094249827105fa00a4a1a81f12402364c0798877106255fc04893790f661ed416b857c811700b417e8067004a3f7402e812703e2022c6a281cd16661e9400f4127804a124c138830f240100b617e8029286a019c01286b10dc61be436486c305623f741bf8877106200b46a887e51b2900b617e8067005250d401286c90df21b8c36182b11fba0dfc43b93110d620174abb8d93005a317c6a28bd9039a1e94599406799fe573c012849300ce1ac413887b90052049c6968e1f03e21e040dd837928e609d434980230fd60b8434086db109e06d4b3a41bb8052387c3b98d751a5a08d41a581f1004a124c1388c7f031e) (q (ReplayFast.packedGroup 6 0x248c046893110c23072090c0d3002604848b58bef073a2f540af8c38873b45ac624826d82be069631d839c82bf08d4421412181a6004c1c2808d02422fbc430893d034a21f45ea815f1805069649a893d262221f476b839d1816057e17880f281a7057c0eb826b00260d3424986cb07d64c94a9a862f026a15fc9bc86d9012206941c9826d01a60354b0181a10ff61ffc49888bb07fe218470988011c350ffe6b888011ae50fae0098d771c4a34bc1f1c18d10c224d43668dda858334a43668dd482bf09ac0af41b5888617ca0afc15f09261b2c0da415f85822f445ff8c1d17c61b5c0af8bba8583598c090801306860f8c5f08bb905fa0b021f1c0130686098c178885106fe21d443b893110960f341f182850e2e5604193952718750f8e36b8bcb03e22ed2090c0130b8230345f98bdf09260e140908bc9049e07c421643c783a2585a1c2c273070a069a1d6cb71063e144a1c2c38504e6004a1cecbdd03ae34c21c2c39d078e041c1d68525070a589a1d6c3ad078e5054a82839d19360e0464543c7873a585a1e1c2252cae4c6c05343c181fa06221dec6170a750c1646f88e112624c4429d8304875b31841cec1cb039e07441d6839d16522bac5b9865b020e023c1de8b68873b0744b0c810707820e7432d83c3070238121cec52507390f0e0e88d2e87830eb40e88e22877b58ac1c043ad83a2073cb0c950516e10ea62dd94550d821c1a1cec3852c050e461858204870f35342938d4686ef13a49b5867f08290d1eb1a869e85ff135417f43258a5a149c7194323960e149c584431396e21f045cf430596b62c9ca258b6285ff012426b82a485db534cb1842e787ba4b2216bd33f07850b4e3df8ba0859712845d041a780260b2a0b1c163034d0b3640c81fa85970b340e882cb16e10b3658582cb83b2073c2f081c50939057e1b8815f07990b162e18483077107de0fb8013058a074464842c7839230ea162c1f71c2d0a7618f8b82848b072462441f7853a07440fb423189d214620fbc29d048a023c0fb8013058a0b1c74a8230858f0b1c047963b039630642f885e1070a5414a6f854b082634bc04884f30b0e376c1b780af08360b2c35d835306090b2e7088cdb0876136412f42c78e42013c04042c5853a0b140838230858b0a742e282450026072c60c808f058a381469783850a4a152c39b42c586ae023c07c81a7012254147038e11070a152c27984852776238444d843a853b004c157829d0f7e09640278c9c853b0abc12281f70026075c14e8bb1011e322c1ab80f9034e02442e88c60853b326c14e9588855f004c640429daa0a023a12fc2352969096e0c78861126a24e449d8841101e097a122c2450cb6586212ccc810f82326a122c0131902075c32d8bb0846f3204118c1cb1831081607c94df025e06020fbc01318ce07446bb41c58cb657ca0b2cd770f823662095c3590f2d004e00981651aed049631295b0822b07dc0604013802605946d4410987764af2055c64107f60ffa009c165022a004c095823f015503d6b01822709321252074d3870bba0de47d094cb26123e3a055d473270e045c0548d2f1bb63364711823506d2081c12a883d107e4c4442c87db01560bbc35782c4815705dc60c859b06f2549c70b85c128e64e1c05985dd2aa203b408b81890a4a02ac3dc8a670e8a3a042818e0f077615446fe40ab82ee3064697965b289655dc38b82451c09004e08a816516e2004c05587a1270e02cc1bc85dd2aa20812009c0e911e2023c1bc85dd2aa251cc0a081a5270e02cc29b80e9008a02ac00984930d261d7c3ad850f00b208c422c83ad29860ad49ad83150549004e2d884930bba0de43bc8197271a071421184210a86049407a8013001e028408483ab067a4884364872f058e0a74aa486dd0d1903d606887f501ea19420bcc52f16e104560b28179022a3892113ce170a5a37f208ac5c3047e05dc2f08259022a17a43dc84131c2e0d6411388db1832383c6ed86d71c0a06341654115847e09643d187690dae218449b893910b2210408a810104b6120424182370e2a374c2a8818903063344177811709f508de2f685e1046e1f2c97b85511a4a37443a58cce84b708fc12c8769022a1e8c0bb85e104b60abc2cd8696855f08fc36b82cd1c2e14b46ed8dfd09324ba495b84b119b1096e11b84930f964bba08ac1772c06142c16684830b8605dc28588612c0624e442089370fb61b5c0d8825b1c2e1e8c08a8dd51a521d2c669425b90c224e442089370fb61b5c0a98bff182a304c5e881db2c5e127c3a58815055e1f9c0008ebe84b30dc42e1817703ce549c12d952b0a4a152c19380a90a16096438a82cd0ee21cec04042598bc20964113841284b30b3424182591ba2081c66742cd8b860ee2165c41b0c2504562cd818d093e149c1578114848b1ac412242af855e13f215dc4830a5a17ca159c527186909ee293852d1bf505e60b2817904f50ac63a88c088547178caf7429786a62f6a13dcb71063e196c60c41e3844e0c7c5b8417982ca07545b8416582ca078c6b0408d826651cc9c380b30bba0de43bc8197011a1a4c1ae930902f109c62018017008e08442c4426b8f8609ea0b2c1e304e209ac9c380a906c6075c14b82a30f721f043f586cf05622fec01f8d190b8212040b242b18fde00fc5fc42a383ae51cc09683790bba) (ReplayFast.packedGroup 6 0x37dc1a785990ee6098c1b48c491aae063411a95c510e2238449787890f0e1ac438b86c7057638fa02ac34f1b3601540eb8d7681a714b416240558b7e13ac2cc8055126a24ec98888a10f121e1c35887170d8e0aec5f240798b624c94a96862f026a160405981b901de01e400480c72b8101ee03a807b01a639ac065c5db026e1514251851b287a032c368958c81a701ec6cc8013026639dc6238df5031a0dc43ba82630a7624d4ae28d5480f701d409980d300f603d40edce1703ae30ea07ac07500f61704009813301ea38941b887a30f4e24d46ed8c19031a1b3469740f5826603d409681d7181104b604b801281eb075c0998c4881a735dc09982468197128c12e4097868607ca03ac09700ea51cc09693870ca203dc1bc85dd2aa2004c065813322d6103401f8d8b1cc239140698525070e03d4105818881a7034c0ed82f104ee351a0edc3811a3d034e1c08d288197004c04b8075026651cc09683790bba55448b59387081a00fc32880cb01a639ac72586370a4a03d49988dee819701d4a398013022e032c76b892311821abc74040cb812e01d401f916b026651cc9c380cb0a4e16fc2ca8117015206d46a08e071bd2093c67840cb8b7e004c2ca9473022e4e1c05481b50195034e2ca8d671b0235cc6c78d0d05e20bcc3dd841b09021aec31b84b725f5032e6b28d6f0e5a0c646c34075812e18a409985c1019601d406996032c7635c43ca8dfe81a7398c03ac097002618a403a81db0432034c10c809700ea076c2ca80130b8204cc293879510c224d49888ed71ca5086603a80970c52588c0998e5507d6004a0edc6291b1a004c0ed85270799076e0998d8480eb16540658097002618a42e08133033a06c40a983852a0654fc9a2823d008203ac04c82b90cb2194407f804d0ed206f41af960304320d341ce8e250f461e9c0ed89351276205436688a10fce3afc7b68fd30be60fa40188074843335cc1618d628197025c00986290b8204cc10c8d8b0196581414782a3070e1e5469d42a39cb208d416088431bd50a3e7328d491c92588c1c040cb812e18a409982191b16004c2e09503268a035404880cb051e0a8c1c3879f1a750a8e1218dea851f35241218dec8433025c00986290b8204cc1cf8219070e0acc04b862904320e1c1cf8595002617040999503268a035404880cb05620a3c6a687510f1a34fa147c2a31a8508661cf8097002618a42e08133046a0f8c10c828f07fe1b5c3988dee87ff588c1ff4219846a1654293821907fe1e544218de687ff39541f5c6371ced0f8e1cf8097002618a42e081332a064d1406a80910196090c6f785950a4e37dc3ca8de6873f025c009862902660e7c6c685271b0a0f3631b8d98873f025c00986290b8204cca81934501aa02440658d8d0b2a149c6c282a31ad50e7669987951a4d0d366ee87951ba50b0e6bd87931add0b061a182f103e6399413b8e48856716541598861077224d424093111dae3502159cd590c6e350a158cd230f2a3472151c4810be62384425889b094a0a1a147c2f1266203cc2948e6e8433149c2ca834305e207cc99880f31cae086443d4243846a0d0c178824301e60a1c43b871710624f4c147405580aa1a545f5428186c60d9c5f94121870a023204bc0972c5204849c3840d01660a8c15881d71c8a51cc096916b00260d340c69473022e4e1c05485dd0ef2065c1c28d291ae2375404a823504c60da40b78e110f8607b40d587eb14ce1094367874529821b7c2c888a711521e3c3fe95c510b20684827828105850ac61518121002645ac04b8c2517aa2fa46018c1306960bc413b856d0f8630da151c121270e02a420680972c520a8c0eb82b11c96004c695850529921fec70c935f0dbe1f0c7c142b1a8e64e1c08b80a90b7e06d470242a38242004c206916b012e58a41518beb180a2f5c60a834b05e24cc42b687c318790a8e2e09473022e4e1c0548c2b036b149c240841b0be6237c9af88c108f24e5c7404121812e04840da81d70546384c6ff8e0b2a5602a42568d70854706d40eb8121012e398c722818d070a36946948d71095a0364054952d1ba906d609080972c52309461c82a3036a30c2151d52b015212b45f441f385e221420dac4810566170c1dc8be88243025cb14812103ae06d471281f304db54b4a9a80a91c0212b46b941f38026063413682a31a5607cc68542a38cde14143fd89310ce60f32136cdd31a4e35bc10ec71310c106d671280130eea149c2df81b50dee0ee20dacd6f0766342a0d2c2b11891048604b9629024254b4a9a80a9034a30fc61384ad17d5069699285bd0a4e31240da81a502be12045f341a58a4e1f3a090c0972c5204840098c4917de06945e98bd703e710dc25641a58a5219bc0d286d710c212b449c80a9108254ac15141b597a61e545e541218026149c2df81210d2a24ec49e88a110fa17cc0da848117a506d624081a586962f9c6088c0105e24f6a090cc2f17be303460e8bf305e212040da80f2812f087404b40d38c7639aa04bc385011a034c009812103ae35dc1c281a5012e34a47098e1110c224d498886912cb5025ea9a81d701c209b47138e1b0a4e025a0d2c1d7031a004c0d28e13058207ca0d2c0130d7e075c0c6839d034a0f8c009439d9c4e377469987731dae0da4131839e8243034c00983850242304c60d8be31dae))))) (q (q (q (ReplayFast.packedGroup 6 0x32a165cb8916d2025c5ad413b890204ea162c81d04ed04ee2df80e9027617cc2b2830516710ace07482b316950446186808f0bc2133425f835b268a540ca9f940b275202fc19d8769082e4ec4944926d24fa4a341f382cb16f103d60048b030c6e03d458688e7022221f457d8b0101e506d60da8b8e8197032c5d142c38c2a1594597424381d2120459f8b6916b6090c59642b381d20acc59f42c1801203a4158808f05820b0c5818b0515f62bf4586827705fa2be2161c5b50ef251cc01c93870bba0de47d980b50a3a161444a87e8858303a4004803f16150af600480e907590aee0eb8b7085732b940eb8b3c81972cdc5b180cb16e50ace04780e9167a2d24592882505ae512a10ec08f01d22d0c5b68b31172a08742618b5d046a1aec43140d981d20acc5c48b7f167203645d142b381d204ec18285f30a5a2df45958b6716b20d4c0f942b1825a004c57f42a38cde35ec1b48ddc853b02bc6bd428f81fe163a142c1cb2ca909b61a193e884bf442449a41098a5a042206cc5bf01b109763a883bc849f16c419e424d8b3e0bca107c20f1831091e27587a281eb165c07a416f868605ba10ec08f0539086e1b4825e83ef580485041db8a4a0f920d3c59f0fb104de1b2813683331bac0d6415f8c4619b209dc6c5035904b613981a6824309cc0fb40e982a60c7a073c4270331033e0a980e680770f5c01d4089844a060202ecc9d0f0a3242004c05d001234ba02ace0f072a37f2004c05d001204b402a838501121dfc09d86bb01d20484067873d0d22057c2f6849925ca1be4976415f819e1a4439e854b25e21be497a412189e6057c090960882bf512c495889f125a228435d821d090a15943a185c50122544463d40e98276022402e812d00aa0e140af820b2c060e1402a812d00ba02243b9877f0b3204eca258923125222ec074815f0aca320470b818f03b6082e07d89490aa21ca40c1812f061d076e3488e0f093e0af20afc0e909e6089cb08408980ba0224711412181f6252404f8688811304ec044805d001204b402a94472a064d1410c80d501220484279413b80ba0024702408980ba00247028e2300ba002409680550bc2511ca8193452c06035404880890f86383c756871728aa1ac470b81318b2e127c2628733117904861058e0e81b3121406c40e98b7e171463e40d98a5a159202ec1d100ba0482067c0fb1dfe03644a483a70132192202ec1d100aa04b406781db01d2057c09880d900b904c6098813b0322544402ecc8f289624a4426805d18b1057e10d815e81b303ec06c421d890a165c1ca865f0ad610e210dc1d1025a540c9a280cf01220354a2381db0012015410c8c8f0416321210cd503268a0ae4a23823d0499082e2cb8485072a14c410588e10be615ac2b484608417226c07282d0837303ec2a28eff1292010c04c86490305017638f834503e20bf4142831d00b904d618d816e819f074402a81db037204b406780fb1292024409a8c9a83b7002402a81d1191506e60969447019f074402a8009019e322cb138c910372120402a85bf0edd06e600480550cd604b42409345012216fc3e194550d62137a0b7c3612cd9033e096800900aa074406780fb288e25240488c9b191604d6259944a819f074402a8c9300120e142f0866b019e1f2c39e962702de17cc6458c9b026a248c49488bb191e1dcc332904d057a127c648416f91c24c4464d8135a896086c3348c6c819f002402a812d0bc202269a280992a0603ac1ad85bb0eee06542ef80890f3223bc21292950b210226a81934501d616ec3bb819501121644255870f099903362ec83210ef206542a2920f1dfe4e341d5941d08460332004c0cf1a5e04b4a8487a5019e58cc20180d500aa0e1424981351b5205bc2f680090726383c38f8ed727c2132a004c0a3014a100c0758493018216e42c484570846002403286f50df2104432284f282df033c09680a3070a019c0f88cd8826b04b406795091c45033e09688210682100c06a95090f4a01540b780cf03a204d2067c1d1019e1c7c76b833705fa3162067c1d1019d05be0e8815f80aa326a09bc37306de35ea09ac055191d04262418108825b0154b0d412180aa318207ac5c10f5d03a602a80cf870a31c200fc0750bc2007caf6966b09dd01d603a8c6b03962fda03ac1d103ae2ea202ac05501ea45ac03a8015070a1224a3980e906f21de40cb835d067e033c34940f582420152069cd85046a34fa063c235031a05ba03dcc2b28962f6a02ac05500ea03bc069807b01ea375c1368e1a80f7034c02a80750b7e01ec07a812d0b36376ca96862f026a02cc06381830a4a154438a85f311be24c44308d76825b03d403d80d300ea12245ff8bd102be2f8a07ac07b01a6075c03a848917b62fbc0af8c0880f701ec71240d380ea03bc24480d303b503bea9580b50166031c09b80d98a8a060a069c0d301de03d40c680131aee036469740f580ea12240698c1881df3894069c12d00f5032e1a281f280f7075c03a84891891015603a83850266004c03c80cb00aa36347368def187635340c6821c80ab01d41c2807901961da403d80130266015407780d318120e1403a807903ae376a069c34f0b321d4429d893526221e243c386b10e2e1b1c24980f50d9a034c69c40f5831a402c2418c1e81df01d40998385002601e403d80550b82) (ReplayFast.packedGroup 6 0x17c40fecda90ee21ee466c81f1000607f48c886190c3610020f1c0eb01ce13ac3dc850b03c6124c2db87970d960c9c3c887172c06383c60c849f1b5217f41428201117e201427c809108b2116c1b69379074a108c14781c08403127c3dc80eb0b6e1b2c3c8849301ce16fc0c687170be2070c07085fd116e22fc40284f90122116422d94b308323c6443641e3802a1dc407380151832383c04085bf1c4a1dd41d98da8837f03fc0df41c3802601d2075c5e108260056073801501d606c420540db81b6037c609414b846636a2075c0eb01ce00540a581d717622bcc13580e8829703ac00a80e7041e074c18940eb802a039c07581c3019e2dc2075c0e7002a03ac0ea831281d72bac5d580cf04d6083a00ac01503a200540e580e71831005607580e70f7217bc2f8801503ae0decb0b916b04d6052a00ac0eb002a070e1358c80802b00548b58c80802b03ac0e180151901070e0738c1901ce0abc2f885ef0f7234bc7078e052c2e141453387eb270e51cc3fd87450d9e02a408b957c829716fc0099473022e4e1c05487eb0d9e299c3a281c310fe2f3c6008be1046a106c0a541c390b621743ee88c92af106d61df8a6681d7039c10780eb0263072c12c40eb81ce1ee4009827304f9039e3dc80e70a2204c407481b505a61ee407381b501d6144409880e916ea2cf45b485970be20e6a0dac0eb036204c407387b928aa1b042888ead09d617842ef814481d7039c3dc8511026203a407582d301ce03ac1ad81e281d704c407381b50f7e3274a8180eb2a7e004c32c87bf0f723ab428894550d621c5c0408df72a0603549a280910ecd06d664080e70f721444a23963b2a0603549a2809128aa1ac47568717036a35bc6b886e70a4e127ca0741b581ce004c3dc8511268a024409894550d6202043b8834b046a1b9c34d88a28333070c21e41318f72039c28895df0262511c378877b161504c607387b90a2251543588ead0e2e4d14a81809101aa06640e88e0509d6580c0988e0e8333039ca8180d50f7251549a280912bbe14443588ead0e2e322c0cc8c610512319a0ccc4eb2c4e04c463d414b8fd64e1c36782be825b1dcc38f948081cf1784073841282131c7c31f40e781ce09c412c8109039e0c4a084c10901ce09c412c849301461e94a0a882108060db4194832706820744054873d02ca13ac3dc96030d2234bc0cc823502f605fc0968ddb02be545c171412d831e048c1b58f3f0a3e4752084c0e704e2096424984eb0f7217840da812d062615749d881190296057ca228109038b37f43e08e3c836b13ac2f087a5282a1554192873d0332074434841998be24b72073c7210332039c18941998e421ee40cc87c1036a38f40e28e61035e004ca398a6722d6045c3a28df51d024d4443f41b5890a14b43e0841b077606bca398489270e045c73080a90fa506660cc81c509321c840da82591c460594057818f0836165c2df87731c1e127c41c89bf124620441b58ddb07221a447648d2e838b3a5410541b58e4212040b287b900261fac244817722d64e1c3678d2f0d221cf46ed80a90dbe08d41a59007200a0da41318871115906660da82590e42059438a80af1c4613ac11385971bfa0eec23b88a7113603940cc8e0f2a2234bc04886bb0dcd06d63dc947314ce1fac2449387022e1d1436780a90e2a16fc0da88c70fba1b7c23d83bb1bf106d613d85bf0a063a041dd8dfa8333127c1ca857b25e5052e0a5833b062247420a2d4472a0a032a09dc49f083616fc3ba8869114e230c24f852708ea0eec3ce95fe8197195c2dd81950e7e4f3c21280190042051204cc099019604ec01f81cf03b2066432d8c6a83330024205413b8026032e01f813b019609c404c81d90401032e065834f01320a2c0e781d90276320401f8821064e028c2cc8493022a34a47098d7106e2218436b893512724c4442087890d62508c9bc8f86822b028c08a413b827602620adc9310f8a312209dc1d503b23062088c1cf03b2320a07ad509007d032e04c81d91c4602640ea81d9007e542460c4099813200fc00485e10026071457f81d1169d026601f80090132032c1388b0b00121dea06ccb7303a22c32065c03f0132032c24985e10f9600fc05184eb00122e7c06c877b022a2c2a06cc2730bc21cf4b0a855908524bd204cc0090131032e004803f2a12026615d8af2807f0024074877b007d01060048b70807f0af4004808f01d20e141588041058200fc5828b07064603d457e403f8012023c074938728e600fc34980a9022e1d14b0a809917062e045c38e8126a63b5a04cc0e90b82044404780e90b8206640da8b948083002407482b1057a023c065819900822c141918afd161e324c3ca4041801203a40cc808f0bc2010404c813b043a03640138e5b02b6149c17e8277165d08765b68b951716130c4118b1c82772e045c38b690e36208c58c40d98b7e0024074819901b2044624082c281b31e545d1409996822cf45a58b1116920d9c17e871f0219010600480e903320e1404785e1097e4d14a81953f00821f44048809901aa18b41c18213061a42742e0824302b62c441dc8b228197002407482b1057a2c2c1c280e9001200e4088821d0b7e0acc06582cb027614942f6846501b2126400182d103e20b1458b42d196722ca404b8b26827700240748039070a044410e82cb0276)) (q (ReplayFast.packedGroup 6 0xbf42c5408f8936153c30287b90392023c64e4135839231c2098c0cd1892311c5d88bef0f7a1d2208dc7c7035503366a680cd004b002401240cd9a2e03340988bdb026a046c6ab41659092145209ac1350297072464d41359aae126c2ea85a70ee6063405881c9191e199c97394ab093e149464596c30bf9046e3e3827c819b00240128d17026235345ed8d55019a072463040cd8f7a40e409a408f98ce218449e887d04da3162013c49b0bae02c481c808f20720d0c0138c3518120334623408f8f721ef4042814a804f06342e49039004e500c2c9811b012e35ac6f38deb10c2038424f808f1269046e2e48e531bea366413c8e60804f14942a9814b0b4e046c6b58de71bc237ac36b80e1004d046e17882632b66362c719811b1c89052e7298df51b32046c71e414588de13f209ac0971a4104c6004802900fa0482095c6cb03d21b641e2937882433184088c1c917b5042e8ef81b32319042614681db02120fb41f492ae82130fd4b2340f5801238e2075c343026903a60048df081cf154c22a405f893e167c02f40858aa60212066c71f0b3e0332072c00919fd03660048d4e819f002464a40cdaa9a1e1a01dc21f0075032e0048d9281330024ad3408f8b3e1c7c072931105ca13242158520811b002472e40818f921442020c2350a1100fe0048e1c802b002473840139ce6002600a800903ae07640478013007e2b94294800903ae00fc0ec808f03a22b7c0658aef02122b9ca9a8ae9002a05ba01fc08f001207640e882b10102005401f8099011a039c00a803f0b72028c00985c30196023c00481d916822e2c59785db00810236009808f0012076400a8ed70e3e248c4948931109a21840464099802a004c047800903b2074457e8861127a21f41368af88103005401f85b90146033400985c30196023c00481d901b22e5459b85db1692010614880a903d5004e0658015007e023c00481d903a2075c0408af7161e2e5c066865b080606eca9a8ba316ae03545c88b6507aa0932004c00903aa0102004cc19001200540678013007e03ac07480990926045470782f50c76358ca9a8d7281d303ac00a803f019e004c0478009013203a459e40eb802a00fc0678013011e00240408b750196386c0dd95351c260bd407a40cf811e1132004c0eb183203342e18015001200fc04c8821019e38641938d310bb635e411a88292625042600a838481eb02046ee40eb8102389c04080cd189103a65b68861037624d41e48b6a81cf124c08a40cf82222dca066c01501e9020604080e903b207540e78c1904e23202065c0150131023e00a8008810301040eb81d1002a00fc004808104e22bca046c015013200fc15c8b43080654d406a82871675020600a80091615010600a804080eb063c1664067834a30ea02fc39502110166a18841f0351013e3ba87731ced007ea98944c802b1ee42f0801f0826013c3df80150a22092a00ac04f0f7e007c00a8e6d011e075c0e88c490c523272027c5e1003e104c3dc804f0f2e0c9c2888c19002a385c14281d52a4e2dc2027c015009e04846d4404f802a1f8400f80811c2e38940278c19046e0634a959535015235dc6ed86d70dbe229c3668770809f17c42f780150fc2007c0408e170bc2104c3dc8ead28aa511c10c93452a061c5c3588e0f00aa024406a8198803f00543dc801f00be0164027812b04d6144403a404f83da019c02785d9011e004c63880e703922fea033c1211b81017e00f80150f72017c033826b0a220f1a033c1ed03ae074403385d9011e039c206961680cf3244aef8c3a80bf09cc02f801f03b20744189808d04b1017e00f87c1002a39ac047840d035d007e00a87b9003e01640f6805f009e17640e18ead28aa14442b180ca80b304840a5401f8be21ee413980cf092601641358511003d016613987b900b20d7410781ab0261016613987b9019e34bc02f85d9092617c413880a310420964193832b039e56dc3d993fd06261b743ad80cd00b2213c348806725ca09048ab40cf802a1f843dc805f081a176406781ed046e039e756814528a9033e02f840d04b2072c10781b9081a09640e5820f0f721fdc6ed826302ca02bc1b7818f04e617c42f786910e7a383c0758d2f04e61cf439087b902ca0d2c11a80cf114e1b7c36795b7064e039a075c54b09324b72073c7210be217bc0e280e70a7e401c05e8f0281cf0e5444c88b70876526c21940cf8be217a42f780e52b8a15c480384c109320e540e2405f802a385a01ac36f0659009e24f8475072a13d44534015802a039c128802704e6039c60c80130509009e00a80e704a203ac00a80e700be009c5b880cf09261ee42d986cb0f22042c6fe83a3260a00d434e87050d061042013c0e71832017c0bc84eb0bc2043c2ac813b0be2009c24c91b482771fc406d855e804f13ac2f0805f0aae009c073810f0a1600542f8870b037a3c748da8493019e2da45ba813b16d506f63f880db03aa2fda02fc01501d6078c02f84990401042e24181fc80bf00546fe80e718321ee407581e309d617c4142810b09261e5c03c83270ed208740de805e8217005407581e30216082a10ec2471c49042e6fe83bb01ce30643b88081012a0a142758da90b661ee466c81f12bba087448e9375288a18bc33e810a837b4dd418480650379087605f91228417005407581e30403) (q (ReplayFast.packedGroup 6 0x91e1f8807c8277091c09d40758b9e01d206dc0db0fe101e611f8078863b45ac47842a3acc60a8a16ec00f05b9007600e8028800f001c014420ba3c200a20a4c149005106ae1058028829f053c0d5430d86d2133a178ce550f7a394a173cd9b0f7a3662168c7bd173d0b3e29a807c853f514c14f93c92c9e0542145c6551ff909c68ec807d07d24262035c68b00d6174c9b140e199a62eec0708cb6831306241c781ac816f1a2c33f80f48037008400d80b68213042420b807c846701f42ad8108844310d492c41fd80fa07f448b8338842f0eec03e40db82a6036a0f5d1a702ce432a03bc73d00ee0c448d341c383860b3440d8b7083870bc4590414986b21f243cb407180e201f20a2c41505ce01f2099c0491fc603d208ac2cb227a10bc89f40f58822085c03e40bb872a01f2047c0bb11f901f603e8e3f011e37f203ecdfd01ea1f1c27980f5059e35f4716931500fa113c1cc841b183e38f461085930b5238dc0c687731c6620e469c882f012a1d4a047c1c301ea13cc2eb8d7d00fa126c71e81491c5a16ac047852510c2173436b8935126e4c443ed8115207204cc05894fb1bc2307c7198e37031a169c69c849f0ea2184c0a281ea822b03d4279807d1c7a126c5bd81d3183e196c08a86a2829303d4279807d1c7a35f40e181491a71070e07a879b038601f427941fd85a207f48d583f5235907f61f783e9236d07de82b815d222507d69ba8019003612ba0f6ccd1177a072462a40838732020a0c9c1130305022e0fa871d0d72022a0b1c2710401021e00a8045002a1dfc3e58413010e039413182f504260884145816303a607f4103824a82c708cc10381ca810f098c04c8769062a4a5a022c77f033a011408381ed03ee156403087cb01321da420992f680c30d5c022877928e60de4030814d1f66064c0b180870d5a1f5217ec34906a6076a030d47300c24e1a0a1c20702864d44a3342f58bb602d4a2e42e785ea0bf4173830d21bd0c461888d048637057484243198c3a5a32189c5ad00510c4667b871f1981091e0b3815d233904ee84381552135036e09d80db17ed08e61d792250471070e71e87bd1c7d01ee03d8c46837b06f40e28371038506f61b383630379088620987cb062a49020f6c24703d900b6016906d22f6087c8b7402d805a41a41109066805b08b4016430d85fa0f6c87b430580064934ae690b085fb0bd417383f107b24382173c3f507e60b9a17ac3df247a0fdc1f092be82e705cc5d681d318f10bce2bb945885e30b1c66c416b82d6428a161c7d72181085e1618611042e19e216dce0503a630aa0ccc19918310b5e0e682d383a62ec2168d07b20fe0f9c84142cd86060bec6ed42cba4e24a042189140834b06943d64173839a05ca163c30305f2332a0b9c1c7182105ae0b5817320ee420c110907483ab075c0e981d4858b30ec70b81c919210b0e30882c307d20f4487042c3a1ae0f7494e42c18ca248720dbc137036d0afe02f8690857b16ac13493790b024d3a15dc579243d0ae616d94bc856718648004293aa1a091e32d81ac841716b41494015805200520f4c20b048e074c0f4421d8f46087470d42b18776308a157c5d7072d0a3e2a481e682d30d44a49824880db01b40b8816921090a3617b8232851707141038218851300fc09882878392033a142c00904fb0d2497f426d844e0bdc0e8403387d200cc136427b8b9a07aa13cc491049d00260048c648053002401441ad801206b2138c0090a0109b600488b084d700245d74263801240c212cc009280109460049204849b00247ee424b80122d12123c0091885090e0048e4c846f00246b442338012301a113c0091bc908660048dd883bb00240ee420f801231fa105c0091c3d08060048e0283fb00245af41f380122e720f6c00915e107a60048b9a83c700245cc41db801234b20ecc0091961075e0048cd683ab00245e141d1801233b20e7c0091b05072e0048bec838b00246ba41c3801238820dec0091b2d03eea8880fb0a9e04bc0c141bb80121d3c0d641b980d210420d7c415034a10420d4c7bd189106962a694d28107175430280830c0506660e38c8082f3388c0e681d3176505be3e387f682cb151c2e9846c826b535c82f41318012310208dc5af1ec10336430930d04d9023e2d584ba80bf0094013c0270baa007401380cd06ba046c02f82c71921017e1ae811b00be023c2ea849b295602c40e48c9b19165324647408f8f8e06ac09a405f97f6311c2ea849b0f8e4b9ca5580b1010a14946158c3500be307a013c0cd004e39b461d8dc1031a072464890391bde3634366887702de158403e8e6a804f023c03e808f207203341a2804f0c1e04c40c680271b9a39dc6cd8df71cc608d417882630a720592013c0cd011e40e4098860f02f206643dc82cf004d06662eb9039004e4e2c29280971bea16346f541798bae40e4aaa8dcb1b3e36ec42a853b1b6a24dc30487db0a7a36ba098c34518922fec6238c090f7a07ca047c0cd011e04c40bc8c71193a1dd42e4849b003a47843e4854f0aa6323c09583b3191505e6066808f039204c66248bb117de08d40c785c90eea126c00e91e10f92153c2a98c3502561eac24f8c2b108a26fa047c08f026104362d3809528961aec20d892b125a227c3ef84410dca0682047c723026a023c0e48c9b193a199c2d387bd021a) (ReplayFast.packedGroup 6 0x3d437a81151855012e0d6810f00ee062c84e80d11106012a03cc0090bae125c011807904d218240b286ff0df2057c18a81c30ed2053c5e28067250e015c8669291006608b4939804923fd053e00485d72716125c0a383fd270101e600485d7285a125c01180790b5e134407387b9035a053c1a2815902c61aac1bf8875126239dc4308d9882c700242eb942d092e16bc16f84d10f72039c0d6814f068a1aac0ac837f10ee4c4443a893102c6512c72585c90e321ea20acc2c7020605620b1cd070026395418187f8829f388c058c675091e381203cc0090bae50b401180790aa606b45e28c19068a0a041818083988e06a419f40798012175ca1682af092e008c30287b90dfe1be40a28109015a012404181ad01620a040a78bc719de1aec03c414f80920024082816b062a0ad410640b198222eec1a181ee8107306401180090bae4c9415184970c0a1bfc0a280ad02121ee41a2808305de0c3c1bf8c4903ce173443a80672b49020e0828bc48047020c00bc3d30012541ca3994ab0f8e4c5401183990d264b9c1088705036a06bc07a86810db6005c10a814f06ba1fcc152408387a600242eb8299010602c42069325295602f60118693017a03d2041c00907a61f1c04141158596088408a414782c2100c32d814682c3002490e847301720df20afc5d706ea2ddc0e0813f04a505568649283065649e200bc047002d051e01780f4827707dc0b3815520b104c6098816702aa4252098c31b2335049e96d92c124ee476a074c03f21f90396193939a81b30024a9a85ab01ca06b42d480d901d2049c44183af0cc22234b1b816105aa05ac08e4127835a54d40b980ff01760b3c08e807121a903e60d283af296e19748f540e9801217e43fb85f72a6a16ac07281ad0b520364189817302f203a407f80bb01f206b40d28883296e58dc09d82d50c3e047207fcc8f038e073460940f9835a05cc19d92ac81df0cec17840e98332074c0d440e58012152409e830b030d03662d78008819f101484e4077821e01da065c547071d02fe95592c5064643ca05ecfc5075d0266872832121e102362a4934c806f00dc6654087a08e18941a3407f801216bc2eb80bf017a0a4203cc5ff0b2609f40b8817521f10186b2b80c0808b0d4c0f8830101be1c7c91981a6807f43ac21a9060805308d40fd94b90f550096024937b0336214a00ac6d71919004e72a8e770d76355a004c01500120094009823f07220a22009c013035a00a42cf80d9007e018412c81d3008a0a1435d8242808b036401f8009002601840128103048609dc0e54009802601840128009002a0bf403c820103b6083c35d944b1256071441a82350492058c0bb804480f3094400a80290b3e0184126827d010e004c121400981b200240098061004a005403c82010432075ca2580f9124501e600a81b100f2098c13685d103920244a6f828d00fd01e600a8353046a0dbc13b93db03a2089c43a8207107602bc12a400981b206c4009802900c200540ec81c50012073c11b859f05ee1aec13e4013807e004c03c81e303a604c2009c0cb004a505400980e9047e0a22009c0d900c2009401f941502620a1c15580cf01e621d407289311076218410d9343002501e632d8024805302340128107040a01e401483d300461774a3983790d2603bc04c93b3028a03d49c982fe81330b840d68315013103be11f81ad05b20b8404cc2dd03a900a6012810700f2090c030802901de08fc0f48259037a0262077c1bd002a033c04ccff9007e09f4043c6bb01b101e607284930b6201e413a8023042251cc3498459076a049c17083ab020a18cc18a407989260094083806100521f2c077808700f2040404c81310ed24bbc8e09111033e458c04d80a101fe060c2a8833906560c7c95d92d7120a07ca043c087047600fc098962d02bd03be01285db01de021c0a381fe840b0094083828883e7441419c832b256a4b3c02484e90c3d05a61aa829682bf00a40f481d30c5e169c12581f3035a2184249825f049d00d62e3818f03f602bc01a8809101a21a442084710435037606e816882070dd431780f10aea0704989813f0172040a030c7b90052104c0728061040a057c3fb83d3004651cc34981b524060b64130c10501e9018601480e500c2104c1308315054e06b413583d3004651cc34988f105bb04149d980f4854f0c5401480e500c2104caf9849304ea008c10888f1020a1162130c02901ca104c3dc82a709260984206831d04ea008c1089473036a11640a2817d02090a9e072806106950986072820580c20a2207cc83b015e086a030c02500c20bbc12c8205019f094401f4061804a033c32d8060819f00a420983910ed600fc06781cd03c5018601f8015004a00a4209824301d203642d186bb01f206b403081cd019d03e606580d9046a081c17e8773004a0d5c3dc80f929be05dc16e8091017e033c1249585108e20bc38b826110760a9c3a58fe329b64fba1a5c131007e005401484130196072412180d901d2033c04a86bb040e0c7413a8211226d0d0e35d801d1835009e2a4802686831f1c042433f86fe01ee43b931100f50cf6b099329061d00061e7800080fb0fe403e433b88fe01f219cc3e900f90cde1f3807c80df01bc03e432d87e601f2195c3dd00f90c961ed807c86470f5c03e432187a201f218fc3f500f9)))) (q (q (ReplayFast.packedGroup 6 0x198c30c960d076e1a8402180fd0782045c177837f10ea21dc49887fd0072015c027807b0002067c21a91b88003445c896913920c63ba432380530bd6000203dc305086a44b489c821f20c5013e0098e4b0b8e1e9a01cc1090092063401b8305214607bc0d18709009e004c01c81e500f63614069830d1bcd01ee32184350d6e068425c856680f3074c0d64033806601de24d800880db0c2407a4033805e008c0ce80090bae00cc90e931306ea01e40a6800900664874184802f00f2002430794d700460674b2b8033270e175c989837500ee087419a9419243a065c19982b90ed2007409980f5017e1bfc30294772d5e01b414f81fd0e7a0afc07080c5221d01e601980c080ef00242eb803326260dd490e802f0046067406080770c1e053203bc023033a00bc00480330182595c03b85d726260dd41989419243a535c084823328ee5abcac5805e80ef00242eb803326260dd41989419243a0074011819d0dfe180c30285a928ee5abc2ad808700bd00ce00485d7003a00bc011819d017202d4059827f00ee183c99280bd00f2017c076807b0dfe220c37a81fd00fa0bc40cf803280fb067c19d905f22960c8c8a14033a0ca456c8b08033229101ee2eb80f5028a58dc07c939280f300bc13f800900ee183c2eb9325017a381400485d700ee4c9405c876900f2087419d915880ef09fc05c802f004606b403d81d31c0a0cec82f807700e2335203dc02f035a008c0e98079805e008c70280951a5d01de10b914a809708d406e402f8012175c13486f9009600242d5844f054601dc2eb8269003a008c01783510f72063402780791a0e32cc66582350dae01ec1868935127221d43e688412b7a0dfa03cc0090bae16ac22782a300ee09a424886ff004600bc1a887b9271601e41bf8875126220ec03d8d9b1bee08d4103821b0e2202a490e94bd28ee0b0a03dc5cd10c21e9c6b581d30ea22d1ca7e8d8c80f300242eb826909221bfc9c585ab05de070c15b855329fa4dd4109826080ef00242eb82690b56113c01787b900ee38946bb867504f624e436b80a910824c4c3a583751bb501de01180090bae007471185a70ee609a437684910b56113c01783510f724e2c0c68cdd195a599413d88610dae08d4054893512721f3490e931301821ff442083750122028404d8257198651dc0d081bf055a43240b38b16805f00bc697404baa6a057c03e402f8012175c1348023003a129c2d5844f0f7200bc99294fd007332ac6ab8d2104123532017c02303a62cd2011c00900462f6c03f84d11202058437c80390806196c01793808073008c69780231a7e3444004802317b601fc26886f90dfe16bc22781611202012cb4a803900f651dc04782f50c52050428b81c303220452025c00900462f6c03f84d10b5e113c3dc804b1a2e32ac0668d56809700240118bdb0b5e01fc26886ff02c224042eb810301e2046ca3b80692aa206e426e81af2c99008e00485d700f2012c24882692716008c0b096950dfe051a011c0790012175c02582690f72008c03b86f918320d1403e8bc5189230241048c3a80fb175c9c583750c5e40e40e0855b027e09e203bc0090bae012c13487b92716008ca9a85490546070c60c8067868a0dfc0ad8874809701e401180090936012c37f806705920584b4a807b11fa01da03dc161001200e4a5e94770b5e1da403d860f020e070c02c909d00da00de01b8cfc80f7002403bc51701e900e6a9a90390072156a033c04b00121ee42eb801d183201dc81c81ad17de2f14181806680ef008c60c82810012175c00e807717e62f845f88be7176a0bdc2d1807c80ef2f1460c800900961ee42eb801d01c6019e03d80f28097002424d84d1183200242eb804b01724c4c1989419243a126c30284d100ce06b40be817b2b16009a033c0090bae012c05c931306ea487424d86030b5201e4a6b84d102a6019c03b80d1029b3ecc0a680a681a3002424d860500f21434a3b80f50dd20554235959880ef002424d84d10bae012c05c931306ea019c1af921d022e180c2d4807929ae1814292801d004601dc286947723064604191906a80ef164c068814e8097002424d86050a4a175c30185a90b26134400e807900460304054804b2a6a0dd481c81c1035a045c0a781630502056418180771769058e5f18c11182a08d41b8841b0676172439c4159850203420a7cc39185e30fc20d833b05621f4a068c07700fb2fc45f386bb0f7a09f203bc6d704f6508c3de883f185a2f1c61b8c3d112e0cec03880bb042e01f2033c06717760bec5ff406786060be45dc404b8012126c06080b50152175c30185a90aee181426880790046012c2a48bc500ce1da413f807700da0344071c2f7181103465f1804118390316111832b249501de0d8815300120774409890f0a92126c2eb9477061e4e4c0bf833d04e603e40fe82c1017e00ac07180c504e101b694390cd065649ea025c00909360a842eb86030b52134400e81ad062a070c025804901a2464439e810f00ee02ac036811503d61e0441540d1809601240e18315035a002424d80c10bae180c2d4860509a2007403c80d108e6062c198832705160acc15480f48097070c18a80090936175c30185a90c0a01e42ad82a100460304059857709a2007402580d108e60cc4193964d05664d0429140d18b520c54b1b81c32d2a) (ReplayFast.packedGroup 6 0x436a029d0e706724a82027c0f507f6000c0278229043e014c1919275258e05fcaaa82832361014e8eb92430366200c8c3404fa1da43d487787812aaa0b9c0f886d71ab1012602992c321e20c8c954403b801206b42a9854f002a0014017803d01ea007c37a93af07f6152402782bf00a600ec001403d8012153c2a98001006f0ec4a6b8062805f002401785af0aa6152448e803702fe4c1c466822e806f00242a98549123a2334174402f8012154c2a48036802b06b4002800905260054004849b00121814017830b030e04e40c480fd027a4c9c01b952f00ae0eda00ac1ad000a0c2c13380090526154c2a785492c6e126c027804901ea00f400a87c907961a1c03040498a9e154c18582670092017433d806181ca0aca02ec30b04ce0d1c34f83272b2a05ec171404f923a02dc07a87551006018200ac06500c100460bd812f124d00160d680050022005400485ad0a92153c2a9830f00920d6411c849b0f9200f407a40498dfe1b52019c1c900b9005600a81ad000a004400080330092013c03986bb024101ce024800100d3052c623404f835a00440028015006601240008c8b039230aa024c04f1c4500d65ed86bb182100ce00485490a9e05f42a98033009230640248e1719b234bc71185a70ee6376c7078123093e00d46bb404985de072462383652c5a020c61d8c35001217541b2859f04fa1ee45e28c0918562fbc30681230176081c8e69225239100ce004854f0aa6000464780271762000462c8c61191631dc05d809518ce54544178837107621cc3a5821b08d610f2013c0011901006600080090a9e323c0138e23175631e462e94c918d50056002801500110046004800500220056149830e8023001400481ad002200cc1a08009092e53ec2d68593088a1ee417985d305de08c437f86f90212012400a801903de00fc15180010046019c0e48c9b0d76322a011c00100450066151800103da0064b16806902223132034c37f10ee4c44033944b0392316a00cce2319421aec00c40158012125c22286ff0212012437c82f30ba608c4a7d87b9072e005405c8069060a11ac01640158212012400082a3001216b42c982ef0182160cb298069060a428c0f781a3007e58b41bf88770ffa008c03381c9191e12e40d08435002a318a01fce23016234ba011c02317b500ce00880770066002430280010dfe1be4a458109009207bc2c540338012181447e86ff29160424024888d29ae0ebc32e8069060a428c0d18247065a420c01f90b5097200ca034c0010b1500460028009035a01a424d801080b736a460c8e051aee031c6974037a6ea09fc0304011800200243028011006e0ec402d4069800a00240d6849700d21864039804b081d01ce03486190012125c329804b028901a60008009092e1814008805b076e00de000830f020200dc0c1405b8dfe0422008c011001e08940c180ed061d015e30c804ba6c644940304037878604a406040198002388c6288cdd02d218d200bccc11a0e025c6654005800206b400480170096154c2a78057093600dc07a803d0f7217d42fc80050bf64dd413f9445003203043128623014e06540fa405787622234044403d8012126c9ba827f1232511400c800f01821c140539557052654c42664037801206b40258553002e57e400481ad0096154c2a788830dea136c37486ff0936005c03c8181051600dc2f286412ce600f400f8053275e002424d8069262a0afa01ec88300ae06acb2680530f02388c25a80ee806f00240d6807903020a2c37f86e90096154c2a788830dea136c24d8017000200f402d8293006e015ea26829b0a0e583201bc1ab2c9a12d43b48037030a07b402b842f2575016e00f8053275e0c4201ec003007a01cc02d827300f616b400f879080e7191c32692a6807b000c9f9803d21a5016e02d81f9102e207c99082eb00e6423c85890dd11c6430203dc73d062200ee80391dd21e24b0c802925300764aa203cc6ff001206b402585530a9e220c26d849b002e0004112812928be03041e18293262a12fc39e876900d20c4401b8053017d01a639e85e50156014c077869080a7014c94f832b21b1014e19c80988097005c00481ad0002061c0c480c902a201a424d91cb005f1bfc0a24017802e06b2011cc61039234ba00bc0090a92000424d91cb0186522c37f8109020a162a000c009005e0004a9a8017035a0a3c187808c802f008c0e98016806735fc6f1820719d5005e0178e0500120004a9a815303860c5424d88fd0bae00740178023033a012c03c803300a60454358801680a70124029407981b6043c34891a680a70bb4152964d04dd012e00480012a6a054c0e18315093623f42eb801d005e1cf4a328033022a58dc26e80ca806700240009535062a126c47e8023033a175c05c921d28324c4c19895ab284d0006011802f0012000481c81ad03a60024000802f207206b401982af0046175c702804b003a388a025c039002f16946978d771c1e02540254001801200cc157802f002e00040298553035a070c66c8ddb1c2e38946bb81431c1d014e01980170002087400485d7003a388c3b48497005e181437c8057009f381401cc6bb1a5d000601980170ed20a8c01180090bae007425382af092e00bc0ce818d00f2054c15b80e700be154c04283770b2609cc3dc86ff0df2051408493630092)) (q (ReplayFast.packedGroup 6 0xc8c8e7850d24e9005e0b3815d236e4664195850d236500560518403013a18b41834013862a0c5c06c94168017002c66c4011800e00140a980010012070c0058cd518a23284656816f19ba00443dc8748802300240038cd50ba6126c00281530002131c08e400b800a00040e68c58800f001400581cd000e000416940078016001c002800100124c540098c590606319c0088c9c800f00040098c5909d6005400080130012326c25f87c90a22001c11e849b268a03d448d9455033600140a9820b0ab6540c00f8317019d0056009800b00020b4c0024013800a0734005401186921ef41c6400b9aee005400480110b5e004c00280270232172c0c7849b002e14ac24f801b00320204051865b1c46002c2cf812d1e2e1064a4e4019800a009c08c80150026005c24f85cb0031007e004849b0f92133425f823d2ab60ea4a6e80b72139006e06a80df1ec2002a00cc775031e00a40fd8f771a4d005e0148d28802b009c0048011262a04dc00980050232172c0c7849b053a00546998d7b1c2606dc704852b093e20344058811137e15cc42087db1c46508c27f87d108ce3be2008c005004e071c00981190012126c00080ff17c6127c0088c1d2a0e52ac711807502e50056009800500124c54040865b1a6633747098e23008a36b2005c00b1a25004e00485a9000a009c08c849b0eb235dc69780291c4900465ed802917c5002e0148d5a800b002400294ab0012004400285ab092253ec0008017058a004400c8009000a16ac24894fb002e017c0a48019002e000400d80010012004400284910016153c00c8017003e005437e962d0b92004c647877d18ce2ec46308c9b093e09ec3d4818d126a24e449e82e5108221f420c84632bde0dfc012956a8027000400c8017003e07240098bee803f006c3de80688037091464e40178032002400580110a9e154c00285ab092253ec00081950526542441084030146006c1948327065e03540bf817b0f7217d406086770dfe09fc21180f5128604141718311002e331c0758cbc8033002400580110a9e154c00285ab092253ec0008019032a208420180a300360cbc0bf85f5018219dc37f827f084603d44a1810519b1006600f802104e6002400580110a9e154c00285ab092253ec00087b90c0616f47078c81183238946978e1714d2127c2d0818f025635dc253877506e6336400c8e228043007c3dc8009000a16ac24880110c06002c2a7855329f600046408d2f1c2e36a409582172bda33646bb86910e7a07c4057921304fe45d200fc0011902389469787491aed006e24880a501460af2008c01116e1006605783a1046a1b5c014804103be1eac045811f0e9a1d1c132883d0a66107443440118022006c00c8b350e922d1a00cc01b00320b4200dcba10022209c98a800880330014a8488270021002e004800b000a124430280a30df20e2a008c0011615002e008800100162c2a008c00b15e600240028491088e002c002800908922e840e48b290e922cf2005c009000a002c1498009092218143dc82bb08924e2c2d594fb00021be437f80250db2051448d80112c5a1bf400a810509ee0c2c1bf88751262008c0198066802b316400a81c91769005600981c91791004e057827b0221004600484910c0a1ee422480010022314466e8ca10e9232b2008c0090416388c0b485ab092253ec30286ff27161be49bc8145123602e436c82bb004a1ee42248001020a13dc016830b0022004c63980af1ac5004e640829d036609741038d768023375c70d8c7d1a56096c6b9400b80120014248860505764e2c2d594fb04161be437686ff004a4de4051814500be246c0088389119a51141849375024a061c026830f05563364851830503de068c19682470c86440c84990ff0e1213c400540118d221cf40d18cd8800b00240d68005002a004424d80190026002400d81090086029c010801f027a23f40c9401f8036004c00c8109008650c4048805f028a042400486050f720bcc056820b25ce1be43708e230096186409283b70c0e138c06a801f03de068c01a878303421e2c3fd401f805e334200dc01900260024000820b018204240a2801f0036002417980010b06012c30c812509c60eda00dc0130032030400480010212007c02f80470212082c7118145015a080c37080090c0a1be43dc82f30002006c70281130b5200bc01c81ee805f2eec0868ca0803f04f447e81830d42006c089401380260066004849b1eb9004e00485af00b203ec0008019092e030c23e8605021205142de85d50f7208f4035801f0172027c229812f076e594c0c3863906320bbc376802f0346004c09b8666805f0c4462c810b005e45d48b2919320de00c4028918e805f06cc8ee846b23c5004e18281ef005a068c348943506fe21d449895970025007e06180c1124e449407b86988033002428b849b02110046004849b001206b42a78553000200dc0d68005002a00bc00c80090a92004409c855300da00242a4854f0aa6007c48b80490dea4ebc15f40198012004400c80090bea007200cc0090f72152402f8018805f06b40028015001215242a78553005e00ec3dc85f50dfe03d428b805f003a006600c8e230f8e04dc02d403b835a001400a802f0012153c2a98001007a03d400f86e90dea4ebc01d93150092199c3488311009e03bc02983210656) (q (ReplayFast.packedGroup 4 0x3c002815300020052005c0030cb6003a001c0090a82151c2e9800502a6000c177801103760c0c16696371c0a01546978d7701b208d400283030012180c00e87b90df21bfc71186bb0c6208ac95940038006002c0048547000a054c37c80128007000c00580090a8e174c00281530002003400785af0c061ee400b86ff062e259c7b08091052a0cec07a80ad060a33640e68c4d189e174462d4017800a054c31e400f800a000416b8198801b0024002815300160c540b78547062e03642e9800105b6534430187b90bce00fa001c0090a82151c00280010a2e05cc00485470a820ebc912800b0032530ca5b82730a2e186431c83b10056003ca6b8883000a006c00b8003003e01c4037815703f2205c9c188f5004205b48a9800d25c100862928127001a446c286914a801b07841208bdb0126035c006401fa986000c912813521da09040cf8bda802f00242a38005002e0c7c192801f0a1a008421a81308043143409d401fa0ba10d487140178012151c002801701d1006e0048547000a054c000811d0eaa01c40f78305086a415a00cc60b0009002e00485410a8e006444183b1075e003c30c8755020a002a00cc0090a8e174c002801906760014000800902e616bc30186ff003601c486283372179006e66881cd18a90066860926b02ba) (ReplayFast.packedGroup 1 0x2400280010006001c0e68c908013001c70b8003800600242e9849b08fa003a001c0090936002400185410016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36327 : (runProg 6 (evenMask 217) (s36327,get4 s36327 0) p36327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h68 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z6614,(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R Z4347 u86 86),Z7521,(R Z933 u84 84)⟩,⟨Z1849,Z5129,Z1849,Z1849⟩,⟨(R Z2484 u80 80),(R Z5719 u96 96),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z6757 u68 68),(R u1 Z195 1)⟩,⟨Z1323,(R (R Z4578 u60 60) u124 124),Z7707,Z1323⟩,⟨(R u39 Z2032 39),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2612 113),Z5935,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3820,(R Z6871 u68 68),Z501⟩,⟨Z1427,Z4925,Z7848,Z1427⟩,⟨Z2212,(R Z5410 u84 84),Z2212,Z2212⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6152,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4134 u87 87),Z7118,(R (R Z612 u68 68) u80 80)⟩,⟨Z1659,Z5022,Z1659,Z1659⟩,⟨(R u109 Z2319 109),(R Z5553 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3169,Z6424,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z6652,(R u65 Z28 65)⟩,⟨Z993,(R (R (R Z4412 u60 60) u87 87) u124 124),Z7544,Z993⟩,⟨(R u109 Z1905 109),Z5155,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2510 113),(R Z5746 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3677,(R Z6798 u68 68),(R u72 Z286 72)⟩,⟨Z1355,Z4616,Z7740,Z1355⟩,⟨Z2107,(R (R (R Z5316 u84 84) u86 86) u96 96),Z2107,Z2107⟩,⟨Z2681,(R Z5990 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z528,Z3868,Z6949,Z528⟩,⟨(R u29 Z1475 29),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,(R (R (R Z5451 u60 60) u86 86) u124 124),Z2240,Z2240⟩,⟨(R Z2967 u60 60),Z6210,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z696,(R Z4195 u86 86),Z7240,Z696⟩,⟨Z1736,(R (R Z5055 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u45 Z2336 45),Z5597,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3229,Z6510,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,Z6688,(R u65 Z67 65)⟩,⟨Z1114,Z4478,Z7587,Z1114⟩,⟨Z1949,(R (R Z5184 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u49 Z2526 49),Z5788,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3716,(R Z6831 u68 68),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1382,(R (R Z4699 u60 60) u124 124),Z7771,Z1382⟩,⟨Z2157,(R (R (R Z5349 u60 60) u84 84) u124 124),Z2157,Z2157⟩,⟨(R u120 Z2762 120),(R Z6024 u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z551,Z4052,Z6987,Z551⟩,⟨Z1500,(R Z4972 u87 87),Z1500,Z1500⟩,⟨Z2269,(R Z5479 u86 86),Z2269,Z2269⟩,⟨Z2997,Z6284,Z2997,Z2997⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4242 u60 60) u124 124),Z7292,(R Z773 u80 80)⟩,⟨Z1800,(R Z5082 u84 84),Z1800,Z1800⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z5640 u60 60) u124 124),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3280,Z6543,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R Z6725 u68 68),(R u65 Z125 65)⟩,⟨Z1254,(R Z4531 u96 96),Z7622,Z1254⟩,⟨(R u39 Z1978 39),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2558 113),(R (R Z5850 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3759,(R Z6850 u68 68),Z478⟩,⟨Z1406,(R Z4905 u84 84),Z7803,Z1406⟩,⟨Z2184,(R Z5375 u84 84),Z2184,Z2184⟩,⟨(R u120 Z2867 120),Z6080,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z572 16),Z4088,Z7030,(R u16 Z572 16)⟩,⟨(R u29 Z1554 29),(R (R Z4999 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5518 u60 60) u87 87) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,Z6378,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4303 u60 60) u84 84) u124 124),Z7390,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R Z5103 u87 87),Z1827,Z1827⟩,⟨Z2435,(R (R Z5669 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3339,Z6576,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z6620,(R u1 Z11 1)⟩,⟨Z957,(R (R (R Z4358 u60 60) u86 86) u124 124),Z7526,Z957⟩,⟨Z1856,(R (R Z5135 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2490 49),(R Z5724 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R Z6766 u68 68),(R u65 Z227 65)⟩,⟨Z1333,Z4584,Z7712,Z1333⟩,⟨Z2067,Z5280,Z2067,Z2067⟩,⟨(R u113 Z2616 113),(R Z5954 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z3830,(R Z6876 u68 68),Z505⟩,⟨(R Z1439 u60 60),Z4931,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2220,(R Z5417 u84 84),Z2220,Z2220⟩,⟨(R u49 Z2895 49),Z6168,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4152,Z7137,(R (R Z617 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5028,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2323 109),(R Z5558 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3182,Z6432,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6664,(R u65 Z34 65)⟩,⟨Z1003,(R Z4426 u96 96),Z7552,Z1003⟩,⟨Z1925,Z5160,Z1925,Z1925⟩,⟨(R u113 Z2514 113),Z5754,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3683,(R Z6803 u68 68),Z300⟩,⟨Z1359,Z4655,Z7745,Z1359⟩,⟨(R u109 Z2122 109),(R (R Z5322 u84 84) u86 86),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2714 113),(R Z5998 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z536,Z3876,Z6954,Z536⟩,⟨(R u93 Z1485 93),(R (R Z4955 u86 86) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R (R Z5457 u86 86) u96 96),Z2244,Z2244⟩,⟨(R Z2972 u60 60),Z6220,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4211 u96 96),Z7248,(R Z719 u80 80)⟩,⟨Z1755,Z5060,Z1755,Z1755⟩,⟨(R u109 Z2356 109),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3235,Z6520,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z6700,(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z4495,Z7601,(R Z1119 u24 24)⟩,⟨Z1957,(R (R Z5191 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u49 Z2530 49),Z5801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3722,(R Z6835 u68 68),(R u65 Z434 65)⟩,⟨Z1388,Z4704,Z7776,Z1388⟩,⟨Z2161,(R Z5358 u84 84),Z2161,Z2161⟩,⟨(R u120 Z2772 120),Z6046,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z558,(R Z4058 u84 84),Z7000,Z558⟩,⟨(R u29 Z1504 29),(R Z4977 u87 87),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,(R Z5493 u86 86),Z2275,Z2275⟩,⟨Z3012,Z6352,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z780 16),Z4247,Z7322,(R u16 Z780 16)⟩,⟨(R Z1814 u103 103),(R Z5087 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2394 45),Z5646,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3304 120),Z6550,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z6735 u68 68),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z4541 u60 60) u96 96) u124 124),Z7688,(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),(R Z5234 u87 87),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2578 49),Z5856,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z485,Z3765,(R Z6856 u68 68),Z485⟩,⟨Z1410,Z4909,Z7813,Z1410⟩,⟨Z2188,(R Z5381 u84 84),Z2188,Z2188⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6095,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4102,Z7084,(R u16 Z577 16)⟩,⟨(R u29 Z1564 29),(R Z5003 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2302 45),(R Z5527 u87 87),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),Z6388,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4315 u86 86) u87 87),Z7494,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z5108 u87 87),Z1831,Z1831⟩,⟨(R u16 Z2451 16),Z5678,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3355,Z6584,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z6628,(R u65 Z20 65)⟩,⟨Z982,(R Z4367 u86 86),Z7534,Z982⟩,⟨(R Z1867 u68 68),(R Z5139 u96 96),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2497 49),(R Z5736 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3647,(R Z6772 u68 68),Z247⟩,⟨Z1345,Z4599,Z7721,Z1345⟩,⟨(R u72 Z2071 72),(R (R Z5300 u60 60) u124 124),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5964 u68 68),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z509,Z3850,(R Z6883 u68 68),Z509⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z4938 u84 84) u87 87),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2230,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6192,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4167,Z7165,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5041,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2328 109),(R Z5576 u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,Z6440,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z6674,(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),Z4447,Z7558,(R Z1010 u24 24)⟩,⟨Z1937,Z5172,Z1937,Z1937⟩,⟨(R u113 Z2518 113),Z5760,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3691,(R Z6810 u68 68),(R Z321 u8 8)⟩,⟨Z1369,Z4667,Z7753,Z1369⟩,⟨Z2145,(R (R Z5335 u84 84) u87 87),Z2145,Z2145⟩,⟨Z2734,(R Z6006 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z542,Z3880,Z6961,Z542⟩,⟨(R u93 Z1489 93),(R Z4960 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,(R (R Z5462 u86 86) u96 96),Z2253,Z2253⟩,⟨Z2989,Z6252,Z2989,Z2989⟩⟩,⟨⟨Z724,Z4219,Z7257,Z724⟩,⟨Z1760,(R (R Z5070 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2360 109),Z5616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z6533,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,Z6708,(R u1 Z90 1)⟩,⟨Z1165,Z4506,Z7608,Z1165⟩,⟨Z1967,(R (R Z5197 u84 84) u96 96),Z1967,Z1967⟩,⟨(R u113 Z2550 113),Z5810,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,(R Z6839 u68 68),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z4723 u60 60) u124 124),Z7789,Z1392⟩,⟨Z2173,(R (R Z5364 u84 84) u96 96),Z2173,Z2173⟩,⟨(R u39 Z2801 39),Z6062,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z564,(R Z4067 u87 87),Z7008,Z564⟩,⟨(R u29 Z1508 29),Z4981,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2283,(R Z5501 u86 86),Z2283,Z2283⟩,⟨Z3018,Z6360,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z787 16),(R Z4273 u84 84),Z7346,(R u16 Z787 16)⟩,⟨Z1819,(R (R Z5091 u86 86) u96 96),Z1819,Z1819⟩,⟨(R u45 Z2398 45),(R Z5653 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z6560,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3596,(R Z6747 u68 68),Z161⟩,⟨Z1304,(R Z4546 u96 96),Z7692,Z1304⟩,⟨(R u39 Z1993 39),(R (R Z5244 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2588 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z3774,(R Z6860 u68 68),Z491⟩,⟨Z1414,Z4916,Z7824,Z1414⟩,⟨Z2199,(R Z5388 u84 84),Z2199,Z2199⟩,⟨(R u120 Z2877 120),Z6120,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4112 u60 60) u124 124),Z7090,(R u16 Z582 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2307 45),(R (R Z5535 u87 87) u96 96),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3105,Z6400,Z3105,Z3105⟩⟩,⟨⟨Z894,(R (R Z4328 u86 86) u96 96),Z7500,Z894⟩,⟨Z1835,(R Z5113 u87 87),Z1835,Z1835⟩,⟨(R u16 Z2455 16),(R (R Z5699 u60 60) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3382,Z6598,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z6640,(R u65 Z24 65)⟩,⟨(R Z986 u84 84),(R Z4395 u87 87),Z7540,(R Z986 u84 84)⟩,⟨Z1871,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2506 113),(R Z5741 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3671,(R Z6777 u68 68),(R u72 Z275 72)⟩,⟨Z1349,(R (R Z4610 u60 60) u124 124),Z7733,Z1349⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5306,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5978 u68 68),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z519,Z3856,Z6916,Z519⟩,⟨(R u29 Z1468 29),(R Z4943 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R Z5441 u86 86),Z2236,Z2236⟩,⟨Z2952,Z6203,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4179 u60 60) u124 124),Z7182,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,(R (R Z5048 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u45 Z2332 45),(R (R (R Z5584 u60 60) u87 87) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z6496,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,Z6681,(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R (R Z4460 u60 60) u124 124),Z7563,(R u29 Z1057 29)⟩,⟨Z1945,Z5177,Z1945,Z1945⟩,⟨Z2522,(R (R Z5780 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3708,(R Z6815 u68 68),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1377,(R (R Z4683 u60 60) u124 124),Z7762,Z1377⟩,⟨Z2152,(R Z5342 u84 84),Z2152,Z2152⟩,⟨Z2752,(R Z6016 u68 68),Z2752,Z2752⟩⟩,⟨⟨Z546,Z3884,Z6969,Z546⟩,⟨(R u93 Z1495 93),(R Z4965 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2264,(R (R (R Z5470 u60 60) u86 86) u124 124),Z2264,Z2264⟩,⟨(R Z2993 u124 124),Z6274,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z767,Z4231,Z7270,Z767⟩,⟨Z1765,(R Z5076 u84 84),Z1765,Z1765⟩,⟨(R u109 Z2364 109),Z5624,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3264,Z6537,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z6715 u68 68),(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),(R Z4518 u96 96),Z7612,(R Z1171 u24 24)⟩,⟨Z1973,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2554 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z469,Z3739,(R Z6845 u68 68),Z469⟩,⟨Z1396,(R (R Z4728 u60 60) u124 124),Z7797,Z1396⟩,⟨Z2178,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),Z2178,Z2178⟩,⟨(R Z2809 u56 56),Z6072,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z568,Z4083,Z7014,Z568⟩,⟨(R u93 Z1533 93),Z4992,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u124 124),(R Z5508 u86 86),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3024 u60 60),Z6368,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4280 u84 84),Z7360,(R u16 Z796 16)⟩,⟨Z1823,(R Z5097 u86 86),Z1823,Z1823⟩,⟨(R u109 Z2420 109),(R Z5658 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,Z6566,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z165,Z3617,(R Z6753 u68 68),Z165⟩,⟨Z1315,(R Z4551 u96 96),Z7701,Z1315⟩,⟨(R u39 Z2001 39),(R Z5259 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2602 113),(R Z5874 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3799,(R Z6864 u68 68),Z497⟩,⟨Z1419,(R Z4921 u84 84),Z7834,Z1419⟩,⟨Z2207,(R Z5401 u84 84),Z2207,Z2207⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6139,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z594,Z4122,Z7099,Z594⟩,⟨(R u93 Z1595 93),Z5015,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2315 109),(R (R Z5540 u87 87) u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6412,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,(R Z4335 u86 86),Z7517,Z907⟩,⟨Z1840,Z5118,Z1840,Z1840⟩,⟨Z2473,(R Z5708 u96 96),Z2473,Z2473⟩,⟨Z3430,Z6606,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z6616,(R u1 Z5 1)⟩,⟨(R Z934 u86 86),(R Z4350 u86 86),Z7522,(R Z934 u86 86)⟩,⟨Z1850,Z5131,Z1850,Z1850⟩,⟨(R Z2485 u80 80),(R Z5720 u96 96),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R Z6758 u68 68),(R u1 Z206 1)⟩,⟨Z1327,(R (R Z4579 u60 60) u124 124),Z7708,Z1327⟩,⟨(R u39 Z2035 39),(R Z5266 u96 96),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2613 113),Z5938,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3823,(R Z6872 u68 68),Z502⟩,⟨Z1430,(R Z4926 u96 96),Z7850,Z1430⟩,⟨Z2214,(R Z5411 u84 84),Z2214,Z2214⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6159,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z4146 u96 96),Z7119,(R (R Z613 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2320 109),(R Z5554 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3175,Z6426,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z6654,(R u65 Z29 65)⟩,⟨Z997,(R Z4414 u87 87),Z7545,Z997⟩,⟨(R u109 Z1906 109),Z5156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2511 113),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3679,(R Z6799 u68 68),(R u72 Z288 72)⟩,⟨Z1356,Z4618,Z7741,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z5317 u84 84) u86 86),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2682 49),(R Z5992 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3873,Z6950,Z531⟩,⟨(R u29 Z1477 29),(R Z4951 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R Z5453 u86 86),Z2241,Z2241⟩,⟨(R Z2968 u60 60),Z6212,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z714,(R Z4196 u86 86),Z7241,Z714⟩,⟨Z1749,Z5056,Z1749,Z1749⟩,⟨(R u45 Z2337 45),(R Z5599 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3232,Z6512,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z6692,(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),Z4479,Z7589,(R Z1116 u24 24)⟩,⟨Z1950,Z5185,Z1950,Z1950⟩,⟨(R u49 Z2527 49),Z5797,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3718,(R Z6832 u68 68),Z406⟩,⟨Z1383,(R (R Z4700 u60 60) u124 124),Z7773,Z1383⟩,⟨Z2158,(R (R Z5352 u84 84) u96 96),Z2158,Z2158⟩,⟨(R u120 Z2763 120),(R Z6026 u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z555,Z4054,Z6993,Z555⟩,⟨(R u29 Z1501 29),(R Z4973 u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,(R Z5480 u86 86),Z2270,Z2270⟩,⟨(R Z2998 u124 124),Z6288,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4243 u60 60) u124 124),Z7309,(R Z774 u80 80)⟩,⟨Z1811,(R Z5083 u84 84),Z1811,Z1811⟩,⟨(R u45 Z2385 45),Z5642,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3292 120),Z6544,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,(R Z6729 u68 68),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z4534 u96 96),Z7625,(R u29 Z1255 29)⟩,⟨(R u39 Z1981 39),(R Z5226 u87 87),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2575,(R (R Z5851 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z480,Z3762,(R Z6851 u68 68),Z480⟩,⟨Z1407,(R Z4906 u86 86),Z7807,Z1407⟩,⟨Z2185,(R Z5376 u84 84),Z2185,Z2185⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6082,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z573,Z4095,Z7036,Z573⟩,⟨(R u29 Z1555 29),Z5000,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2298 45),(R (R Z5521 u87 87) u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z6380,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4304 u60 60) u84 84) u124 124),Z7392,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z5104 u87 87) u96 96),Z1828,Z1828⟩,⟨(R u16 Z2442 16),Z5673,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3351,Z6578,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,Z6621,(R u1 Z15 1)⟩,⟨Z959,(R (R (R Z4359 u60 60) u86 86) u124 124),Z7530,Z959⟩,⟨Z1858,Z5136,Z1858,Z1858⟩,⟨(R u49 Z2492 49),(R Z5732 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R Z6768 u68 68),(R u65 Z232 65)⟩,⟨Z1335,Z4587,Z7715,Z1335⟩,⟨(R u120 Z2068 120),(R (R Z5282 u60 60) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2617 113),(R Z5956 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,Z3843,(R Z6877 u68 68),Z506⟩,⟨Z1442,(R (R Z4934 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2223,(R (R (R Z5420 u86 86) u87 87) u96 96),Z2223,Z2223⟩,⟨(R u49 Z2901 49),Z6172,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z618,Z4156,Z7151,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5036,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2324 109),(R (R (R Z5569 u60 60) u87 87) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z6434,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z6668,Z35⟩,⟨Z1004,(R Z4427 u96 96),Z7554,Z1004⟩,⟨Z1930,(R (R Z5162 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2515 113),Z5756,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z314,Z3684,(R Z6805 u68 68),Z314⟩,⟨Z1360,Z4656,Z7746,Z1360⟩,⟨Z2133,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z2133,Z2133⟩,⟨(R u113 Z2719 113),(R Z6000 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z537,Z3877,Z6955,Z537⟩,⟨(R u93 Z1486 93),(R Z4956 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2246,(R (R Z5458 u86 86) u96 96),Z2246,Z2246⟩,⟨Z2978,Z6224,Z2978,Z2978⟩⟩,⟨⟨(R Z720 u80 80),(R Z4212 u96 96),Z7249,(R Z720 u80 80)⟩,⟨Z1756,(R Z5062 u96 96),Z1756,Z1756⟩,⟨(R u109 Z2357 109),(R Z5606 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z6524,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3564,Z6704,(R Z87 u68 68)⟩,⟨Z1120,(R (R Z4502 u60 60) u124 124),Z7603,Z1120⟩,⟨Z1960,Z5192,Z1960,Z1960⟩,⟨(R u49 Z2531 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3725,(R Z6836 u68 68),(R u65 Z440 65)⟩,⟨Z1389,Z4706,Z7781,Z1389⟩,⟨Z2162,(R (R (R Z5360 u60 60) u84 84) u124 124),Z2162,Z2162⟩,⟨(R u120 Z2774 120),Z6050,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z561,(R Z4062 u86 86),Z7001,Z561⟩,⟨(R u29 Z1505 29),(R Z4978 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,(R Z5494 u86 86),Z2277,Z2277⟩,⟨Z3015,Z6357,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z781 16),Z4248,Z7323,(R u16 Z781 16)⟩,⟨Z1815,(R (R Z5088 u86 86) u87 87),Z1815,Z1815⟩,⟨(R u45 Z2395 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6552,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R Z6737 u68 68),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z4542 u60 60) u96 96) u124 124),Z7689,(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),(R Z5236 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2579 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,Z3767,(R Z6857 u68 68),Z486⟩,⟨Z1411,(R Z4910 u96 96),Z7814,Z1411⟩,⟨Z2189,(R Z5383 u84 84),Z2189,Z2189⟩,⟨(R u120 Z2874 120),Z6096,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z578 16),Z4104,Z7086,(R u16 Z578 16)⟩,⟨(R u29 Z1565 29),(R Z5005 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),Z6392,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4319 u86 86),Z7495,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,(R Z5109 u87 87),Z1832,Z1832⟩,⟨Z2452,(R (R Z5690 u60 60) u124 124),Z2452,Z2452⟩,⟨Z3357,Z6588,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z6632,(R u65 Z21 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4378 u87 87) u96 96),Z7536,(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1868 u68 68),(R Z5141 u96 96),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2498 49),(R Z5737 u96 96),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z256,Z3649,(R Z6773 u68 68),Z256⟩,⟨Z1346,Z4602,Z7722,Z1346⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5302,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5968 u68 68),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z510,Z3852,Z6901,Z510⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z4939 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2231,(R (R Z5432 u86 86) u96 96),Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z6196,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4170,Z7170,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,(R (R Z5044 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2329,(R (R (R Z5578 u60 60) u87 87) u124 124),Z2329,Z2329⟩,⟨Z3206,Z6444,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,Z6676,(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),Z4451,Z7559,(R Z1011 u24 24)⟩,⟨Z1938,Z5173,Z1938,Z1938⟩,⟨(R u113 Z2519 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3696,(R Z6811 u68 68),(R u72 Z328 72)⟩,⟨Z1370,Z4668,Z7754,Z1370⟩,⟨Z2146,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z2146,Z2146⟩,⟨Z2742,(R Z6008 u68 68),Z2742,Z2742⟩⟩,⟨⟨Z543,Z3881,Z6962,Z543⟩,⟨(R u93 Z1490 93),(R Z4961 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,(R (R Z5463 u86 86) u96 96),Z2255,Z2255⟩,⟨Z2990,Z6256,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z729 16),Z4220,Z7259,(R u16 Z729 16)⟩,⟨Z1761,Z5071,Z1761,Z1761⟩,⟨(R u109 Z2361 109),Z5620,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,Z6534,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,Z6709,(R u1 Z91 1)⟩,⟨Z1167,Z4507,Z7609,Z1167⟩,⟨Z1969,(R Z5198 u84 84),Z1969,Z1969⟩,⟨(R u113 Z2551 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3735,(R Z6840 u68 68),Z455⟩,⟨Z1393,(R (R Z4724 u60 60) u124 124),Z7792,Z1393⟩,⟨Z2175,(R (R Z5366 u84 84) u96 96),Z2175,Z2175⟩,⟨Z2802,Z6064,Z2802,Z2802⟩⟩,⟨⟨Z565,(R Z4078 u96 96),Z7010,Z565⟩,⟨(R u29 Z1509 29),Z4986,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2286,(R Z5502 u86 86),Z2286,Z2286⟩,⟨(R Z3020 u60 60),Z6362,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4275 u84 84),Z7349,(R u16 Z789 16)⟩,⟨Z1820,(R Z5093 u86 86),Z1820,Z1820⟩,⟨(R u109 Z2409 109),(R Z5654 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z6561,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,(R Z6748 u68 68),(R Z162 u8 8)⟩,⟨Z1307,(R Z4547 u96 96),Z7695,Z1307⟩,⟨(R u39 Z1996 39),(R Z5247 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2589 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z3793,(R Z6861 u68 68),Z492⟩,⟨Z1415,(R (R Z4918 u60 60) u124 124),Z7825,Z1415⟩,⟨Z2204,(R Z5397 u84 84),Z2204,Z2204⟩,⟨(R u120 Z2878 120),Z6131,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4114,Z7091,(R u16 Z583 16)⟩,⟨(R u29 Z1569 29),(R Z5010 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2312 45),(R (R Z5536 u87 87) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6406,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z895,(R Z4331 u86 86),Z7513,Z895⟩,⟨Z1836,(R Z5114 u87 87),Z1836,Z1836⟩,⟨Z2456,Z5701,Z2456,Z2456⟩,⟨Z3413,Z6600,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z6644,(R u65 Z25 65)⟩,⟨(R Z988 u87 87),(R Z4402 u87 87),Z7541,(R Z988 u87 87)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5146 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2507 113),(R Z5742 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3672,(R Z6778 u68 68),(R u72 Z277 72)⟩,⟨Z1352,(R (R Z4611 u60 60) u124 124),Z7734,Z1352⟩,⟨(R u120 (R u72 Z2076 72) 120),(R (R Z5310 u60 60) u124 124),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z5980 u68 68),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z522,Z3857,Z6924,Z522⟩,⟨(R u29 Z1470 29),(R Z4945 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,(R Z5442 u86 86),Z2237,Z2237⟩,⟨Z2956,Z6204,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4180 u60 60) u124 124),Z7183,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,Z5049,Z1733,Z1733⟩,⟨(R u45 Z2333 45),(R (R (R Z5585 u60 60) u87 87) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,Z6500,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z6682,(R u1 Z44 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4467,Z7580,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1946,(R (R Z5180 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u49 Z2523 49),Z5781,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3710,(R Z6817 u68 68),(R u72 Z383 72)⟩,⟨Z1378,(R (R Z4684 u60 60) u124 124),Z7768,Z1378⟩,⟨Z2154,(R Z5345 u84 84),Z2154,Z2154⟩,⟨Z2754,(R Z6018 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z547,Z3885,Z6970,Z547⟩,⟨(R u93 Z1496 93),(R Z4967 u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2266 u60 60),(R Z5474 u86 86),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2994 u124 124),Z6276,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z769,Z4234,Z7271,Z769⟩,⟨(R u39 Z1770 39),(R (R Z5077 u84 84) u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2365 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3267,Z6538,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R Z6717 u68 68),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R Z4519 u96 96),Z7617,(R Z1172 u24 24)⟩,⟨Z1974,(R Z5206 u84 84),Z1974,Z1974⟩,⟨(R u113 Z2555 113),Z5841,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3741,(R Z6847 u68 68),Z471⟩,⟨Z1400,Z4730,Z7798,Z1400⟩,⟨Z2180,(R (R Z5371 u84 84) u96 96),Z2180,Z2180⟩,⟨(R u120 Z2815 120),Z6074,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z569,Z4084,Z7015,Z569⟩,⟨(R u93 Z1536 93),Z4993,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2292 u124 124),(R (R Z5510 u87 87) u96 96),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3037,Z6370,Z3037,Z3037⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4288 u84 84),Z7372,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1824,(R (R (R Z5099 u60 60) u86 86) u124 124),Z1824,Z1824⟩,⟨(R u109 Z2421 109),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,Z6568,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3618,(R Z6754 u68 68),(R Z166 u8 8)⟩,⟨Z1316,Z4556,Z7703,Z1316⟩,⟨(R u39 Z2002 39),(R Z5261 u96 96),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2603 113),Z5890,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z3800,(R Z6868 u68 68),Z498⟩,⟨Z1421,(R Z4922 u86 86),Z7835,Z1421⟩,⟨Z2209,(R Z5403 u84 84),Z2209,Z2209⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6140,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z595,Z4124,Z7101,Z595⟩,⟨(R u16 Z1616 16),(R (R Z5018 u60 60) u124 124),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 Z2316 109),(R (R Z5541 u87 87) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6416,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4336 u86 86),Z7518,(R (R Z930 u84 84) u86 86)⟩,⟨Z1845,(R (R Z5124 u60 60) u124 124),Z1845,Z1845⟩,⟨Z2478,(R Z5710 u96 96),Z2478,Z2478⟩,⟨Z3451,Z6608,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z6617,(R u1 Z6 1)⟩,⟨Z936,(R Z4351 u86 86),Z7523,Z936⟩,⟨Z1852,Z5132,Z1852,Z1852⟩,⟨(R Z2486 u80 80),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R Z6759 u68 68),(R u65 Z221 65)⟩,⟨Z1329,(R (R Z4580 u60 60) u124 124),Z7709,Z1329⟩,⟨Z2041,(R (R Z5274 u60 60) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2614 113),Z5942,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3824,(R Z6873 u68 68),Z503⟩,⟨(R Z1437 u60 60),Z4928,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2217,(R (R (R Z5415 u60 60) u84 84) u124 124),Z2217,Z2217⟩,⟨(R u120 Z2887 120),Z6160,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4147 u96 96),Z7122,(R Z615 u68 68)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5026 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2321 109),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3180,Z6428,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z6656,(R u65 Z30 65)⟩,⟨Z998,(R Z4415 u87 87),Z7546,Z998⟩,⟨(R Z1920 u103 103),Z5158,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2512 113),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3680,(R Z6800 u68 68),Z291⟩,⟨Z1357,Z4619,Z7742,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z5318 u84 84) u86 86),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2708 113),(R Z5994 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z533,Z3874,Z6951,Z533⟩,⟨(R u29 Z1483 29),(R (R Z4952 u86 86) u87 87),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,(R (R Z5454 u86 86) u96 96),Z2242,Z2242⟩,⟨(R Z2969 u60 60),Z6214,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z715,Z4203,Z7243,Z715⟩,⟨Z1751,(R Z5057 u84 84),Z1751,Z1751⟩,⟨(R u45 Z2338 45),(R Z5601 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3233,Z6514,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,Z6696,(R u65 Z69 65)⟩,⟨(R Z1117 u24 24),Z4487,Z7592,(R Z1117 u24 24)⟩,⟨Z1951,Z5186,Z1951,Z1951⟩,⟨(R u49 Z2528 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R Z6833 u68 68),(R u1 Z408 1)⟩,⟨Z1384,Z4702,Z7774,Z1384⟩,⟨Z2159,(R Z5353 u84 84),Z2159,Z2159⟩,⟨Z2768,(R Z6028 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z556,Z4055,Z6995,Z556⟩,⟨(R u29 Z1502 29),(R Z4974 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2272,(R Z5489 u86 86),Z2272,Z2272⟩,⟨Z2999,Z6292,Z2999,Z2999⟩⟩,⟨⟨Z776,(R (R Z4244 u60 60) u124 124),Z7312,Z776⟩,⟨(R Z1812 u103 103),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2386 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3293,Z6546,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3586,(R Z6730 u68 68),(R u65 Z127 65)⟩,⟨Z1278,(R Z4535 u96 96),Z7626,Z1278⟩,⟨(R u39 Z1982 39),(R Z5230 u87 87),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2576 49),Z5852,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z481,Z3763,(R Z6853 u68 68),Z481⟩,⟨Z1408,(R Z4907 u87 87),Z7809,Z1408⟩,⟨Z2186,(R (R (R Z5379 u60 60) u84 84) u124 124),Z2186,Z2186⟩,⟨(R u120 Z2871 120),Z6084,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z574,Z4096,Z7065,Z574⟩,⟨(R u29 Z1556 29),Z5001,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2299 45),(R Z5523 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3046 u124 124),Z6382,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4308 u84 84),Z7490,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R Z5105 u87 87),Z1829,Z1829⟩,⟨(R u16 Z2444 16),Z5675,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z6624,(R u1 Z18 1)⟩,⟨Z960,(R Z4362 u86 86),Z7531,Z960⟩,⟨Z1865,Z5137,Z1865,Z1865⟩,⟨(R u49 Z2493 49),(R Z5733 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R Z6770 u68 68),(R u65 Z233 65)⟩,⟨Z1336,Z4595,Z7716,Z1336⟩,⟨(R u72 Z2069 72),Z5284,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2626,(R Z5960 u68 68),Z2626,Z2626⟩⟩,⟨⟨Z507,Z3847,(R Z6880 u68 68),Z507⟩,⟨(R (R Z1460 u84 84) u96 96),Z4935,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2224,(R (R Z5425 u86 86) u87 87),Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z6180,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4163,Z7155,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5039 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2325 109),(R (R (R Z5574 u60 60) u87 87) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,Z6436,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z6670,(R u1 Z36 1)⟩,⟨Z1005,Z4435,Z7556,Z1005⟩,⟨Z1935,Z5163,Z1935,Z1935⟩,⟨(R u113 Z2516 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3688,(R Z6807 u68 68),(R u39 Z315 39)⟩,⟨Z1362,(R (R Z4663 u60 60) u124 124),Z7747,Z1362⟩,⟨Z2136,(R (R (R Z5329 u84 84) u87 87) u96 96),Z2136,Z2136⟩,⟨(R u113 Z2720 113),(R Z6002 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z539,Z3878,Z6957,Z539⟩,⟨(R u93 Z1487 93),(R Z4957 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,(R (R Z5459 u86 86) u96 96),Z2247,Z2247⟩,⟨Z2979,Z6228,Z2979,Z2979⟩⟩,⟨⟨(R Z721 u80 80),Z4215,Z7251,(R Z721 u80 80)⟩,⟨Z1757,Z5064,Z1757,Z1757⟩,⟨(R u109 Z2358 109),(R Z5607 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z6528,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6705,Z88⟩,⟨(R Z1121 u24 24),(R (R Z4503 u60 60) u124 124),Z7606,(R Z1121 u24 24)⟩,⟨Z1961,(R (R Z5193 u84 84) u86 86),Z1961,Z1961⟩,⟨(R u49 Z2532 49),(R (R Z5808 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3729,(R Z6837 u68 68),(R u65 Z441 65)⟩,⟨Z1390,Z4707,Z7782,Z1390⟩,⟨Z2166,(R Z5362 u84 84),Z2166,Z2166⟩,⟨(R Z2785 u86 86),Z6052,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z562,(R Z4063 u86 86),Z7003,Z562⟩,⟨(R u29 Z1506 29),Z4979,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2279,Z2279⟩,⟨Z3016,Z6358,Z3016,Z3016⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4253 u84 84) u86 86),Z7327,(R u16 Z783 16)⟩,⟨(R Z1817 u103 103),(R Z5089 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5651 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3317,Z6556,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3594,(R Z6742 u68 68),(R Z139 u68 68)⟩,⟨(R u93 Z1292 93),(R (R (R Z4543 u60 60) u96 96) u124 124),Z7690,(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z5238,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2586 49),(R (R Z5861 u60 60) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z488,Z3771,(R Z6858 u68 68),Z488⟩,⟨Z1412,Z4912,Z7816,Z1412⟩,⟨Z2197,(R Z5385 u84 84),Z2197,Z2197⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6098,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z579,(R (R Z4110 u60 60) u124 124),Z7087,Z579⟩,⟨(R u29 Z1566 29),(R Z5006 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2305 45),(R Z5531 u87 87),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),Z6393,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4326 u86 86) u96 96),Z7496,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5110 u87 87),Z1833,Z1833⟩,⟨(R u16 Z2453 16),Z5692,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z6634,(R u65 Z22 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4386 u87 87),Z7538,(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1869 u68 68),(R Z5142 u96 96),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2499 49),(R Z5738 u96 96),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3651,(R Z6774 u68 68),Z267⟩,⟨Z1347,Z4603,Z7725,Z1347⟩,⟨(R u120 Z2073 120),(R (R Z5304 u60 60) u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2651 u56 56),(R Z5974 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z511,Z3854,Z6911,Z511⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z4940 u84 84),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2233,(R Z5438 u86 86),Z2233,Z2233⟩,⟨Z2942,Z6200,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,Z7177,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1723,Z5045,Z1723,Z1723⟩,⟨(R u45 Z2330 45),(R Z5579 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,Z6446,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z6678,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R Z4458 u60 60) u124 124),Z7560,(R u29 Z1044 29)⟩,⟨Z1940,(R (R Z5175 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2520 113),Z5772,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3697,(R Z6812 u68 68),(R u72 Z331 72)⟩,⟨Z1374,Z4671,Z7758,Z1374⟩,⟨Z2150,(R Z5340 u84 84),Z2150,Z2150⟩,⟨Z2743,(R Z6010 u68 68),Z2743,Z2743⟩⟩,⟨⟨Z544,Z3882,Z6963,Z544⟩,⟨(R u93 Z1492 93),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2257,(R Z5464 u86 86),Z2257,Z2257⟩,⟨Z2991,Z6268,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z732 16),Z4227,Z7265,(R u16 Z732 16)⟩,⟨Z1762,(R (R Z5074 u84 84) u87 87),Z1762,Z1762⟩,⟨(R u109 Z2362 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3261,Z6535,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z6712,(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),(R Z4515 u96 96),Z7610,(R Z1169 u24 24)⟩,⟨Z1971,(R Z5199 u84 84),Z1971,Z1971⟩,⟨(R u113 Z2552 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3737,(R Z6841 u68 68),Z459⟩,⟨Z1394,(R (R Z4726 u60 60) u124 124),Z7795,Z1394⟩,⟨Z2176,(R (R Z5367 u84 84) u96 96),Z2176,Z2176⟩,⟨(R u39 Z2803 39),Z6068,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4079 u96 96),Z7011,(R u16 Z566 16)⟩,⟨(R u29 Z1510 29),(R (R Z4988 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2289 u124 124),(R (R (R Z5506 u60 60) u86 86) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3022 u60 60),Z6364,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4276 u84 84),Z7350,(R u16 Z790 16)⟩,⟨Z1821,(R Z5095 u86 86),Z1821,Z1821⟩,⟨(R u109 Z2411 109),(R Z5656 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z6564,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3614,(R Z6750 u68 68),(R Z163 u8 8)⟩,⟨Z1309,(R Z4548 u96 96),Z7697,Z1309⟩,⟨(R u39 Z1998 39),Z5253,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2590 49),Z5868,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z495,Z3794,(R Z6862 u68 68),Z495⟩,⟨Z1416,Z4919,Z7831,Z1416⟩,⟨Z2205,(R Z5398 u84 84),Z2205,Z2205⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6132,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4115,Z7092,(R u16 Z584 16)⟩,⟨(R u93 Z1591 93),(R Z5011 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),(R (R Z5537 u87 87) u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6408,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z896,(R Z4332 u86 86),Z7514,Z896⟩,⟨Z1837,Z5115,Z1837,Z1837⟩,⟨Z2467,(R (R Z5705 u60 60) u124 124),Z2467,Z2467⟩,⟨Z3422,Z6602,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z6648,(R u65 Z26 65)⟩,⟨Z991,(R Z4403 u87 87),Z7542,Z991⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5147 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2508 113),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z3674,(R Z6793 u68 68),Z282⟩,⟨Z1353,(R (R Z4612 u60 60) u124 124),Z7735,Z1353⟩,⟨Z2083,(R (R Z5311 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 Z2660 120),(R Z5986 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z524,Z3861,Z6946,Z524⟩,⟨(R u29 Z1473 29),(R Z4946 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,(R Z5445 u86 86),Z2238,Z2238⟩,⟨Z2963,Z6205,Z2963,Z2963⟩⟩,⟨⟨Z671,Z4184,Z7187,Z671⟩,⟨Z1734,Z5050,Z1734,Z1734⟩,⟨(R u45 Z2334 45),Z5593,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3216,Z6504,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,Z6683,(R u1 Z45 1)⟩,⟨Z1101,(R Z4470 u96 96),Z7582,Z1101⟩,⟨Z1947,Z5181,Z1947,Z1947⟩,⟨(R u49 Z2524 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3712,(R Z6829 u68 68),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1380,Z4687,Z7769,Z1380⟩,⟨Z2155,(R Z5346 u84 84),Z2155,Z2155⟩,⟨(R Z2755 u56 56),(R Z6020 u68 68),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z548,Z3886,Z6982,Z548⟩,⟨(R u93 Z1498 93),(R (R Z4968 u87 87) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2267 u60 60),(R Z5476 u86 86),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z2995 u124 124),Z6280,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4235,Z7285,(R Z771 u80 80)⟩,⟨Z1789,(R Z5079 u84 84),Z1789,Z1789⟩,⟨Z2382,Z5637,Z2382,Z2382⟩,⟨Z3268,Z6540,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R Z6722 u68 68),(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R Z4520 u96 96),Z7618,(R Z1173 u24 24)⟩,⟨Z1975,(R (R Z5211 u86 86) u96 96),Z1975,Z1975⟩,⟨(R u113 Z2556 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z3756,(R Z6848 u68 68),Z472⟩,⟨Z1402,Z4731,Z7800,Z1402⟩,⟨Z2182,(R (R Z5372 u84 84) u96 96),Z2182,Z2182⟩,⟨(R u120 Z2818 120),Z6076,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z570 16),Z4086,Z7022,(R u16 Z570 16)⟩,⟨(R (R Z1552 u86 86) u96 96),Z4996,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2293 u124 124),(R Z5511 u87 87),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3038,Z6372,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4294 u84 84),Z7374,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1825,(R Z5100 u86 86),Z1825,Z1825⟩,⟨(R u109 Z2424 109),(R Z5662 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3335,Z6570,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3619,(R Z6755 u68 68),(R Z167 u8 8)⟩,⟨Z1321,Z4566,Z7705,Z1321⟩,⟨Z2030,(R Z5262 u96 96),Z2030,Z2030⟩,⟨(R u113 Z2604 113),Z5902,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3811,(R Z6869 u68 68),Z499⟩,⟨Z1424,(R Z4923 u87 87),Z7844,Z1424⟩,⟨Z2210,(R (R (R Z5405 u60 60) u84 84) u124 124),Z2210,Z2210⟩,⟨(R u120 Z2883 120),Z6148,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z601,(R Z4128 u84 84),Z7103,Z601⟩,⟨(R u16 Z1625 16),Z5019,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2317 109),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6418,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4343 u86 86),Z7519,(R (R Z931 u84 84) u86 86)⟩,⟨Z1846,Z5126,Z1846,Z1846⟩,⟨Z2482,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2482,Z2482⟩,⟨Z3452,Z6610,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z6619,(R u1 Z7 1)⟩,⟨Z941,(R Z4352 u86 86),Z7525,Z941⟩,⟨Z1855,Z5133,Z1855,Z1855⟩,⟨(R Z2487 u80 80),(R Z5723 u96 96),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R Z6763 u68 68),(R u65 Z226 65)⟩,⟨Z1330,Z4583,Z7710,Z1330⟩,⟨(R (R Z2056 u8 8) u56 56),Z5278,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2615 113),Z5950,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z3825,(R Z6875 u68 68),Z504⟩,⟨(R Z1438 u60 60),Z4930,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2219,(R (R (R Z5416 u60 60) u84 84) u124 124),Z2219,Z2219⟩,⟨Z2893,Z6164,Z2893,Z2893⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4148 u96 96),Z7129,(R (R Z616 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5027,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2322 109),(R Z5557 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3181,Z6430,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z6660,(R u65 Z32 65)⟩,⟨Z999,(R Z4418 u87 87),Z7551,Z999⟩,⟨Z1924,Z5159,Z1924,Z1924⟩,⟨(R u113 Z2513 113),(R Z5752 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3682,(R Z6801 u68 68),(R Z298 u86 86)⟩,⟨Z1358,Z4651,Z7743,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5320 u84 84) u86 86),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2713 113),(R Z5996 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z534,Z3875,Z6953,Z534⟩,⟨(R u93 Z1484 93),(R Z4954 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R (R Z5455 u86 86) u96 96),Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6216,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4210 u96 96),Z7245,(R Z718 u80 80)⟩,⟨Z1753,(R Z5058 u86 86),Z1753,Z1753⟩,⟨(R u45 Z2339 45),(R Z5603 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3234,Z6516,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z6698,(R u65 Z70 65)⟩,⟨(R Z1118 u24 24),Z4494,Z7600,(R Z1118 u24 24)⟩,⟨Z1956,(R (R Z5190 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2529 49),Z5800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3721,(R Z6834 u68 68),(R u1 Z421 1)⟩,⟨Z1385,Z4703,Z7775,Z1385⟩,⟨Z2160,(R Z5357 u84 84),Z2160,Z2160⟩,⟨(R u120 Z2771 120),Z6036,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z557,Z4056,Z6996,Z557⟩,⟨(R u29 Z1503 29),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2273,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2273,Z2273⟩,⟨Z3011,Z6350,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z778 16),Z4246,Z7317,(R u16 Z778 16)⟩,⟨(R Z1813 u103 103),(R Z5086 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5645,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u120 Z3298 120),Z6548,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z6734 u68 68),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z4536 u96 96),Z7629,(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2577 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z483,Z3764,(R Z6855 u68 68),Z483⟩,⟨Z1409,Z4908,Z7810,Z1409⟩,⟨Z2187,(R Z5380 u84 84),Z2187,Z2187⟩,⟨(R u120 Z2872 120),Z6092,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u16 Z576 16),Z4100,Z7082,(R u16 Z576 16)⟩,⟨(R u29 Z1557 29),(R Z5002 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2301 45),(R Z5526 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u124 124),Z6384,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4314 u86 86) u87 87),Z7493,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z5106 u87 87),Z1830,Z1830⟩,⟨(R u16 Z2445 16),(R (R Z5677 u60 60) u124 124),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3353,Z6582,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z6626,(R u65 Z19 65)⟩,⟨Z962,(R Z4366 u86 86),Z7533,Z962⟩,⟨(R Z1866 u68 68),(R Z5138 u96 96),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u49 Z2496 49),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3644,(R Z6771 u68 68),Z244⟩,⟨Z1344,Z4596,Z7718,Z1344⟩,⟨(R u120 Z2070 120),(R (R Z5295 u60 60) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2628,(R Z5962 u68 68),Z2628,Z2628⟩⟩,⟨⟨Z508,Z3848,(R Z6881 u68 68),Z508⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z4936,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2225,(R (R Z5426 u86 86) u87 87),Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z6184,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4164,Z7160,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2326 109),(R Z5575 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3203,Z6438,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,Z6672,(R u1 Z37 1)⟩,⟨Z1009,Z4444,Z7557,Z1009⟩,⟨Z1936,Z5164,Z1936,Z1936⟩,⟨(R u113 Z2517 113),Z5759,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3689,(R Z6809 u68 68),(R u39 Z320 39)⟩,⟨Z1368,(R (R Z4664 u60 60) u124 124),Z7748,Z1368⟩,⟨Z2144,(R (R Z5330 u84 84) u87 87),Z2144,Z2144⟩,⟨Z2731,(R Z6004 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z541,Z3879,Z6958,Z541⟩,⟨(R u93 Z1488 93),(R Z4959 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124),Z2249,Z2249⟩,⟨Z2982,Z6232,Z2982,Z2982⟩⟩,⟨⟨Z722,Z4218,Z7256,Z722⟩,⟨Z1759,Z5068,Z1759,Z1759⟩,⟨(R u109 Z2359 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3258,Z6532,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,Z6707,(R u1 Z89 1)⟩,⟨Z1160,(R (R Z4504 u60 60) u124 124),Z7607,Z1160⟩,⟨Z1963,(R (R Z5194 u84 84) u87 87),Z1963,Z1963⟩,⟨(R u113 Z2549 113),Z5809,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3732,(R Z6838 u68 68),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z4722 u60 60) u124 124),Z7786,Z1391⟩,⟨Z2171,(R (R Z5363 u84 84) u96 96),Z2171,Z2171⟩,⟨Z2787,Z6060,Z2787,Z2787⟩⟩,⟨⟨Z563,(R Z4064 u86 86),Z7004,Z563⟩,⟨(R u29 Z1507 29),(R Z4980 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2281,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2281,Z2281⟩,⟨Z3017,Z6359,Z3017,Z3017⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4256 u84 84) u86 86),Z7345,(R u16 Z784 16)⟩,⟨Z1818,(R Z5090 u86 86),Z1818,Z1818⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5652,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3318,Z6557,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z150,Z3595,(R Z6745 u68 68),Z150⟩,⟨(R u93 Z1293 93),(R (R (R Z4544 u60 60) u96 96) u124 124),Z7691,(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),Z5242,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u49 Z2587 49),Z5862,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z3773,(R Z6859 u68 68),Z489⟩,⟨Z1413,Z4915,Z7817,Z1413⟩,⟨Z2198,(R (R (R Z5387 u60 60) u84 84) u124 124),Z2198,Z2198⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6100,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z580,(R (R Z4111 u60 60) u124 124),Z7089,Z580⟩,⟨(R u29 Z1567 29),(R Z5007 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2306 45),(R (R Z5533 u87 87) u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z6396,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4327 u86 86) u96 96),Z7498,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,(R (R (R Z5112 u60 60) u87 87) u124 124),Z1834,Z1834⟩,⟨(R u16 Z2454 16),(R (R Z5695 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3373,Z6596,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z6636,(R u65 Z23 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4387 u87 87),Z7539,(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1870 u68 68),(R Z5143 u96 96),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u49 Z2505 49),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3654,(R Z6775 u68 68),(R Z269 u8 8)⟩,⟨Z1348,Z4604,Z7732,Z1348⟩,⟨(R u72 Z2074 72),Z5305,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2652 u60 60),(R Z5976 u68 68),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z512,Z3855,Z6915,Z512⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z4941 u84 84) u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨Z2235,(R (R (R Z5440 u60 60) u86 86) u124 124),Z2235,Z2235⟩,⟨Z2946,Z6202,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4178 u60 60) u124 124),Z7181,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1729,Z5046,Z1729,Z1729⟩,⟨(R u45 Z2331 45),(R Z5580 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,Z6448,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,Z6680,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R (R Z4459 u60 60) u124 124),Z7561,(R u29 Z1056 29)⟩,⟨Z1943,Z5176,Z1943,Z1943⟩,⟨(R u113 Z2521 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3707,(R Z6813 u68 68),(R (R Z352 u87 87) u103 103)⟩,⟨Z1375,(R (R Z4682 u60 60) u124 124),Z7761,Z1375⟩,⟨Z2151,(R (R Z5341 u84 84) u96 96),Z2151,Z2151⟩,⟨Z2744,(R Z6012 u68 68),Z2744,Z2744⟩⟩,⟨⟨Z545,Z3883,Z6966,Z545⟩,⟨(R u93 Z1494 93),(R Z4964 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,(R Z5468 u86 86),Z2260,Z2260⟩,⟨Z2992,Z6272,Z2992,Z2992⟩⟩,⟨⟨Z750,Z4228,Z7266,Z750⟩,⟨Z1763,(R Z5075 u84 84),Z1763,Z1763⟩,⟨(R u109 Z2363 109),Z5623,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z6536,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R Z6714 u68 68),(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R Z4516 u96 96),Z7611,(R Z1170 u24 24)⟩,⟨Z1972,(R Z5203 u84 84),Z1972,Z1972⟩,⟨(R u113 Z2553 113),Z5816,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z460,Z3738,(R Z6842 u68 68),Z460⟩,⟨Z1395,(R (R Z4727 u60 60) u124 124),Z7796,Z1395⟩,⟨Z2177,(R (R Z5368 u84 84) u96 96),Z2177,Z2177⟩,⟨(R u39 Z2807 39),Z6070,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z567,(R Z4080 u96 96),Z7013,Z567⟩,⟨(R u93 Z1532 93),Z4990,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2290,(R (R (R Z5507 u60 60) u86 86) u124 124),Z2290,Z2290⟩,⟨(R Z3023 u60 60),Z6366,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),(R Z4277 u84 84),Z7354,(R u16 Z793 16)⟩,⟨Z1822,(R Z5096 u86 86),Z1822,Z1822⟩,⟨(R u109 Z2412 109),(R Z5657 u96 96),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3326,Z6565,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3615,(R Z6751 u68 68),(R Z164 u8 8)⟩,⟨Z1310,(R Z4550 u96 96),Z7699,Z1310⟩,⟨(R u39 Z1999 39),(R (R Z5255 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u49 Z2591 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3797,(R Z6863 u68 68),Z496⟩,⟨Z1418,Z4920,Z7832,Z1418⟩,⟨Z2206,(R (R (R Z5400 u60 60) u84 84) u124 124),Z2206,Z2206⟩,⟨(R u120 Z2880 120),Z6136,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z585,Z4116,Z7094,Z585⟩,⟨(R u93 Z1592 93),Z5014,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2314 109),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6410,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,(R Z4334 u86 86),Z7516,Z906⟩,⟨Z1838,(R Z5116 u96 96),Z1838,Z1838⟩,⟨Z2472,(R (R Z5706 u60 60) u124 124),Z2472,Z2472⟩,⟨Z3427,Z6604,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z6650,(R u65 Z27 65)⟩,⟨Z992,(R (R (R Z4411 u60 60) u87 87) u124 124),Z7543,Z992⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5154 u60 60) u124 124),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2509 113),(R Z5745 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3675,(R Z6795 u68 68),(R u72 Z284 72)⟩,⟨Z1354,Z4615,Z7738,Z1354⟩,⟨(R u45 Z2084 45),(R (R Z5314 u84 84) u86 86),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z5988 u68 68),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z525,Z3866,Z6948,Z525⟩,⟨(R u29 Z1474 29),(R Z4947 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,(R Z5447 u86 86),Z2239,Z2239⟩,⟨Z2965,Z6208,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z682 16),(R Z4194 u86 86),Z7207,(R u16 Z682 16)⟩,⟨Z1735,(R (R Z5054 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u45 Z2335 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3228,Z6508,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,Z6684,(R u65 Z66 65)⟩,⟨Z1112,Z4474,Z7583,Z1112⟩,⟨Z1948,Z5182,Z1948,Z1948⟩,⟨(R u49 Z2525 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3715,(R Z6830 u68 68),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1381,(R (R Z4698 u60 60) u124 124),Z7770,Z1381⟩,⟨Z2156,(R Z5347 u84 84),Z2156,Z2156⟩,⟨(R Z2757 u56 56),(R Z6021 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z550,Z4050,Z6984,Z550⟩,⟨(R u93 Z1499 93),(R Z4970 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2268 u60 60),(R (R (R Z5478 u60 60) u86 86) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z2996 u124 124),Z6283,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4236,Z7286,(R Z772 u80 80)⟩,⟨Z1799,(R Z5081 u84 84),Z1799,Z1799⟩,⟨(R u45 Z2383 45),Z5638,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3274,Z6541,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R Z6723 u68 68),(R u1 Z104 1)⟩,⟨Z1174,(R Z4527 u96 96),Z7620,Z1174⟩,⟨Z1976,(R Z5217 u86 86),Z1976,Z1976⟩,⟨(R u113 Z2557 113),Z5846,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3758,(R Z6849 u68 68),Z475⟩,⟨Z1403,Z4904,Z7801,Z1403⟩,⟨Z2183,(R Z5373 u84 84),Z2183,Z2183⟩,⟨(R (R Z2839 u87 87) u103 103),Z6078,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4087,Z7029,(R u16 Z571 16)⟩,⟨Z1553,Z4997,Z1553,Z1553⟩,⟨(R Z2294 u124 124),(R Z5516 u87 87),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3042,Z6376,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7380,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1826,(R Z5101 u86 86),Z1826,Z1826⟩,⟨(R Z2433 u103 103),Z5666,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3337,Z6572,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R Z6756 u68 68),Z194⟩,⟨Z1322,(R (R Z4577 u60 60) u124 124),Z7706,Z1322⟩,⟨(R u39 Z2031 39),(R Z5263 u96 96),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2605 113),Z5926,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3813,(R Z6870 u68 68),Z500⟩,⟨Z1425,Z4924,Z7846,Z1425⟩,⟨Z2211,(R (R (R Z5409 u60 60) u84 84) u124 124),Z2211,Z2211⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6150,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z607,(R Z4132 u86 86),Z7106,Z607⟩,⟨(R Z1628 u24 24),Z5020,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2318 109),(R Z5552 u87 87),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z6420,Z3158,Z3158⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4344 u86 86),Z7520,(R (R Z932 u84 84) u86 86)⟩,⟨Z1847,(R Z5127 u96 96),Z1847,Z1847⟩,⟨(R Z2483 u80 80),(R Z5718 u96 96),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3454,Z6612,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36327 ok36327)
