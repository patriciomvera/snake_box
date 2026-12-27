import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s34782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1974385) (lf 666609719254876172) (lf 57349)) (node (lf 156136825651220) (lf 3211625) (lf 891820486949388356) (lf 156136825651220)) (node (lf 12416622761) (lf 1008922875703066708) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726248130400632852) (lf 7896017206044386557996) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 13355901063) (lf 16577880247) (lf 135249863294996) (lf 13355901063)) (node (lf 97318121824393) (lf 878297595049787416) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624304816) (lf 7379562399781945344016) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101272279) (lf 7527091336166825705524) (lf 15101272279) (lf 15101272279))) (node (node (lf 9961448981879698046982) (lf 3293449) (lf 13960085584) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 105564391104576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 99135164195684672269221896) (lf 7379517368183718068248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 942181) (lf 8265105227498765598796) (lf 942181) (lf 942181))) (node (node (lf 7822230218758660702340) (lf 3359035) (lf 8707836070477622345764) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 1008905283517022260) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027415751) (lf 8855301933377975222302) (lf 14027415751) (lf 14027415751)) (node (lf 1908841) (lf 11812274184) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1597575) (lf 132507192074417) (lf 747674512547692556) (lf 1597575)) (node (lf 1351843) (lf 3211639) (lf 8560226107782356140102) (lf 1351843)) (node (lf 1548443) (lf 6346364587667236257808) (lf 1548443) (lf 1548443)) (node (lf 8117540287063797563540) (lf 7822320301741961707564) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 110511187370117) (lf 16577798361) (lf 101165136543766) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 954870333587488792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 8265105194513416765456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761931) (lf 7896125296833490157620) (lf 761931) (lf 761931))) (node (node (lf 1187857) (lf 3227925) (lf 108864805060676) (lf 1187857)) (node (lf 8781505959783715651750) (lf 810742495423397932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 8265060162915189489688) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990891) (lf 10403102742) (lf 1990891) (lf 1990891))) (node (node (lf 87421443301511) (lf 3227973) (lf 972868787567788070) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 1008906378532118582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418185) (lf 864785697729937452) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638012073) (lf 8781388844198808289288) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 4630683653) (lf 16443662547) (lf 101164599672846) (lf 4630683653)) (node (lf 125905424130181) (lf 92369916657680) (lf 9003083083436616695896) (lf 125905424130181)) (node (lf 1581245) (lf 963862688898400272) (lf 1581245) (lf 1581245)) (node (lf 119311441748167) (lf 7527082325669036064814) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476787339) (lf 16443613373) (lf 882787998927192086) (lf 11476787339)) (node (lf 59927477723173) (lf 810737553727979550) (lf 59927477723173) (lf 59927477723173)) (node (lf 47833655336967) (lf 864783497632940056) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510321749) (lf 8855337975369133785142) (lf 6510321749) (lf 6510321749))) (node (node (lf 114908697043081) (lf 3408159) (lf 118761215164496) (lf 114908697043081)) (node (lf 97318390276241) (lf 810743593928343587) (lf 97318390276241) (lf 97318390276241)) (node (lf 1679437) (lf 7527046288075924013086) (lf 1679437) (lf 1679437)) (node (lf 6778560549) (lf 101166881923128) (lf 6778560549) (lf 6778560549))) (node (node (lf 31337759301653) (lf 3457357) (lf 108863463358534) (lf 31337759301653)) (node (lf 105015777091751) (lf 1008911880586788928) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948553) (lf 864791195288076342) (lf 16174948553) (lf 16174948553)) (node (lf 13429734148748914294828) (lf 828737106817253384) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 2617319431) (lf 2007269) (lf 7305586274501646270484) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 954870333050617872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 7895990169053459496976) (lf 12819292319) (lf 12819292319)) (node (lf 48934106603593) (lf 8265006131814288850990) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112709673787525) (lf 3219847) (lf 129753378816036) (lf 112709673787525)) (node (lf 130304812916909) (lf 963859941058854942) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852103) (lf 7084333434206809341976) (lf 48933703852103) (lf 48933703852103)) (node (lf 70925010329681) (lf 7896125303430559924288) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 5704425491) (lf 3375405) (lf 135256305746036) (lf 5704425491)) (node (lf 3691421747) (lf 1080959579020197934) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 7527082316872943042590) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986864231) (lf 6051198663690790535176) (lf 7986864231) (lf 7986864231))) (node (node (lf 119309428007063) (lf 3359067) (lf 882806690624864312) (lf 119309428007063)) (node (lf 1405154423445291032) (lf 1080973869248479299) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167571) (lf 963886879764824148) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8707800026287440527368) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 548871) (lf 70926084202601) (lf 91268860657676) (lf 548871)) (node (lf 1288063580368977934) (lf 3195245) (lf 9002947964452679057476) (lf 1288063580368977934)) (node (lf 12953526425) (lf 1080980466318344259) (lf 12953526425) (lf 12953526425)) (node (lf 134704738771155) (lf 7379517379178834346028) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 13745036271623) (lf 16577781975) (lf 7674728321559367811092) (lf 13745036271623)) (node (lf 128104447402121) (lf 819744752580083736) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 8855301925681393827856) (lf 565315) (lf 565315)) (node (lf 14564384921) (lf 8855256909476329340980) (lf 14564384921) (lf 14564384921))) (node (node (lf 9731956871) (lf 3293453) (lf 16376004724) (lf 9731956871)) (node (lf 97318524510375) (lf 116561320149076) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 8855256894083166552088) (lf 110514274869385) (lf 110514274869385)) (node (lf 843843) (lf 8855446078252865290324) (lf 843843) (lf 843843))) (node (node (lf 30238247673875) (lf 3506491) (lf 96768164364326) (lf 30238247673875)) (node (lf 93091568025198314593337364) (lf 1080962874132160564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 8855337962174994251806) (lf 14027382927) (lf 14027382927)) (node (lf 1621353597059760200) (lf 114358336749576) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1335443) (lf 132507057660081) (lf 96766419533836) (lf 1335443)) (node (lf 1351717) (lf 3342711) (lf 9002983994349209714758) (lf 1351717)) (node (lf 1466539) (lf 7822104113566684741648) (lf 1466539) (lf 1466539)) (node (lf 9003002018649834291348) (lf 7896125292435443646508) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 110512261243017) (lf 16443580601) (lf 118757322850326) (lf 110512261243017)) (node (lf 1400875) (lf 1008889885857701912) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 6346391613663047041048) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007711) (lf 8265096207105371308084) (lf 1007711) (lf 1007711))) (node (node (lf 44531361882121) (lf 3277079) (lf 129755526299716) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 864785690951942188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 8855392002071987912728) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990819) (lf 1441947) (lf 1990819) (lf 1990819))) (node (node (lf 118207768879239) (lf 3162439) (lf 972878686393663544) (lf 118207768879239)) (node (lf 1499191) (lf 1080971125167358006) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 1080958479844114476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040960235) (lf 828759097586679816) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 11074084997) (lf 1108019665060905138) (lf 118756785979406) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 819744752043212816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 6715389541134645952528) (lf 1564735) (lf 1564735)) (node (lf 135804250415255) (lf 8855247898978539700270) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1140957195) (lf 15839494332) (lf 8707800033984021921814) (lf 1140957195)) (node (lf 11068532857727317475340) (lf 819741998096760862) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736550504384708614) (lf 1008898685709058072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 761941) (lf 8855355989767643299894) (lf 761941) (lf 761941))) (node (node (lf 7674638247921714299016) (lf 3178789) (lf 135253889826896) (lf 7674638247921714299016)) (node (lf 132503030833297) (lf 819750794189783086) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132727140421) (lf 8855211861385427648542) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241445) (lf 107760730464324) (lf 15638241445) (lf 15638241445))) (node (node (lf 48932092846103) (lf 3211601) (lf 1062968271127281752) (lf 48932092846103)) (node (lf 135801968320663) (lf 1080969471201927232) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948497) (lf 1080963977402253366) (lf 16174948497) (lf 16174948497)) (node (lf 15906726093) (lf 8560172030501967134728) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4764852231) (lf 16443547829) (lf 90169885884436) (lf 4764852231)) (node (lf 127005875364007) (lf 1008895936393117712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564831) (lf 7084360451406527102992) (lf 1564831) (lf 1564831)) (node (lf 48934106505241) (lf 7822338317239982850094) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7527046280383705464964) (lf 3293443) (lf 11812519974) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1008893184392585246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166964745) (lf 7895990173451506008088) (lf 48933166964745) (lf 48933166964745)) (node (lf 12987084341976450695256) (lf 8265096213702441074752) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 3556941829) (lf 3522861) (lf 882802294994272292) (lf 3556941829)) (node (lf 12282388627) (lf 864790088998453300) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 8855247890182446678046) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 7674512142180183867400) (lf 7986798631) (lf 7986798631))) (node (node (lf 119309428007049) (lf 3318163) (lf 891813889879621688) (lf 119309428007049)) (node (lf 101717107974297) (lf 963882476215304259) (lf 101717107974297) (lf 101717107974297)) (node (lf 16309215443) (lf 1080987067146436704) (lf 16309215443) (lf 16309215443)) (node (lf 16175194343) (lf 8707836055084459556872) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1106053) (lf 62129722695761) (lf 108861046964236) (lf 1106053)) (node (lf 105014031999119) (lf 3285391) (lf 8781623064364780814404) (lf 105014031999119)) (node (lf 1007677) (lf 1008923977362178134) (lf 1007677) (lf 1007677)) (node (lf 121510599237829) (lf 8855256905078282829868) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 79791760533807327459983364) (lf 16577880247) (lf 8560181044298291658772) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 864774695835664408) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 8855337954478412857360) (lf 1614019) (lf 1614019)) (node (lf 119311307448473) (lf 7896071253637961613364) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 96217938911371) (lf 3375377) (lf 108863999754296) (lf 96217938911371)) (node (lf 131403519221927) (lf 123156577935456) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 7896071238244798824472) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 85221279006728) (lf 1892581) (lf 1892581))) (node (node (lf 30238650327059) (lf 3408193) (lf 8781532975879558823974) (lf 30238650327059)) (node (lf 103916265447589) (lf 878307492667850806) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040648847) (lf 8855355976573503766558) (lf 16040648847) (lf 16040648847)) (node (lf 15638257865) (lf 130851011411976) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 872488965) (lf 1085498367919390896) (lf 7969930265536739541004) (lf 872488965)) (node (lf 10773348927599370608674) (lf 3416479) (lf 1098987169320435782) (lf 10773348927599370608674)) (node (lf 4362575925) (lf 6641539514444890226704) (lf 4362575925) (lf 4362575925)) (node (lf 48934106488855) (lf 8265096202707324796972) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7379454317793297612932) (lf 135256306679992) (lf 10067378198) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 1080971123154092056) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 7084261376612771282968) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810643) (lf 7379562420672666271798) (lf 1810643) (lf 1810643))) (node (node (lf 1225023080250834952) (lf 3424537) (lf 114362497499206) (lf 1225023080250834952)) (node (lf 132503030849709) (lf 954857684640038947) (lf 132503030849709) (lf 132503030849709)) (node (lf 8560262138234951729288) (lf 918826693564137502) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 13288824902) (lf 7852597349) (lf 7852597349))) (node (node (lf 6715326495144419672198) (lf 3293511) (lf 101166881964088) (lf 6715326495144419672198)) (node (lf 65424767508519) (lf 918839882200670272) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192721) (lf 1008901985317683246) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943787) (lf 96766151098376) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 13221601413) (lf 1675403390463148084) (lf 135249460641806) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 878307490117713936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 7822194185559232315408) (lf 4228309039) (lf 4228309039)) (node (lf 135804116066455) (lf 7822239238048180518958) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42334217707533) (lf 16510730430) (lf 972859991474765846) (lf 42334217707533)) (node (lf 97318390292645) (lf 878307491057238046) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 7084324427007554584600) (lf 14430036103) (lf 14430036103)) (node (lf 1843421) (lf 8855401025763917086774) (lf 1843421) (lf 1843421))) (node (node (lf 10134659219) (lf 3309861) (lf 14496563288) (lf 10134659219)) (node (lf 132504104607889) (lf 878307492130979886) (lf 132504104607889) (lf 132504104607889)) (node (lf 59928551661581) (lf 7379481342685233922078) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547845) (lf 118757658722392) (lf 16443547845) (lf 16443547845))) (node (node (lf 48932092846089) (lf 3473749) (lf 134152230797428) (lf 48932092846089)) (node (lf 9076626847213796245654) (lf 954873083104755784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085556881) (lf 918844286421270600) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057823917) (lf 7674737322161552801800) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 9597689991) (lf 16443416757) (lf 107762072190996) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1080971122617221136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441222253865320508) (lf 8264952072126085890064) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 53332287234073) (lf 7896161322331974303790) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1171471) (lf 3482023) (lf 114360350015526) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1080971123556745246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 7084360455804573614104) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 8855446067257749012544) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516071190675) (lf 3391797) (lf 7305793448880598712356) (lf 99516071190675)) (node (lf 31339638579237) (lf 918833290969448500) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 7822239229252087496734) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 82472499068936) (lf 15638257863) (lf 15638257863))) (node (node (lf 7969822186296669536392) (lf 3473761) (lf 8707836081472738623544) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 1008918479804039244) (lf 12953526455) (lf 12953526455)) (node (lf 48933972369429) (lf 7822203208151649861676) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194287) (lf 9003074032256896827400) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 1597573) (lf 132507192107241) (lf 134149814779916) (lf 1597573)) (node (lf 104464276209806) (lf 3178869) (lf 1062957272789778500) (lf 104464276209806)) (node (lf 11585104751533025017898) (lf 1080987066810892384) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 134705007206597) (lf 7896071249239915102252) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 9740205143287027277828) (lf 135805189939383) (lf 972858891963138068) (lf 9740205143287027277828)) (node (lf 128105521225897) (lf 918817891968114712) (lf 128105521225897) (lf 128105521225897)) (node (lf 46734412161093) (lf 8855355968876922372112) (lf 46734412161093) (lf 46734412161093)) (node (lf 14564270233) (lf 7822320306140008218676) (lf 14564270233) (lf 14564270233))) (node (node (lf 10671480967) (lf 3522833) (lf 129754720993336) (lf 10671480967)) (node (lf 96218744414351) (lf 131954482937968) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 7822320290746845429784) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 10403037198) (lf 1925351) (lf 1925351))) (node (node (lf 84023517546404981246148614) (lf 3522881) (lf 7969930279830390702118) (lf 84023517546404981246148614)) (node (lf 134702859460757) (lf 954870335600754742) (lf 134702859460757) (lf 134702859460757)) (node (lf 130855843971214) (lf 8265105202209998159902) (lf 130855843971214) (lf 130855843971214)) (node (lf 15638241449) (lf 7231862342004387381256) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1409392645) (lf 7986913395) (lf 82472901722126) (lf 1409392645)) (node (lf 99517413531813) (lf 878285499884830736) (lf 972891877311971408) (lf 99517413531813)) (node (lf 499765) (lf 7895918111459421437968) (lf 499765) (lf 499765)) (node (lf 103366625961301253300994070) (lf 8855446056262632734764) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1006739467) (lf 134155989614776) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 878296495940796446) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 8264852997332330070040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728667) (lf 8855301946572114755638) (lf 1728667) (lf 1728667))) (node (node (lf 97316511015049) (lf 3473693) (lf 130855172161606) (lf 97316511015049)) (node (lf 106114751783057) (lf 1008900880973979692) (lf 106114751783057) (lf 106114751783057)) (node (lf 15772262603) (lf 6420241643651337650206) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 1269888) (lf 7315693637) (lf 7315693637))) (node (node (lf 7896026205551489900678) (lf 3457353) (lf 107763951730756) (lf 7896026205551489900678)) (node (lf 93694038668630720082395158) (lf 954870336271843392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 954862088324022324) (lf 15101206733) (lf 15101206733)) (node (lf 62129722466349) (lf 7969822176946659196936) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 7231862348606289805445) (lf 16443662549) (lf 891790800135438350) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 918823943845543952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 6641611572038928285712) (lf 12953575599) (lf 12953575599)) (node (lf 1108004270018969750) (lf 7379562416274619760686) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 81000834017446539126980612) (lf 70926084087873) (lf 107763145932836) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 918821190502998046) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 8264916047727113371672) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510338135) (lf 7896107289032050409536) (lf 6510338135) (lf 6510338135))) (node (node (lf 14161207443) (lf 3227943) (lf 135255768875116) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1008901980485435427) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100344827939109294114947084) (lf 8264925058224903012382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 7231754255613330292744) (lf 7449944167) (lf 7449944167))) (node (node (lf 101715094462613) (lf 3424599) (lf 7969876246530466807864) (lf 101715094462613)) (node (lf 35737953558581) (lf 963880284506996808) (lf 35737953558581) (lf 35737953558581)) (node (lf 132505178546321) (lf 1080973873006903368) (lf 132505178546321) (lf 132505178546321)) (node (lf 15906676941) (lf 9076689871766028861448) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 10134610055) (lf 1684411689229664310) (lf 127553281785876) (lf 10134610055)) (node (lf 101716168335525) (lf 92369916723224) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115557171377) (lf 7527091316375616405520) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709622509781) (lf 8855401021365870575662) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 25840603766799) (lf 3178761) (lf 11141120038) (lf 25840603766799)) (node (lf 34637770711055) (lf 98967322124340) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333810761) (lf 7896017195049270280216) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101296848) (lf 8855392028460266979400) (lf 15101296848) (lf 15101296848))) (node (node (lf 117110136316053) (lf 3424567) (lf 882795695508586532) (lf 117110136316053)) (node (lf 33538930286629) (lf 954870335466537012) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707800064226900869260) (lf 7527136360068471586846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911015) (lf 8559964864919107715080) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269907) (lf 3162467) (lf 7969885260326791331908) (lf 1269907)) (node (lf 106115288703145) (lf 1080976073842098252) (lf 106115288703145) (lf 106115288703145)) (node (lf 64327403610133) (lf 6715425585324827770924) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958119) (lf 78074720927756) (lf 1958119) (lf 1958119)))))) (node (node (node (node (node (lf 155653) (lf 62129856946281) (lf 82472767504396) (lf 155653)) (node (lf 156136825651212) (lf 3260777) (lf 7969930296323065118788) (lf 156136825651212)) (node (lf 12416622745) (lf 1008922871206674499) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 8264952087519248678956) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 13356032135) (lf 2023655) (lf 9933160468) (lf 13356032135)) (node (lf 128104984289447) (lf 810737553325326360) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115624272048) (lf 7527136352371890192400) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622509721) (lf 7822239241346715402292) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 87420906365067) (lf 3326217) (lf 14496956504) (lf 87420906365067)) (node (lf 11142328842320922066958) (lf 109962438402120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614661) (lf 7527091320773662916632) (lf 114912455614661) (lf 114912455614661)) (node (lf 827459) (lf 8855401037858544992332) (lf 827459) (lf 827459))) (node (node (lf 954862087049461892) (lf 3391803) (lf 8781623046772594769956) (lf 954862087049461892)) (node (lf 64324987297813) (lf 1008905279020490804) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730827) (lf 7527172388865490616350) (lf 16040730827) (lf 16040730827)) (node (lf 13282160193960349040712) (lf 101164197019656) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 1204363) (lf 132507191877809) (lf 828759097855115276) (lf 1204363)) (node (lf 1368227) (lf 3252619) (lf 8707800060372300988486) (lf 1368227)) (node (lf 1564851) (lf 6641512492847125954576) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834406036) (lf 8265042159511796252716) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92919001391241) (lf 16577798329) (lf 107762206408726) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 963853888912908312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681115941660810297348) (lf 8855401004873196158992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1007709) (lf 8265060178308352278580) (lf 1007709) (lf 1007709))) (node (node (lf 9346855575561) (lf 3277077) (lf 114362363281476) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 819749693805658147) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 8855355973274968883224) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925315) (lf 10067337238) (lf 1925315) (lf 1925315))) (node (node (lf 100615985504407) (lf 3260741) (lf 882806693846089784) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 1008913531129298998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 900814494748966956) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855486620552901755048) (lf 738665114269679624) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 4630814725) (lf 16443662515) (lf 107761669537806) (lf 4630814725)) (node (lf 99517413499013) (lf 774708755769425936) (lf 1098997064925085784) (lf 99517413499013)) (node (lf 12685058221) (lf 1008898685172187152) (lf 12685058221) (lf 12685058221)) (node (lf 119311441748119) (lf 7822230230848925761582) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13624270987) (lf 16376496348) (lf 891795198181949462) (lf 13624270987)) (node (lf 59926403915789) (lf 810734798842003486) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027664485213765386246) (lf 900812294651969560) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510321741) (lf 7822338321638029361206) (lf 6510321741) (lf 6510321741))) (node (node (lf 114910844559501) (lf 3440927) (lf 127557308317776) (lf 114910844559501)) (node (lf 132503030833321) (lf 810743601377476654) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535388921925) (lf 7822194193255813709854) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906709733) (lf 11812429952) (lf 15906709733) (lf 15906709733))) (node (node (lf 48929945346069) (lf 3490125) (lf 972891880533196880) (lf 48929945346069)) (node (lf 101717107859607) (lf 1008911876090257472) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 900819992307105846) (lf 14027399313) (lf 14027399313)) (node (lf 16175177963) (lf 7305793433487435923464) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 4764803079) (lf 2007253) (lf 7674521155976508391444) (lf 4764803079)) (node (lf 100617059377319) (lf 963859940119330832) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 8264925050528321617936) (lf 1564855) (lf 1564855)) (node (lf 48934106603545) (lf 8855301942174068244526) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112711552868493) (lf 3227907) (lf 134151425392676) (lf 112711552868493)) (node (lf 130304007577741) (lf 963857187447791646) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 7379481339386699038744) (lf 57729796874311) (lf 57729796874311)) (node (lf 70925010280529) (lf 8265060184905422045248) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 3556974613) (lf 3391789) (lf 16375611508) (lf 3556974613)) (node (lf 12282405043) (lf 819754099167117364) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 7822230222052832739358) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 6789068426640514777096) (lf 7449927751) (lf 7449927751))) (node (node (lf 101715094446217) (lf 3391835) (lf 7674737348549831868472) (lf 101715094446217)) (node (lf 1405158271937331224) (lf 1080973874818842696) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14430150867) (lf 1008922876038611028) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 9002947931467330224136) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 286739) (lf 62129856913489) (lf 11812306956) (lf 286739)) (node (lf 1288081172555022350) (lf 3244397) (lf 936856483223175236) (lf 1288081172555022350)) (node (lf 12416524441) (lf 1080980471888609364) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530389) (lf 7527091331768779194412) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 40133315338247) (lf 16577781943) (lf 7969876226739257507860) (lf 40133315338247)) (node (lf 101716705222821) (lf 819738699561877528) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 7527172381168909221904) (lf 581699) (lf 581699)) (node (lf 15101272277) (lf 7379562419573154644020) (lf 15101272277) (lf 15101272277))) (node (node (lf 96217938927759) (lf 3162383) (lf 16510222454) (lf 96217938927759)) (node (lf 97318524510351) (lf 117659019796566) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311039013063) (lf 7379562404179991855128) (lf 119311039013063) (lf 119311039013063)) (node (lf 942187) (lf 8855446079352376918102) (lf 942187) (lf 942187))) (node (node (lf 30238650343447) (lf 3522875) (lf 7674728331454972461094) (lf 30238650343447)) (node (lf 101716973740197) (lf 1080971125033140276) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 7822338308443889827870) (lf 16040730767) (lf 16040730767)) (node (lf 1621357445551800392) (lf 118756383326216) (lf 1621357445551800392) (lf 1621357445551800392)))) (node (node (node (lf 1597587) (lf 132506789224625) (lf 7969876222341210996748) (lf 1597587)) (node (lf 29140078338053) (lf 3449251) (lf 972886379753832518) (lf 29140078338053)) (node (lf 1466523) (lf 8264825971336519286800) (lf 1466523) (lf 1466523)) (node (lf 1761367) (lf 8265060173910305767468) (lf 1761367) (lf 1761367))) (node (node (lf 6198790635083801870468) (lf 16443449529) (lf 127553416003606) (lf 6198790635083801870468)) (node (lf 3154485291) (lf 1008913529116033048) (lf 3154485291) (lf 3154485291)) (node (lf 125908377215173) (lf 6420178589958019465240) (lf 125908377215173) (lf 125908377215173)) (node (lf 680011) (lf 8855392017465150701620) (lf 680011) (lf 680011))) (node (node (lf 1224988445433233416) (lf 3293463) (lf 134153572876356) (lf 1224988445433233416)) (node (lf 97318524526761) (lf 900814488306475052) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560262142083443769540) (lf 8265105198911463276568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 1441915) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118209782161559) (lf 3211591) (lf 1044936280431722552) (lf 118209782161559)) (node (lf 31339772796967) (lf 900825483422752832) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192777) (lf 810743601713020974) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726091) (lf 882802293115224072) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221568645) (lf 2007157) (lf 127552879132686) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 878301992559493136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7084324422609508073488) (lf 4362592311) (lf 4362592311)) (node (lf 135804116164807) (lf 7084369475098456277038) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 3020005387) (lf 134156258083004) (lf 936831194455736342) (lf 3020005387)) (node (lf 11068532865973856059404) (lf 878301993499017246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430052551) (lf 6420241640352802766872) (lf 14430052551) (lf 14430052551)) (node (lf 761933) (lf 7896161326730020814902) (lf 761933) (lf 761933))) (node (node (lf 936845489248256136) (lf 3195173) (lf 13959692368) (lf 936845489248256136)) (node (lf 106114751733905) (lf 878301994572759086) (lf 106114751733905) (lf 106114751733905)) (node (lf 59928820162629) (lf 6641611579735509680158) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443613413) (lf 972886381565771846) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759285257) (lf 3244369) (lf 1071975470382039128) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 1080971125838446656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579145) (lf 900825489865244736) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906726061) (lf 8707745983091911983112) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 2617434119) (lf 16443416757) (lf 91269397528596) (lf 2617434119)) (node (lf 127005338427527) (lf 1008913528579162128) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 7527082309176361648144) (lf 1581121) (lf 1581121)) (node (lf 53332287332425) (lf 7896125293534955274286) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 918828891648401546) (lf 3326211) (lf 101166210285606) (lf 918828891648401546)) (node (lf 8707655931444491223180) (lf 1008913529518686238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 8264925054926368129048) (lf 57729259986953) (lf 57729259986953)) (node (lf 12987084341976450695248) (lf 8855392024062220468288) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 5704425477) (lf 3359023) (lf 891809494249029668) (lf 5704425477)) (node (lf 16308953267) (lf 878307492533633076) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 7084369466302363254814) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 8559955857719852957704) (lf 6912794663) (lf 6912794663))) (node (node (lf 828746454143238280) (lf 3375457) (lf 7969930289725995352120) (lf 828746454143238280)) (node (lf 12416639157) (lf 963882483530252364) (lf 12416639157) (lf 12416639157)) (node (lf 14430134419) (lf 6641611587432091074604) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 9002983960264349253640) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1138821) (lf 70926084186193) (lf 118756651761676) (lf 1138821)) (node (lf 855771350710796430) (lf 3457393) (lf 9002983993249698086980) (lf 855771350710796430)) (node (lf 516139) (lf 1080981569252753494) (lf 516139) (lf 516139)) (node (lf 121510599237781) (lf 7379562415175108132908) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 9740205138888510980100) (lf 16577781975) (lf 891794098670321684) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 878307490654584856) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 7822338300747308433424) (lf 1630403) (lf 1630403)) (node (lf 14564368537) (lf 8265006135112823734324) (lf 14564368537) (lf 14564368537))) (node (node (lf 10671480971) (lf 3408145) (lf 114361557975096) (lf 10671480971)) (node (lf 105015240155279) (lf 123158389915744) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502125705) (lf 8265006119719660945432) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885))) (node (node (lf 47830836371475) (lf 3440961) (lf 882796795020214310) (lf 47830836371475)) (node (lf 101716973625493) (lf 900827140072210486) (lf 101716973625493) (lf 101716973625493)) (node (lf 130855844004038) (lf 7896161313535881281566) (lf 130855844004038) (lf 130855844004038)) (node (lf 15638257833) (lf 134149546344456) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 1409359877) (lf 1085498367650955440) (lf 972854493916626956) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 3383707) (lf 8560262142076933308496) (lf 10773348923200854310916)) (node (lf 4362575917) (lf 7084261372214724771856) (lf 4362575917) (lf 4362575917)) (node (lf 65426915254295) (lf 8855392013067104190508) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7379454317793767399558) (lf 135256306548920) (lf 882802294054748182) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 92369916772382) (lf 11745452171) (lf 11745452171)) (node (lf 125907840311429) (lf 7526983234382605828120) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810635) (lf 7527136373262611120182) (lf 1810635) (lf 1810635))) (node (node (lf 79724190736521) (lf 3375389) (lf 118760544075846) (lf 79724190736521)) (node (lf 106114751783081) (lf 954857684640227372) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769480) (lf 954855490583167006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 16375570548) (lf 7047258181) (lf 7047258181))) (node (node (lf 7895918115861830975622) (lf 3342663) (lf 936856486444400708) (lf 7895918115861830975622)) (node (lf 65424767508503) (lf 918841539252813888) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716465226405969936) (lf 819754099502661684) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1071986469458493610) (lf 7231952413996934955016) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 11074183301) (lf 13724904574675183108148) (lf 9530507278) (lf 11074183301)) (node (lf 1368103) (lf 900809545336029200) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 7895981161854204739600) (lf 4228309023) (lf 4228309023)) (node (lf 1108004270019068102) (lf 7896026214343152943150) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 3020005381) (lf 2015422) (lf 91270471270436) (lf 3020005381)) (node (lf 130304007577771) (lf 900806791725080606) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503777927) (lf 7379472332187444281368) (lf 15503777927) (lf 15503777927)) (node (lf 14832804045) (lf 8855446061760190873654) (lf 14832804045) (lf 14832804045))) (node (node (lf 12013707411) (lf 3326245) (lf 134155988795496) (lf 12013707411)) (node (lf 7084346957107568115856) (lf 918829992434565166) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100344827939109294114947140) (lf 7527055295275178770462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547813) (lf 118755846742104) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330573011789929414664) (lf 3539285) (lf 135251742425206) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 954873077803057219) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579089) (lf 954873083440300104) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 7969885227341442498568) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 10134560903) (lf 2023543) (lf 108861583835156) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 734173610880778264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441222253865320504) (lf 8855247882485865283600) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12691760790363645214744) (lf 8265096203806836424750) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 25839664226315) (lf 3514795) (lf 118758396592166) (lf 25839664226315)) (node (lf 1433647) (lf 94569275613228) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 7379508360984463310872) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709823844560) (lf 7822338331533634011208) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 117108257235091) (lf 3424565) (lf 7969876235535350530084) (lf 117108257235091)) (node (lf 31339638579221) (lf 918833285130903604) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629901) (lf 8264961087021922041886) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638257831) (lf 7231799291609604079624) (lf 15638257831) (lf 15638257831))) (node (node (lf 972878684850667656) (lf 3490145) (lf 8781623057767711047736) (lf 972878684850667656)) (node (lf 101717107875993) (lf 1080976068271767587) (lf 101717107875993) (lf 101717107875993)) (node (lf 64327672078421) (lf 7895990184446622285868) (lf 64327672078421) (lf 64327672078421)) (node (lf 1958123) (lf 9003083039456151584776) (lf 1958123) (lf 1958123))))) (node (node (node (node (lf 1138823) (lf 132507192107217) (lf 135249326424076) (lf 1138823)) (node (lf 1335331) (lf 3195253) (lf 9003083072441500418116) (lf 1335331)) (node (lf 1564861) (lf 1080987063388209219) (lf 1564861) (lf 1564861)) (node (lf 121510330671253) (lf 8265006130714777223212) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 92919001325703) (lf 16577896681) (lf 90170020102166) (lf 92919001325703)) (node (lf 128104984289417) (lf 918841536568459288) (lf 128104984289417) (lf 128104984289417)) (node (lf 55531042086981) (lf 7896161305839299887120) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265118743802991411352) (lf 7896107282434980642868) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 11745222791) (lf 3358995) (lf 134152767569976) (lf 11745222791)) (node (lf 131403384971407) (lf 783720904101576748) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 8855337958876459368472) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990887) (lf 10403086356) (lf 1990887) (lf 1990887))) (node (node (lf 87421443301523) (lf 3547567) (lf 936839990548758566) (lf 87421443301523)) (node (lf 134702322458773) (lf 963870381587324982) (lf 134702322458773) (lf 134702322458773)) (node (lf 130855441318030) (lf 8855401012569777553438) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175145161) (lf 7305649318299359805448) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 2483134469) (lf 7852679219) (lf 90169483231246) (lf 2483134469)) (node (lf 125905692598437) (lf 734173610343907344) (lf 1098992666878574672) (lf 125905692598437)) (node (lf 499757) (lf 8855148803294062952464) (lf 499757) (lf 499757)) (node (lf 103367511432038939215151126) (lf 6715425586424339398702) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 5033287691) (lf 1007731) (lf 7674728322658879438870) (lf 5033287691)) (node (lf 1417261) (lf 783715955963707422) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 8855148807692109463576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1663131) (lf 7527172402059630149686) (lf 1663131) (lf 1663131))) (node (node (lf 114908697059465) (lf 3490077) (lf 134153707094086) (lf 114908697059465)) (node (lf 132504104607919) (lf 1008913530458210348) (lf 132504104607919) (lf 132504104607919)) (node (lf 13758980235) (lf 6641602572536254922782) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 1048699) (lf 7315693605) (lf 7315693605))) (node (node (lf 7896026205551422750854) (lf 3539273) (lf 936857585956028486) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 963875884313002048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 963869287578779700) (lf 16174948557) (lf 16174948557)) (node (lf 110016382146554406048989228) (lf 8560117987306438590472) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1105927) (lf 16443662517) (lf 82473304375316) (lf 1105927)) (node (lf 10847144912193109418018) (lf 918813493921603600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 7084333429808762830864) (lf 12953575583) (lf 12953575583)) (node (lf 1108003719927611542) (lf 7527136368864564609070) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 95117487743115) (lf 3162371) (lf 108862657576996) (lf 95117487743115)) (node (lf 97318390243469) (lf 954852741804097566) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964805) (lf 8855211858086892765208) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510338079) (lf 8265042170506912530496) (lf 6510338079) (lf 6510338079))) (node (node (lf 7748434236364146507923) (lf 3260711) (lf 15838740588) (lf 7748434236364146507923)) (node (lf 8855301943827497287824) (lf 1008901984982138926) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 100344827939109294114897932) (lf 8855220868584682405918) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986815079) (lf 7969624018563054534664) (lf 7986815079) (lf 7986815079))) (node (node (lf 119307280507029) (lf 3539287) (lf 8560172056890246201400) (lf 119307280507029)) (node (lf 31339772813337) (lf 1008916278633300040) (lf 31339772813337) (lf 31339772813337)) (node (lf 132506252353681) (lf 963882481718313036) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676909) (lf 891787501600555016) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 11208351879) (lf 13798700558169410289718) (lf 129752305074196) (lf 11208351879)) (node (lf 92919941079177) (lf 107213659242520) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 7822239221555506102288) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 119311441764553) (lf 8855446057362144362542) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 25840603750411) (lf 3211529) (lf 12349472824) (lf 25840603750411)) (node (lf 61027123585063) (lf 100066833752118) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933703852041) (lf 8264952076524132401176) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101264080) (lf 7896161338824648720460) (lf 15101264080) (lf 15101264080))) (node (node (lf 810731505810817156) (lf 3178809) (lf 7969885242734605287460) (lf 810731505810817156)) (node (lf 31339638464533) (lf 963869287243235380) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 7822284265248361283614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781959) (lf 675614719486377992) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 3195235) (lf 8560181070686570725444) (lf 1269899)) (node (lf 106115288703129) (lf 963886879429279828) (lf 106115288703129) (lf 106115288703129)) (node (lf 64327135043605) (lf 7084360466799689891884) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 81373255860236) (lf 16040911023) (lf 16040911023)))))) (node (node (node (node (node (lf 548869) (lf 70926084202605) (lf 675616918509633548) (lf 548869)) (node (lf 1279072875734794252) (lf 3309929) (lf 8560226106682844512324) (lf 1279072875734794252)) (node (lf 106115288604825) (lf 1008922877850550356) (lf 106115288604825) (lf 106115288604825)) (node (lf 102762974726248130400518164) (lf 8855247897879028072492) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 7305658333200028598407) (lf 2023639) (lf 7231952420594004721684) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 810731500307120152) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115490054320) (lf 7822284257551779889168) (lf 106115490054320) (lf 106115490054320)) (node (lf 14564384969) (lf 7896026217641687826484) (lf 14564384969) (lf 14564384969))) (node (node (lf 96216999387275) (lf 3195149) (lf 15570698344) (lf 96216999387275)) (node (lf 11142328850567594852366) (lf 109962437656643) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125765) (lf 7896026202248525037592) (lf 119310502125765) (lf 119310502125765)) (node (lf 827427) (lf 8855446073854818779212) (lf 827427) (lf 827427))) (node (node (lf 954862087250813060) (lf 3440955) (lf 972867688056160292) (lf 954862087250813060)) (node (lf 93089501971846011145191444) (lf 1008913530995081268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027415695) (lf 7822320294045380313118) (lf 14027415695) (lf 14027415695)) (node (lf 1621357445551800420) (lf 107761266884616) (lf 1621357445551800420) (lf 1621357445551800420)))) (node (node (node (lf 1335435) (lf 132507057856721) (lf 882802293383659532) (lf 1335435)) (node (lf 1400995) (lf 3277175) (lf 936857582734803014) (lf 1400995)) (node (lf 1564843) (lf 7379382255796850196496) (lf 1564843) (lf 1564843)) (node (lf 9002984002601856041108) (lf 8855337969871575646252) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110511187435657) (lf 16577667257) (lf 108861718052886) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 963877532842246168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681115943859833552900) (lf 8855446040869469945872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778323) (lf 8855355988668131672116) (lf 778323) (lf 778323))) (node (node (lf 44531361898509) (lf 3162391) (lf 118760409858116) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 819749701120606252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013001) (lf 7896161310237346398232) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925283) (lf 85222218530838) (lf 1925283) (lf 1925283))) (node (node (lf 118208171548823) (lf 3293509) (lf 891813893100847160) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 1080963977066709046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192781) (lf 954857690277511212) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925227) (lf 7305658325498614562824) (lf 1925227) (lf 1925227)))) (node (node (node (lf 9463472261) (lf 16577880275) (lf 108861181181966) (lf 9463472261)) (node (lf 125906229502117) (lf 783715955024183312) (lf 1099008060041363564) (lf 125906229502117)) (node (lf 1548469) (lf 6420241635954756255760) (lf 1548469) (lf 1548469)) (node (lf 135804250415303) (lf 7896017207143898185774) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 7453250302387237781643) (lf 16376496316) (lf 7969930271034297679894) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 878300893987373086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736542807803314182) (lf 954855490180513816) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 794717) (lf 7896125297933001785398) (lf 794717) (lf 794717))) (node (node (lf 114910844559497) (lf 3473695) (lf 130855843250256) (lf 114910844559497)) (node (lf 106114751766673) (lf 878300895061114926) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162635) (lf 7895981169550786134046) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645))) (node (node (lf 31337759301641) (lf 3539277) (lf 114361021497424) (lf 31337759301641)) (node (lf 135801968418967) (lf 1008913531800387648) (lf 135801968418967) (lf 135801968418967)) (node (lf 16175079633) (lf 918834390816620598) (lf 16175079633) (lf 16175079633)) (node (lf 132507057873101) (lf 7674728314962298044424) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1543626759) (lf 2007221) (lf 7969669061156398088212) (lf 1543626759)) (node (lf 100616656707719) (lf 963849490866397200) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 8855220860888101011472) (lf 12819226783) (lf 12819226783)) (node (lf 53332287348809) (lf 7822320302841473335342) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 774698310208405636) (lf 3260675) (lf 135250937036836) (lf 774698310208405636)) (node (lf 130303739076749) (lf 963877533244899358) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 7527055291976643887128) (lf 44535120453641) (lf 44535120453641)) (node (lf 106390194929471084095537232) (lf 8855355995265201438784) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5704458261) (lf 3457325) (lf 16509829238) (lf 5704458261)) (node (lf 12148170899) (lf 819754092724666420) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 7896017198347805163550) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927719) (lf 7231790284410349322248) (lf 7449927719) (lf 7449927719))) (node (node (lf 119307280490633) (lf 3440987) (lf 7969885253729721565240) (lf 119307280490633)) (node (lf 1405158271937314840) (lf 954875276826345507) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16309199059) (lf 1080980470076670036) (lf 16309199059) (lf 16309199059)) (node (lf 16175194347) (lf 936823497874341896) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 548883) (lf 70926084202577) (lf 101164465455116) (lf 548883)) (node (lf 1288081174635470870) (lf 3309933) (lf 8560262135479863541828) (lf 1288081174635470870)) (node (lf 516157) (lf 1008923975214694486) (lf 516157) (lf 516157)) (node (lf 134704470319301) (lf 7896026213243641315372) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 40133852274697) (lf 16577650871) (lf 882786899415564308) (lf 40133852274697)) (node (lf 97318121808009) (lf 878301993096364056) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 7822320286348798918672) (lf 614467) (lf 614467)) (node (lf 123709622493337) (lf 7527136372163099492404) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10671497359) (lf 3211535) (lf 1441920) (lf 10671497359)) (node (lf 105015240155303) (lf 117659019165763) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 7527136356769936703512) (lf 128107132035271) (lf 128107132035271)) (node (lf 942147) (lf 10402988040) (lf 942147) (lf 942147))) (node (node (lf 47830836387863) (lf 3350935) (lf 7969876236634862157862) (lf 47830836387863)) (node (lf 101716973740181) (lf 864791194952532022) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681671) (lf 7896125284738862252062) (lf 16040681671) (lf 16040681671)) (node (lf 1621357445551784008) (lf 127552476479496) (lf 1621357445551784008) (lf 1621357445551784008)))) (node (node (node (lf 7158066364012550996100) (lf 1085498367919587536) (lf 7969885229540465754124) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 3187075) (lf 9003074066341757288518) (lf 55528894341157)) (node (lf 855787295240175770) (lf 8855121781696298680336) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 48934106587207) (lf 8855355984270085161004) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 7379382255801213173892) (lf 15638143161) (lf 134150485868566) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 1080953530968047640) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 6641539518842936737816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1007699) (lf 8855401024664405458996) (lf 1007699) (lf 1007699))) (node (node (lf 1225023080250851340) (lf 3326231) (lf 135253084520516) (lf 1225023080250851340)) (node (lf 106114751783085) (lf 918828892922937388) (lf 106114751783085) (lf 106114751783085)) (node (lf 7969930299079227113608) (lf 8855401009271242670104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 12349300792) (lf 1876069) (lf 1876069))) (node (node (lf 118208171532435) (lf 3227975) (lf 1062950678941237304) (lf 118208171532435)) (node (lf 34638441930791) (lf 900827140743299136) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 819750800967778350) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726059) (lf 936845488643768328) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 10000375941) (lf 1675403390463279188) (lf 129751902421006) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 864780748316999696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 7379472327789397770256) (lf 4362592303) (lf 4362592303)) (node (lf 118211661586583) (lf 7379517380278345973806) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 3020038157) (lf 16577847487) (lf 8707836062781040951318) (lf 3020038157)) (node (lf 90673421238057828838834188) (lf 864780749256523806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15503794375) (lf 6641602569237720039448) (lf 15503794375) (lf 15503794375)) (node (lf 15101305045) (lf 8855392018564662329398) (lf 15101305045) (lf 15101305045))) (node (node (lf 1543675923) (lf 3227941) (lf 127557845188696) (lf 1543675923)) (node (lf 132504104607913) (lf 864786796906020910) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535388872717) (lf 6715398556030482104350) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 108860242092102) (lf 15906676933) (lf 15906676933))) (node (node (lf 48929945329673) (lf 3391829) (lf 1098997068146311256) (lf 48929945329673)) (node (lf 9076653869361651925158) (lf 918844280247222339) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 918839888374759488) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175177957) (lf 9002893888271801679880) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 4764917767) (lf 16443547861) (lf 11812372500) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 1080953530431176720) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 7822230214356251344912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332287332377) (lf 8265060175009817395246) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 918828891447050372) (lf 3350935) (lf 107763280150566) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 1080953531370700830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852101) (lf 8855220865286147522584) (lf 48933703852101) (lf 48933703852101)) (node (lf 12987084341976450662480) (lf 8265105220901695832128) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 5704687637) (lf 3408175) (lf 972874287541846052) (lf 5704687637)) (node (lf 8929043885775664726162) (lf 900818892459933748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 7379517371482252951582) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463))) (node (node (lf 972861642219094152) (lf 3408225) (lf 8560226100085774745656) (lf 972861642219094152)) (node (lf 106115288719529) (lf 1008918477656555596) (lf 106115288719529) (lf 106115288719529)) (node (lf 8929188018558074372242) (lf 6715398563727063498796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974511) (lf 972852294893371400) (lf 1974511) (lf 1974511))))) (node (node (node (node (lf 1204357) (lf 70926084153425) (lf 127552744914956) (lf 1204357)) (node (lf 87421510402190) (lf 3482023) (lf 972885280242204740) (lf 87421510402190)) (node (lf 1007679) (lf 1080981565829988419) (lf 1007679) (lf 1007679)) (node (lf 134704738771141) (lf 7527136367765052981292) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 9740205143286557491204) (lf 16577781943) (lf 8560226080294565445652) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 900809545872900120) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 7896125277042280857616) (lf 1663171) (lf 1663171)) (node (lf 15101272265) (lf 8855301945472603127860) (lf 15101272265) (lf 15101272265))) (node (node (lf 11745222795) (lf 3440913) (lf 118759604551736) (lf 11745222795)) (node (lf 131404458762415) (lf 131952670957680) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 8855301930079440338968) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876163) (lf 9396248588) (lf 1876163) (lf 1876163))) (node (node (lf 47832447049751) (lf 3473729) (lf 8707755006783841157158) (lf 47832447049751)) (node (lf 134702591025317) (lf 918834384642531382) (lf 134702591025317) (lf 134702591025317)) (node (lf 114362766901390) (lf 8265096195010743402526) (lf 114362766901390) (lf 114362766901390)) (node (lf 16175145189) (lf 135249057988616) (lf 16175145189) (lf 16175145189)))) (node (node (node (lf 2483101701) (lf 1085497268139327664) (lf 1098955283483230220) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 94568939282476) (lf 8707836094666878156880) (lf 10773348927598900822020)) (node (lf 532541) (lf 7526983229984559317008) (lf 532541) (lf 532541)) (node (lf 65426780905495) (lf 8265105209906579554348) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 7379454317793767399556) (lf 1108019664322756792) (lf 96767090622486) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 92369580482590) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 7822131139562495524888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810587) (lf 7896071254737473241142) (lf 1810587) (lf 1810587))) (node (node (lf 97316511015053) (lf 3391773) (lf 127556637229126) (lf 97316511015053)) (node (lf 97318524493969) (lf 963864884029186092) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560262142083443753096) (lf 1008898686111711262) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 16510050422) (lf 7047258149) (lf 7047258149))) (node (node (lf 7896026205551489900690) (lf 3375433) (lf 972885283463430212) (lf 7896026205551489900690)) (node (lf 30239992635415) (lf 954868685058244672) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396716473473078722576) (lf 864790095776448564) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941613) (lf 7305739390291907379208) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13221666949) (lf 1675403389523623988) (lf 828759097989333006) (lf 13221666949)) (node (lf 30239724199943) (lf 900799095143686160) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228243487) (lf 8264916043329066860560) (lf 4228243487) (lf 4228243487)) (node (lf 972895731106496662) (lf 8264961095818015064110) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 5167489029) (lf 1949886) (lf 11812503588) (lf 5167489029)) (node (lf 130303739125925) (lf 900827138461597726) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 7527046284777389129752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810645) (lf 7527172407557188288576) (lf 1810645) (lf 1810645))) (node (node (lf 14161191059) (lf 3162407) (lf 135255500439656) (lf 14161191059)) (node (lf 8855301943827497320616) (lf 963865983540813870) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 100344237589254090412032012) (lf 7822203200455068467230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369543845) (lf 134150821511284) (lf 15369543845) (lf 15369543845))) (node (node (lf 10330573028832560988180) (lf 3359063) (lf 7305793459875714990136) (lf 10330573028832560988180)) (node (lf 9076653868811560468630) (lf 954873085252239432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353737) (lf 963880282695057480) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 8560181037701221892104) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 11208302727) (lf 65427854778423) (lf 114359142055956) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 711652308504789016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441222253865304120) (lf 7084369458605781860368) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 12691792317210438467608) (lf 8855392014166615818286) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 17043571204103) (lf 3547567) (lf 127554489745446) (lf 17043571204103)) (node (lf 25841409253391) (lf 95668787241006) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166948361) (lf 7527082313574408159256) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709823844560) (lf 7896125307828606435400) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 99516071190661) (lf 3359031) (lf 8707745998485074772004) (lf 99516071190661)) (node (lf 29140480991253) (lf 954862087988478004) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 8855256897381701435422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577847527) (lf 7305586267904576503816) (lf 16577847527) (lf 16577847527))) (node (node (lf 972878684850651272) (lf 3514795) (lf 972878683172438072) (lf 972878684850651272)) (node (lf 12416639145) (lf 1080976071694614604) (lf 12416639145) (lf 12416639145)) (node (lf 64327403610181) (lf 8264925065921484406828) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 1071931486695702536) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1204359) (lf 132507192107185) (lf 9396289548) (lf 1204359)) (node (lf 303139) (lf 3277173) (lf 1098986069808808004) (lf 303139)) (node (lf 1548467) (lf 1080987068958376032) (lf 1548467) (lf 1548467)) (node (lf 134704470204565) (lf 8855301941074556616748) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370119) (lf 16577896665) (lf 91269531746326) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 954852741401444376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 97926681115943860034904130) (lf 8265096187314162008080) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778333) (lf 8855337974269622157364) (lf 778333) (lf 778333))) (node (node (lf 11745353871) (lf 3490067) (lf 135252279214136) (lf 11745353871)) (node (lf 131403384938639) (lf 810742494416699427) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 7822338305145354944536) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 9933119508) (lf 1892547) (lf 1892547))) (node (node (lf 100615582834835) (lf 3178821) (lf 8707836071577133973542) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 963877534855512118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 8855446048566051340318) (lf 1712209) (lf 1712209)) (node (lf 16175145129) (lf 7969732104954111623176) (lf 16175145129) (lf 16175145129)))) (node (node (node (lf 4630618117) (lf 111830139851395719213236274) (lf 91268994875406) (lf 4630618117)) (node (lf 99517145063557) (lf 711647910458277904) (lf 9003074076237361938520) (lf 99517145063557)) (node (lf 12953559221) (lf 900812294115098640) (lf 12953559221) (lf 12953559221)) (node (lf 103367511432038939215052822) (lf 7084360467899201519662) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 9597722763) (lf 1007723) (lf 8560172038198548529174) (lf 9597722763)) (node (lf 24741897609229) (lf 783713201077731358) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 810740302104395800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 120960373571738) (lf 7896107283534492270646) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 114910844559503) (lf 3522845) (lf 135253218738246) (lf 114910844559503)) (node (lf 132503030849681) (lf 1080958479508570156) (lf 132503030849681) (lf 132503030849681)) (node (lf 1925323) (lf 6715389548831227346974) (lf 1925323) (lf 1925323)) (node (lf 7852564549) (lf 90170356400164) (lf 7852564549) (lf 7852564549))) (node (node (lf 1253401) (lf 3391821) (lf 972886382975057990) (lf 1253401)) (node (lf 101717107957927) (lf 963875879145463872) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 1008905283852566580) (lf 14027432081) (lf 14027432081)) (node (lf 13429734148749316948012) (lf 8707691939896383438856) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 1006706695) (lf 16443662549) (lf 6124994653782087483412) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 954852740864573456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581247) (lf 7527055287578597376016) (lf 1581247) (lf 1581247)) (node (lf 1777753) (lf 7822284274044454305838) (lf 1777753) (lf 1777753))) (node (node (lf 112709673787531) (lf 3187075) (lf 114360215797796) (lf 112709673787531)) (node (lf 130304007577765) (lf 954849988058832926) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 6641611576436974796824) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 8855337980866691924032) (lf 6376054815) (lf 6376054815))) (node (node (lf 1220629) (lf 3309863) (lf 135255903092846) (lf 1220629)) (node (lf 8855301943827363070096) (lf 1008901980485607470) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912724082885) (lf 7084360459103108497438) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567))) (node (node (lf 101715094462601) (lf 3211609) (lf 8707746009480191049784) (lf 101715094462601)) (node (lf 35737953558553) (lf 1008916280780783688) (lf 35737953558553) (lf 35737953558553)) (node (lf 8855446076609772716176) (lf 1008918477992099916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906480301) (lf 7969930263337716285448) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 13355835527) (lf 2023667) (lf 130851816718356) (lf 13355835527)) (node (lf 128104447402149) (lf 774708756306296856) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305118384) (lf 7896026197850478526480) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14564384981) (lf 7084369478396991160372) (lf 14564384981) (lf 14564384981))) (node (node (lf 9961376916589078724614) (lf 3227913) (lf 13154779204) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 100066832965686) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 8855247886883911794712) (lf 57729796874249) (lf 57729796874249)) (node (lf 843877) (lf 8265096220299510841420) (lf 843877) (lf 843877))) (node (node (lf 954846693886673028) (lf 3211577) (lf 8707755005684329529380) (lf 954846693886673028)) (node (lf 64325255864357) (lf 963869282075697204) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 7896071241543333707806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 156134677839884) (lf 3309923) (lf 8707755023276515573828) (lf 156134677839884)) (node (lf 12953526453) (lf 963886874261880899) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632900) (lf 7527082324569524437036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 6789068428839538032652) (lf 16040911023) (lf 16040911023)))))) (node (node (node (node (node (lf 286727) (lf 62129856946257) (lf 90169349013516) (lf 286727)) (node (lf 1302559) (lf 3342697) (lf 8707800059272789360708) (lf 1302559)) (node (lf 12953526441) (lf 1080980469741125716) (lf 12953526441) (lf 12953526441)) (node (lf 119311307530437) (lf 7084369473998944649260) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 1122313) (lf 2023607) (lf 7674674278363839266836) (lf 1122313)) (node (lf 128105521160359) (lf 878300893584719896) (lf 128105521160359) (lf 128105521160359)) (node (lf 1597507) (lf 7896071233846752313360) (lf 1597507) (lf 1597507)) (node (lf 119311441666201) (lf 8264961099116549947444) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9731956875) (lf 3244301) (lf 15973351534) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 112161461657676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 8264961083723387158552) (lf 128106595147973) (lf 128106595147973)) (node (lf 942183) (lf 8855401042256591503444) (lf 942183) (lf 942183))) (node (node (lf 1237015) (lf 3473723) (lf 828759099599945766) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1080962877555081268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730823) (lf 7896107270340352737310) (lf 16040730823) (lf 16040730823)) (node (lf 13282160193960349040712) (lf 108860778528776) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 1597579) (lf 132507057856689) (lf 972874285931233292) (lf 1597579)) (node (lf 1466531) (lf 3309943) (lf 8707836089169320017990) (lf 1466531)) (node (lf 1564827) (lf 7526956208386795044880) (lf 1564827) (lf 1564827)) (node (lf 9003002017000365523092) (lf 7822338316140471222316) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110512261177481) (lf 16443580633) (lf 114359276273686) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 1008895936929988632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111747322053) (lf 756691609017630744) (lf 117111747322053) (lf 117111747322053)) (node (lf 778315) (lf 7896161325630509187124) (lf 778315) (lf 778315))) (node (node (lf 44531361898505) (lf 3211543) (lf 127556503011396) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 864785697394393132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 8265096191712208519192) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990851) (lf 11007123492) (lf 1990851) (lf 1990851))) (node (node (lf 100615582834823) (lf 3342661) (lf 936849889374634040) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 1080963973643788342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 1008900885806055468) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976939) (lf 747672313524437000) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 10000343173) (lf 16577880243) (lf 114358739402766) (lf 10000343173)) (node (lf 125906229436549) (lf 810737552788455440) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548461) (lf 6641602564839673528336) (lf 1548461) (lf 1548461)) (node (lf 119311441649815) (lf 8264952088618760306734) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1155085) (lf 16376365244) (lf 8560226081394077073430) (lf 1155085)) (node (lf 11068532865973856059428) (lf 819744752982736926) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 98531217821732469624815622) (lf 963862689435271192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6241820749) (lf 8265060179407863906358) (lf 6241820749) (lf 6241820749))) (node (node (lf 936828446616682632) (lf 3522847) (lf 134154378182736) (lf 936828446616682632)) (node (lf 132504104607917) (lf 819750800632234030) (lf 132504104607917) (lf 132504104607917)) (node (lf 42336231399437) (lf 8264916051025648255006) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241477) (lf 972885282054144068) (lf 15638241477) (lf 15638241477))) (node (node (lf 48929945346057) (lf 3178833) (lf 1044953872617767000) (lf 48929945346057)) (node (lf 105015642742935) (lf 1080969474624847936) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206673) (lf 1008906383364194358) (lf 15101206673) (lf 15101206673)) (node (lf 132507057873069) (lf 7969876220142187741192) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 2617368583) (lf 16443547861) (lf 8559964871516177481748) (lf 2617368583)) (node (lf 100617059360903) (lf 963877532305375248) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564847) (lf 6715425569931664982032) (lf 1564847) (lf 1564847)) (node (lf 53332287348761) (lf 8855337970971087274030) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 918813498284261508) (lf 3285391) (lf 11006902308) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 1008895937332641822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745223) (lf 7822203197156533583896) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517712) (lf 7896161332227578953792) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 46732801155093) (lf 3506477) (lf 828759099465728036) (lf 46732801155093)) (node (lf 16308936883) (lf 864790095440904244) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 8264952079822667284510) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798663) (lf 7305577260705321746440) (lf 7986798663) (lf 7986798663))) (node (node (lf 119309428007061) (lf 3539291) (lf 8707755016679445807160) (lf 119309428007061)) (node (lf 106115288719541) (lf 954875276826345539) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295916691) (lf 1008923975550238806) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 8560262102494514708488) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084186217) (lf 107761535320076) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 3162479) (lf 8707836088069808390212) (lf 1288081174635470862)) (node (lf 499755) (lf 1008923970718318659) (lf 499755) (lf 499755)) (node (lf 117112149942421) (lf 8264961094718503436332) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 9739988966106397196292) (lf 16577880279) (lf 7674737328758622568468) (lf 9739988966106397196292)) (node (lf 128104984289445) (lf 864780748853870616) (lf 128104984289445) (lf 128104984289445)) (node (lf 680003) (lf 8265042144118633463824) (lf 680003) (lf 680003)) (node (lf 14564368585) (lf 7822284277342989189172) (lf 14564368585) (lf 14564368585))) (node (node (lf 11745239183) (lf 3244303) (lf 107764488110136) (lf 11745239183)) (node (lf 97318524477583) (lf 117660831776854) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 7822284261949826400280) (lf 114912455614601) (lf 114912455614601)) (node (lf 106994141370981130044981282) (lf 972862740790706184) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832447000599) (lf 3375425) (lf 8707745999584586399782) (lf 47832447000599)) (node (lf 99517816152213) (lf 864791188510081078) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 8265060166213724373022) (lf 13624729743) (lf 13624729743)) (node (lf 16175145191) (lf 129751499767816) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 1089541) (lf 1085498367919587504) (lf 891789700623810572) (lf 1089541)) (node (lf 10773132750418740527108) (lf 3219847) (lf 1062958372301406278) (lf 10773132750418740527108)) (node (lf 1548349) (lf 6346391609265000529936) (lf 1548349) (lf 1548349)) (node (lf 65426915254343) (lf 7896161321232462676012) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7379454313395251101828) (lf 135256306680024) (lf 135249997512726) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 1080947480969371672) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 6715326495137909162008) (lf 125908377247941) (lf 125908377247941)) (node (lf 12765696389844770111562) (lf 8855446060660679245876) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 1225023080250851336) (lf 3375385) (lf 13154385988) (lf 1225023080250851336)) (node (lf 97318524526737) (lf 918841537910636588) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560226109437932765320) (lf 8855446045267516456984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 13154607172) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782210711) (lf 3260743) (lf 1071957878195994680) (lf 118209782210711)) (node (lf 31339772698647) (lf 918839888039215168) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843385361) (lf 864786797241565230) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943819) (lf 972874285662797832) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 11074117765) (lf 1675403390463279156) (lf 130851414065166) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 864770297789153296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 7527046280379342618640) (lf 4362592287) (lf 4362592287)) (node (lf 135804116164759) (lf 7527091332868290822190) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 5167521805) (lf 2015470) (lf 8781623039076013375510) (lf 5167521805)) (node (lf 11068532865973856010252) (lf 864777994370547742) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490512007) (lf 6715389545532692463640) (lf 13490512007) (lf 13490512007)) (node (lf 15101305037) (lf 8265105215404137693238) (lf 15101305037) (lf 15101305037))) (node (node (lf 10109185075051545919507) (lf 3260709) (lf 135254426697816) (lf 10109185075051545919507)) (node (lf 132503030800529) (lf 864786790463569966) (lf 132503030800529) (lf 132503030800529)) (node (lf 59928820162573) (lf 7084333437505344225310) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676901) (lf 114359612211280) (lf 15906676901) (lf 15906676901))) (node (node (lf 48932092846101) (lf 3424597) (lf 118759068008536) (lf 48932092846101)) (node (lf 9076653869361651925142) (lf 918844288233209928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 1008911880922333248) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823949) (lf 882780302345797640) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 4765048839) (lf 16443547829) (lf 101165002326036) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1080943082922860560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11806492703664705601592) (lf 7896017190651223769104) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 48933972287513) (lf 8855355985369596788782) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 918828891648401540) (lf 3449251) (lf 108862791794726) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 1080950779504255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 6715425574329711493144) (lf 57729796874309) (lf 57729796874309)) (node (lf 12987084341976316444752) (lf 8855401031261475225664) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 83418980840614172431630340) (lf 3457327) (lf 96768030146596) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 900827139937992756) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 7527091324072197799966) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 666607520231620616) (lf 16577798375) (lf 16577798375))) (node (node (lf 972878684850667668) (lf 3440993) (lf 936849886153408568) (lf 972878684850667668)) (node (lf 106115288719513) (lf 1008918473160097859) (lf 106115288719513) (lf 106115288719513)) (node (lf 1744981) (lf 7084333445201925619756) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 8707908112678497615880) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 1335429) (lf 13577312605488510992464) (lf 129751768203276) (lf 1335429)) (node (lf 104464276209814) (lf 3539315) (lf 9003074065242245660740) (lf 104464276209814)) (node (lf 417835) (lf 1080981571400237142) (lf 417835) (lf 417835)) (node (lf 119311307415701) (lf 7822284272944942678060) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 9740205143287027277830) (lf 16577650871) (lf 936830094944108564) (lf 9740205143287027277830)) (node (lf 101716705222793) (lf 918823944382414872) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 8265060158517142978576) (lf 1728707) (lf 1728707)) (node (lf 15101272217) (lf 7527172400960118521908) (lf 15101272217) (lf 15101272217))) (node (node (lf 96217938911367) (lf 3457297) (lf 127555697705016) (lf 96217938911367)) (node (lf 131403519221903) (lf 131952670539843) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013061) (lf 7527172385566955733016) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876131) (lf 85221547442188) (lf 1876131) (lf 1876131))) (node (node (lf 84022336846697872777953286) (lf 3506497) (lf 891803994274971686) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 954863182198366262) (lf 103915996881045) (lf 103915996881045)) (node (lf 130855844003982) (lf 8855392005370522796062) (lf 130855844003982) (lf 130855844003982)) (node (lf 15638241481) (lf 9127854088) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 4630585349) (lf 1990771) (lf 81373390077966) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 684626312694005776) (lf 9002983999846767853648) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 7822131135164449013776) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151174) (lf 8855401020266358947884) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1138699) (lf 135255501242552) (lf 7305739397988488773654) (lf 1138699)) (node (lf 15771984011) (lf 774708756708950046) (lf 15771984011) (lf 15771984011)) (node (lf 7822338331541218279556) (lf 7895918115857467949080) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1728715) (lf 8265006136212335362102) (lf 1728715) (lf 1728715))) (node (node (lf 114908697059469) (lf 3440925) (lf 129755660517446) (lf 114908697059469)) (node (lf 132503030849705) (lf 1008900885470511148) (lf 132503030849705) (lf 132503030849705)) (node (lf 1679563) (lf 1080956280149770270) (lf 1679563) (lf 1679563)) (node (lf 7852630117) (lf 16509788278) (lf 7852630117) (lf 7852630117))) (node (node (lf 7896026202252887867526) (lf 3424585) (lf 1098986073030033476) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 954868679756505152) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 900818892795478068) (lf 14027432137) (lf 14027432137)) (node (lf 59930564993069) (lf 7674674271766769500168) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 13221798021) (lf 2007283) (lf 96766553751566) (lf 13221798021)) (node (lf 56628540203047) (lf 900827137522073616) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 8855211853688846254096) (lf 12953575607) (lf 12953575607)) (node (lf 1108004270019068054) (lf 8855256906177794457646) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 5167751181) (lf 16510730430) (lf 101166076067876) (lf 5167751181)) (node (lf 130303739125901) (lf 918823944785068062) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 7895981166252251250712) (lf 1646665) (lf 1646665)) (node (lf 1810637) (lf 7822320312737077985344) (lf 1810637) (lf 1810637))) (node (node (lf 12013723795) (lf 3211559) (lf 15570305128) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 963877534318641198) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 100344827885064449117683724) (lf 7895990176750040891422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455))) (node (node (lf 84122774184073) (lf 3408215) (lf 7674728341350577111096) (lf 84122774184073)) (node (lf 1515577) (lf 963880277192015939) (lf 1515577) (lf 1515577)) (node (lf 123709085524113) (lf 1008916278968844360) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057627309) (lf 9002902895471056437256) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 13355786375) (lf 1684411689229664342) (lf 118757188632596) (lf 13355786375)) (node (lf 97318121824421) (lf 878288798956634136) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 7379517363785671557136) (lf 106115691389105) (lf 106115691389105)) (node (lf 12691792317210304249880) (lf 8265105211006091182126) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 25839664226311) (lf 3383707) (lf 135251071254566) (lf 25839664226311)) (node (lf 61026049810471) (lf 107214062026798) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 7822230218754297856024) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101296856) (lf 8855355999663247949896) (lf 15101296856) (lf 15101296856))) (node (node (lf 117108257235077) (lf 3408183) (lf 8781532974780047196196) (lf 117108257235077)) (node (lf 64324987412517) (lf 954862082686738484) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 7379562407478526738462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911047) (lf 7674521149379438624776) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302683) (lf 3539297) (lf 7674737355146901635140) (lf 1302683)) (node (lf 12416639129) (lf 1080976068271767619) (lf 12416639129) (lf 12416639129)) (node (lf 48933972254741) (lf 8855220876281263800364) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 1098953084459974664) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1335431) (lf 132507192074449) (lf 738667313292935180) (lf 1335431)) (node (lf 319523) (lf 3342709) (lf 7969930297422576746566) (lf 319523)) (node (lf 1548459) (lf 756688309945827344) (lf 1548459) (lf 1548459)) (node (lf 9003002018649834406084) (lf 7527172396562072010796) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 92919001325701) (lf 16577896633) (lf 11812388886) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 954846689523949592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926090784102505085681668) (lf 8855391997673941401616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761939) (lf 7822338320538517733428) (lf 761939) (lf 761939))) (node (node (lf 6420178585566483398790) (lf 3195157) (lf 12349079608) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 810742501865848876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 7896125281440327368728) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892515) (lf 85222084313108) (lf 1892515) (lf 1892515))) (node (node (lf 118207768879251) (lf 3195205) (lf 8781623047872106397734) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 1008906383028650038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 810742502201393196) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789159081) (lf 8707601867903835865096) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 2483200005) (lf 16577896691) (lf 11812323342) (lf 2483200005)) (node (lf 125906229469349) (lf 878288798419763216) (lf 1062968267906056280) (lf 125906229469349)) (node (lf 12953559213) (lf 918826692624613392) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038389123694614) (lf 7379508373079091216430) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13624254603) (lf 16443613405) (lf 8707745990788493377558) (lf 13624254603)) (node (lf 59926403964965) (lf 878297595452440606) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 819747501359153176) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 8265042165009354391606) (lf 1810525) (lf 1810525))) (node (node (lf 97316510998665) (lf 3359007) (lf 13288603718) (lf 97316510998665)) (node (lf 106114751766697) (lf 1080958476085649452) (lf 106114751766697) (lf 106114751766697)) (node (lf 1663115) (lf 7084324430306089467934) (lf 1663115) (lf 1663115)) (node (lf 7852564517) (lf 91269868027942) (lf 7852564517) (lf 7852564517))) (node (node (lf 13745439023113) (lf 3440973) (lf 1098987172541661254) (lf 13745439023113)) (node (lf 101717107957911) (lf 963877535526600768) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 1080962877890625588) (lf 15101206729) (lf 15101206729)) (node (lf 13429720636300764741676) (lf 8781478916191355863048) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1543577607) (lf 16443662517) (lf 7231799298206673846292) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 954842291477438480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 7822203192758487072784) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348821) (lf 7896071250339426730030) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 95117487743109) (lf 3195139) (lf 127554355527716) (lf 95117487743109)) (node (lf 103915728511117) (lf 954870333990141982) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 6715398552731947221016) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297))) (node (node (lf 3556941843) (lf 3326247) (lf 15972958318) (lf 3556941843)) (node (lf 1466419) (lf 1008913530592428078) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7379508364282998194206) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535))) (node (node (lf 119307280507017) (lf 3277145) (lf 8781532985775163473976) (lf 119307280507017)) (node (lf 35737953542169) (lf 1080973872671359048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728595) (lf 1080976072030158924) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 8560226073697495678984) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11208417415) (lf 16577880279) (lf 134150351650836) (lf 11208417415)) (node (lf 101716705222823) (lf 783715955561054232) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115624304824) (lf 8855256889685120040976) (lf 106115624304824) (lf 106115624304824)) (node (lf 119311441764505) (lf 7379517383576880857140) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9961448974183116652550) (lf 3260681) (lf 13288996934) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 105564391891008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745161) (lf 7084369463003828371480) (lf 57730333745161) (lf 57730333745161)) (node (lf 876645) (lf 8855392030659290234956) (lf 876645) (lf 876645))) (node (node (lf 954862087250813074) (lf 3277113) (lf 891802894763343908) (lf 954862087250813074)) (node (lf 64325255864341) (lf 963877534721294388) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 8265006123018195828766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959))) (node (node (lf 156136825323532) (lf 3178857) (lf 9002902928456405270596) (lf 156136825323532)) (node (lf 101716973658265) (lf 963886881576763476) (lf 101716973658265) (lf 101716973658265)) (node (lf 102762089264516544363790356) (lf 7822230229749414133804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958063) (lf 7231790286609372577804) (lf 1958063) (lf 1958063)))))))
set_option maxRecDepth 524288 in
private def p34782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56432185eca62f181c98453158126252e4a59313945e23ea988d25d13fd4c3e24584c501264c364d48a2d11f1273e51589cea617047c2ca53098922147c983c04b09754c1639588450d794c0e0078949145a236a980c21d134a08da97fc43508dd128624484a0a5fb28b44d452fb8d6a1aec2bb52f9843a08ca97bc07301594bd6244873309de1282979c5370aed4bc642086bca5df0dec39a803f04694bb639984f30f114bae1f092d592aa28b44bd52d190e2231a958c15102f903be23488d481d703ac00980eea55b169c096526588c24992878d0f10dd14a4644b88d2a28f114c0c5820ca28b11744bf513990da217439551378dd643c623886a193e627d44cb455b83ee085a2abc5570d42156a372c6c10cd61b92827c6d510c6232a824c45d11a9411e31d903791de250a242c6d71191120e29e87f311aa10943d94185918e232441f874b0e5505fe0bf801503090a4611080490ea60e54148824e816b121420d8482816702d400880b2940701cc05948e180aa12da46fc8fb0abf003c47088de817f02fc2af80e892ff21f44694931945624c24a9c46711ad239e3a384b4850f1d2413e87a28117088c1e1828704e5001e02f806100c60174090808b011204a489c89532262411485290ff21de016c187822311ce1d5c3be8779000e09b41e388d687c71cd4119400780b64b9489a8007000209dc13f90db22221cd41f148e780b64b9489a8223000e000481b827104ea444413b83c921b644f439a875b07c71e245008a0311c2239c4a5897f04660f8c15d82c308d644dc414835892a704a402f805d12a6429c2c49038a06f088c95649538252018c02e8953206e411c94e9144a06f254c02e85890b0e413a4a9c1290116018402e805b000e000481b9101208e43c418782230efe4b9494a827122860f0c1e482770eb2444c86e873512a61e248918a0111c2252c11a836f06f60df483a914702a2015430e818103b622da81bc0890116018402e805b25a240dc96a904925ca1624825504984461dfc187904b0a1a0a0c82492dea06f4b44045806100ba4a4496a87810926016c3bf929507860f242c4903709aa191c45b5291a5a2022c030805d25aa016c111877f25224ab613f83c304e54a46187877f0f02124c02d903709aa191c32888b6a0934ab413950378446142c28190492086254c94892b12076154481b8277209a014c16e874f04994ba61fb88b6a5cf118c46846198c1a186435e52e584461dcc1418270a5c70dac21652e18da615ea96fc4930a1a1dc426a52dd86c60f3296dc05503014b6695c897ca5af28b44ff49df91ce277c33952cb82a206da956c1ab19854a9e508897ea273017c030805d00b60ea489c92ad2072427484f830f252944e61d4812901160184031805d00b6001c0009131208a43fc877830f044609d413687110e321d5c3bc877304ee44e489a90db0e6a254c3c492a7140223844a5823305760b0c9659136a55b04a4030805d255a43c496ac58920794b4e2b286bca55b0ea4094805d00b64a549569101061e411a956c05b07524a54111877f04e6124c094812100c2018c02e92d3255a140c26a864d253616042c483371e321af42b286d10bb94b4e1d4805b04461dfc1399295011601749688311061e0a0c13b904f2096254c81d52d18252018c02e929aa593124496452cf8922088402b802ca59b178c35e52cb8ace20a43ef52c9897a16dc25d52c78e9a15b425a52c58e9a15b425e52c38da61af2960d2bd0f11247e517891e941f28b450752bf8b02193435e52bda572280295dc75500ae12e2931c82b24c54ae6517894aa56f0cdc2ee52b587b232f20a9c15308594ace029839b0301254e3ac8733000e0004948878901a2281c11988ed91da254a062c1fb01894ac62fb92b086130c34184842ca563002400087330eb21e2450984a2a55f28444ef52a18d9e14dc2dc857691eb251c37588f513ed24fe950893ea55b410c87e830f21d94aae13a87790efa235a954c77d04e54a9e890929521d94a961118274a54705440d8432b855a0cac19252a1946627aa0b9c17302ee00b294fc6d30c414a762c5859122614a6e880903f0b1243fa94cc1f7023a086294bc7ff11a94a56111877f04e9241e5118906a527110424052918eb249fa947c6990ddd4a360b789a3124728444914a0b9446282a945ca2f133d4a263bf8272a50f27ac4eaca3313a94a1649a89ec92c728c44b148ef91de27624d2c9a513d22542941c6d70af927764cf8a2f13b94a064b98a2b126d49fe00480010e6612843c48a13933e28bc50048f191e2284a93ec225044e10b2176c2ad05d949ee22387dd119549a62259268a4f323c448b812ca4ef264449aca31126949d608b8218a4e7056410b4971946225c2938c495092e1af2937c5e10c7549b61b1926b855a110c21648f791ee275431d4e4d889a112c726526986c20eea933c17903e949960fb81a3042d498e14c835aa4c31d4425d525f929249765168954933323d44cc49f991ba27e4387496f942a25ba4b5ca3312d5496e0a8802ca4b307dc10c52578bc6188a92ac98f24a728cc49f5251889a493e21a8471019a265c10188f391e624ea926c0cd040611d609689351462244a239c475081a11ca925c6c5086a0802924c6db089e0832377c0a903e91bb6377869d0dd9491e1ee844b08e5) (ReplayFast.packedGroup 6 0x7e40ad42b9844a0ae2138c22304e109be111826e84a30884128424f8442093a125c22104950936110824c84db088c13644b7892212da25ec4910979135624984d486db089c1b645ed892e17b2124c221049108560fb8214842707dc10944b9892212e225ac49109690f2603f83c8925b1dec496408b80fe022a169c22505a54b9603d92e4a523118c948529581064a5295dc491257549ee36b927aa86f15a425c5435885210941e65433850204e40574103820600b2a0dc4f3283550c6142928884bf1d7c10f92a904bd0bc603a822305020c3c13842eb85d6107c178542f8d66165aa16d38113ba19daa15c297027202aa9bcc4f326f150a609c939aa84f01049bc43d38a26124c32283d2a5af1acc2ca49558eba255496b934ea77f1d349df526d88be49b2a12c157036d24ee49d841913ea26224d4c36f0301257e4c6895e92ab087c24589551352097c26383a90c5606da1dec3bd0859508e29b857aa8434c443c3541f8096147c9b643e588d60f9246ec75d11b950763ba87a90e55506e02092ed14264de2a0cc09925534c443c443c984460f249545417a70a1e1aa0ac55f135509ce111827304e20ef4184541393da273651889cca6f312243999378a82309fc94453ff80c21e249ff9406a81f49dc23649e589162792a06d2f10d7a05642f6534b8c364d2a251c48909454f2610f825e8f5b087c3af93c885a71eb416953a3843e0c2c17e93a2a6531d74994540b8246024a99dc07f04460f2499d54098eba1312944c2232511501e01981cd0129501608a802c93cb18c426349d98d5e276451589e4a5130f0c94454038e624d3aa00ca13269d281e4818a070f0d4ffe5038902a7e71ffc4a95369a6260252514c1e327e527ee04093688c17182c35e492d8926020432884d4925301ac494487b8da6188a3b0c29b27f912ee02a84bb0972186c9fd400b8ec21e9c43d8a21145228bc4c689fb125a1c3c0058198a7fb20843d14a09945e28229fdc5370d794fe639e85fb10a54fde1d892eb0131242e516890aa7eb07949f9c04701614e963a393a4a7e302dc07f53a58c2e4e924c0ca33130210629f7c45d09014fb60a681c30bee01040b753eba79e0c2a9f4d3e501214e36318938c90331d0c3d488190fbd4f9e37e84c4a7cb240c4c689b30987122c261538d89164e329f1c44507394f862fd8db8a71b1dac9c693df875e4e9a9eec1e5008e02b29cfc06f273e4e9a9edc22325114f6634481eea7af22341e8462983ae02c2312c6250d6218a29cfd39f12bd4f564468658a7a7124425d538da71a131a9e8c4c5279f03fc48789aca7671adc329499f933e28bc03793b2a79b01042fb814d094606644ce8925945a24929e5c7050dfa4f261d7825ea77f124402893bea78f018c9d0d3a101294f1629b85968133087c04c53c38f4e1eea10bc21726814f060a68198a6d31dc4249851126d14b9618792e4a71b4e344d853bf8ae212e29dec56f0ac61af29ddc64b0d790c2e3b184c485a70c2c16980c105710e9e36883a6a77321f439553b78a0e1e8a9dac22304e54eae9d5872aa76726ac99253b1a74202429d7c00303314cae01180ec81331da499540978f521f7a000c09700020262965c1d925954e9624893a4a75b24d44a053ab8a7a1eca989d313133d4ea601b9380a74b01549d253a7843e1dac12f408b8ee6022a9d2c51d09754e8e4d8938d04b94e86481939f931a26cc992539d86224b929cdc1e9052e02ca9ccc4690ab54e5e502878892b70ebc1bf92eb12b54e5600880210ea2185425d53938ebe0ebc4ad931127114e4630b817ca71f4a2c4d5538d93d225729c5c2e30ae203a29c4c72f0f114e1e3c49385a5fa27fa9c1c2df26914e06244873d0bea128a983c4930a124c1a9bfc67f26fb178c32b537b907e1d4439553798bee128a9bbc7510c2a4c22930c49124c14dd61db895aa6e74d3c0319371940a4dbe04a890193d224029b6c1df00e602c21e9c77b00ee13521e8c3d108460f4a9b5c04502664cfa977c21d25dd256e10f895a92b32564487ca23121d1c9e393871b26d3191c26a5367802206ca9b2c21f04ba4c6404a495b8ebe01ac12f4929843e05340e083af04be06644ad8a1112510e9e2e386f487470e9c20e83a2a6c7132c329528981064a229b0c5c50df14d7e3f688cea52f119c94b535d88c6234a9adc0450156006c0745115837241bc0e691148373072c0e89076836b06e400e81b4a5cf221c97353599ebe3e4c1c18f7ca6af113c36d90f0a6ab14dc2ca535382a205ea2eac5d50d2a1bea4b2ca1512c94d462cc85930186047a4b4c99b12d14d3e3ae8788a69b0aac182534b8c1e1af29a4c0bd01c90866210841b04314d1e089802c84eb11842328274a68b117c1e5534382a206ca503c98d140d237646e89fe8467087401d82c304654d0605e811ea67f02f4074527383ee49cc35e533d84464cee3be8274a6731acc2c95337867e101c05a5335867e12024c5c4191336262a4bcca2b12f14a662329298a66717e467b5331880e11ea997c0bd01cd4cb62f28848943728bc50d42af844a0abc016530f80c64c3a995c3b104bd4ca647c88dd91ba26a42625327803e1caa992c76b098b122c2625323891601bc2635321929e28765088a1ca63f0d8c2164a0383be280a98ec05502f94c6e11187790e554c6692e88f88c87)) (q (ReplayFast.packedGroup 6 0x3af62fd8ebcaa330484987431d80f60c72a8bc901140a54563af8788aa270dbc11a55118ebe4bb2a87c0510ade12e2a86c03309ea526a07dc8f9124a497447d821f295e0ebc0a6870904b203ec0cb550b86f608baa78c75529e154264a582348527014c14949a98e8226a2a83c04d0c3a060aa82c04d0305524e3aa80572925540e03f83c327690e5e029839726a5540602987530736093aa7fc051096d53f601981cb14651ec63aa805709790ae63d882b8a9f700dc04a54f98d7a05542f6540b80620174a0554f782a20e4c0c054f58c8e14149b254f385160e5412754f180ae4f4aa77c0310eb204a4a76c80b140f281c04954eb8aba1594a74c6410d7951d6a3a8234a72f24049cb54e783a20002a72c61711c1538e30886070b0a1af2a0bc759282d53863a38519142d537e02b9494a8870154a214a1780a2285aa4ac27d292953763a394c0a9b7163c35e429385261d24a6cc393049d53561be94d4a9af1d0425053198eca00c40919318a9ab1cfc11a543d8e8250f2a68c76329a1534e41585190f4553460188129261d533e29c87b2a99b1dc43d154cb86c60f3a96cd2d907c151d6a3a816ea9931d9412e54c7a8b223e26e1c3d1075e370aa62c76500c2049c98cc2fd01264c6412e54c3828620ac1ae439181720bf407f430980fe525216cc24904e61c44127824d07160b44184842d078209b2124c2d907220922a60c507097152fe3bf8270a97b0b442165263862611dc93154bb8062048ca5cc05d06164c3404854b780ea02c297bc1df25ed52d697a84a0a96701041bd8234a96314a4024829526d952be03583af279152b6a3c8a00a9570d8c22f83cea95305e492b54a780e6077405854a5852a012403a9494a9471d2412654a18da6508aa4fc0430e82526c1bd949d934e23b411a549b8bee128aa4cd4591291516ea2d8786a92f1d0497c89a5094552563b9874929274ed4138824f24da0932a48c82b0f45523e3aa824ca91b511c2cc548b85b60932a44c1c313bf279431889df135d50560a680b900725052a43c07303ba02aaa0ac48b282a2792a42c0490491520e3af9481a5de1cd4960547f91d651f64d984c8a8f701d414080aaa8f34ae411a4d0587a207241d78d04a8ef01dc28a80aea8eb248c4a7547380961484057536b80861cd43c38a0125164ae425092f90a820aec9b554718e6a1e22a37c9b1140a51863af94549353010c25182350bde26a2a1bc91b12ee0eea2bfc061280d15e62bc86b30afd50060209460a71b1ccca00935c820705440819342863b0c749c64613a86e4d72305c6130c15065e0a681c1032d279603689e4a8db215c39549c9807a15344e4546b92ca24729f3c6e9130a27b24e4c5b31392271c94592fd27cd51a60a892daa8cf0d8c1ce42b5856a1caaa32c6b70b2d1aee35d8594a8c7187425e52f594261e0a4eec54b25e919de33b89dd093d51862fb849ea6b70b8c9ad545f8da2230aa2ec93524950efe1df81b68f5b01ac3d65417898a202ca0b545b93fe516697e9324a8af1d742628733270d51563998788a81b1cc43c4535d807a503275ec73d0945361e443935c9adb35b46c3818b1d7935b60c7818d1ad9514e0c784c691c7238c07f545180961d1c25c544f88c2084aa26c28900ea02baa25cc7f032a328a471c90f11c5512636986210d6e15daa23c28100ea4e8a3c6c733145d1e2e3c686fd0f1551163a69422a8871874930544180ee4aaaa1fc7610b3114ee29d80c4a87b153425053e7a7ce1282a1dc015287301cc9b954379426509aa19d4270e660104500928b094550ae3af825ca84f1ccc3c354198eee1352a06c54d25e920fe45c883f116d500e3a684b8a7ef05449b953df8d6e16529e6c6cf0df14f2ea1786f4a7470c449c6c77904e14e0e2349258a6f7248c0075373836606dc2309258a6cb1dfc26a52ab8ee2135207dc0fb0abd49d60e193cca4d349c4a0644bb892212ea139c27f04e549360309364946713ac9b94a3188764932517c75f283128b63b193a2945701849fb4a2580de4e32511c2232555285e2489436942b01eca194a1180e250aa4fec4e728051d863b6876093eb01ac9e549f3826a4e0a4f4c49126f5279e03793de87c708741f14231843a08c211bc21d046d08be10e822e846b087411a449d8912127224fc489093d129624484a493c70f649344261843e098212cc21f04b1131e24584c684bb087c12e425b843e096a4f0c46524e9132624584c8933713cca1349479336251a49ec99b127924664cd891891cb27d447249c393ea27ca4c6c9f5138523ae4c688ea9207263448148e993d223a24d8c9e9136124ae4f4892a921327a448449c1942a27024dcca151371245e50a8916936f28ac4db4973945625ca4c2ca311309246e518891a937b28c44de49879466261a0a7ca33029d25d651989749397284451249899446272a482ca2f1209236e51688da907b285c41e470f93fa1c3a357c9e70d5d261e4f086ae930b278c3574419931210624c1c985083124764c384189237260c20c414f9236053a472c91d029d003e472800e91c7238c00748db91b6003a474c8e9001d23ae475800e861701a4185472781021c9a9d3c06f274d09d6111827484671cec1194643892e190a992c06f2649238624888e0a58f124496352c589224b12473c49111cd0a1e3b9828682b7) (ReplayFast.packedGroup 6 0x5a7644288cead3701ec99e56998d9e16e437c56978fba1212b4ac7f30e555a4e2dd9422ad23033c101568f88ce1fbc46853b991064ee2b46c46901de234c3f493b8ad1701d414080aead1301241469596ad0f14dc35e85650b2d5a162b0856d0d795a0e3a59600ad0300d439a8a32acff17e41c1816ea65701349959504acfb143cb1b49a9a5164ae44d4546380aa518ab3dd4410a2a1d1c983967728a159e60218741094553063a385072982020c9e992ab2cef1b4c29b92ccaceb1dcc144944d0ba61e8ab39c07302a2075c0db56719e26048c78c566f870608d2b06c74d2c1959b60379416abe3020432395f0a843508412e566b902a1e2ab34c5b726a9599e1d7825eaccb01e40dd49a58e822692a4ec74100865272b31c18b1e41269602189a4945b01bc516549d9d7a0e0ca4e566180861d0497c4af783f207ec57a8af70059592e13e964aa64f008499349a58942269497c55ff8a3257fa9b7d4b303964dbc4a8565b88421ad43d4965aaa471d04a9154b38e8252cab2fc16d02ca308ab2ec949124a0662b2dc1852c21596639984a0acaf140caff56558a06159c95d564b809e592ab29c5f906fe33dab28c0532b2d593e171856b01d558a602a9628ac4b209c3b99624ac9b075c055564b8e9e0b94126564982da2e12b23c8270e861f7aa66c8270e865332b22c8650749565e16e9596ac874c4ca0354f38ea653cab20c99d05e65902b01c61d2c0551d639f838328e9590692e825cac7f0ebca92563d8e9220ac14787a2ac77252c977560b8ea2582ab1cd25f25f1131626f84c4ac6f0504b1ac045015d58ce0fc81fb0446020c0165315a62a4be2b18c1c50001184e2778612ac5f1cbc3c3562da4aa11baa5fc083297d53be27e873529dd58ae4b28994ac5307e49c854d189ca53429bdd37b02dd151e2a38986ac4f27ac37356258e861e8ab11c8850ca558862748a24ac3f071c318952cabef1d34025851b2bed58762498594ac37124c2c9449f9916035c6264161a516157c0b0849eac33215c4245617884e2352b0ac857118d582e28b960a9e8b3d1427484df1e8d3d167a284f51e95575602995d4898f18ac2635613913a231ab08c42711a52986533865f14c1583e44788d2ac0f1d34b03560d8a2e159cb05c61509694f4603493d0ac1301549a956078ace025a263c063098d58160fc805302f9580e1cd8182ac031ea498d55ff8e9a57daafec7a911a957ee0fc81f70c8e06caafcc901140a1d6c3c455f78ace12e2afac0632be7074404a55f183f2109c21581f7036606ec0f083ccabdf200c3c255e9abd208caaf6cc4d019e387aaf5c05f037e023aaf4c9511202547aaf3c4a12626024aaf2c6db2b894f0631583a900be06fc9e055e38ee609c2322c645079d029e053879f0a5d5786227846eabbf1d7498752d18daa111496854938efe020ca4955dd81ae080a3e7c7c50f9e1caaaedc74d0e96187a4c9c97913251ebe3d786bcabb30894111831eabaf1b14aa655d587360942ae9c7cd0f861caa42fc85f10de1caaae8c461035e156aae7c4610346084a0d2c1a50ab557363e9857cab971b14ae055c98d8a570494286e8ab8f1b14ae092850dd5571610782cf927e1ba2164c2cf081e0b22ae1c5bb2789570621d80cd040548169028fdf09be488204bc81b012d56fe2f086630c0156f6219958884a31d4c12855bb8ffe0c8a193c88511a50c8e1938425064556e6442935eab6f22149f955b580fa1352ad9c7d30ae956c613183d0ab5f1fbcad455ad84c650d419055ab93321abaad4c46711a94d86368936082b717ac0ad55a788b20d5aab4c4410da255a446355a5881211faad1c6d12b431104464559f887a0fec23f559d85561ee406b82caab3724b49b283ccab33117423f40c58a7e0312acbc74f0499565642285ecab270f0c03f92a2ab230ff423f558f880e54e2ac6c5cf279954de3669536ab17218c463558985560b2aac3c5370ae9561643288c6aaef14fcabb55838fa21f1c39555818b8a1beaabfc3452ac5037e1f6847a81b7037c06d557d855a0cbc08787ff08ce0c92abdc697074d55e618e83d081b7036c0165577820e0312abac34104720a72ab9c74d27a555c6223956f8da2231aab6c1790c4555ae4bc89428fe31fc419049d3927a274aab4c45d08fe227e44f88d2aacf08e41cf5545887e0cb4aa255658bc61952ab1c409016955862e386f8aabf1a5caaec6d10ded556e3689546aab305e41d0555780f600b2aaac5c72aa71b4437c55519156231aaa7c45707e211faa9ec4652a7955360b18200aa9710a417455498d4e1562aa3c6810ded551622c8480aa870d844c05535aa6a1552aa0c4370d8e035c0b68204aa7f1a2ca9d553d82164962a9dc6cd0ded10162029539869602d2a9bc6790ded54d64e08938aa671d4c125553184c60c7a1f7c45707de11fa956c0d101f2083c956952f922e2512a96c06109d21dac04a930d098d54ae0eb9342aa531d24024824caa4f510428a81ab0161510628a9440a76f1d1c9db5525a9aa0df496c5523839652cc4a5800089771d1c25d525b80f2496aa90c76b04b950ae39a803511f623e495c925d07c608d4a1584370556546aa8fc095000e0002a8dc75f00c250aca8d93c8aa3b25b4182551b86c2114448ec30512de247240fc81f0f454da69b49380a6f300cca03931326f1))) (q (q (ReplayFast.packedGroup 6 0x57f43ef53518242219422288c70dae5a9c07586b30d625b5420187cd0f865aacbc2900b0fda4d7cb5493512b7220a42c9887d264e1352b53c865088a231c36b86bf0d6a1ac4b6a840302425cec3ed87d50f965e0c0ae97692f0e10d410096a7127239547638ed31ae6245cbc4c5a9019e03e409656a7ae0e10d410097852d4e5aa45ad8b5f1b621cac1b39566af0f0b94073839f004a009c21193b911a55a9e21a8935132211c4090900b06b65aa4ab3822706ce1cac1e496a715d55e160678bed17e25aa49dc971f0e555da60ae80ef2d6a11a492c877510fa49f4078872b07922fc421a976904015e0eb6a87cb0fb6219422283a30742088411c842311a62c4c9dc578190d208fc1d1568d81de1f94b46577f8b523c02b4fc5a90d8e5a7abbec80702595dee07784692ef349642c5914aac575b1cb1595bcaeef132c29643b5a4a603e41da86a9041d5dd678980cf1bb93c2673d8f091e1636744a096ecaee75cd4b48573fae7e36c2b70d27103093c264b18935088a38e478480cd2eba21c40bc96e0aee310d47698f0508965dbea079690aedb21cc9f94f099c725b14784575d8dae1b54bae576b86b243eab70c8cb07461ed4b7057698b525d9e0678474aecb1094177576390e64d7abb0c7ed11a95d7e21a846caebb10d4b8196912d8a38aabadc7d309095d6621a9690aeaf36c407c8d34aeab07842ad57538f4222e2ba8c4cb0b315d3e24c85568afb1ac435b857cae9b08a41d1574b844e5c62195c7ff06555d26158842cae8f110c1228869073d0ed6929896b076a2602ba2c071015d5cb6b968e7aae8711a4ba0c0f124b149e693c8944a68f04649a3573f9a6a5bb46f3540588aa083a08dc11b28095cf60fc836524d55c8e08b9722ae77090c0ba83a2ae73466c86583af23dd5bb607c84552dd95c26ade961b92ca24e29a8c7ed0b82586c3cd86992e1220b49af96a911724d441a9887d10d64a5405482a30a6a08843e787b0a6a34d4404e8532ae6f5a4473642f7a35e461c17b8980ae2f01fc138531b88c60d8c3cd897f25ce221cb8b88b725221f943f496b5079a0f3c34c9327263600ac0d95735a4ee11c2b99d48f0c495cc692a820eae5f11342278d58ae5b03e46ce572b836e156a511ca2300f64962b94c7a129455b6e34296daac0b0e841cf960508595c9e8af91571006456a695cd2b032a32e2b92c429083e0e7ab91c11100593b3e6838ecf031a35cab90c69911715c7e1b38848ae3b0e7c1d0805304995c6e59b8b3b0e55306670783dd19b10f2660c8c1d0e550cae23388d7055a0474b61832b07920ca24a9c88512a55c661b2802cae2f21a44585715888649ac93e83670e555b9e36984a72dce187a1dac2ff076a0822b89c40106a55c461598328856b49f415a842cae1f113c2258d72ae1b013ca515707889a5c1ab85d00b2202049481f57098f3620cab83c44b1ca95c1624884930a555c0eb488efcae03282c4a6561b892a586ab7fd6911bb95bf692a846ca97b110c1c594bcadf7014425e56f9804606dab7bc07504d95bd61ac910cade7497c11848d788d2235a3fdc7fb0e555bc694b8e46addf221c9af56e38d1e5b8ab76c6dd041d5bae230842ca917013ca4556e9832a1b7410656e78d6e15d2b72c1790c495b8e2538624adc308a416448819102222c39547ebadc220b23f3c7e70fd61caab70c7750fce1caab6fc5c110655b7615682e8adb7132c32c40fb80d603ea956c4552559272626c89c885b309e416c567f807e59fab3ac5272ce959b6271966cac5f1d7cb1755f380c257caafac4e92be957a601d95e8a6f313cc9bc53eb80d24faaa0bc4e3282d4e36271938c861309f4184531980ce4c62a2bc4dd28ad511629b9444ad6f116c1a256338db25adaa60d633298159be39f966e898b018c26256d988825692af5c0332bd5573636b95ccaa9b10e4aa6551f8062547aab3c4432acd15fe27f857eaa1700fca8554d38e8e534aa1ec03b2879525e0219496a9370104a4d43bf82ae0efa9c5c051271520f645d883c92b707044ad56d788765772b6ac4452d5d5a9636796a4acfb01dcb3e564f8286593aa6bc04329ad58961419624aa4301bca9055fb810257eaaccc4412b314ede3b893b6a75313d49d44ebd80823af2ac9c1d92b2554ae039952a84930a2c12454f5810253d24f9c04d13e55b4e22d925893c307dc4f054638ea2518ab19c4932c65523e02b948eaa530a54a9454518a4251429b2c08326c9507622e9049283a234ab68c6c30b4a1baaaeec6cb2bb95b3e365940f2bb95b36365846f24ee5772b65d2bb277e0b9a9a2c26326895b2629b85b90b2d173e36785cf0de55b1e219846cad8b1b24ae056918d965a42b61c465023a084aa22d4450aed5b0644383cead7f1b6436286e88fdf1fbc077544f835e513ab5ec6cf0b721bca823d047041955e623488d707ee068cabc8214a6f702e401c937aad771b740c6820c868b0d1424056b9821a4962b5bc65f24dd54c622f9530ad6b11a4469556d90d655b2b59c6a10dd55ac60d1846107955abe43288c4ad5b110422d95a4ad571fb4077555786420c9405e9556aa97110caa5839ead531fe444188cead4f03e44998939126a494c4b5891713220824096846d101a0ebc18356a58a6e16e42bd56a38b5204b2b50c88511655a7e09689111226494c4de9549041d) (ReplayFast.packedGroup 6 0x1fee3a4874507451fde26597848ea7063c0c58d98856754bc10440c585660312190c22504460c822b9c39d0ea6093208dc7f70ff502ee08d81212faa02ec1ac857320160ae4b89c6d726a115ce08d81210ae502eebea8445023602ec09097d12eb60ae4b89900aafab111405d811b02420fe422e84812ec20d5abe8c4452eb603aabe7c2b92f9b1b5c3e996928ae7219422296d5118e15cc07542b9819a033c71540c181820ae2be2c6d7090a1f24be957bd8bd61af2bd8c43308e10bfe929896b04120bfc0c3825307955a7e3dc969eaf1b250cb8ec93103a95a7e068969eadd71184bc64c1997da2fc40164753873a1d4c1d04b598ebe1e12404c4610799126e04081b685930d8cb75423f8dba198cbde4191873e1d3cb8e4101aa5e04aa05dc19101761114432811b02424b4446288c70f6a1b5c07588df1c362cec59b8e2b1012033c805900d06b2209c0808c18832302ec730880919d6048408d8df5019a10d45af8b5b088a219446288c70dae5d740758935201626441ac88272f6204063e187cd110222c205dc11b10de02ec222886502424b4446288c70f6a1afc36b88df1c7238ac2d480cf08ba4124afe847d0f5220640ae83570fbe5efc11f8939073e245c1b1812d026203e40438d4714460a8a05dc11b1bea21bc73d80cd08762d745ac844510ca0dbc96888c5118e39cc3da86bf0dae5b147368933127216a448b8965138228c42ac81310aae0b2c16486ab0176017401a849b082e08a41d1839f02ba0d8c72a82351292242c46d81010322053a46fc43b019a0aac46f97c3ac360b2abe0c79905455ec6b838e5507ba11b2bcbd023230e4d2417a9054aeeb01e40d8574d85560b12ba4c67d24ad5d1e0ae974cae77508c2ba971580a24d22b57c8d50fe61fe4b8d56058d321e6c45c5567a68200449a4532f8a96535a935c6d30ae944262d78130a08f1f9cae149e188aa25acbcb830492a70eac4c048df88765b14b81486f88ba5d823e2c8df01291e4e22e847c8efb094c14e43658f3a20d211bc7e50f89046e968886f0f961f6c43282370236100411c95670746089c1b383652f9605f439580470f260a8c3be88b090df219411b811b0886232c36a84010472110cab383a32e4a0d94177804d02f91ff693b846e871b1784172c6dd208d0b5e3f997c4846f5ec44048bc1178a046c1ff823910ca415c93d95672e760e8c7788ee306ce05740bc85a90d96033c77497bf12722704b6a87b50fb61f2c2ab872b097a12643c98edb01521a64266853082375ec4090811b046e0b943ea87dd05c60d6cbba82d7071a119c93542d782365ec411b82e50fba0b74201886508860e941b28dcf086a1ff44c8893525a20b5a3fec1212f6208dc08d82e50faa0d6c3ee82e32eea49b41eb84031b9e11b44a9970e85cb110cb5742d58d920b5216bc43510de1b24b81426ba68200449974237adaa1f7443291090fb6046c221836f25a22c4c11b82d704d6378a16bc425044a25fcb4a426b88865f3c17397cd21f908de15d82d705ca5f3c86a90fd0e7e010c11b894f143a213c42a88390bea442c452910284874f6c2cd41a18342085208dd7b104861ff408d826b1e5a49b46e78dc70896219493d843508da49dcb7f486f886a5c0c100969102ca3482135c26b13c2373a135c865055a110c1b1845f073e581416e904e8237090c3fe84672e7a2194b9d97b110122f045e282ad088621bc46297c10f960b8c2159715023609aa3fec2432f62048482b835a88f71b2421a82d582ca0802135c0c50ffa00b4135832884875ec422197d108f643ec794880916265f0c93e836310ca5d24ba3839f07420b544408243209e4ac41e742d5888610b416a839eafa75ad407787752dc15f46bd890fb08c65f0e6e7880913c15ec61fe97c28717110c1c597b0af9f12f43d8805105cd5f361ca8393221217ec83657cb803200ac0be57c988b611fabe3c8d511a61fcc44057c58ff2217a437c44310de1f6c46257c3816a110c23f84232f83110c43296d505ba0e7abdfc0cf03fd1fae3f588b690b717a443f885b2e3d4eaeac193aaaf7b178482357bba1f20ec488f57b98d121962bdbc4dd1fa15ed624c9214af675d846f457b185aa10b2bd7c55b00f24962bd6d34704255eae359859aaf5314dc2cd57a780e606c2bd2c4cb0b255e8e02280ac88f7110c23d8dceaf43164489f579f8026047ab4ad6a92d2a2352bcec9751265066e2ad819b24b15e6e0e28fecaf33221c1e657978fc22352bcac073036d5e4e03f93a2a76b01d49da579182ba0e92bc7c8872d6949be331926eaf1b22340d783ceaf17062c1dd56df8fda5b7abc3c1870ab55e169ef8654af07112c1ee846e93c333241ee8dc692a7119c4f0855b24b206dc18b8952944711a4511576986ca0e7ab53c0ef24b21f840788304a6a31114ac250578faa5b523e0d0290246415a3ded40f03f91bfe3e086ff0f791f163e294cea20f21ac0bc83a290134a5c4044f098d325d4a404cd871011066e0cd934690131114432840302425b5446386b50dae5a9c9a883592bfa05c40ba9769221a202440c88b9220a1a6434485dd1e1220548804809a21a100c43284452daa231c36b95fd02ea048446a88cf220e108c442839f1e122024406910522025ca42ee576981de11a492c87a924fa4d1c38a87deabfb0e8c1d0874f0846)) (q (ReplayFast.packedGroup 6 0xae41818e1b06e638acb4889352ec2264423197fd2ebd0dcebad841b2ec10c0e220834d27dd0ae607a8df50552351c07c8e3905721b5c59b8b3b02420c0c1ac903f2ace0dca15cc0bb1c0610e415c8e2b090b5a442d484748607117422080bb1c061b5c24288c70fb20c0c4a089352fda38c442e96ae86075bb471a960f2d5d03d615480bb01ea0c0c7308d591c8e113c2bb97610876106c231975b1caa39b41ec96ce8aef03340908359201603ac36b8b5f16b65aa4183841b11aa234c3f993b90aaf1f641dac86111850c0e15480f506060aac05d843b0aae15dc74983b5126654721dac45501f202ec1da89e108c63a1a2bbc45501f2033421d82ab0efa5a9c3f089411322083c34e86a911aa570423189332fea0ed42368eb68aaf0aac05d8d671afe5cbcb5389912d8e5bbc6b9430382420d641814373ad520c1c20d88d511a61fcc2c5944527710c1e36b8485118e1f243ec946c8607048479582ab017603348059567207e03e46b38d7f2e5e60144c896c72fea0dca07ac86f01e9037e22b80de81eb033421d8441055202ec07a8d671d5e391c07c82ab08ba2784c0389612b1103d607a82f787ae566207ac2f71cf62d7c5ad82a91ab2033421d844108ba03d420984531caa6024165896711e65cdc24287d92f8d03d65af8b5b1ab2033421d88d511a61f843fc87f310e6061435f86d70daa57047368e73126624e449b87b90b5205b4b4f89d512ca270447889730ab20b2c40b855701ea1a9c3558417071217d4a2b83270c6e39da17bc2a90882117446a88d30fc21fe43f982f70efa11545738aeb1b3a061435f86d7146216a46c742f781f25cb45738aeb030a1b5c36a8d8f0f72237a154d80b0606369c6fa82a905ee031cbe742f79c36113405d8e0308720bdc23683d72ffa0f7c66c879d2c5638c40b697ed0d9224e449b8917139e068c2308b371676084c078812b025a16743f5865d0d321a24711888b1c690bde05d8e0308722cdc59d8121132224d4b4897ed2eba38ac71887d303ee411a154c303301602ec70182a92f1e5ff2154d80b060637d409083592d8a386c22680bb1c0610e459b8b3b1b4e07dcbaf898f132224d44b896912fda5d747158e310a6e1af42f285e708d20aa406385771c1e288c1b082f727065d540898119268e05cc04f84b10c4a0164425830685ef3d048c382f713020bd43fc87f320aa5c6c2c594448aef11a40fb85370d7a179c0d182132f5a12c494185770f921f642c5888111ad0aa618181f71bea602c70d8e39089a5d7c4c780bb1c0610e44c889352d2238acbf68e3108d25d7429b86bd0bce17944ca891702420d64b628b371676369c0fe820302ba1a8c8b38e0f06da0d844c082a9144610b481193832eaa03c49a3812d0962167431288c10ae9408e8119797013e013c14e516788c20fcc0d1902304265eb4078804f00a204b48b391a30b5e2692b62ce1b089a02ec701843919b20f7c0b1975f20da26440bf89350daa5a440fe8e2b018e07dc29b96772696182c71a8577220616dc3348e22ad271b5c3e985372e7558ae43197f8911713c42f085fe8fd722e445b886110ae222cae987eaaa3b10ec05d96912d8a5d747518ea90fa651ae43188c2a08f16ec29b96930aea1af425884af0bca4d248234303ad560c0a3bec2ab2d4e5472181d80b02420d6405d80cd0efa36f47498eaf1c8e1134155830307ae4e0cb1596c701e2263c4ca896b122e5df418243038176391c74980ef0fc25d0c155844d019a10ec05d8303060a5b14bae896d1d52258c43182cb0f6a230a3bec0cd301604841ac877d1b623984c06938328d65c1c1f997f319d551ae066843b28d6603ac06ce61301a43eac07c46d301b0f64bc78e54afe7402c0b197f2ad4f033449a98050d4657023bed80b2d4d0c0e15580cd087624cc49c896b122e2594096812b058a0b2c403808704521df41814373819a10ecae081fd0d460dcab53d6a7089a1144bc78eb6ad4f03bc3f082ab019a5a9cae086a3300a25b4ba18304ad4f0aac234893312d65a9aa35c991126a07f40b1840b19d50dce1bd837328d60b12bfac4372fe9602eb55980b0882116c2408121080e0d5aaeed5892c365772c05c45b088211fac04c7b50f72121473658078f6a1ee42428ea2b00b10ec49a8963123607f4c01c37505896006349861e9ae7359c1ec8d72afff56e4776571dae3a24dabfece0f07b2386abfdc36926895fe634988b8afef0c5c1ac431b88965b1a060c31b01815fcebf9906c87db0fb405a57f5926624e44c089652fe909460248250afeb105c1b882c4afe701349a448eb82be05a44755579910e55e2bf8c369085921663a4824e870f0dac42c932c860f08a41c34303860e104c18157ef911a06ac9eb94bf2f71278e0d5937e9327278c4c9846c90cf219c45c57ed88721b240b68200afd724d44c897e9889611bab74c4532dd15f9e34988b2afcb24d4100556b832a1b741dd956b04195f8e9408388afc3009400b80e681774a5c05d485582ca3d7a428c4452b211c0642a870110a15f7e21982c6afbb10cc16557db8f56166abecc8652c095f5e008817c8ae74ac42b957d58742014c1cf57d18036004407457a983222312bc2c44510e21b5446556c3808a5a2a4edc93d13b5090e1218328aa5f0474b6185370ffe4fcc2cb97a90b6e24b26ccc44b08d9) (q (ReplayFast.packedGroup 6 0x88417457fd8d3214cabfdc1d12a490b260fb82c8ad9b10ecb6657f9818e5fd621a820285d3089417457f389ba3f4abf3c6c30d823b7abf1c6c30d8239a2711c4930ef6388c26a57d380c6515abe7d2bb096a23843a883a2af8f1d1c9e9423d847a01541d14ee7af8e343c3338ee6af8f19b432f8d108aeb1b5c2ba57c58f9a1f4c25e46ef8442088c15143ff87fe05e437757c1af8230babb9c2212ee55f06b6b8c34af675ba45dd57ad9af25e7eb6b8d3eaf2f0384016578b86c6118c1e55789889e11c2009c0130022047abc0c5a71da95df64e685fcaee7088c14e5771926a5b5abafc74d09695bee3a696fa912322441b5575d824a049c7ab575780ee01240575741927e0832167c6db059e0832b9fc6d90dd1599e0359666ae77135438d85ecae6f397cb748e4aae3349f4b8c842cae5f472481382c322d95cb636d844f0dd65c0e49f820eabcb1154af256ff8eca24a2ae2c6db089e571231bc6d90c6d5be600d96f8ad975b2c22395a72d524ee439588d3132a215c21196df8d622122b65c7cb09055b16bf695dda75a5ba2104c45504114b8629b80e30b7a4b8293bd6d724ee5ec21b6c46906d951ae36a946a993b5aa464e87c909053b3e23096b89b7b04349c14c9d860e1aa420d88d298e3035c3dc95dc988731c46218dbc868b11741a24c4398e2310c1dc845d1b0e234c19396d910e63b3c69a8dc72ad6379a1a2c43f0689310e07a8c4298e3563c82487f90fe64a5c07a8ca518c631c422e88d314d629a499a843918aa0aac22081850dae1b5464b8c9d01ae1ee4be19540ad5f101cacc43b988b65ae2104d25312ea260410482f50771069e0d3826707a15a9e3a1874b11613b3e6de8cc907b6371a3a9c7531d9d4dbe01b936ead3f01c4bcf80acaa630fd413194352a61599601a857682af055c216402380465992695c0232ee91d4e3a98d2aad2f371c6de83d91b9d58562009780ac1f0aac48e43c588d25e3c19381b682af0f140ab4fe1901e3f823e3c44b0f8d3e068058f81024640faadfc1dd0ab5008e011801d023d4c16938930487ab089c014801f03660f52ad3c7db2b432184462558b91a6106c463436d83ee49f4be2415782ae211c1b6409f813e0904151556b86c2114cab555678daa187aa8ec19d2ff54df622d855aa67b05948415167ab4e11fa882c88d036511f6220845708f9408e1b084849d27110446f4e2390fe388a723c87f0bd2194a711c8890f9d06869a381a10059378e0b395be9b630aac21b891a9ae70d841ed978a9acf0f6c1c442c792c6246c1bb82c681eb4a5c07a4995888e58524c9c3d92df920be92a97e88ddf1a44377423b888e10b207ac82f1bc608ec6e78db1089a02ec6de843901ea111cb4b96ff126624d492989912e7e11b494883d91b8d20be11d96b510e611a46f18dcf1b62113405d8dbd08725e3c4178dc6847703d4223823a905f5e1c3e347d183be156a3e3c3d9132509ae880858b270508ee11d80f522ce1f1cb4b80bb1c8e359c07c903f0242408c13547c78476459c74980f52d2e1f1c46f8e231b0e35cc4ca47c7aec2118c212935f0fda56e43ce96a910fa20bcb6f91050f8e1f44b65932721fa4cf426a90e921fe01bca2b51679d2610d411d80f5017607dc234927d2a3a4df45c28e4720463a8c2269691127224d448b899108da0f5cb5596b51d5e16a4098978f10fa5a540438a2322cd4df6bc7937d2d562652152c40b0f3a0a92749cde30176398474984392a3a3b8cb48893324a6562c6bf95672dda5ffaac5cde32a3a02ec749846908723b8cb488939122e033cba096a32d563bc2445c16302f641b2242c439111508ee11d80f50686378c05d951d2b16359c7238e931d5e408c75180f9086a1212ac5d51d1b0e378c11d80f5068610e4ab389951ae6237c7114d73ae5e10e405d8939126a245c4c8846d07b235cc72a97891d8d222e44597ecaacf39847788d7f1dc603e40678484aa8703e478c546d804a007c08f423b88d207dc93e80f50686378c05d946d170a391c7498eaf089a10d4bc78a232d2e408c75196910b5224e449a8917132204c4236808707ae03bcb5a87f3277208ecbe0546d81ea0d0ca36978f2a3a26549bed7070872237c7118939126a245c4c8846d07b23b1c067937caa3b5a5c07a528388d207dc93e9283119151b607a8de308720d0c77896971dc6033cb488939122e4df6ba196a2902f221440b5337a75a55326f1d29708ba03d421f80bb2d2e378c99a8dbd1bba5d5c21c86cb019e080c49c89172d465eca99ac43f2669378e07a80bb26fa1b5499b8de31b7a36c4bf6893312ea5e3c6e3845106c25ad4439845d064e5ab46f38cc9031e4dfe1ed83baa6fb10fc22e81f724fa5684941c7cb2fa54a062289542a30f4a04aa6516784760a7282ac89726fd0dae1b583cca08f143c0565023819e3a8a739c4472d2d388e21c97ed2e0509ae135900a93c310d4bb949959da60f64bb84973a4ee5fb24b0c3df0ffa553214fc22104460a7a478c58b042511f61f8847c91bf1b54ac5488b82da5f8a40bc67d26f903d694b80f48fd71f4c461477d90c65d22355c18d03a91aa62ab93b88aef13a43b5924c8aaf1b5c2ab4251853e0944152431790c65f9a181c69303dd0ae6077831727050aa6075900a829f057c0a740f581760aa407a8da71c06351c6fa843908aa) (ReplayFast.packedGroup 6 0x22349da8797125a368c6d491950e8e1d0c3ca87491146226c45080b306b60d74a3b81bd048600bc0228579129a1efc8f5494d8b5e168461f47bfa1ba48dc862963f23311c2e38588a10f2a1d0c3cc91951b52375c913922b102646f47cf8f5a8e17228444d88a30e5a1e5c3a487430e8e1e648ca8da91b46375c3ca8f5909b23e744a68a0b129e287438587bf1f3f05148a047bf91421d243ca87430f3246546d48dd71b46226c451872d0f2e1d1c7ac84d91f3a2534505894f143a3d6c385d1c9239a37448b684d906fa470c380884f09321c2c3df82bb0586409c0a0c14126013e76450889b11461cb43a487950e861d1c3cc91951b52375c7ac8da31f3a45b40218dd129aa47327cecdd70e861d244508f9d028a04fc86e9235046640c27cec7950f3246547add5a706b93d668ec921522e6483c909880510260df490891b52406161c0a291f906b60d747ce82bb2de5375e6d18da9232a1e643a387430f2a1d2438b87151146226c4508dd71eb23d6c7e3921522e6483c9098805102600d490891b5240653542c3894923f249747ce96cb06a93e7617983112a4246327adc8a111461e5c3a187471b52368c6eb8f590f321d24396889b1f3a3d6cc0c8f9f09e2204c7f64f9f9fba4374aab837d09be535490f8949129e24b492e8a1d218a213c0e287072a4a52bc1d493db23313e768c08fe9247a00d426f9227125a43340e2952507520ebc9ed919c9eb7228445187430e8e36a46d18dd71eb246543cc87490e5a226c7cf8feb1f3a0df402182351f5e25344a78a0b143a1c0442784990e161efc15d82c329863d6a7cfc8a111461e5c3a187471b52368c6eb8f59232a1e643a4872d1136137c01b8f9f22f648a41be94d5237a25344a78a0b143a1c0442784990e161efc15d82c3298640b27cfc03709be24b42c391831f3e201491f92432a4a0ea46ef4f9fa19e49040e2952507520ebc9ed919e9eb347c48ec91f51f72201440984df23e647ac2c391e49baf368c6d491950f321d1c3a187950e921e5c39688a31136375c7cf8f5909da136c7de8fa11f563efa7d0d0dd1f423e8a7decff71fc63f5c40285871fe53eae02185f51f330df4c1594d49eb3226c451872d0f2e1d243ca87470f3246546d48da30e86375c7cf8fcf1f663e647e6881306fa3eac7e28f591b77253c50e87010cc22214b6a8dba9eb308cc1188f590576530a7cfc4fb09d213d47de8fcb1f3e475c8f0880523aa161c8ef4f9f83a23e7a7e5d21d23fe4824402858724353ef686e917922e220142c391769f3f00d41be82352a4a25244a789510752497450e8901109e1c1c890892d27b63e7ca578061011e097409082f306b642ca7cfd193231620142c391909baf375c27484f523fa47748ba9217125a074401a90bf2a4a0ea41d793db231d375e7de8ff11f3e3f2c2fa837d00861c046e9d321046937468d891a3235246b46e8880509b646bc2c391a49ba346c48d68813234d090e15687990e861d24b3e858704860bba6e5d29706a9368e8ca87990f2e372c6d487990e8e1d0c3cb889b114251acad385571186374c6d18dd10da21ee46eb88d92431422eb9a924aa057197cb5f4da98f321d1c3a187950f2e226c4508da89bbf48ac49693db21a20ebc8d04da9adaa51acad3855711861b446ec8dbf1bca36a46ef8de90cd605b406b849921164cac815497392e611b28cac7431136609a7e0d18f09b646527dfcfc11f6e3ef4c1888050b0e3efa7d0cf9b100a161c7d058319f66136c7da5183a302461440291829f373e6426d8f9a8d6f1adc359861eac6b5f2405a843f06ad49169228c910b3e3262922c5ad0b4e3bda90cd21924894c0600d9634894b4c042524c8b8b5616c464551efa1ba48ec1be91eeb05f4d9444693daa85b17d4a1657d7803a5f5ac16c1bd016660b40e884f523c160b67e78fc109b607247ed892d1ef548fe26f81c5245624b48685219a47e17d490c582ba6421c02c14d17f09b645e2121c41f08361e643cb85810b12090c194888d26c9609e22088c4a4af062c22982ce8cf31b3433c9256b04b4eb41065823aa9a4eb4b5d45bf8b7e1bd2aacc36307d25562c04c86530111aa6a3596b50f921aa2c10c6a10dd9607e3e9946aaf7f1f6443688caad9f10e410056c38d965efa784c40b1e114c6e1f5931aabeb00d4afa55a7888e569aa8ec3f32a395ade09f96c2acdf00fcb3755d7887e5ada08ac4392bad031608a80c4aaaf00d486e495580de25520b0c48902c10c861909556a82b01a4a0a410380f2040a93ac48924e9596e21d96ceab371c6cb2d4ae18102566a539cae10cce29ca687cd0f1dae19b46854d0f8ce219ac687581d911a194ac0dc6472fe5606691b921309e23faab0ec43b04054f560d593d4a75705e4435961d27555cce0bc886b2e66441ab0ec4952c39605ec098bd90cbe2f52c0ac6990d121352883c403220d604e332866b17fd46eeb6b8e069f5b46cc7d684df237560463a884bcabcb03e4af25805889e5aea97fc44f25fd501607c9404afe7020426a401b8036004407256fbae821baaaa5c5712df54eae22182e92a960e8412298049bc337846e9865f1ba9378633586651bc10ac639582b127553f9e7e397f31fcd603e38884d4b01b1adc3598622b01710ec1005809888a232ac03c42308360e7ac02c3670fcd5ffe0aa817c85d3))))) (q (q (q (ReplayFast.packedGroup 6 0x161c7ad47c1a9c2000c3e0829b20521f0400182950fae00ec87347d78282135c3e0804b27a6226c3cc87d722c617bc7cc47d780060a5487347c19f2e22848a884e9227d1c1e38388528af74bac9d3400391421e64001857b00aa012c44d88a300ae0144008876f09ae377ca6987c11f62470427491ce8f8305043b787a311421e643df88a3125a16243eb81f10b921f0460f4ddf8f7e0e8c26b8ddd097e24b426a81f1111a32f465f91ef1bbe13ec7fb837d1f4537766ee8e232456139491c4e2389d213ec9124ddd9fda3f942708fda8f7f1efc7f681cf1edd1efe0e881cb213115ee00184d70f32228c44d88a10f7e1f3c02380491b765104c17888d09ae36ec49683a30c4a15ec6ee8e831c4645e2741c4d709da490c84c91851bbe0df42fd8e829bbb47bcb9c8db29b7715ec912920109da48aa3dfc1410ede135c3d188a110561efcc178ddc8f7f000c3df81410ede135c3d1882b009222840178dbb1bb9388e3129215243a42341be85f91b7137768e791c109b646e26ddc1410ede1e8c4158799113624b42e480b3037a47448c4916f2c7e42d23dfc1410ede135c3d1882b114236ea001c1410ede135c3d188a100061efc3e7882b1b771f5c8dc8afd89ea473a3ebc1410ede1e8c4158fb08f9f1f3c7e78fed09da3f923e7c7cf09f613d490547cfa42a13c491c47bf91421dbc44d81410f32000c3df84d70f464f4c25c86d30f9e3fb4921922b298224b48d090d1038a0ebc57e87d70b3a508c8e78dbb230a00d4a924afd904e473a3e7c4d7028222843b7879900061efc3e784fb03a21f5e3eb814109721dbc3d185bb23891f5e0a093d309721b4c3b787a30f32228c44d94d3104e489491d9423125a53046dd97392aae549486e47cf82824f4c25c86d30ede1e8c3cc889b1fee3f6ca60892d1f4e3dec0e4806b075e3ec4a6994cd1042508c7fa8dbb0eca3e8c1be83e125aa4f223dfc4d70f4608c425c87bf09c213a47f294d31f611efe7f684e50b7648e2118c2311fda137c90a423189b613a47e740039142000c118915109b644ba2bdc57b242a136491c457b897e13846ee4231800605043b788a10f7e480491584ed1bba090c8e0400382821dbc26b87a30f32228c9e984b90da6000c1188afd0ba61f3c2bd80772846209c7118025016a3e7a3e7c7d725c115ee44d923102821dbc3d184b915fa174c9e984910f3254a47ac837d0e7e40bc01d86d30bde53544a78a1d10a620dc7d091070162007c99387cf0a7215ea7d0caf91b3e1f3c161922e95fb05049e98799113651dca26947301665d148cb9059246240bc02d8073037a430c1d78afd2a523e8257ec799075e087c8178141113606f49188afd049e3e867ac803b2a492bf60de85ef06de110c0bc955921262bf40a6937a8463000c26b814109724f4c3b787a3114653842b882311eb254a442c8dbb01c620c40599745275508c626b8003028212e42b8879911363e8415d80e328ee5134a3980b3232e48c49178073037a1cdc1be90c304620ebc96c4fa189ae000c980814109721e64451813f01ba02d489f8f9f828212e49e986d30922226c4508077288202c4446974902e65ccc7cecafb15fe0f6457c4f599e7a59ec8bf400380063d6427094e122953d6645091508007135c0a084b927a61b4c3b787a31142000c7ac8f9d104e508a7cec8a10006473a7acc243239d000e26b84e11eb2000a7adc6d3260a533c21288d49eb3050425c876f0f4601cca3985d32295000e3cc88a30ede3d6486581c90c62000c1d493b52e71000e44d88a302823d6c865923b0f3201b47a783e112fa25ec95c925d124a279c0cc919b00065294a6a90dc9eb70dbc12791ee9eb3050425c876f0b761e8a6d1c28f1b45375e01a80929b770b6ca474da9838e18c43394da385b65c3261fc4512c1d253631588128487149c12148138ed64c8a3ccc8a3223d090e14d94908283228c3a38da30486253461f814123d2136c8f04141987e25346dd81410486375c6d18da9232a1e643a387951146204c7ac91e309b6475a61fc89b0e5a1e5c3a487950e8e1e648ca8dd7028236ec4a68da90ede228c6d18243187e204c7ad95a706ba05148914f5b89b644ec4098fab21ba3d660a28f5a987f60a47ac8ddd028a0d6c1ae982d05e60aec7ce84db187d3e76900921d06fa08c44a4894f24ba4a9ca9083e11ba2464a7acc4ed09c248026eed20b09b648926ddc1410486375c6d191950f321d1c3a187950e921e5c39688a311361dbc6dd91dd22ea485c1be87bf23fa1384903814501660d6c1ae81bd05e60aec1188949129e4974953952107c23f046e8c3a9276936ee1218da30e861d24451889b09b625346dd41418486368c3a387430e92228c44d894d028244a426d8dbba3ce45f47d5922c828325341218da30e8e1d24451889b028260a489784db23d230fe7d59230828325341218dd71b4636a43cc87470e861d243cb872d1146226c45088131ba230fc8d99169236e0df46dd9169046608c481282bb028130fe26d916b1f5646fa4a6cdd70f7f2214a20470ba3c248748bc90c1232607241d7837d07c115e64298707295d090e6d4874311421c2c12185792392204c8e74579a392470c2c391cf100a472a121c8a10e861d1c3cc8da91bae368c1218145027e1bec2bc8f9f0b5616846ee42438ede1e646eb870b2882) (ReplayFast.packedGroup 6 0x3e5c00188a7115a45948b1911f0e7a20e4812881f12be02bc058936d22be456c09d81bd2162414c03283b30c6a002a812d11f052a0a2487390f92f76010c9d3925f29a93f460b290769ba7374c24984911fa1408627b97b69fa33f447e184e11f893f4627684db1fa1374e27a8dd2957f2d2c55f96e9064e2d5a2e0c79b0b825c1280fc493092e588a802c0a50a593fc62e18ff09fef033ca9a4ff5892612443d080a90a61029e2498491014d3fc624984951fe13fce49b89cf0bfd3fc608685949fdb29ac05d8b8494c33fb45ff8c170cda16c45308aa49fdb197c3338c0b154216c4530c0a514c13fae3f685929fd312448974dd38926124427d84e923ed0f069ae84ef25e90ef61e083bc8e331c4438c87de8f771cfc0218dd30f7536e66dc816519792c6658c85a511b2373258ccb1516325b2a7f1c07514513f6e091808e9f9f017409384fd01253ef602f8fbc9f9b497497e945327913f2e4088dd89f83018c01a93149f7f1cd43c34fbd806a071404a4fb98172048c9f54fb18bf63af41bf928c92fb21c4aac46338e7225f2317c62f214a18cc89e462f8c6218bc8574fa79f4e41c42fa907e9f4f17e42fb912a9f4705349814fa18d261892799c8631e651bd636686f4933f13644cf932e9f3f14843a387609f33010c25148478da2211a4f4c77b13d13dee0f480b09edf01ccb264f5b80c21dba509d38114264bb27acc50f028a5d5a4e4c069024a27227aac069281125f601e897c93bf07244ef4f51875218acb394f4f93fe4bf42624f43a50e1b9a262c75d09893cfe03180330396025279ec99f1d793c9602994d89e3f14940f28f17828a02ca40fc76d103d257e41287a284c3257c1304645a7b619149b24f1180be07144bd4e87806e2772741d3e50129388e02994f69bbf28043c548dd91ba27f20c4c1890abd3776a639406872301840918390809f013c16d8dbb826a4cfa1f2c3e506b1307e3978a3296c7015cb014afd806204a4049497d8aa212824bdc4f729f5252e9c287be91131cbcaf7487f8e621e1243dc8890ca5214e0e78672908f110446347d780ea012413d80ae8f9f1bc4a7447c182fa567c0c147bf8e6613749a747bb8bea1cf4429424b8e920a3c16e824a8f33201c3d382c30f751dbe3af94208e174d942c092cc8413113c218836108da08244c746b982ca5c7416a440f889a11c420783048cf3113c36d91368c97111436895848c53117446944bb8316451c1ed978c894b14dc961423d8e821292035c073008e18a2001c00300d608f414490f8847b228411e806b000612ec3258283234213d47d3464b800608f403588a109762bf47cb4539a572535225dd193050646e2118c94b29a901ae11e912f1142226c3cc8003047a228c035823109ae136c25d892d227d12ee450889b0f32000c11e88a300d608c427a853909760a547cb45399142226c3cc8003047a228c035823109ea3fdc14d91d08977228444d8799000608f4451806b046217d427a84bb06fa14e47bd829b216912ee0018fa3053645ba118c4d70ede48549219239097608c47f6922b006e48fc49690d1075e2bf4a92963d230912ee14d91ce80d7135c2ce87cf1b760a5414d8289288224b431584bb239e13b490e91790e1643044bd83af00d6072449293af2a4912ee8c984ed234108f6001879d0f32228c44d88a10d7212ec11e91a10506473a11ec7d709ae138427d86790f821efc496864b039208f23dfc29504fa3e9a33ccddd0512465a11ec23d05123cfcb3d423d89f6135c7d38fa326ca53041be823d00aa1efc7b781f10cf24cca3ebd19b0506471225dc6b90976452a29cc1c90af112ee45091510976138489f44bb8d72000c44d88a10f8214e425d8f4f1ea23cf427d82951e2112ee450889b0d721f0429c84d7125a192c3cc967b0fae3fb48c281c529e217bc2bc837f097642623ebc8a111361ae43e0853909ae24b4325879903921f5c27d90dd29e217bc2bc837f0976425a3ebd67b1142226c35c87c10a72135c496864b0f323e8ca7885ef0af20dfc7b784bb8c1e12ea2bcc3af07c225ec2bc925d13e91f06921923b1eaa13ecb3d8ff68a731e6445086b909ae24b432583af02820df439f8539084259ec5b193d30bde15e41f081c92f3515e64be897b143649742bc464ba196434479284fb2cf63dea29cc76f1136228c0a084d7000608a43cc87c10a720ebc3254539892208f41d1839f27a612e4307842b108e1b4c39585390d79192e3cc84d702822284325944116c6237c9e947bf8f7e07c467e85ab19f5192e3cc837d0d721244001879d09ae050444d876f114221fc446864b0e563a243eb967b16c64f4c25c887b0a724d2a5b1c02f00aa1efca9247d78d6a3d3c37985ab1d0d1f06114892d044e007c00b84d527a612e4446967708423d54792839f06fa0ebc5b146b9983e1f0426b892d00061e64451889b0ede22843eb8f551e4a3d440e486b929823cfc6ef8f1105363ca26efc3af006254947a1963d1e791ae67a88f2503923d5435a86b9047a015402581f11e3e188cb2947d789ae1f042c4876f0fae00442c384d50c96160435e96870daa239a60fd4e10006307c81082832051307ea7088a120661e6426b87c1125a40140e48f17113640d41d787d7005e015ca92901e8faf050444d876f27a612e4aff85650aba4d2cba492df003e)) (q (ReplayFast.packedGroup 6 0x5f424c8ffe970b111c3ea88c496bf2d7c1fc8bc513a62aac1eb88651f5a425a5afc3f9178a2bac0f08435003200ac013802117d6209460c86cb18392bae5758bea904b174c36b882493a72fac01580210032009c5d18b851fda111482b92d12eb62cec60286c918325b5c4e98b5e97472e8c0018bdd1fea2c4a5d1cba310c630143448c110bc21974425836f03c23eb48468601afda274c3004ba397d610e40f0836f1f5a4234100893513220fe45e28aeb205e0f5c1ec8b1317461e7444388b0a05f0fe42368bc496bf2fac0f08495092240bc5ee80030cba1a2460885e10bfe12645f887d30ba615d2575c44d089e2d7c3f78aeaa1271264891508d8922125c36586c917e23014349929e9feb1a647fa4beb805600645f5908d1f5a100c968817c97d7424c7d68beb1b0e2e8a7d6c02b0032124424b818302f6218c36a980097d70fe45e280f514d6424c5f5844b086a07849a886bf183b503c1004beb983a1c8c38a84930056008400c8491004e0f741ec8b1315562e14051886502f25b549a88f090dae2f745f58c190fbe16841a08faca1270fe45e290931b0e2e8c58983d9170a219422296d526a20e8c36b82392bf9425e1ee83df17462e141b19034a1270784837508d83c200ac0108b1308160fd45558ba3211a2294b5a8aeb0362062c82d508d83c2124c248800317ba1e84298829720d90fe6846909307f2310a849c0b5069a2c4a846c407162541663ea96dc87f32c4c1fc836f1fd93f6622d8850890f0d449f741e183c22aac24381631709121e0f0815d090e3f621fcc34b07f202d20d2c469034940d64329033888a0e82787c36308c65b02243c491092e21c436a8626814f176405341e1a0b2121c819869917ba1a240f0815d092612440f5903522423e14275912711423c3a81ad0330d322f743498c050bf640d4432964883c307848195035892612447c9903522750786849836f03c21c5400c84910d121a6434988ab081630445ee8c05211a093c2fd838321b1424e2018b84a11b124c24890ad225644ec26e863522a622848b05059a0661a4c602816d1fd940d626f912aa067000c5ee815d0f7630140b68b8508063fb4818c0a503e940a636a8620a04f0d8c1f38457079540963cd88348017124c89f800b09ba455a7f3c40104720e8a7eed6d7250a1bb27eccc0502ca2aaa7ebd151225e17dc8414fd38926008424a80270b3a3f1e94b930a94c3000c7e3849309221ba4375859d0a5a605c24984910b3a40a45304fc797b2605cb9f4faf830e49222e0c6bf01ce2f142e08bcb0dae1b545d98bb90b4a3ebc8198d870db217845c886e713d6494c4ea96e915a211a4b5a88732f0e18ea7d7c0e7178a1b545dc865f2065170600185c11759209624a84912b65039e0018faf2d7a2f3c7d78003074e295c00c80270a82033c0738f1310493ebe36885be9f570a541274b2f892a125c5974fa58b161bea597c1f70d792096368927085d719943388aa480072cbc17580031f4a3eac249882509e644d27d5c49109b6139c8934fa58e3a1c5424882431f4a136c87e4fa5892643fa597c2eb165e124c26d84ed22612cbe249849105d6448c270912085d70bac0018b2f0536440a7cdc75911110bae26b871d0e2a0064175824f049a2cbc82b87a2965f12448928b2f09ba4532597c49322650bae24991330032008426b8003015e12441758f9b028a471c26e91b485d7006401084d7000602bc38e8715092a12443d18fab1f4a135c38a871d0f4600640108003015e1244b1b814512be174c1759027236a2cbc8e44fab89ae1c5438e87a30032008400180af1f5658dc0a2895f2e5d3eae001849509223e967d281391042165a7d2d1c309b246d2597c551165d3e6e7cd920309ba48ca7cdc4e309b248327a2cb9111b22ea26e9c18b031e2b92001cfc7000613a47e94aa19d262a82412c49309224482001c0031ba620947cd882b1f5d20963dd84932aba125c82c8f45104a226c3294f45892612447ee84db09ce3f22412d55d0f7641640018dd30926124424b88250f3a5b54c138653204a228cc1896970cd62c223ddc8630f75374e6e98f44847b010c11e4f9b892612447f34f0f80560084b5a8d870375000e7e380032062557424984db09e63f5444d8863206a4162001d55d000618ac7e387bb20b12fae391871d0e2a00ac010801902fa060c20596d526a21b5c6c385dd0fbe55f49529574800740c40018f0f0f76407c5ff849917d62e6636b92708f77124424b95668007557424884970006559c82c4003892640c426d8fd70922125cab387150e3a135c249903109b613cc7ea87a30bea55746058c050ce22a8420593d51f6a2e640018bb91f5602d2001c49309b613cc7ea849111b20f640018fd910720ec43dd8fa504fa3e6a7d5c49309b613cc7ea8dd309ae1c74248963d1f563e6a82cd8131822198460250358926125c3295033a03e2efa818c4911f093f767e184f31fa93f4e248849309ea44827e3c4930922449489984df1f153d1624984911e8a3f1c7e984d91fb93d1624984911e8a139427891f89e8b124c248920309be487a787c49309223d14787502f892612443cd8699014a14c2816c6db08a65bea814c79b0a554096249849730393fa62329258890f028c589400b892644fc7f484d70e3a1c5424380210032137c26d914b22a2) (q (ReplayFast.packedGroup 6 0x40b2249c43b05a90f9e1f394ca881f0efc21642eba2ce02d211cc4412661047e27184fd1f85039eb7e9804814f15342a59016804f05947fd400b889e5ec2001c00b004e000a015c44d08e1009e3688b9280430594b614019887631c2005c0e70007029c0058469064e002cbc7800b08d2000c01580212e55002e001859b0056008400c82eb0016361c0d882390cb61b6c0138ab117522e2c60b866702c612ea013c65b004e2a4c46c8630804f196c36d8493092a009c4a0894524a624d44b7898f13d6047c2ca859301e2043c3f0811516d62d1446c840e8cb7166c5788a7715962b1456883db08622364bf48991126a0452318ca8d150e2a942e0c3d9086220bcb7444978d8a2baa248c3f52b61002e00182eb0056008400583d708020fac0d8823914f618c424892d12f962ee40b2905a89230084001802b036208e4318859b0922236460b92d10cce302c21a86b889230084001802b036242c2005c0030016108c96897cb206908e62498497110a196a005c327000600ac01081b31e1e0bac00c859b0e461c54249849525a24d44b6a88652f961b1436b87df0746002c11c85c30b2a03c42e08ab11536169424845c18b8218c458c90b08c63374c5ce818d1595170685390750382444a248cab1152629dc46c972c804f451c013844f17210bae010871d000600ac22e83270366361c94b92a50c52124c24882eb14ee2b9456586671ba63a4c56f97cb02ca417c832906120ba2284037945720cd0bae3148873252e361c22e8327000617041758453167517065528a8d2dd206544a188ef2c662a82175c6db0c5221cc22e8327004e250c4bc88ef10a20bac333818d0c7658cc34f98231d262de2175cb9d1ae62dfa08fc59d0b861b1437382eb0cce2f62013d1472d762e7200cc0030b821b6c7e98fc5003211748248d870c520c9c2c58873023e11540138a391496299c8a3818b0cce0b94929869f2c4d047e00c862910e64a5c22e83271b0e3f4c2e086db0006295c5408b571696494c333818d08a627ac373869f05c9009e7e986db01f21154107925313d6008401581b109263c64822903924e21afc3738631154a374c5ce40199fa600642e08003005600840138a511526361c94b81b11722047c5a8818b01f240e200cc0030b821b6c2cd87d1156200643628435178a302a3e8c8d90b821eee3628b988b831704568859b15e223640018a7700325f2c99e8ade8b83166c5788a3f0b62000c53b845d064e2b9436c86670d8a2bac4288ac480071f440018bf10b36170460b8be30db21b143dd8c0b0cbe2ae45e5843514c22cbc36b8bf9157e1b9c4f689352fda492cb488b8b02ba29c42019030957f2fe42d38ff114e129862cd8bf10b82305c3e887bb1816197c36286d900062f8c249849115e22984373859d200a3f4a530c59b0b822ae45e587d10f76302c5f88c1713d627b492989352dd24924bf68ba9030e30445c545c19572170252bc45d1b0e4a5c55f45c18fa21eec00185c117aa3fd458445c18fa21eec362800317e212442e08bd9302e2eb436c88d914c248544f689352fda492c56a8b6e8b832fc47fa8b0f0fa2295c2e08b2f26a22b445b596c51b0e2e4252bc65f14ad2b562fd88652485295e3e888d922a11f4652b87d11b7a1a643498bf11572002e2cd802b004212446c381bb15aa2ffc2d5800b1e8a23645688bbf17722f3c5d94bff805600840dd8491182e302c5788bf917522f3e0ca84992145002e248800b225d2b563628be315aa2f3c5d685a511b22e6621a8678972749c421384212c26234a55cc45d2db1295e34987d11b7a1a645f88a570dae4d4455c85ab17b22b545ea8b6f1b0e5b145c94ab98b36305c6058af117165b146c38ba894af1a4c36287d10cba2fc424984950b7a164c2ca87ff01e2295c36c86e713d627b4929893515722b7cbf6971315892ae6b74820f08aa301252bcae516ae1b6c22a97030dcd1f4634c86930cba2fc42cd86df14ae1f447e285dd0d8a2ae45cc8ae517fe1ad436d86e713da24d4bf6935116fd2ae636c865d0dce27ac4f69253126a2ae4b748c1d1b0e292a55ccab9147d3f162498021092a009c7e34ab9ab9639cc55c4c1d93d6494c60e96ed1b0e2b2a60ecc1d110e4a5c5a54c1da7e630166c38b4a8fa31a649c180ef0b1630742cd8a5708d21f446028bf117b21b643498bd5165e1afc32e855b030e5ad44398f432c65295e52b8a710b5a2f8a52bc5b10b56295a645d2450b4a322a602c4930922301490284dd1f5b13ac7e24c1d91425ad2608c3f71e1d3016249849123ee4084910462787ba428200cc02b0032124424b86d510c6189a5f8c689203d27c64e089f0927f199c49f98048b3756bc2498021092a009c2cd4beb8d4211ba5eed77113d9209606b901c8b371fb42cd88252d56047a5e2c66d0dce4a1416a4ba388d20c9a412c5c910492d7e3628a30967711545a54b1382ce12ea575c6e7250a045249fc93f0dcd2aae22a982294d7063c35c49d382c60752412c493092a3faa1fcc89d0d0a06cc1e841e190d61a4cb7240a7814e29ac7f689d315562fac0f0849509220fe421c8bc515d60f7c8178991126a07f4b4880c72b9a2fc2053cb5f003200ac013802117d6209460c89d30922125c5c28b3b01da035c58980a717ba2e8c36a8627a5a205ec3134ba383c200ac00c8491180a) (ReplayFast.packedGroup 6 0xd642ea8801207602a426b946d002e0094446875f0f1627fc92e93c900ce3fe482180e90a8249fa446c017005208841d49117229a437c82591272082019c4d48957013209648aa80f9111a29cc573472d89ae20046ef80670e5a14ac4148a67145d377e11180170052088486990f521da26a46ef472d8e3e08843af93c924ba27fc3c38fbf0e5940ee1118221053a0a8c3cf835894cf019c5334a2f8446088486b90d321be40ec8708067145d42361bd8b3a8733406453e8089000e04841118017044a089c01283a9079a0f2c0728f13085a40341109007002e227444d90130dde40548438ffb0732075c9a9508786f64bbc0e792d8a083445c8a690df224e527c83c50198242005c012800701ca406259dcac101f22d0a53ec3f501110ad658f816314f902265798007044a089c59d8f1301122bfc22b84410859022600380891676403478981210e3e1c5c394822708d6402c1a9845f056a11141109007002e00a457c837d06f640648438ffa81130fac11180071676402411090070242005c00f83a915f208b41f883f7015629e47ab900b011a02241ae8b0304be1e6c80a4b3b8242096e00b802501c9001e0668af307ea423409080071636096c2308ab728da03e4820425b800e088c84690eb0442435c7968af30242089c1d483cd079649f412d89492572497450093a7222224b459d90fb08820d6259dc4d710021e7c59d911684b700ec97c83e30e7e445c44d911a800f088484690d70076088c8758f2d15e61c7c38b8729044e0ea4179845f268a0ad41e6800712ae4ae411992f922321cfc460911a800f4e9c12d825922221d7c003892d222e14547c15097888249f2846c3d70446089c2319798a10f218c0c15067819a2bca832c36126fd1ece1ec956a8d671f0c46a841b084a232435987b29127224c467502387b2408a831c871295141868308f772172072c8315061a0c23da40e29086a0c307040df8fb6a0bf132cb34505d88b65ebc9be96d303ee1104ad1929308fe0b4c2075039ac5a0832818c44d24ed2f8e226953d1cad1a8633686db08e61a845f1502f8b7a508a80fc18d0cce0b3a802c10d04293ffe22e83269feb199c3744ff1830a234a7f6c6d917c5223e449888f0e553fae33396be905f5e5400a92f68cab0334be195ca8c1b1b5cbdf81f7094a179429b859726aa1954602860d1195195629b859726aa3014935432589961952176c88510ae3d6446742e7855a0c94197831f05da20bc1734fc388aa3f0a7e9c6232c12187a7e3c1871f8b494c92449f193e2154a7e1d2971cad3eae2278f99af1a08327bdc6d111a6061446a46018d9205b4300423f831a08fa7acc7f90fe61caa7a2c4f115013c6601a80612c724f22787c0f514d12a1e1bd8a869baf231c35a88d324fa2e62170c2e108820d726e9d3df26c536ee44681ab2f711cb6793872d0e662c6486c44a3807a128a517c72f272628bc12f909b21ca0ea403981512ce6255432890da9b731ccc030951712f5367e01b84f100c2579a6b9c0bd009a000a64ec4f529cd31c60b18b6c983b01c409993dc932b111443297a88eeb111c4ca95a711921f2c39541858eea23243d48184982f00fc3c394331402059ca3c4c118e8217dc7cc4c0b8e822a949898f98980b1ea43bb872a97ff01740188fda97f3452482881271f292fc644392e897c71b043744bd988d249ca5eac5e10db218e25e7c6cf0ba21be25e5c6db2e821b9a29ec53d0fe6165a4afc74312bd0ef63bc8311077a09ba09bc137267d000e001925a8d53000c35442b180060ac25e2c0032e952efe00197189773000c64e41a180060682183c003060d046e001811a85af000c16b47e780061f9a5d9c0032d29066e001819a975b000c9a34ba980065c8a15ac00305692e76001968c8643000c1904b9980064ee25c9c0032c012e4600196829717000cac14881800622025bfc00328392de6001959a82e7000c0b94b6f8006574a42fc00310bd036e00180da8207000c08142af80060aba5b5c0032271061600181848e57000c395402d800600b25abc4f1265d2d463af80610e6a00d45a893c916ae02541ed94ad2a292d5e39a939696a31d7c39a92a896970b8c6dd4b4580c250ac53b4b3b8ebe3efa597c537257504ee09d97449633012c03b850909aa4c1cb3b84b88e0f1cc4383940c961f049c9874ad182a2076c323849b01024d0c23094f515a20fac96e4b0980a65252578c07f04220f1c9514ae584ee524a43fc28d1eb11d6e3ad887e95bf01247d54ad5ac865432568c61703b651a2565c61725b52b160369416957f01d414093f49563012c25b4aa5806a017c04a4aa182a2075c02389a891131d6495e888895370b0c6cf4a9387b25fa22bbc1d10aed2a3603a828927e92a1e0e08cef195a065467c4a81a87a4c4c57e4a7b850252da53bc0611bad29c6030825e94cf1cd412f476f85fa019c3b74a61827e4e6a52bc2851ef5294614b8f169497113c21a86c52e6a080a0ffc16503fd28fe2d89136947302e49f540dd80060374bcb49bfa1423e0c0df906e92df058c6dc494582c641a483f837d20dd20be001874f2c011f4600a93668e475534bf68d268e3b0fa4a554715939e26fa32dd45d13d90c96156832f064918c621883df08dd166e31a90fe8b275d54be443e788ae0f9a25dd0f722ba0bf482844958316)))) (q (q (ReplayFast.packedGroup 6 0x1eea3f8c4670fe10f561ea83f7079928be06680cf165928ae5a98ad701f229624d2c8a5113a0e8a4b0c6971f4925164c78991130224d415e961c84b7102c12d4913af764592488c6db228d20a60fb88288ffb10d43fe847a8fd71b5c3f54897889e112c563478d84460894232878c911b2294b5a482988d249f23adc8290eb62a72414c16502c62dd2404c6db28091e7e22e8605844a089c22086048f1b042c18f472389de52d2377c225044e10fc302cf29085917ce3ee844705d106e60dc884b0be61c8c30281f50cba1a2445386ef161618062f086008c0b17cc0c0822304421b240b697ed20de41ac7af8937139e181483b9115154e29e433582a30f422a52302c06110961974453889d0c0a41e484084f70f191c8e0dc85f3109622ac454816d07ae088c110848520f241dc834906b1ebe0d8439a84ff14e117ce0c08b810be622ac3918a8308162be22f9c181170217cc45381f515061c8e3368fd08be71bbc57c42a183ee116c84b41b983720a842f9872308161d6e0b68a828e4706e415085f30e2e088c00b822105461e743d093d3111a3e9c391875b223617ec887475b8302088c1bd8a8317022e1c5b681f503d61b242d58689030e2dec36c85e10dce27ac4ea863b17aa28ac26f90ec8e47438c2fd90d88be705b457c42a1844241a483f82a114f22be41be83812fda41bc49a83f70f3e26446cc8afa85430884111906b1ebe41a401a907f05420f5ca92837d05460ec45419081114207d2150d07f044241a40c0906f0816101c1fa8a83154e0a845478a8907025fb455688d92fd506e6111816520d61d6c0b28809044608848348f5f20fe00d403085f307ae06e4a6a82a31292228492e8099210117ce0b2907f044241a43ad8809037a0604837840707ea20a433685f317022f045cf87230702112ca07482982ca41bc1109069030241dc4529081210620a41c08b87170223645b34829912e244446c8829173d24464148ba4912f2e34414c3b70d7120260b28181044608845888af9162a04543368fd1126e2514835893107ae22940ea908121060edc46c8afb07e22bfa3adc1650302200440482a104460884588866d08722514835907f1fa20f5c45688a50d7241e4840875b26224dd2150c8010446005c11080250f3a0a841a7834301ca41a48358f5f20fe41e47fd80610e7e1d7c3c28a01257208cc83d8829103a41d4a77907c90132004111822120d241ac7af907f006a1cfc11a8af925721e745008b5920f106ce111801f0052089c0d98809036d22361108f851ebe4d647c985fb16e9215634b96bc8f3f102c2048afe8e5b102c05197728bab29b407c8b6087f30fd43d088b4830355540c043998dba06347d54181aaba1a2c38b80170d2a4f4c01486970302088417f8399152a31c452990711ff641a406780cd13490e66aae869700521a2c34a8017003e02b41cc871f0d02135438b93d3030208841fc8a8302da17521fcc22107f2059c2eac5d520e6137c83845d59ece3d947b084dd1ed622b44538f6306fa3db21fcca47011a21521ccd55d0d1600a434080170d2e060434a86d1003e088454e8b7517a20e6456d905d176a0f7cab080ad14ba02349ac88ab1f050e665fd8a9d003e00a43688207031a06ccab08bd1153a005c00f80ad14ba02347b84331a8d6218c2b3862485ff005c012829f81ca39ccbf0425b8f3a0a7a105d7b3171904aebf68bb4820310e44b0408986624162003c227044229f41cc884b000e11141cf4007844629f411384630796096c1fc80870732212c04480070242005c00f8b1f020207dcae896b1015a082c17f8b43055604ac488891312d6258c2ea879f053e0d345b395bd089a1ed418287e12ea6149441645d5802e009493e80e5088215ee1ac900a85ff29f412d8463000e0fe40438b1f25320402105c01f005203c49b941018446089c1e58187079a089456082ff020203c42bd41018202082c36e889716f50bfe560822716862cec155845502560bfc488425b824208840038a7d0732096c803837d201915ee3ff832887f30e6453e8089000e04841108223053a0a8c00b8227004a1e743d083f906b20bcc22f9345079a24b445080e5044608848039009201a404c7ab901103a259921fcc223002e089c11080250752115c1e683cb114224b40729007201240348098f5720220df40e8857a873329f40448121044608841cc845708be0fe414e82a30f3a0d621fcc3f9000e022453e90190732115c22f812108361c7c1118017003e009405685d50e5a0f440f793d71136510c26a829f06b22234bad80e8911b402480690132022400c80a900f09e62892396c3f90242005c00f80ad037a0ea40038a7d0732118422f841b0e3e089c11081d703560e7426a872d04b640347fd9011200e0dec2bd472d824251b4111822121d6434c81e908d20d517561118017113a4bdc1e843f9811229f480c839908ae118422f81210446007c014903b01520fe4090839908ae117c53e8089075211843d0829f06b2200481d80a909ae51b411182210baa43ac86990f321ea40f4843878b20d627fc39692fd0a123d5487745d582420e6422b845f14fa02241d484610f420a7c1ac88012076135ca3685d50a1222349cf9134911b1d7c3c589ff24ba4e9c9e48067208917561d48007011229f41cc845708c2117c09087a1053e) (ReplayFast.packedGroup 6 0x110422e83b19fe2412218ac8730c510786883948f03c10bfe5f586e88437089c11183d48417082c223821a85eb088c87c822121ce0bf4886905306920d3c09c8135027a3e5c80e914b00c253bc57991570586209c8ad42a191a6233c3f0812a83730654858412b8836001c064801f0306082c09582f5062a23346de846322ca0a848ab82ff1f2e05140dc955306aa39cc53941b98192028c0dc42ff8442439c39a8061006a0bfcafc809285ff13ac27e913f0b0e452a150c01f22ca1da411090e7019236f40c1822305fe0d0414d829905423e5c489911f00c200d45d28b8d173e4f2456384350d8a25743dd9357120216acaf942ff86aa39cc0c08a7285eb007c8af42a18da20324392871711922f3c3ef42558e82367a112cb67002e00a44458a8e8417007c88641b991be007c00b8029044e08840be90832c8a1d6a0c1c441003e0a82095c22321f1007e0dc81b10192088c1138dbd044a04ac20d842f088e11141938b2716ce1b1400f888707a9007e5dd8acd003e00a41108b8d0376082c2298361032a2504791909b126a246c15e8202825706c40dc80c91b7a089412a8acd0db6005c01482270442237c93e844908ce118c5a68b8d0dde2ed4111801700522d9c0c1843902560d840b6893311e63c74835925308320bd41074255959a1ad4213842126a20c9c6c388df16ce2eec5c696c51769089639287170882566422e889f1bad06e60d880c903022f04ac78b1083630324392871f0e2e1ca40d881b92aaa0f220dcc1b10192088c6de8aed089e1b6c6c38ba50372304c19388850836237c60382251266494c1069147030e2ab4bdc868909962f7c33590f3076e453a112d7ed08f6492c5c38aad02ba100c59d41b9819236f4576844f1b0e2e94112801f005218ac0dd8b150372088c0648dbd15da065484e841b119a237c8578c0707625b148508401170d089646a88cf083621cc44288df1826301c0ca865f071906e621a8aed044a007c014822703762e940ca8f21085a111414f8b868363032446c82551b7a2b9c0d88327181a10d40dc844517020a7c6c38b9e853f113c4c996e883730c9c60687250e2e375c4328d8711a62e045cf88730f6506c657382270442106c23188df173e300421a86c903623034b7496c512822e0449a88652f2208020d8c41b11be30042318b9f0192005c00f8029110a233c14f82ff17b6132c34286590ca606c435880a526a2060c0dc42ff91be1c5c00b84d727a630042408bed0dae0bfa240c5a121250a7e46f8c01173e032438b8017003e00a401285bd2592161c2e18c1917b6126414f86890ca61ac417fd351118e2e04174c84b20450a7e5cf8ae7003e00a455381b10316428a12ad5550193001c536829f149a032446c82548193001c14f8a4d01920ba44148447270603bcbfb910c85d3001c21a8225044e088451d844f08e2264417f90e7203a3cec79c842d088e11145218a47057a0b0c8ad82c71182458a064c007053e293421a844908d2118c51d8a4908e2263c92980072dd2298c1118181110a29a487c80c922c90a8622e8f3924f90a7e0038017003e00a4749959908ba297420383fd08121f0405581b884ab0604534421b8faa0ba2064c3b72491022621a844f0db61eec23881252e61001e94b829f0542022400380c9178e16c45608b6c81930484003946d053e022406488d905fe17547fc80cf019a1202064c007053e0224064844d053e001c0c080890242032410d86c5044a08844f08a79249e2b5c0638ab7088e2a2210dc12128da03e482940c996c22a0c55d4007853e048415080890446005c10d80250d8a20a49c1842f088e1114078835901ca001c874900b164a03340648b1b167a28d45938b1f08a2095c12a88d90b6244dc84588eb25361b64a3e46ef90ca0e7c1d2840302f90a7e09081811e1d022615081810242005c11282270442009414f808901ca1bbc49d8a2f1e26402c19b8897088a119c216493b853e08840448121002e009407297cc8fe3088c11287f0912f08840908017004a03948038f15000e2bfc5798afb15f23e7421a86c508960d844a2831a8ddf048400b802501ca2cdc066900b066e2c42044c447011117ce1ec965a853f5aac090829f0b962bdc2f997cd145d17ce090829f0b962bdc003946d0542060411190091ff23c54be68a2b0be603e45ad8b4d16362d1c36d9759112e596c1d798248be72b3455d8ab7158e5d6444b843505ea596c1d5893a8b97005c01280e52fc20d0c2f9429f8242005c012829f024251b41508017003e1bbc57b8353145e5c2c7c085cb015d2bde1128221088e1f5417746ef824251b47fc8ab301f22bd2150c2a10dde1e7c1998121002e0094072844108b249f48338f128ddf116419686ee85431174150448197ea39cc59e42a1888249f409082a128da005c00f82ff090211fcb388f0d052e2bdcaa18ab296f7033c53e4b75886a422a5b6cb4d14fa2b32592c0cd164917562ea8aec96b324d44f696d096a710e4b484b3b844e08849f14adb8996374a560c0cd019e2c9c7398bae953b16a4bb39758952b181c321432986520d620c0c64b03012a263ee82ee950716c43dd4a7d901203e493c4a79886a11c44c7899124a624d4101869d0d8a2b9c5ad940514d129ce57f8b1515662c445298b0694e30fdcbf74a67886a1b2c1004a538b4a)) (q (ReplayFast.packedGroup 6 0x453c0e6803300fa414402e8087030e07b404282990506447487b80fb17fe023c80d94e117f10216043914f052a02143b885071986534c27d9148852b414402e80870ee6020ca69913d0c5e2fe427493e880fb420414a801100f201c403e807b215e3e5489e90f7037e0534019847721ca442c14794a310b20f948a78a8909d2260c986881287cb0044147885906de528c15d959722b214749ca94f1257625648b091650bde15048ae8737100a05bc9e18a0b12410a561f290e5052a453c28e94f12576181c79a84a4852b3cd41f290e510d60a5489e49839b46406c0308f352be6024488e8121025252f4931914890d7015c28392ab29ba59dca78429587ca439414a8f951e6a537c87b9081039a00cc03084e927410a5632e8057052a1484058889729e2100c43588b287cb42041f290f712534b94885456f915244721f2d10b05823e544c1913d0a0e4aac2c885890c5645748a4876507ca04d480d839122b2533414c911d0ade24a427d8adf215d260e88582c11f2a018401f821d0e8e3cd4245876b12364524415813d29c2146480d858b22ba260c9e384e9229e22b488e89f322b21cec16182330f4e3c644a489f907520ebc97e8837215e16142648a690c5628ec50884b50c864b4a508c4b10d1a17724f9c5190ace538c4734983839607344bccb252239246e3b5910b05823e541f284e52a3111de88582c11f2a00d43a3801100f201f4857913d2c3e453c28e93a5272a4f4c84091610bde06fc0a6947487cb442c0ee915505823e5423b8299223a0f9426b84e509f644f48a792ab0b224e94323862b22ba4204b7f90ae87cb07748aa910b05823e5423b8299223a158c01a8061012a23ec47c92b929aa45841f290812886141c32643e583ba45548858477053244741608f95006a01842b1809511fe4a9c47d92b906f6542c11a82bb0dfa1cec926915905e6209c1f2464da8b244f22b7d10b05823e5401a80610ac6025447d92b929aa458447c92fd24ba1d1c79a862b102644f428394430b22163c840915d0c320dec3b284b5046a52bc39d90af22b21934b42456383a2072c8a793a5210111de88581dd22aa0b047ca803508ee158c283851d227a453cb0f90af0ade420402a8151123618aca9681bd0ca6178c0be491ba21607748aa82c11f2a00d42b18507227a14748a7961f215e11dc2b7908102a2018479a891b11f22bf404a901b037a2a0c4f99343036e118493e491ba21607748aa82c11f2a158c283913d08ee51622b7d10b03ba45541608f95229e01846ee456383ba455488582c11f2a11dc3a38f35187a2c0c094901b00a202f4a8793d3097200b42b185e70d7911de26b84e509f644f48a78591255627ec9d288ad22ba18ac85790812dfe4472160c07102720a6ca3941dda216077480d8051017a04d49c5915910220b047ca807108ee135c27c80af229e0a5c9bb92f7183a2e7c88e447780e2442c09a80510ebe1cd43c38a0113fe4ae492e9459227a142405780ad052e447497794af17190b060ee901b221604d405e938b22b22044028875f0e6a03c479a8f3700c200d427e8b512c5e3d6c88e8a0113fe281417992b924ba24041f182352792025415d82c1057e0d84228933f1306246ca8d85630ade25e44c8966d20ca11b489e8187038e063c03e8217229e11dc28294e91db107760788f3703ba3e5403084fd025215b6a778b4483bb1d7c39a910b00e204e4025856d227a138c5d2851f229e0774508911d144a5204857908102a225520eed14f227a138c2ce80a916f244740ee86590c5e459437d86e31bcd2e96025910b015e02b414b911d16f2453c9bb92f727ba2e7e8b090af12b642025bcc75f144a52045c6456d8096442c09c80710ebe1cd479a85910a12457405780ad07220a5c8ac911d0e9a500c2b68b79229e13e4a409667171b42040eb90ae96f34c5ca6d4b6d8b1244f25b3c59120a12d869df9158968f22b488e4b3789ea2c96456914e963f161c8a44b1b8b0e457257bd4d515db229c8b04ae78ed601bc550895713564f247a8881295bf191c8a74ad78eb2202c277942714024a2c399872329ae00dc8728f95159b0a348854ac780ea012416c4ac182722ab655687bf8eba1efca0d89ff21024bf449d89e5215d2ab63998297051a0a0488e90e521ee599ca4f9511215e42045508a00954f2a049b7901b151b35cc8404a8980f201f43174a83839a071c8408d73215d29e636a886328d61f343e188c7115e10743c7932d0e5529b62f284a490cf05044334a6989724f4c2b2855d14c7181c35e4a5d806e13d49b44a4786fe072c65e4a3b802a00440db49598eda1d2414793fc8723153c39d82332e021e6217ec2fd07222564a90426788be0cbcaec826685cf04549428fea84cf117c156831f04ce111c17380db03f25fc2173c44708be0ab479492e305cd28d621a90f0838710d44c7899124a624d492481c3040128be32f8bd4945719fc83141ff8d9207fa4c9c4ef204125f60d59054928b1b6c956477d8daa1df249dc0471edd244e2948a8c91d711144be4285850a3f8a466c1d91c45227e2718f54912f1d2456f42c7886e0b1a445c06128550586020816085631f9c15847c788621f1a3e0c6932ad91bbe1a693308d77111c94145d58e522de2240c5bd2cee1aec0fd81f909a2037401684b125f50f5644788d28793) (q (ReplayFast.packedGroup 6 0x5972019d10b00fa455401980578eba1d8c89e403383da442c03e915521023cd405f90f704fe12f47ca82110066439402b875504922b9416c948b049a44f403d807f20360b442759051215e0ef409181bf0ac512f6025851f03d252da108c1ed042222ac8b04211a21602fc87b827f03da01f48aa90812cde25244928211097a3e54025857e897b135c13f84eb227a50449ed9365278242ba108d0812cde4ae4500807d28e2455205fd081043e084487286fd0f063e5403080bf00a2406c25e91612cde25244a8890115fa502c8a4905128b22db225ec8ab03d902fe10f821121ca01f48aa86fd0f063e540309081007e07b479b84bd203602fc8b087510c2a4f4c2828517227a4524a68873711162bf205fc061210207b4b37894912a2240457e91490a2e02fc32644bd843e0844872807d22aa1bf43c18f950e6a420425e9161258259ba25ec07d22aa420401f81ed0ea2185425e93d30ad214148a4913d102b077439b90508f07420401f81ed2216012c28f9377052e50a40f4941f01622984582916120a242bc02d901b2cde02e47d146fd842243940f6910b00fa45543088f9500960a5c2bf461189ae01f48aa825300c213ac27e913d229202fc0288587203618444a4925d0dfa0972308c1ed210259bc11991612c1a456205fc1ed22163cd4b2b91590f060aec161901b142e15a40a1871129fe5f4405f861129d213523c1c07d22aa420401f825307c6252492e825d0b0e1bf62c484ba842307b479a821109ae181ea7886110c0e2cbc35e457f89ae07a40588f170a3b01dc8a484e32279084688580570eaa0a2c1268f35049e52f4acb91592916406ca79916103da01f48aa908104223e5428f939b03d23c5c1a48fcb22910846398806100721e2412f89ff140a0ea492e890104ba0254049940b05e606f40df812120a242bc1088d2a83db442c03e915521023cd48a7851d1f2a13fc37e913d0afe44743b181ed21ca015ca798ae522c243dc39893fe83db01f48aa910b0dfa44f42bf911d0ec6453c28e8f9509fe420439a81ed27fe43da0f6c07d22aa14747ca873522161bf489e857f223a1d8c840914f039a13fc0199411010609fc85781ed2746330ca5f805f22ba140c187914917f253b23b1c75f0eb243dc8ae80830ec309fc9d1457f8dfa44f403e9155229e14747ca84ff221642042bf90e516a2520484390f70eb20ea48ae8311252915fe03e9155229e14747ca86fd227a13fc88590811e6a2b9487b875f0afe240450293890f164564b2a91490eaf20548b246fda102453c28e8f9500fa455427f80630dfa447439dd3291e7d1bf603e91552102453c28e8f95039a00cc88586fd21ca015ca7991610e6228ca37ec1cd2d0114768a7851d21ca1cec89e807d22aa1d7437e8735221642043ab9481223a4e1c03e91550eba012c88589e5215e529ca43851b0272452444f90508eaf0a5c37f473ba29e147487286fd221601f48aa90810e760a0414b90f72906447239dd14f0a3a4394840807d22aa442c02586fd0a123cd439d911d06f652046db8757116a21a458c473b80ee02bc09f901b0272414405c80b10e6a00fc10e94a7215e05340328b0507ee157c9ed8a012a2a43da37fd48122391bf6025910b00fa455484084d709ce13e489e914900ee57dc0a2858722b202bc8ae8297223a2224977451da29e442c03e91550a3a139c27c913d10fe452228ed14f2216147489e887f0a121cea28ed10b2d1245643aa828d2916406c28e804b049a0aec03e91550dfa4524408875d0e5e1e0c5008a090dfd1cee88596890eaa0a34a4594f129424aea37ec07d22aa1d743aa910b051a522c80d804b2102146c0a2813b0fae02bc82890f700e6087ca0a90ae8a3b15042a792bb0a36452217ed32521ed07ae30a94f0810b13f42c4914880fb442c03e874721023cd4042851d05fa07ac7ca967b287d158ea5c915c83d7021428e908100fa414417e91490ac600cc04387470dfa44f445689fb299a229c88e81eb22c25b5452346fd897e1cdc3ab93fd0b31158e093803300ba0a641478283223a439487b856306f6023c47d80fb257242bc11a89fb0dfa44f439bc4e5161d0bf628e905129c222b480d911d00721cdc7ca856305fa0a3c14190e506f608ba17ed4e1203620ac3a394d3103e4edc3b9915d227a0bf487b47378a3a1d1c14d93090d263c5a042c07d20a21d1c8408f35229e02147ca967b0096148414d94510ec244f48ae848b00d21d8c23b94e12cea051480d90f7015e00e405c821f00e642bc317814d28fd11de79a967b0e8e1484a1f4085a29e01f48289081010e017401981cd010a11dc14c828f050644740fa90e506f608bc8a48bf909f6024414a88fb227a4ae42838235184a1cec5b08146845f43dc828805d29c2406c7ed88fb11f24ae492e822f046a08cc15d86fd22b20974b0384ba88ef41443a384771056538428c881f276e406c8ae913d09d252ea23bd05100ba021c8a48bf909f6024447e8989052a44f49db88010b6a0f963719164852b017404888f925fa4c94a5c90f7273a4572042d081229e0734019807d20a201740438011010a42bc040807f227a43dc274876b052a0f945fc93b087cb1d1ca708519103e406ca5d915c852b13a4019805d05320a3ca038b0f223a439447d914925725384aff950b20360b0c8ac4085a102) (ReplayFast.packedGroup 6 0x497450287ad281a42bc8b0815116c507ae018806109ae2bf4af981ea80b7020c02d41eba292145c8a740bf817e442a0c4c2791e4902fe02d913d0eba088c01d84d700663cd40c4915d0ef20c449d1876104ee447487280bf006a453c28b91490e6e41440f581210252406c6b9821704ea4d020f5c0352bbd062602d913d0eba088c043803b09ae1e0401980551e6a06248a78533017e447413f82d921ca07ac80d81ed215e071c4f2930d154907b6111803300aa0544ac983c304da0bcc5d48fb920a107ae0c4914f0076135c019856928c645844fe968113fe2a0c97e81e7861641420c4c063007600cc30b85172292505ca68872f2036552c8ac40bf80660744b4090e50eaa09dca459651203645640188c1e80b7088c01d84d700663cd42828503229e452402d915d0eb2202c8858ae521ca00d47df8a0512023f3c828830f297e09fc88e81d11f7a547c85780859ae6406a02dd10b0066016c30e9161007614148a78f3515ca0c443b090e5252a447401a83a92ff5016e02d911d0ec2442a02dc03b0a064524282914f09ae00cc02a8f3503a2442c572831121ca4a5439a8035075254948b0946300b6456440895e90f16406c5008a052572240411a8fbd06de42bc0a8950680b71d445c992c50ac24bc201dc03300aa510c8b0873100b600ec7ca808521ca00d4a6a92b9140202fcab991591f3645740f3878b269e20440c441e789d613f40c4cb1f227902fe04290e500b600cca21916100763e5401a94d5257228044a78a1d06fa17bc30b870709fe453a042c0332886016c1eb878129e2185c45a403b810a00cc02a8075007643943aa94f104f6093c0bc80b0807702fc8a7808500b600cca2191611e6a0df40c485ef0c3600ec4a792b9143a28044fe8707227a13e43859148807700cca21916129aa00ec0f341898066021402a957322b2062411981e7a0365adc885418980660154ab99159010a4ae45008f9b22ba511c88540bf810a00cc55f910a810b00cca21916100b61cc487b81890c2e53c487280bf2cce2d448578f9503ae021205fc0330312185ca7890e521ee016ca219161017e3e542758035227a53545688949215e49743d640bfa1ee00cc0c4861729e2439488580552ae6456402d81e5010a42bc3d68957257208cc05f901b027e02ca05fc0330312079430b94f121ca442c02a957322b2238402d944322c208cc05f901b015a15a428e418980b60f5c3c08033288622d205fc28d027e439480d803b29a9016e019911d00b6439401fc03f00fb0a2c885405ba23a016c03e90f704fe442a042c055256101f688e807d00b600cca2191610e623cdc3af910b052e3e5401a8061010a453ca8a825f140227fc50292b924ba24041f1823504ba02541bb838108a20aac0e39436810b016c885829700fa00cc02a8f3503ce185c47095730312456203ec05b00663cd488582971f2a13fc27e914f2292079c30b808503d6238202dc07d21ee016c7ca803300aa07b405f861711c2155c9e940bf806601548a780bf215e4a24a81807f07861c4496593d30c1e21ea0f6c1bd2d020fdc9ed913c80fb016c7ca80350066510c8b0873100c201f40de81e7229e13fc9b8951480fb00cca218781115e01f402d8f950066015479a861711c24f4c38881ed09d613f489e914929d613520f6c03300aa185cab9915911c2016c79a8189831202140f5c55d0aca055435e41899f2a01843af80350066510c8b08731229207744088bf9140d01f602d8f950066015400e807d227a020485780bf2722453a05fc4ff038e330a042c055272101f600e80610ebe00d4019944322c21cc42758cc300fa4524042905100f242bc0e38fcd229e2524a898aca810b442c0198f35145a45740428c3d0246406c2c18569269653fa042c12102863f0480d82bb0586581c8ac407d8ebe00d440a405b843a00cc02a8285294e28a40f190f7215e016c03880770166414489e910b09163c5c09f91492036138c44f80b90076330c4d58189273d00fe3aa8f24806700fc89e81eb010a42bc03680bf00664474885807d22aa42040f6916129fa256c7ca90f70096511cb45915d028a505c8a441ed83d600fc89e8033223a07b403e915521024ddc30a8f9529e213ac79f963b21c907ae01f913d006644740f6807d22aa420426b851f1f2a018c39d4085810a02fe0f6807d22aa1cd439890e503d64582042c03f227a00cc88e81ed00fa4554840808521ca4bbc4a88901017e45849bb8f9509d63cfa05fc033223a01f48aa9081010a439497792b9140200fc89e80bf03da442ca7e940d1f2a138c02592f7042305148a44085807e44f4019911d03da442c03e9155210253f47ca828d283d00fe0f68f350a0a00fc30390e4807f07b428280bf00664474885807d22aa420401f873525de4ae450080851f2a012c9bb91610f0a0844857895b038243dca92877f05023742108d2f7303605143bb914910164572042c0bf0066447403e9155010a43dc3088b50810b00cc88e90810396021c03e915525de25444808949124a07b4282910b1e6a53d49b290af0c56190402f814d1f7a57ac0cc808502422fe41d485870b021f3c9ed92952d0e4ada05fc033223a07b4885807d22aa420479a875d0ebe1d6489e90f722ba141457294f526ca511c18890e5215e18ac7ca929525de017c0df814d0752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58f48ae87a321ca0c2c3a289ab0a72458201ac033223a135c01a913d0a2214348a78929000244b47ca81d122922fe464e88ff255e45943718674806b24a401984d7006a00cc7ca806309ae4474000912d0a46453c26189ab13664a2c48193a92bea4584a8090e4806b3e540318001225a00dc5fc93e5012500ce1118075008e578c179803300d6054449d84d70a2a00b40908105227a02dc8288069279e130a019c0752bc60bcc3b993b508be3cd4a5290e51226453c023911d044642bca5583cf03920da401680b70066135c2938515229244f40368035007724a48284035800244b426189ab135a26bc945890f255e535c07f85a70ce900ce023822300ea1dcc9da8369005a10a4489914f000244b4a2680b1006644f4a2089e32a0a55da019c4bf09b619646ea40019e6a00cc02a80011f2a00d489e803b22aa1d1c9d2852128a2453ca21916100fa43dc3b994a52cea0a1403a828904e24ed48729149223a02c4035871d1b760df4270862f1d3501f6019803b22aa4e948a780011f2a148401a913d04a601bc3b5807d00d642bc317910b05823e7c23b84bb1e2e078c264911d13660ebc130407d80764554000805b9f2a0a6c885403b80023e5401d851b006a01f4885805b291a43da02dc03b017e26c4502805b21ca1cd426b951480fb016c8728035227a00047ca803b0a364524885807d0e6a00cc0ee813921ee24eca2390af158a457205fc07d00023e5401d851b2292147c8a784d7006a44f43ae803313ca227c8579051127604e4885407d80b643940008f950076146c8a48035227a01f44ff92fd113e41440ee90f70502442a03ec05b21ca1cd401d84d7006a4d3c89e405b807600047ca803300b6458430e839b2a0202a40bf405b8076135c01a913d0eba00047ca851f229e016c85789e5136228144fe405b8eaa00047ca803b09ae00d489e875d0066015479a815100e6075c96780b700b643dc13d80ab049a093c1cb8121055e0e3c21683c715e25bdc82882f327a1016e0008f95007600cc0a881d700b64584398807309ae00d44aa913c80b71874959403580023e5479a967b0a1200ec8aa40019e6a00048aa803521ca016c857807d227a0204435407d806600048aa803521ca0a4c88e8f3500aa016c857830921ee018410f93a5229e0744110815d1e6e122c274807d20a235cc001901b016e030c018951f0f8a15dca9688fb11f218b4482925d274e0eb41d588e5269653c43d885190a82452409480d908760aac20c407d806a439400091551e6a00cc02a805b215e0c2487b876b274a453c2748a2d22ba1db4885828f1b46534c80d914900621cda02dc033000245549d2914f006a4394149911d03a2021c0c381f300b644f432c862f2c4243dc13e8cc680b700cc0009155274a00d48728293010e061c0f9914f223a07443a380551e6a141c43594c128864f4c00e90f722c217bc2bc803f86de05ea01ac033000245549d2914f0e8e015479a805b007e44f428393d30c36183c03e90af038e536c01a407d8ee259dcbf94035a0a200cc02a800122aa00fc89e94c12216141ca2191610ee200d403e914929a608bc14c837d223901f601980550002455401f913d298243dc88580610a0e510c8b08035274a453c27d94c5012a457447d882125724edca6a8299223900fe019800122aa4e948a784e900c612fc01a803f215e18bc0e38e82807f01f487b8033000245549d2914f09d200d4043808b00fe44740e8803f22c2510c28c892920a22fe414a910a80fb00cc000915500b61d1c02a8f3500fa452428c855d26964f4a03ec035006600048aa93a500fa453a02dc035006600048aa93a5229e1d1c02a94dd097244f428c914900b643dc03ed61f0ed642bc39b905100f2246a02dc033000245549d2914f00aa537489e946322c200fc88e87470972135c04590af0c5e071c03193e5154900fe39f80352bea0df4a844001806600ec26b800121ee016c89e875d007e518c8b0807d0a2e453c05f90e52d0227f40e881c713fe447485792fd00fe0f0c26392ca817f00cc01f803b00fa145c8a7800121ee016c89e875d09ae1d5405f81890f6201fc88e85ef13be42ba03ec03f000243dc02d803b0f02021c01991490a6601f430b87b121c900fe00090f700b644f401d84d7010e00cc254803f229201f487280bf031201ec03f911d20a22fe4857889f261a58c203ec00121ee016c89e875d006a1cdc828807b017d00fe01d84d70066145c2b48567229e406c8ac803f21ca57a40de81c703da42ba01fc03b0a2e12a4253800121ee021c0198055017e062400e807f03e605f2000c03b09ae00cc3af8001007e23ec47c92b925fa07ac253807d0a2e140c2b48567229e44f480d915913ca08cc85788cd21c901f601d81eb09520004019821700fa439210bd149007e2404502875f0076135c3ab8fbe83d700fc4808a050076135c019946322c21cc4a8a403f80c200ec26b8087006600fc872803514ee02540de81eb0a2e140c8a7913d038e42bc0f6946311ba45820f6c055094e4ac20f5d14903ba2fe201fc001007e00ca03ec07d1e4900063af803b09ae00cc88e8b512216439411081ed03d6406c16d95d522c21cc4a06966713fe42bc97e8d73000215a40a180ea8003135c0438bf9264a000489e81d10a0a453a0f6c75f0076135c01988f91202) (ReplayFast.packedGroup 6 0x279ca9093a7215e0bcc1d4807d1366240caf9803b012a024c8a79081037a04840298151011e2eb4695408f80f6439401990f700c2021c5fc808b0a462564885407d80660bf203dc03321ee0184000912d006e1d0403d936f210201f447d88f925164ae497e9661046a535415d837106f202148a4808f0b120246992913c811f45843a282bb000244b4a6b85412cf24bf492e803321ee1d0410f84891e6e4144045809722b20afc3db8587227a1daca90881313f20be42f0898b1079022e87b915d09765322042c001225a535c2a0803321ee442c030803715022d5c80d9159009a20645a5915d298a414203ec03321ee0004896807b006e57cc7de914f215e27ec89e803321ee526457b407b806643dc0308001225a00dc26f84f509e244f48a7914913f6162485788a7075e4584a6a894924ba09642c384ba806700cc141910a8077137c79f40338ee600048968033210200ec7ca807d010a439488592e51056414402e807b223a4dbc26b84df09ea1e8c89e914f0e8a1fec0419161302a291a03dc08521ca01ec01d8f950066420404580ff115a22a485789a3229e45840a689232cfd0216885808500763e549728da320a2048c80d408580fa01ec01d8f95000244b4019908100821dcc88592e520a2017404788fb11fe4a2c95c92af01fe4474a5990e52c7a135c291850d229e44f42fb8da9297242bcbc9915c80fb442c0199081000244b401d8f95229213c4042807d223a548c872807b00824b946d190512036017405c854d012223ec94584a10e0a0582042c92917f101f601d8f95011642bc02f8001225a13c403d80332102010404888fb25163af4061407b80763e540199081039606fc88e808b215d00ee000912d0066420402087731e6a529403a93b521ca578c179803b203624a482880b900f645242a681252216511c8ae807d01b20b0c8ac962509ae145451c913c80fb15343a08909120e28344d08799287a456426b962480f70004896852712be45642a882c32216149c000912d1e2e090c1fb8745223a45841bd85fb047901b62fd9474807700048968f35294a43943a080752bc61dcc9da845f075200cc840804500c600ec972831d063204cc1909477289a02ac89e84d70a5206748a790af00da01ea031c5272c6d00ee828804500ea1dcc9da80332292018c01d913d2882145405883f727b100ee8578065000244b479a94a521ca1d043b993b5075201d40199081097e136403d914f0a52295c01d80b080f718bc93a403b9e6a52948728033210207bc01d8aec80c70114000912d1e6a52948728773276a01d4019908101164474a93913d09b201ec0ef806280f70114000912d016214a4031d49f229d00ee000912d09b2527201ad44722b900ce3b98223006618ac01a8f95122601d49da80472882453caf1845f0c5e075c49d952b0206496201ac07d229200048968f35010e00dc2788035215e017c01d90e505262c24a80911d00f645840e28bf90e7a024447d928b0942152c2a691592c96406a01dc035215e01f48a48033007602dc88e403b800244b43a0805f09e200dc79b81c51f7a302c7a288fb11f223f42f0901b25164ae497e898916ae128497c91590a8215242a182bb103245948ae880d0076049c18585b50dc21b8c4ec86368077000489680370e824be415d84f1094215040269051017a03b201ac07d22921dcc1118f3502a2022c03f9717223a2c2417990e5006a44f44fd914f03a200ec000912d09e200dc02e81271e8a025480d88f9009a242c9f8802c806b3cd403f8b0921ca022c88e87732e2e0544000912d00fa45242788037010e088c25f80631e8a2a9c80d905117f2013401a80930a5a23ec0ed89a880fb00cc000912d017e3e5401b807d09ae148c286914f227a18bc031808b00fe44740e8809511f24bf488592e5273a4144185915c80fb02fc7ca80330c561dcc000912d26ca44f426f807d229e229c8b08085215e04a4872814bac7a442a094c001225a00dc5a382311f7902163b9807d229e229c8b080bf1f2a000489680330c564d9489e84df12be3cd4045807f223a2c24872837d2daa36da03ec0bf1f2a000489680330c564d9489e84df0ee6257c8ac82231e6a18bc045807f2e2e4474584807d03a2439482895e9010902fe019862b1226149ca20914f00d618ba019c033017e04a47ca8527050904a6000912d011642bc07f89a3255e22b4454914f22c213d40e385f50ce503fe000912d115a22a48a793a922c102fe000912d00660a4c8728043011642bc05f8f9512260a148a784d70a2a44f403684c313564a2c9c080c39152458205fc033052643948a480b7800244b42788043011642bc45691651152453c3719161038e50b201ad149024e03c4000912d09e2021c06140338ee60004896911d00663e5401a892920a202dc8a48bf909e202fc061cc3d02960cf4b1283111bb24564403915c817f000489684f100ba00dca5f9717227a42bc0e293e8816f24a4828803500663e5488e877300fa52fcb8b826f227a42bc0e28001225a137c6ea8a71198501f63b9895f22b24474000912d1e6a01f489e808327b6161c584858108be457487280b709ea453c4fd8645114e182ca55841d08520da48b0950506fa406c1778a9a816f442c4af915910563764402916480fb1dcc000912d006e137c88583111056)) (q (ReplayFast.packedGroup 6 0x1ccca2d8063807e4394024803322aa0004896881122164524146887f028a44f40578063251618cc80d82db0035018e03789ab281100fe0199155007e2804031403f807e44f48858001225a010c019915525164ae4b2c83e30a820aec03689ff24ba01ec8a4935d203604fc075407b84a6161c2c4905100ce022a036c03322aa018e00094612259016e000912d006651bc8aa403f800244b40199155129600cc8aa806f281100ee0ef882e80670004896803321ee00ec7ca805b00da018c872910b007e420403d81e300fa28a40598f1700ee04fc8a4913d20364c949c7943c80fb00cc87b806321ca442c01d8f95007e420403d81e300da016c000912d0a4e14548a4913d264a26ac4cf928b22b2535ca1e8541203604fc9ad407b807e420403190e500da00ec7ca803321ee0004896911d00fa453c03d8515227a289457390ae80f700cc87b911d007e4204036805b00763e54035807a80fb00cc87b911d00763e5401f9081008e01b402d852926da01ee6e190ae807f00cc87b806321ca01b402d803b1f2a0004896807b223a52cca4f8949229e4bf4294803f012101ee036806321ca000489688ad229e30444d18a1d0bee22a48b083830e01018e031914f115a00ec7ca8063229e52c4857807b21020534000912d008201b488e81c11f622bb203dc03b1f2a018c8a794b1215e14a4036805b006643dc1498dc32239018e01d8f9500b601ec89e9529044201b401990f7000244b432e806321020a4ca80808722c218ac32c873d0bea204c0398151127626ac06d928b016d018e000912d0bee01f43b6915d006643dc01d8f9500b601ec89e876b009201b4a4490af00e6021404785270276018c05790510976406c0908a38810b00ec7ca805b00f644f4036803321ee00048968291012d01f601d8f9500b601ec89e806d006643dc000912d00fa0a4c1488097210101f603e80850cba00ec7ca805b00f644f4a94822100da00cc87b8001225a447404e862b0cb2204c4d589af25164abc05390812a02054449d916101b61cf42fa80b78946406a053c5f710a5027601d8f950a4e021c0479080812f3cf48b0408fa23a073c8a4910b000244b42fb804100763e540368da32d12029c1f28676810f447401990f700763e5402d807b227a1daca948897088601b4000912d2a0245842fa89df215e59cca9594350591021601d8f950cba016c03d913d112e0dbc036803321ee00048968073013a42bc3178659264a26ac48f93ed21020a4c682911c80fb016c3a487a300763e5444b90572a5101ee44b95290e920884a2087710a2a1e8c42d82b080db016c01d8f95000244b426b806d229e13b426d9149227a1dc403d90e50e925d5c2e487a280f7016c01d8f95000244b4036914f09b644f427691492cfa406c26b877112be45642a882c32216051412194770e8a011c8b08fa721020e0c11e405b8076016a036c4d700763e5403690e5009201ec89e80770ee26054058407b915a01b487284d7000244b425f84d9229200cc01d8f95009204ec3a4881f097643dc88e94b1215e0ebc1e888971b5a0c8cbd59689301101b6456911d09ae00ec7ca8001225a08a4885803f227a13648a488a71e2e3c7c8b083a30d2642041be93e0807f0004896804300763e5403b89fb27ea229c857908122c207040a6806c80770004896803b223a2cdc01d911d000244b401990f700f600fc84081cd00c22974061403f80fa1db403d803b223a00cc87b8001225a0a4c872910b053220844549161007e17d49d49159292e269c3d482bb1206591c53b800702420b84183403f800244b43a08061006e45842fa93a914ba525c4d381bd038e0b0c47690af203608d40a8804d007d01f68ae807d22b21e9c000912d0e7200cc87b876500f600ec88e8061006e087c2448f37010a0a4c872808722c217d49d48a5d292e26744d381c724ba27e4476825d279220ec11a82fb1b6225dc8324087807615ba042c03321ee01ec000912d00fa456439c908100c22b5203ec07b0076447401990f700c20004896807d21ca0a4c8408ad50e7a45841ca824b221501f601990f722ba1d9403d803b223a0184000912d006e3cd43a0910b15aa0a64413908100fa4524042901b263241442c482d3027a44f4b0f90af03b2021c15d949925f1021e03c835706ba0bcc189847904ba10b44ae83bf13622532042c82705c60134a6181430ad60d5c09b84592e2203a203ec07b006643dc0308001225a1d0456a90812216209c01d911d05321d9401b8a81298a406c82882e3026a0214b20835680f725e401dc03321ee0184000912d006e01ec01d895d120226c4af98095229e071485789fb012101ee03d90e5000244b426b84df09e244f48a48771029500ee01990f700c200048968037007626744d389032be602548a781c5215e27ec326403b807644f403d90e5006643dc0308001225a00dc043807d20a2022c2c3914917f2024c04790af13ea03ec250910b2102152c147965122b1023e01990f700c20004896807d007644f4045807b21ca27ec8a793a922c2023c8408ad528021ce42a0915922160b7440c408faa020a3c885407d807644f403d90e5006643dc000912d0b1216448a4915d0eca52bc88590af051e368c4fd901b229e1534319940122b25944840403b80f64394110803321ee0184000912d006e) (q (ReplayFast.packedGroup 6 0x1b5c97940758e3e1c5c58c406d962a2c1c3dc8af280d7016c0c14063889a113c55d405f964e035c5d7405d8e4a1c7c38b872917825c6c5f6903116b5016e021834f067a1fb457a82f522bd015e3f695c2809f1a542df404d819a4072024c6430d79010e11180070086032419b834d068629145268a43089a10cc15585cb2ec25f342318a5914925b5c06b965b12663c544a990088087001c520404188ca08ea01fc6d7119500de41987a9106900ce0a6806511b500be03280b911c500060199155000244b401784f71f2a13bc8a484dd227a00dc872887f221500de01b911d005e135c000912d00664554277914909ba44f402f84f3229e13dc7ca803f03be0794857908125de252492e94af21ee018c885403f806e447401784d7000244b4019915509de452426e913d00be13dc7ca807709e6453c8858063028a43dc9ee80ad21020054977894924ba52bc85786470b124dca01bc03322aa0004896802f09ee3e54277914909e6453c26b81e914a2442a017c03322aa010c8a4807d009244740198001005e00fc021852f2292442c8968f95006e45543998fcf1e224144857804d00c243dc111877f061e5c5c020827722ba43943ac8ad7101615343c3901b140235cc95c92ef21010136019803f000200bc021852f0a6a3e54024911d225a455478890af0c8e00dc8a48fcf20a2025457e81bd0396406c0d98a8c809300cc01f8001005e010c2979149221644b47ca803722aa012402b804f1402281494589012cb23a1c9ae80930a82456480d85a9009a2fe2027c0330002442c024912d28aa4552021c02f1f2a0004896803322aa1ccc02188f912024bf450284c500d9010e0178f95007e00cc8aa8001225a010c28585890996133c8a7905100ba4de44bd9081037a071c9fb90ae80870004896802f1f2a00cc0429154808301745b340358b0e14c2017d10b000244b401991550e66013c8ac805b229220442a580350f0e1c8c3098a0113fe00bc020804320364a2c92e908121ca04fc16d849d2baa0a34a42916112760e4c2fa90af223a453c3d681e528f643da01ac03322aa1d7c3ac803521ed016e01f803322aa0004035912c809f00fc0199155000244b403a915d00b6452429281450b0e013a02dd68921ca01d48ae944721ee016c01991550ebe00048968043007e01ec8b08a13229e144c048407b903a1ea4000912d008600cc8aa874b0eae0004896803322aa1ccca5a86130a82406c17187de80eb0004896968921ca010c01f803322aa1ccc3ac8075296a1e1c2a08a0113fe4a2c95c92fd141e598415d807b2292184c80d8045027e4dacbe880e920a20094185876f227a43dc289877f05024ed4a3d914f04e2117c509949b05e6458484087e30e96078c55087a50e56210c1e7407b807e00cc8aa8001225a1494287914f227a2b040f3407580664554000912d007e202c8a4806b8a4a0514287804fa29e2ab489e403f800244b401991550e6601d403d913d007e1e243b1910a807f01ec89e8075000244b401f8f95006e00cc8aa8a01140a4a2c48096590a8201ac80d8083229227747e7915920a216448ae87591016442c026c001225a00cc8aa873300ae013c5a5897b21ca013460b9080810700cc8aa803f1f2a27fc92e807b227a01d404391592216015c2c480830b0e4574045880304fe3762041c03f1f2a01ec89e803322aa0004896803714024a2cb2c854100d6406c885814300ea015c2c489ff24ba3cd4411808b01061dfc13982df01d5021e035901b2c9e442a035c03322aa0004896803f1f2a28049458a05120201ec89e935d281601ac8a4407b800244b401f8f9500665f4c8aa4075807e3e540199155000244b403a807b010b5f4c89e407580ea4524019915500fb2404502966b22c901ee03a9149223a0004896803f1f2a00dc01991550e663f3c7889051215e16448ae875910161e241e08a0120364a2c03d914f2a1a57cc84090f7044635ca03dc03f1f2a00cc8aa8001225a191cc0d93650e3e43dc6b98db90396420203ad11d000244b401f8f950066455403a89ff140a3d3c92e913d12023c4485785870b12414402e897b0116074456f936480eb0004896803322aa1ccc9a7806d8f12017c89e406b8b12414202fc03322aa1d6458d405780c2017c87b9411215d0126019805722a900fe885806b227a00fc87b82812d6e406c024914f00664554000912d0f7e4e3410840498066455401f90f700d644f402490e505021d7403a93f521021bfc01f90f7288e0a0403581e928523c5c2cc40498fae01240199155000244b4a2396b7142a05148ae901b20a2452440589c880d7442c01f90f726ca18ac3bf807504460004896803322aa1ccc14096b705e24f6ca5f905107520314031914f00d642044cd89a711da01b402490e525de4474a1890af00ca49d2036c075044629ec01681ab06d2056a035c04700d600b40aa865680c75adc14094bf018a0c3417993db07521dfc178905126ca18ac03a82230066455455f8647210242bc0a6806500c6447432281c106d20664016892700924ae497790e480c75adc80d80b9000244b401e84891e6a2b1c9cd90e502420874471403f807e439403191592d12442a031c03f21ca00cc8aa875f000244b439980630f0e28049458633203601b489e8acd2eae04fc885406d800244b401991550ebe) (ReplayFast.packedGroup 6 0x94258862083b707e40fd848909163d2c7a384d1026312c4012412faabe04bc0988bcf0b8e077c0cd8bcd03ca076c5f341e58d161bd20cec17b03662ff2099c1952dd240dc31c4131825e077c5e78a98825f077c098865d025e1a5c345821d153104beac6812e82635604097d55d2abe077c097809d153104be32e8217033604bc569817b0d022f5a097c2110cba085c0f2955f033616bc04681eb026226d44dd80c724a6246409780f1033a16e4950813303c63e220cec1df15b21a04227819c842f0844aaf81df013a2a6410b865d0d1608760d98be6842f077c54c819b179a085c3348ba317d1085e0ef8a990336085c5e6421183be5a6452d41f388d2022a0f2c1df17ee21540cd8be103e61a2c0f241f383be5af45fb41ed856604ba0efc1df0422066c5f081ed14de07cc1d341e5981207943378aae84371fb49af85c527961bcc99c877b2b69085e0908489091602347c5912503c644ca108d58103e74d840f9420b889a113c55e41d983b229d20f9c65d03be1a5c34581e483db168c0d041eb8912122c046850083d312dc25a8011301d079655781b3181104c60468489091604c428089b71229078e02580770159077e36881e32aba197422781e502f6077c34081e7a6a22df20bdc6dd02f640dcc0241e5aaba1b440f193511b0e1a5c3408a851516010c55141e383a207940f1846903cd078e0f1955d0d2e29d20f3c8d509164a7492c41e5833616845698dbd14a9078e3258d8715862b2422581df8d96077621a83df281e55320edc66f036507660d98adc83af0a6414b853483a316a40d041b38912123c0d8c6c902ca3fcc23d41ab86c65baa0d0c489091a5d643658ff6833b2a64b5d8be883371b440274199adae2cd20c4c93508f5061644293628307178c244848b099655947a591f903061af2092c48f091a1abc4a3893d041e049410141838352067c256853f0049060605281f082f7123c245818d0c7105ce21e931e82c323643dd415b86c640ca0a5d28516a5051eaa6979d20c9050e246848f130904fe22f95ac827b1b4c43186b70c3e49ac2f287c9004d04ee36888ab114a562a09cc6d1026e0ed425a41378ace5d7a09ac7ed0b920d243ea8830824f117422086d7024d04ce2dc9354825704ac0b1816d1a3104ae67981651d3104a63d497da800f001c53c4127800e0ec208dc0070791040e00383d481ff001c24040fb800e35ca076c0070c1903a60038c0481bb001c7ac40db800e223a06cc007030903260038774818b001c17640c3800e3dea05fc00701b902de00389e88007001c00140af800e1aa2053c007056102760038bb8812f001c0d04095800e046a049c00705ad024600387e6811f001c5d9408b800e066a043c007175902160038b9c8107001cb70407d800e2e6203dc007171501d6003888080db001c5bf405f800e05ca018c00716dd00b6003885e8053001c5b54027800e1caa012c0070059007e3cd93d2802f221446b400780621e7c018910d003e009400380170052089c1108027088a4b440be9644804f00c41058017005205ec013875b056a017c0b1946b303e1fc43da8a9700b629fa02fc03128d6607c3f887b516e2016c5a14027806241b2012c007006201b400f82250062082c54780170052009422292d12eb605f45da80ed00be009a003c075000e00c439680c880eb001c018825a80db00c488640618d9a5582003c031221a00c4036806104163cac11090d5000e29043c68af515e60aac57f81b1089a10d49c1882901de03c4222807b0fc22be458886c5123a0c141ba97e512d901b6018807500c300c4030879f15fd018621a806d1566113c018822308e2263c929818100c22c448c48afb24920edcb7491d3110a2c2a036c1811622236458a806d00c3118c030406d886a2acc227846b15f601f44a09253126a263c925846d02ba0f5c036407dadd256e4585407b8da2176c37c407588b61812036cb3b1f3901ae201899480c34a44443978f0435010e218829e806301840218031002e5f14031d76100bb106c46f40318062010e03080430b921fb4bb0935f105a106c44d88c4806300c4021805d0b92007a02ec04300ba0d24030405d802e009402e80ed0fa6018600f803080bb1ed402187250e2e01ec3ef833d069e0d445798b0715ea2bfc02dc0d72e125b5a018c05b00d601747398dcb00b6017436b8537008616f411180290e52088479c90f921ce00c403180610aea230c15085950d7a18649dd85ec80c700c4021805d1e721b5c2de813f25e601d49aa4061a296150409081471f2e15c412a912e8063010c02e85bd00b6452c79d822121ce088c87c86d72d3214dc09080f1027204d47cb902f203a4bcc0308031223e0a648ab84fd0ad900c611190f91f2e0184018822121ce0f5c1518063118e458c22294d506fa25445c08b87120216ac04940639e721c5c00b88c124fa04aca68913f0a0e18649e9405d80d6016c021805d2aaa36f40218063068229ca031cf3924fa04ac11090e70e4a1c7c38b80170e5200943ef80ed22b6232480e86bf0da2017c16183912e3610d433c8ab680bb016c11090e700d6010c3928717002e009420d84472d721f7c076915b203a01b41618335165a018c2a7805d0b8e452a031c6c300fa10d403180830b4a19e493b8ab6810749dc59e407d978e2c9c00c8b4c80f7)))) (q (q (ReplayFast.packedGroup 6 0x5a74442842308ce2d3cb54809d1762006459495a70192092e06296df01b904e6049817b010a09cc22e82791d262ff4125823726a25b541fe886512fe1b5c036874f17d2569c1d185a5166a057406b8138849702140bd809304e63a4c22e824a84f302140bd809304e611740cd8e9304975b6412f419b8496066c04982790b4a361c04e8ad902662e5213cc27303360c5413a42738496066c5de8acf04e604cc6c38b8e84e72ef404986670cca09545488bab10c63c24580424b8336024c3628489091a5ad4439824b177a09cc13a82550daa51ac05786bb0f6a2ec459481e50aa509ce04985a5013a2ec2125d6b510e6066c139824a84eb024c362848f09163d0c31b427381261b14247848b2d5a049c74982610c6e23bc4f786e70b6216941dc8a5a8497024c36296ad024e3a4c551826117d22ff42d281650dce504c129419b81261b6436d819b15c62ef42348127228a4a5c0478be916aa569c00c8b3483373ffc5d18ace82f7066c0bd80852d5656e4437935f177a2b3c4398272833705ec04280930d8a123c245848d17923ffc60a86d9049621cc1398aef033618fc4eb8e932d5a24d44c28c09155e104416a427381261b64247848b04e5092e0428629179105ee6c3817a834300a44588795070e009a0bdc085171e21bc5d3408581262364042844b089e05ec5d3978f15dd05ee225844d089e05ec56487ef169105eebc788872d1e082a042c085012623640bd88852b722abc34481a1171208d643282748343021404988d902f60a14adc8aaf0d120c9c9488ba708360a2c811866b10962f840cec8c70d620612042c19d01262364247848b010a305460486d90cbe0a2c5c493512daa361c36b8ba717ee04cc57796b501de21cc3d4863700fa275cad389352dae2cfa042c19d012623640bd86c5046a0214371828f03422ff459a97ed170a24dc42589cf04f1068604280930cbe2ccc7398be7034204d452f40858522024c11b86d904960a2c59095a7010a361c561813316c9092e04986d91666569c0428d8715ba04cc5cb423797fa0a2c5be4235852208dc147828d16fa0a44125935f01261b14244848f091621cc43e88830c6e00c44eb82351185092e04986d9091e122c36b8d8716e62d94b6b81331266092c5614291a6a25b5422288650d621f343e18dd700fa108c42488cf0fd200c2146c28f17fa0a345bb893326a25b5c36b8be6851f024c12f828f17fa2ddc332840310ca58145e9428f8126197c3358b7d17ae100cbec423781261b1411b8bfd15465fb414589370cd6273c5eb827910963c245864237886a024c147865d04be199432f8bd30f362fc45cb83d9281e1e6c04995cb2dae297c5f385cd014a5d6c3f585570fa65ff420f8857105a1ddc11b8026851f0a2c14689332dae0dcc5f3428d8126123c24589d52ec618da145c0932fda05b449b89cf04a5067604988d902f6237c031841b155e25fc349819d062e219c047419d80c6102c58b417b83660a140ce8093091e122c03192d1182a2e24333817b022a2bbc1258932833b06cc0de80931812097c0ce96ab03b10a16193969d0836237c3f68c08800f001c3e687c301b506ce049866d03650a0e2de93c48503080413fc15d0ef9024e0978281050a04bc0498c0f05062ba436e827f18065b140998b830cba198c43288b308062aa2142c12f0126303c1418ae90dba123c2458873110e09cc5d04283825e5ad443e8469013a023cb55929717de569c60d8b5d00322ce213fc12f1d262f0c36a93511706024c607827f15d2010c140cd87174109fe0978e931786237c2238b390daa4d445c180af2f1e2fbc5d0827d889617ca049c885025e234c4678423083611742338bc316ba024c09788c70d621b5c4248bef118a04bc3da805b16721f6c06e4093825e0174601888511a611745e192911742233c425902301262e0a02ec88500ba234a041c8d52c2e106c04186bd0f56232213dc44d13c109e6244848f02da180a0efc6d303bd09d620188b284e70654b7490370c7d09c636a886326a23f4a12fc2710cda097a138ca9f0cce2ff2137cadd0cd62b4a136c489091a1b0c2d289f12da10986130866d0cce3ffc5fe4261953e3ffc12fc65f1545097653a866715c5096e532865f14bd0966571865f15b909565de865f176d08762d3821c84a7122424786c10bfd093e22582fe8263123c24686db27cd03feb3b80ff03f607e47978109026109369cc96b50c921944915424b93aa18dc43996b4849324ac51388788267123c245813284875ab456e423daeb62bba11ac84b2ef908c6247848d0dd208c44f58411130d089e11384a484671224247848d1e924f9a118c48f091a0bfc20a93e6845f0ee452f42278bce021a112d7b11665088e5db812717cd088603b980f260d056e1f5815a842f04bc57485a510de2bba0f5c48f091618dc9438fec8337061c9cc41398912123c2468216825f55a409781392abe2a4209cc12f2ab62ef411086c902ca12240cd8bab0cc2123c2ff89d1137206f42f795532aba16740f58a4f1b0e192c09d85d1171e2da40bf813907b64212110c12f2ad22edc3459569025e54ec5db421d8772299210bc6c70aaa1c542ff42118912123406786cb0aa907b6228818b01f207b20f2c9c5127a5b5a0edc1db2ced077e29b92cd0bc607ec0fc81df03521344ab241df80be) (ReplayFast.packedGroup 6 0x5aa403d80a70f2a20b207fd29718c1023e0478c87089e314c93b8093813a3252047cc532ad2328436d886f194602140938c94810b2f74b68400988d249644b080ee800b00145d1808f0206021404980ff024a21cc0978009176e050c5de412f810a024c5cb81431735002621a812510e6023c004808501265fa41ec813102862ddc0978291181104be047808501260494439843500125fa41ec81310286112c1128085012604944398131028604bc04781391ce62f9a0a1c65f03d504e604280930b4a09b412987b50cbe5b545bb4131825e02140498b7d03ce5b5414886d70f6a30541368be8825f03fc0028103010a024c36c8bbd173636f404e844b14ca27845f44125ad6a001207fd78f0009023e04781bd000a07dc0428489091651ac03186d52f1e02bc0778ba30d761ea43ef874d240216342c886bd042a179c24d408f800a2e8c0428093011e2a8c36c946b00c603fc3da826d155d023e04780ff80120014081808511be5e3c05792d1085e2e545d88a9316e5023e00281030126023c36c8bbd2d5630546de81d114c9023e04986c5091a123c0928693025d002609c8991126a024c098924b02ba03fc004899713860214047877d0cba5afc5514139932224d404981312496057407f8997138602143628feb2a9a1df436a81e6826303fc00489971386040c042809315223fac5de88170bc619f413840ff8012265c4e180051746040c042809304be5afc5fe8bbd03662a8a004c991126a263c4ea8005010a024c362848f0916123400480ef2d6a21cc07f86d90c7e261c0c38f4d0b22085207fc005174603bc234810301262ff45de97ed24962df40f3815d08062194b6a84450dae0e8c3d48dd7048a04e2004c991126a1a4c0474005800a024c362848f091a03fc57186d90012263c092c237130d00260028093001203fc571866515a6096412e8103159e10d4042812515925fa41ec8ac307fe2ad2092c0050126002407f8ae30cca2b4c36c82590cba1b14247848d110e0494139412f9266023a07fc0ff000a040c5678435010a56dc1058470824b002432e800502062b3c21a80850912122c20a846f07ae3d347a48507116d03fe4c8800502062b3c04989352496002432e808509162214047826f15ba233cb5484cb02da17e43f98ac3005a48c2004c005001203fc5714009800a040c567808501261b143868009091e1c2424586d92d7e08c44f589ed13aa24d431c863724960ecc124819681ff001404981250daa04bc07f867f03be060c56c859f15a503fe0028093010a0494097848b14ea03fc56c859f15a6132c89f412f824a00140818acf010a024c37689ed126a09fc9254125800a2b741458ac3088a040c56781d9010a024c09286ed025e2b4c2d5859f047a2b62092c00502062b3c9488ac908960a2c5618435010a024c3628489091e27b44fb8935139a266492585fd08de057442583d70742108c193410382620014092810308d63ffc7498ae30486066c1458aef05222b0a098c005024a024c7ff8e9304b104be042848b0d0e132c915412588ba4964042848b2f4203ba07fc0050912122cb3b81db01fe19ec51e8ad31e623cbc04681e31e19040e7498103000a0214049812f024a04c409386ed153229d41dc89ed146e26f4108412f8206021404986c5025e123c245848d27ce08cc7a98f4d0a0a3ffc34d413188d600140428093024a1bb44f689bd139a04c456e8223042208ba098c17b012504960938005024a085c56c4125824e024c36c808509160494126821c824b024c1dc96ab14b616c45fb41039d26050a074c74701b90016002812501d2024c36280850262104436d86e913da24d414040e9800a04942f186d50cba096caed8103118e217407488cf1126020a074c0d901d2194a12dc5e30daa230c464886d0207106c21081030f5e235212ac0a303e1049604980850d8a049479d8130824b0214245913f010a12248978005099604920a1c2610125049604986c50db6123424782370d5e24f44cc8133024a10ecb6b814301260954335822284ab2eac0938bcc82870214bc44133888e39cc25a975f0ea22312092c093166619ac5954005810a3cec13c8275000a024c099825f0cba1b6c04286c5091e12343578143128e26644f686eb04aa113c924846f024a061c1eb825b03e202940518de084ab024c002813304aa097a13cc005012604cc13c825e84eb0014049813304be09d413cc43504ab2ae412a427582ba024c36d80850d8a123c246820112663cec4c34133800a197404986db0d8a123c246813304e71abc49e808f90c6024c36288df28d6106c217820102ba023c3124237810a3cea099c0850912237ca358f490836023e3a6800d92fe023a002c0930db6021436281310dd227b449a80050daa00340f381151ea61a4c551400d800a17bc04986c5010a04c436d86e913d62754386848f0e121c0c24581330c6e21e45108a1b109a3cca002c0930d8a021409884110db61ba44f68935040210544e689eb13aa1c342478709091608dc80f81330c6e21e4510891f14360014bf68d87172d001604986c50e1a12240068005091e1c0c0b7884f0bf908de04280930d8a122c11b93512daa08cc7a68f530a0a4b1a0c0c6910301094e04986d904e9066636a8029118505ee0b28252827306645f44085810a05ec09c8fff064e)) (q (ReplayFast.packedGroup 6 0x54e0fc815285a316c42d38e6e859b1a1c19242c986c2058c6b3424b910a0c9cb4e84232b4e092c09242c19cc620246c042bf8daa28aa010cd7b196200846bc42b58a56012c29942b384b25b52158c44b02010abe6bd97ed1ab90106156804085431f54a35429f8b4e09c214bd7ed18d10a560fc97bc8527597c614816318d903a626597a52eee03a4299428f83163eaa146c5b10b4e3b920d5c3eb03550a2e90289931f5a47da142c7910f2e009a140c5ad2f0109fe2f48848835310c4549419f8352067a13dc5b11d4902b603b904680e302b497b8071042909d62cf86e4833f067c01242718db623d4404425dab4e013c22e800c847b34b43368f0683d708f40f58f0a84b7098c1f9836a823b5c54ac3404f823a4d84027424987be058c3de42378ffa38ba027c04f2d320472119c01919ad089622388de809f4a5c027811d012608947818e79089a10d4bac8935132211b43258ead045b0f64115cd871da10896112811d0126013c735844d0456557c68f422b8c963a8421a81dd02c60f7c364846d1df6264443189352ae2090c0fe42258456013c117811d0c96024c3688d87024a08941168e451be617cc729422d81f22a72115c11d01261b4435d8359046d085e00e84d4809f3bbc08e8ee10126033c3258e9116a624e448b86d12abe344410b804e823b0474018c7ed2ec24d7cb5486b3083621f403e80312b4107b6ad3807c814f569c5c288572d52029a0d1c0eb048640720cdc9630862113415598031b61047608e825c825b08ac1168232823b024c08e92970336236473c8435025a38dcae582ab126a19546c389910f6a3b4418d96d507b23ab2096ce732b4e04b412d419b9dde397c1248e19003209fa096c469001904760f68093033604b477786c503460cac71b924f08960474ae78ed0834702246cd412d833607b4049828104f60224096827504e202746c6412daa5e1b1421a85b104865fd449c8935122e2644096847101e2112c10a81a31c1a09c47624281812616c40cd86c504f6386406695cb2b8e24e435386db138235f4a978ee10f72156213dc19b04a7119c0d9419b8126094c2d881eb1dde39e421a86c5011211349288d9b08e2066c71b42538126094c1408e79086a1b143dd844d24a209ec6cd84711c6e3c0c0cdc1f71322066c49a97f885035bd40f68e732b4e04948a5910d0bba0d6c78487a110ae22fc06e972684a7024c14082531c310a060498249849a092213fc09d1dc109e694b8e5e83db02740f64275811235120f6c09303da03ac121900b252e0d62139c87d012909c621985b10d8603443dc82732da21a9c2ac89c5133225a41384273886627b44fb8963133209c613684132f6109be0b381d484a703345af974304a509b606887b90595098642281590bd907b694b81ec84bf27ac92991471b0e3ad20f6ce7304ba0934049824904b623640f6910c84bb03d404942598fb61f2c01341ed86b6024c12680f51b0e07b2124ce5f1afa09247398ee083db024c0f68e730d8a096446c825b9cf23c0c1248d9a84b308bc0da90b104ba09640ee825a84bb278468f425b88e6447c4c7840124a639144048d6484b307045ba41ed836a024c6888eef1cbe3ad46be818b03da16c412490a71db216dc77042539cbe29f46be424d88d206ca124c5a716f509160d19579110e1242108c44d042108de0758243201508ce11982368283102422d92650c52288cb1a809f801a022c0a0809e8487033c0668e28847b16c4bbf41978f3a22c2019c19727a500160028032805f0014017400f800a003a11bc0050e1d08ce00288e8846300142af422f889e11346ab4229ad4a55cc95042259aae366c00c8d448447058c0b28ea6843b0d1c3c94217811a44220f6c08d0b5e07b2027c04f1db108462258e5284170f7472941b7ae7a49b40db41eb8b62169c78141e7822a3ab203dc59d00f502260448a4a83c71174ac841dfa75a04520ecd54d1d0907460c58bca82731ed402d40ff888e030a049c093026203fc64384350126361c63e844b18a607640e88c6f07b2596c2368c95132224d4bf68c9b02720d640edc4672b521fd4469855700f907666c38c7d01fe321c22581d118de0f640ec8c6108ce56a43fa88d300fa155cb2d8c9483b303fc64380931b0e31f41ec8361086a112c155965b08da32544c78991130224d43518f412fda5b3c09d8c9b02ba0cc437d41d18c96024a07fd5690127023c650809301fe321c46c8ca300c60a44b778b85193631bc1748c7c81ff11740d980939942023c629843b0126321c46c8ca300c60a44b778c9b18de31f4bf6844b07b2503a049c0ff03a2328c00c809283a3110422e86ef188105ee3da839f04520b32047c08f187211a40bd8c530367569c006419b8dae49ec29b87dd0d7a21042be94230c321d449648197802a17b20bdc08f187205ec64396ab1946027464a8183a4ee1ee406b96d70826586cbee417b811e30e422d81431942412409396ab192a328c2d297788287116c220905d0b26557209cc68b0b9d040e2269136811f023c08186db02623282081c08f020604c63688125ad520322081cca1011e39cc64a8103190e0494651812f8b4a0582092c1031e7632840478e73192a1b2c6438435089e1f54a35915b16ea11c43dd90f1193615142f895aa8207023c22e9335188101ee9af87ed10fa) (q (ReplayFast.packedGroup 6 0x90404a41d98f72552203fc4692f5e4e649c181f708824124acc80c1081d01ee00186c3000e01ec03f81d90db2199c37489ed126a0bba156c33504c656ea0eccd7d1dde1b6c18396d080ff1b0c03f929706ed01fe748816300c60b7a03dc003000e21bc03f807a81bf0d2c06f407f8d86199c36c86e913da273449a89eb2dae0d74aa68e931bfd01ee36192971d26361c1b881d90db6351400c8d5680070dac03f81e308861b0c003807b009e31d436c866724ae3fac61989eb13da07dc234938327325ebc49a89cd2df228ec5e2835d000632144389785074a0e2c1d0407b80f608ee234811588862194b6a95a70f96375a085c187200901ee003957d036a1b0c03d810b0d860d6c2d28eee80f706d4361807b0217042c0c790b080f71b0c03d835a80ff0dac00382cd00fd042e72583411ad501fe3618351068a045436c8667055a119c19786e913da24d41a6925705ea07dc0858215063e01fca12823a86a3013c1738c68822b1b0c1a286d90cce0ddc37489eb13da275449a834d031e0894b5a887324de0454747434d822a39f21a2c6c31d6a0dcc4999253122209346be42cdaa8a0b320ecc6c306a227ac4f69253126a07648a3834c859b001c1bc8667087e1b0c1a282cd2d6a3a4c0bf8293213222740f687cb11890b3617b82cc86f30d1404943518d865b441a886e886ef1b6433386e913da24d408a8d5d068238f21b5c46303650d762f082d503fe05941b542cd8db2199c37489ef126227b449a82cd2a9a30c2166c341059a0d721bad54d1ad10dceaa68e9086e308f476892571b35056e432815a86d717fc208854686d31104aa741a3812608840d1435d8cce1aaa1adcd7d092a3ad2118c23112190d46749823c869b55346b24347916e0f3c1e6879d0f1e5c5a1a0c455203d0bfe1ef8340850b112c2278d6e838710d436286db089e070c37482ff050a0b3a1a1c5ab1da90d061ee8e80867b16c4ae34337aa9a124c74f426f87b609ba198d54d188d099e1338cae86575b5c66d43178bd258620e7c0eb062d001eadb800683931df46a141c3886a073c0e195e1126607247e241cfa49610d40e181cf2bc10c1e4fb899913da24d44f592530d860bbc1839248863b1b6c18e43218316114c1904267821e099a192d54d2dae34ea003cfff000d0c2e36186db0dce27ac4f69253126a451c18543238882121a190c1651f310c763368b128637167c2d38c4c863355346fe4317819e4072189c1870623170c3fb430d86960fb2185d6d71bd90c26211819085fb215c01342e3adae3842170d6d718ad0b66b6b8d48859316942d38c2c856b36442d58d82850b070432d427f9dfe0f7435c4007ab72001a0e1c6c5038509a621c82c884b7117c12d425d88164a3a0b9c45702e50886125825c8413142411041e3887a078a0e8c3d9041106762279038830b10ec32a4069837a25ba02ec6dd127d001e0c2805d000e01a437188d91a46092c9488327174638b4764841b1b2210cc1ee818b11be1ae477f4069830a0174003859d110a092cb4e80c5064e2e8c211841b00d209fc46f88c5033a0374baf88192d4e44bc8ab83d709de3bdc2d58d830d423bca0cecd170b56348a0c4c44d089e354a0c2c0070b4a167c02e81852b72346c733844d04964a447128ec107ba596a0c2c0070b3a2e8c03440e9889a113c6ad40ab88962f8a034c4cb0d0a391c44281852db64ecc56d85eb0bc65e9407480790fe65e9c14282d9056a0fe4012810701550176adc8007064e106c0348ee50b3e017476e4069864e106c2d585a51daa017606286850339001e034805d11b2001c5d19291064e106c22488df2fc6074417e86db04d20a440c4866d1ca20c2c72141898db62f2c373818b13da062472842699cea19b418441d1864e106c46f969d252233b466f8ce705220b8466e405d800e2e8c72d8ce11a9e1b0c9488e4b08a6062c5e5866d00ba3972003c0691746074446c800705c656e4134430ba66e451a134c3270836237c4429291089a0c2c184865d0ce219b477c80c504d24d8a185c6c30d823bfa184c6db17961b9c0c589ed03123b32171d5b9064e106c691824b018a336c09c88c4800f001cadc83270836237c948844d1aea365c1ee81891322092cb638d48800f4a4465d8caf2d3a0c9c0038291083632d465682e182fe408c0b6884b20ea206c46241d1861211541709291064e106c46f97e705c63acc0e88ede85c71154193841b11be4a4417186b1118e031643080c485c70b8c36d8bcb0dce062c4f68935049646ea184cba31af20b84193841b11be35ec336969d252235ac36181650612357417a817f15d60f6c49b90751fa241bc35289cf0b0e1a1445685ff20e635dc26e907886130a446c08019049634fa170cd0d05c200641258cd0860f10d492581c12bc10bf6adc8d5a80d318ac442969d0002452c2c5858720a644fc0348767099226bc4e58877106e20e406e886122c50bee68691471d650be6491800e85eb55346ae42f1b04211c2177d6d72a9a37ea176c44d2f61001e33e800728d50ba62ec902485c719740c28d0e85c356e468a40d19bde034472d41d18cda074216fc17f21050b360b18c58833f067c16642dd88a62f2a134c6b1118d06b613481ac85b7178c81441ad91320f42043c55b035a021a16cc52b0a66012cc0842d7a71e535a169c1c51ebd) (ReplayFast.packedGroup 6 0x26640db802b1c9d084634f88f6834736f403fc08f1b0e000c00381b5042201fa047c1e300bb09446c38003000e0174127804e80bb01740018251000e1b14749817f011e068c4f6893503be00a2047c08f0442088c12180eb200109466c38003000e01740a28251049f199c36c82e71d023a34362843505fe093a128cec50d8a3a841588ee080bb361c00381b500060174108c1e7216101767628d8d1d420c7402e807e83cf063c0c68d6e838f0b4462e410b82c6059474f407f9dc2070c6c6407b98f20334705405d9d263bea014c3370631000e00180290062236402e84692d6a21cc03d807f2f1e4b4408a93510216199c36c86c3126624d44ea89ed0dce16742d3821103ce04340e3863c821711ecb6b8e3280ff5e3c33386d92d6a21cc23486c3086a042c2d382510366079c10880ab051e0f740a3807e851f07747444251af1e5ad4439822528d61ed494b81e7047a112c0a38e0500b6392211ece570457016c70841e7830e063c10a810d18fd042e21a86670db2125c1288e89044a0f740c7807f8d723aaa03dc003000e00a4018805d2d6a21cc23488d908d6013cbc78ed101560f7403d81152cb638da03dc6c31d5a042c0a3405d800e000c014803111b2079c333805d25a2361c03d8d751b2e10d403f407b805200c400188d9000e079c02e92d110ca60144a0893514ce11ecb6b815d1c663f9c6f2405d8cce1b0c02e859f252e361c07481b500f635a47448e9d031a10d41ee86b921521a3c755407b8cce608c1ba8d75126e063c498823680bb1b0c02e807a83cf366c36d81e725a2361c11e8f071da205941ee828e83cf1b6c11581e685ab0f7c218846c859b0f74160c433089a11b211bc3df13a501fe1ee8a6a805301fc00382c10052169436182370db2199c37389eb13da24d44e682ef2dae0d749688e1680530b0403f80df00621b0c0038eef1c3a1b6433396d7126624d44ea89ed0dce16742cf85a71dba322408680ef2d6a14f410a87f910e6061c31d863d24de177c25f8eeb25ae4b44014868f1fa50b0612680de84bf24cc4ea963280ff001c06f81df00fd084664f82e118fe24cc0c789d524dd077e22d81b2828b575c03f40df8062001c06f821103be05146c041df83be169436d86c3046e199c0c686e7179627b42298935065d08de70c801904f1084601880df0d86001c11b8d811afa169436c86670dce08944f589ed042235ea11bc0310d86001c0ef85a50db608dc333818d0dce125c5e589ed0892103449a82d5022a089474742378db60894773825f0dcd077e3618eef0cce077c94b8e6308aa2aacb5d8e9512824b4449a89cd1dd607fc2f081650a9a17fa0efc18d0cce1b6c36186e7092e2f2c4f58e9508aa4b441988e6281bf001c16081df01be05162d286c3046e1b6433386e713d627b449a89cd064a5b5c1ae8144846f351400c92971aad037e220845d1b360b6403d89330b4e275461d8e9311a6365c4399633031e35d406f8d3683bf0b0436181df0cce063411b85a5179611546c39297061508de0ef86db0582361c11b8941126a0b8c2298e932dae38cc18a823e83bf001c160845d059a16947498d8710a21b0c0ef42cd8db638dcb6b822b9266494c8a3822a858311740d9407b8cce1b6436186e7092e27ac4f68d69126a2734968807a84db4a5c72441df84da19b47658ea703be2442136c6db0dce125c4f58e8524a62442128c6c30dce27b449a84972dae381211bd1471f865aea10ec1632e39084649a89cd06b9082e21e954e83b310fc10e41a1831e06346b5407586c6118c44392e726360facb4787e50fd2068434d8346806f1e741a783f5106620d401b87cd00ea22c442b8b9104a1065e22288652daa0fac1b187cd0f86064403a8196839f0c24b6a41c7897e4b5a0d1c6d91fe9040621980218b4a19e2001c02100061b0c003843500624a5c6c381010db23fac4f689f7126a2664b6b97831c2237b42d281028203084408081a32062082cb6641a39c1a38041ee92d1046d05169688d42814f16940ec80848043000c3618007014e008436c86670dd227ac4f69253126a601411281a303664a5c234847b1aa9008623580a70dbe013c1128d87036611a401081b50b4a42c4886914b028a170c7cb869b038e45420d1c6c30cce1b6437489eb13ee26644f689cd126a113431881a30b4a10d408141a3844a494cc02807b08d2045423d8eaa80f70d746cb40218386366a001c0030042169cbbd40218006169c09086c303461b6433386e713da24d403d80212f3e0084001812100f61b0c0d186670b4e1b6437389ed12c627ac92996ed203e104c224840d252e37bc136976105810086001807b0d86169c09081a3039e111c33386d90dce27b449a88df0041073e36180030242068c80f8449036501ee090807b039d068e00381a280f704841108667087e0b32001c003000e01ec17a831f05be1b0c36c86670dd227b449a96d7088a1b0c36c86670dd227b44e6893513d60d7446f8e1686835ba4703433193aa3bacbb69632863f0bd403d80030d86001c18f86d90cce1ba44f589ed24a624d4bcf96e9065f361c8dd431f9afa386436d808505223bba183d6d718a10bd60f1807a85bf36f404942ad821e0ab2166c45d0c5211fc452915080f7000c361800700f6024c36c86670dd227b449a96d7066101ee6de807a8483))))) (q (q (q (ReplayFast.packedGroup 6 0x38400f882c83ab0d3c1b2406b806201aa09fc187021a084a062c16303aa04fc02e406b83ba01ac0628ef1038e01ac062958f1de1077603580c518863bc20e7c6d7205d071e1fe844110a221940e7417b88765672035cdbd00d504fe108892e80d7071c0bd81bd03ba04fc428842300d5077620281bd027f5c4c09f417b838e310c0de817a83b7173434896e6838f03140e38e1b08ba08746d341c7838e361c0628d7f03b639840ee81471dc507760628eb708a6344cb6b893324a608fcb5d8eec83b7027406280191dc5036e225843301b503160ed80c5013a38aa0edc1db2a7a088a0edc1dd018a088c6c3843503b65c3c6c78ec707ba11b44c792532d7656dc78040db82c60b541b080da8447077421a80c51b0e088cb8997071d8e0f742368991126a11ec9688efc844710d404e97071cda3a8c17f8ec705820d840b180db81b62642102c55711be1a4c431946b083625fc3e4807d004e23443b688ae82d705340b5802e833724d4b0e81fd0d46066a06dc971126a08040fe838507121a8c16182bd058d02fe36b85370b7a4f149aa82950a7a134405f944501ba036c2f496110d79051e087814683bb11ac0bdc09d027d051e3ff8282818b11ac2a0813f018a38e40ee846b0a8204fcb6b8935132224e44b2893312ea035c219978f028e5ad476980ab1e1621cc1ee818f077641947578de910ca10040bd41dd9c725b5c49a89911266494c6ce844f2d763c2c0a3d2912b6e3b4c1668e7a818b11ac2a0813f018a1b2c21a81dd2f1e2e8cb5a8e0f1c6a21cc22583dd031e051c70192d11c6207ae33186b883bb10d46a3844f1b0e383c1ee846d03ba2644701893525a211ec71840c59b7a361cb8781eb064e106c4428423062e5a7406280dd118a5a9c1eb965a83d711ac2a0813f037a06d43a9909f03d64a5c2358355080242841ee823883d75c3c365801903ba5bc206cc0d911a505ee1af8417088a05ec46240838b924d7ca32942f0b321dec04140a3869e028c152413f827e07ac6de8d8e83d7049494b813f1cda3b8c0238e2b08660aac6c382371d8e3c0402196e91d4625049a888652daa100c49a89630d7e1ed410097472fbd003e953800e827f011c1118125252e04fa0d3d80d0b2d04fe7788e6103d6373c3658e1b08761ee4ac4896711e608140ae898d081609741258edb049e3ba2082c3f7110e069c05183352a62098ca8e829d04b604fc08282410049088e0928dbd008e361c11b8222849f1684ba7424ba8d6237cb15841b10322352121c40b06a905c60b88175004908fe70d80192b6e398211cce0f0032395211bc327110a5a740628689083622bc40c88c483671a1c1884125ab4e111cb5481b3024a108c0f6848305fa23120f6c6b10f96096445f81ed1091088e1118e351e16006494b8e768447088c71c8d9d03fe3b4a111d297044639546fa81ff1ab1088e00c8d471c1e010cb748e031282100c49a8a6702ba369c81a9615084600320ffd5dd2dad07ae06b8e1a83a7111406141318da204c20e8d2b5197d06e6baf88e71069011e01880470372071e0f18c428373011c0dc80f5185506e66de80471a2606e466c8cb9252e092cb548d87024a33ac0da87531a0e1ac479181d119f62194159887d2e3d06e60238d2f1a424a5c00c8cea808f55a40234131aa8e050a023c131008e348c68a8cdb0c96361c67e827d1a11011e94b8047036f343467081a380323342023d297008e33546728433055611343258cf51b0e340c1ec83610582263c4c889352fda260468e86a30d16570437d85c7184d011e94b955506b2011c154417d8d965fd20a9cd871a05046e29a87710a59011e06780d7184100f60da81b8805300ac0018007005200c403686670d8a361c01e84692d6a21cc08d88d9086a3b240c783dd008e1ae47528145a5a23bfa08dc6c50cce3acc0c780471d1a4b4408a8edf1c2a58cc4ed8492807b000c01580290062001c6c386c500da199c0da81e72152011c01e88d9086a3a9476492d104fd00f600186c5000e00ac03686671b0e079c02386d90dbe3a347598d7905f64b44229894112861a6c76f8bcb126a273449888ef09ae17840b2823f145e17fc0ff828d03a621d401e930e80db3b8446c8f02808f553449b893100fe08dc75940298346046c35f96b510e63a4c824886f028a110422e8003000e1b7cbc781b703be451401488652daa0ff4036874d0e861d3cb9288b907461a6c0a9817d1476011c10a88f10b2214ba014c6670db200a4499893513aa27b43739297038e07ac0c78451028e58cc74f41eb98f216c476441b7800e000c0a2886f03465e3c08d86bf1d26117436f8221012607ac7628efb1c5219b451895cb01e224dc10a8931030e28ec137800d2562376cb0a8ea083470514acc845d0006001c36283f1036a068c36c866710a23a4c20381b6834708840498d8d1d8a03ac121818b2005051622e8003000e051474986c51b0e068c36c8667043a078c0dbc1e7036e371210ec34b047106de085807f1ac2114c17b8f988347363477d86db0cda068c1eb95391bb5068e6c68ec506423bea03fc3db00bb0874aa6402b80560174003807f011e000c0d18469009e199c36c8feb13ee26649238c832b92045470a402b80fe11a4047800303465ebc9cc8007009e199c36c81f700ba361c7598c79086a3facae489f71c16) (ReplayFast.packedGroup 6 0x5ac77a417d805604bc68f41759dc20354201801900fa38620b9cd8d02e6100c00c807d1a8905ce0158cb682d702949298faf03e103f6b898007080621940ab40d98b6209c206ac02b1a21028e2f184cb0b86029429684ad033e14fc0838594812316941a1403d80ea00f40488ab91c790246048807501f9024603a803d0146024471e840903b201d400b8d4b0db6392406c8e412da227ac9298075012238f400b8d4b01aa5ba471d845701464cd46d540d99ce6028a06ac03d00ea024471e80a32afe0882048c075012239240b9812102d6028c5a080171a960a8406c8e42812301d40b9816b002e352c0518b41007a06f400780911c81003e21a86c5089e1b6cb6885a513d627b44fb972d24a624d44cc92492dd205f4237806503260f8405c80d5001d05ce03a8c5900ea005c0448d4a82d700f403a8e450d12028c110816b1c920a843ea83491ce6569c72182e91c8238fc25a866b2f6905ae03a80a3044210d401e8e450d12005c6a5844f0db6024472096d113d627b44fb9253126a2664924924b08de36ac0c3815d07ae0952051c07502d639140518e3d002e352c01e84411d26390c81589eb24a65ba41f78e3a82d701d40518fff1c79028e00b80751a96113c6f5803d014639140b58e412dae060cb6689351c920f5c6d589ed0f3a40acb158e4282d701d400b8d4b011231640b58e490fa6174c0ea8daa82d701d40518e45002e352c22786db0f7607745ba85ab0cbe057471f8e4310c65b8a051c075002e352c0448c590d8a113c36d803d0d12027472096d703065b3449a8e4907ae36ac4f6879d0dd620fc45c859d01450456ac781c680eb078c01e80df00e9036681586c5089e1b6c4f589ed24a624d406c40df880601f206cd249041e037c925407d90ca4d4408a96d52b4e108c3e581ed00fa22c43b688ce80eb4b4401e801700ea036206fc16b2fe901d603a82912daa1ed42228865118e1b5c20180df11b237dc7378d8702ae5b5c11e95dd1cf1037e2228865118e1b5c2018def1cb65b5c4998d8702ae494cb9b4075852201d422788650d8a100cb898d8702ae05cc06f8df11cea060c73440df8cbe40ac16789f7032a037a0b9ce791be6060c73541578d125a8203ac6db1cc65c4c03a40d99a9e036446c82911ab503661488d391ab6060cb898d52805b10f422e80d902e60d8c1fd80b507ce5e2c44a826504ee519c1cf8171056e00b20a0c5a502e9037e4cc814080eb396c0428dee807b027403a846b007a337400b80df1c8101d601e8e3d00ea03f646c80311c9101d601e8e3d007a337400b81c31a9500f60f1803d02ae338446c829119d900f600b80fd030a32ac36f807519be56e401e8ce8830b03f400b8cab19c2113c36d8ced030a5c4c0038ce504220214665844311bd06160ee8ce080eb4a4403a41418282392a0bac195205905060058dec802f36f400b8185028205d4b568e3c82eb5ab411d8c5b2e26396c06780eb052215ea0a0c01702ea33740a080031c810506093814082eb078c0a0c017030a38f41118ce10006396a043ccfd00063a9200bcdbd049a021c00b818502825ab46344141810e061400b96ab028237ec74a86c50b625d0c51840c18b4e09ea043c24d002e06140438c2318d2049c0144087830a005c0608cf1199a572c49c886f12ca33f40bd8086818300a4b558127002e06146c38469064e37ec1ac80cd27064e648058a3b2691021e0938cf4802f005c2348403088a219400688c50e9e05d41d140179b7a078c00b406f8656348a00bc23b2706044c23497af27325aac0fb8359002e03bc6c380c1147611145df4017a70611a431580070356005c42d8885010e150451180dd0b22162c00084b3048e43a487f910121fa43543b4806f0992136416b40a3869e028c0ea8b91106508c632f95c8830b36f40c24223888a0db2108c2110cce19b4738421199ce197c67441f38196019a0e7c4332e99019e1808305043e019a0ccc5b10b4e348a0c2c125039e061446c819903e6311462c81832e2631720f9c8d908d611340f98c4705da265c4e18ba3009e40ac93b8c6d015e31aa0f9c40310ca111422688d916ea05741d183a106ce03bcb5a96d511061ea43a78026833311ac0c288d9039e16c40f981991bd62e8c02786d92b8d06662d8846b10020d6446c819883e7113423581f30db22e8c02741998dbe100c222886501de0db4b6a91c510325c842ee4185830a0664632829118b106660c281992d5631ca0ccc4450522315c1b696d5027232620c2c18503325aac724419988d61b145d1804f0db20a446fb95cb126a27b49a892d10dae39d41688222830b0844226846b1746013cb558e050556572c0c2978f01de5ad449989350f6a3a243f087f90fe621cc4b589d51322066418082c11d560ebcb1942238cbe1b9a108d3510dae03acb6a87b508d6061414883591c5a033c8054185855606120f9c8d90d8a10d451f417582ea07ca0e7c125039e2364400846b2de9073e0e796ab19fa33b422296d508d20db408a87b51a46016c66d41dd8d8a28d20e7c09d0051055e9a886d7005103f6b89802a81cf113c07340e383ee11a407796b527064e64060815681c314f403e935e81b31ad406c961680cf019c11880fc80d70494035409181c61f740e740838fda020a00fc7d30dae230c42b981f0aae174cbe695870122)) (q (ReplayFast.packedGroup 6 0xbc04f8e2d1c665fb4499893524a627b4924902b04ea061c71b83111c49027e04f812f1c4d00be04b808b013a1b14010844f005e02fc77f90312d9a379473a83d9020a3b3205fc6c50042027e227816d16e900be0108435089e1b6c090800b0306263c4c887bb16ea494c49a859d0b5605740b6816902be492410782031de62f940c380c7005e02940f881b305e6052477d83552dd20fcc7614021886a003c04f8dfd0042381204fc6db001e028437486eb013e3a9475590310cbe00f4adb8eac813f002c0c185ab131e3a7c74b92530cbe49241898ea08117020c0458035001e02f404f80352fda24d44c881a9017e046e6c38d3c817f02fc0c18d871ae902fe6c38d6e813f365c6a181831b15022e02b8121006a022c04f8431028e16f49e287e1017e350c6aa82ed055611344c7899116ea25ac0cd816902be07ca05fc65f017d027e0078d630cbe19ac6b2905f1abd022e01a809f028e022cb5f86ed017e365c6c985ab20be361205fc16d16ea02fc117409f801e051c01e809f0db202fc6b240978106025c04e86c50cba00d400780ed0db61ba44f689350233044c70b8115afda37ea089d6d7030a3b7c0b68e8c81db34fc6bc81ed1b01025e04180970db6113c32e81dc812f027432e803501da022cb5f86ed012e5fb449a8991252e03ec6a085a51a9103ee1768d530306356a076c00f017b35a469d81831ac102864fb89990015025e6cb8d930b561a1c6c2408b93da27dc49a89992fda06a46b88d4305da34cc0828d5480b310c49ab4035817a5aac01a4045a3763aca01ac0971b7a03ac02280351916003c23493830232044c02f8691011609740508058801b218ca35800d0e9a3e8201ac0451b7a025c36f929906b200d202cc4ad0c4a54cc02c40358d2611a412580ef2d6a51ac8e295bf1146581c01a85dc81cb052c37540bd9d26011204bc0450a6e1b4c0fb88630d7a02f42f382270116025c072841b01d9039692c841b084a413c2b5853a817b05dc2588fa0813f11340ee407590c61a4c05281db094e173408d87d9027901166de80450db206940ad404580ea4a640a08469008a385c93284090c52288c04f8da4808b36f403a9299002e050408a8469019a572419e865d032210242ad9259203a02f407280fb008a07d20c8d6ab1dd504566288c85086e499463d8f3b06c204520a0c1a52532005c21880751b7a056c36c814118a237c4362844d147e5aac71941418db20504362833d24a25aac73a414198be40c404e8c9280eb06942348dbd0322056c36c902b13d627b44ea89352fda01d40a0419183221b046de846b009e1b6432f902b13da24d4bf684352b92005c00782450fde37e4702844b147d06462348dbd001e024c81589eb13da275449a8191052e01d62ad818700e906466de8093205627b449a81912fda005a0c8cdbd012640ac4fb899913da24d400797ed188e06441228c668323112cbd8415bad5a013a0a0c00f009e31a41188dfa822b499463d938301e2558c07782b90fc230fc62f4075862a58ca016c8b11032233a007c02d03c60454007836f033e100c94b807d0db2005c03a971302b61ba4815865d0cca05020adc9ed13ee24d44cc82ed2f5904561b7929700ea003c00b81e31a7e113403e86d9088a237c6a1865f03b9003e007802d8d7e4d42007c36f252e01f403a802d001e045432f86650cba067c201814190ca111496897132daa22e440c88d50846601cbea97291dae40c4779411588aa1b6416786e9032a27b44fb893513320bb4c0596d702ba056c04e8eb2801f21941b7819f08064a5c03e81150cca197c00792d12c0a3882007cd872e260dbc94b807d022a197c016862b033e06f40a092d1166238cc0078e26822b0a44b89836f252e01f436c86e913d6494c03a8455059e0654016819f037a361c3158e0b1646384400781d8805b067c20181910cba04540164191ae265b5443288b910324122016c02d2e261b14b6a8865088a0dbc94b807508aa067c201807d059e061c0cb836308fa409c1cf82770321065e36c86e913da24d422a82cf032a5794b6b8c78805b5c4c3628e9306de4a5c03a845500fa06ec32f95e5059e00b40ca8197189106ee713829f18a100b6362836f252e01d422a807d033e57941678187032a00b46244179add24954176402d87d202d4016835681370afc47586d502f2100c34987c103c2179c93381ef013606ea0a0ce1d1c0e38540a08e188423385c32f8e18841b30d40c18c3a83db16947ee41d9868238620eacee10cbe3b7a0e3c0cf019a35020cec1950339070e1838c9280f7033c03d41ab9a065b5c66741a3996632ec0428ca8833f0dbc94b806e833332ccb6b8ca883270704169418588761b14100417d85920664613406f83c600c4037416b99625ba467f406f824a111403e86d90c5600f400b971310ca361c01488c5036a1ed40b5845502fa08348588941126a01bc46c81a31a1905f60ca8d03199e0064684416b996632c402d8ca880fb078c148807c81fb00ac68f407d807a05ac0be80fd1dde5c4cb6a806d0f6a016c71b807d080600a4696417d91b203f4b89806d02eb00640928e1882d700f407e816b1dde5c4c7818173080640c403e8e3682e700ac696416b81fa00f400b971302e6013c0ba817d0806115436d843502c22dd40ee84710b4a16ac0ae865d131e) (q (ReplayFast.packedGroup 6 0x6aa03ec02719ca33b40428cca801b1694006407b8faa01940cf8007004e1b7c150817f05d2420c34d8133025645447eb86651a4901d60158017195901be0488ee50b3e3b72032c1250009018e090807a80bf001c06a4059800e05ca02bc17d008d013600380fc808306f4047403583ee0102015c36f00dd00a61b7807c804f06f401540038a82000a00fc1bd0051003646c81028017145c534400595720014078800b001a007c01380630db6003c08c893324a6083c2249760804f00340058063013d007e0068005004e007c0064021adae3872006c005006a002c04e80210212041c007810f01da1b6c078804d08aa083c4a089350232017c006404d9cb637bc0428e62804f16ecb49400b80161b6c00280f1004d002e01a800b000a03c4007809d009a350469d8c2f019e2d4c2d38474809b00d4005809d0d8a013402c893513224a5c02b4059ab825f02026c0eb006a01341064057af620bb422596ef1a99002e00280f100161b6c013c44f041e494c4c7843508e1002e018809d086a1b140028035001e02f4087800b1a82352469c85a5089a040c5ba86d902ba05b40e48d44801700d4002809d001e02f408780fb132224d492597ed2dae05740068d8a800b00d4007800500161b1404e80271a7e312c70a8dfb0db6169c0724027806a0014005809d01d6009c36d8057019a571c7fc82810b4e5d740548dcc80af03ac4128c82804f03ac0138c328043003c0108d3f189638546fd8e1d0db62d645a9402180421b6c02b828d2b8d015e64180851911008636280a71866271449e95c08017002c01a8005011202740e380eb2039002e3628005001e016436d805700ca002c6278c4700421bac2ce831b0fda5d4404985c125ce3122005c065000a015c02c844f0db61b14007807500421bac2ce927716ea05b40058c9280eb31ac8188067a52e00f2032c05700b21b6c002800f00ca313c6238c5700425b42032c057000a01640078065089e49dc5ba815d02da0034649406598e6060c635405780ae001402c87bb0b3a4f143ff96f480b300d40028c2f013a03ac4128c34804f071c80e4021811227ac4f689f724a624d44cc924924965fb497f818702ba070c1eb8302800b008400285c900171fb4a1794650d2603843ca95db10590016010800500161b6c04e80271c3a3b9436296d7126624d492989ed0dd21bac32e859f1dba028c77796e90073361c75c4027813a002c36d80050042003c36280391c2a37ecb68843913da24d4013820080731b6c042803900b2218c7848dcc80b33b5433282371dc100e636d86c50dd227b449a8185004f0574006c8df08360032005c005004200d469f86c5040a35e40f280a6800b008400780590cba019436d800b0d8a001470282051c5a009c71b897d0146384471281a90b3e5aca013c00f1c0a17046c38e10800b008402c8065252e002c227865d040a0014041802720620bb478180a1131d009e7378e792d9a25f41ec8e56800b10d422786db0242003c332802720620bb43dd8b751d4a2fcc4c789910b6605a4929819b138e492410780cb0009009e227803d0b82361c03a400b80ca016432e80210bde06f4362800b040a00e404580a500ce009a052c5ab02c102867e38816811717045298d871c15009e0978e1e8017008402c8065252e1b14227865d0306002c3dd8b75131e26442ce85ab02ba494c49a92492fea061c063808b014202dc052818102920d540eb8299095614cc29e84cd004e21742f286d50c4502de2ce8ef50bc6559432b82db0a7a1b5405b8622814349240c3859d2dd20284052818104860522050cd871d75022e362800b132224d4bfa80c7089e2dd40ae87bb0b3a19743699449095e14dc817859701ba175453640838d8a1b6c0078ea501423ab4375859f01463a7203ad2771d91019e0518a531c5100e636d800f1bfa1694b68972d13d627b4929893500724922032c059004200d494b80651a9203a493b8b751b22057403a877d1b350196102800f006a02f421886c500ca350469c85a5089a040c5ba86d902ba1df46a24065840a003c01a80bd08621b1409080fb0306263c4c88d53031225ac0cd82ab16ea034c065815d02be019c3f080650cba1b64081859d10c6069a03ac66500e901963be8d8c80b300840328059011600d40418d4901d249dc6c84083801e00d405e84310106350469c85a5089a0bc2041c03501f6060c05c405980ca008436280830db61ba44fb899913da24d422782cf2b8a17bc0de97b100b1020e01a800f017a020c6a48d912dae24d44c889ed03525afc6ba897d1b35020e0078035017a020c6a085a50dda27dc4cc81a90235020e01a8183010602e64cb89c32d7e1bb46c682b50cfe028a041d7b1050a0ab4698405980b200e2032c205004100e6032800f163a492cbfa8039029a05bc05c82f880eb01d46c440218106008204fc035001e35ec157893513da40ac6be809d046d00860108035252e027407686db013e3bac70b80851dbd027e01a8021252e027407686db001e02fc32f809f126a27b408282371ddd0416b68823703a903b669f8d811af200646a740bf813a00843628035001e03b436d86e913da24d404f40a79a7e36046bc80d7014d027e0898114812f5504b0d817a8043020c010408b889e1b6c0ee402f87b20672010c08b0db6025c04e86c50042) (ReplayFast.packedGroup 6 0x49c00640078006001c02c802b012603646744003805e007cb8996d510ca067c06f8403005a21f4001801701de4e0c40c8095022e044445c874f02e22692001c003008a007c432802311b200c40cf840302ae013c06f8d8725a25c4c031401f80462364018801f005e016c6b44023a52e009c0188045005e005c0114027803e0114017800300b630ca00fd2970062013402f80650b4e16c41038045005e000c04e8d87024a00a400f80c11a46026c013804e80cb16c4022802f051a5c4c74a405f809a1b8c018804500060194b89819f1916037c94b869906b2440a026c031040e0114001809d00be067c201804d11b2361c968886501be055c0278063a52e009a026c04d0062081c02292970045017e0178031013a017c46c8ea5009a033c033405f80620114017804d013a081c0118e8d04a6018c6fd404d80620114017800300ca4d446c392d110ca1afc0cf840302ae013c02f929711b2013401e406794fa019a032c045005e000c63988d918d1018e017894500cd017e64f8c7f2896197c16e405b81de1ffc00b402187b2008200dc01b2f4500be94b80450062000c02d88d900be018c077809d024a0d6401785a704d500be07787e12f1e00c47378ec9005e38b2031c05f00b623640228031000602746c38125005203ac1ac804f2016071c06780431d91017e02d88d9008a00c4001809d024a3264075835918ae035c805405b808a00c4001805b004603bc02f85b1024a0d64135405f808a00c402d802301de1f84bc78e631d7200bc0928e1c8047000c04e8d87024a00a407580ed06b2013c80580d101f240fc011909f032a018a02dc0450062000c6448c5b009b02740928c830032312a022c125252e000c018803988824fbcb578356805f11441b084392b960334155893312724a044b589650d5a22ec45e934d06020b1407880f301ee087c12b8215025a061c0a7402b800e32da010c4311b31000e04e802108ba3ffc001802b043a007c663402b957200860108029813a049411b8006804300c4001802b004223647569297005100ae001803100422364015809d00d900ae01592971cf100ae01581251c6d00ae226822d2cb5008604e803100063bbc036817504f1000e94b8d87004200ac0178003007233ba001c02f000600847498039007a1144015807519ee065432f8315071900be001845d043a00840158e9302fe11040269599005e32fc333801f02c61b5caa89076805f000c0108e93005e0114653402f8d8a00ba026c3b90005008655c80038042000c46c8125013a007c0db4039813a007a001c021006200e46c3802b009a089402d809d010e007c00180431a11016e00b80ab015e007c6848cdb0be6348a026c04d013a007c03e8002809b005cb5a846910e6016c09f804c80b71b146948ecd005f199c0174039804200ac0188d151d2a398c33386c5155600bc6c0978f1d71008601088d9006236f404e8d87024a009c96888df0496106c20588d310e634dc6df87b31b91009e0748065004e00e402f96d510ca100c3da805b0cbe00b4439838d032a08ac764405b9c66016c77f405f9d4a3a240ff8e048073017c4998939126a494c4b289912dd23b247088ecd01ae0b04037837d039d009e01c8d91004e3522037c65f0c0101966ad8e57007a5b1473a405fafda010c7664039886a03a46ba8d971ad20f644b9402782725b52010cd87004200c46de809d024a03b401380390496102c6e68da1003236ba01cc62b0072197c0ea82110032397201cc6c50db21b9c2d2806f1cb63b7c759869908aa17840ca96c505ca3a344398234804300c401c80311b7a3604b748941126a017c77281250041017e10297131dd65fb474a404d84be5fb2022d6c5198900de4f589ed24a624d40418198805f063c03f402793d627b492989352dd20112001ccbb00063642006c00d006e1b6c0328007004e110402f819f11be00bc0268d2d19f23494b6892852fd900be006844111be01940cf805f006e009c03d807d005e1b6c01381252da227ac4f69253126a020eb7481aa80fb067c0438d092d8a34a203dc3690019017e191800c805f33d468196c51a3900360138065001a00dc103805f1a1a1b6c0188d152da227ac9298d8702d5003694b8065033e00dc36d8007004e00bc6748cf9009a10c4361807b001a34b203dc1352062335a017c065033e00dc013812500f600bc67a8cfd199a1b0c080402f8db6009c218802f02a61b6c218802f0db6009c03e90311b0e333a03dc12500ca067c01b80272dde01ec01e8ccd02f233ba03dc065006e5bbc36d8027086201ec0178d0280f700dc36d8431005e049401380652dde337c8188cce806f019403d8027000e32dc36c8cb3033e32b401b808319765b444f689352fda3a4c65a408390de00da03dc3b9006f01940cf8007004e020c6598cb7196232b436c807b195600dc0d18cbb2da227dc4cc81a904cd00de0328027000e32dc36c819f195a1b14abe8199126a26444f681a90dd632bc653859d006d01ee032819f004e32b42188007196e1b6465986c500f6003465d407b80ca009c659903119520d2403d4083a52e5aac013806500ea04940418d0d19a2338400c8d14810704940328007004e020c6748d2d04660132041c46900ca009c21881250db201f42268471132224d40868213030e5e3cb5a88730f8e)))) (q (q (ReplayFast.packedGroup 6 0x5554031402189ea0082052c4f70041028e2d18020814316bc010409f89e2008204dc4ef0041025e27d8020812b13ac010409189ce0082047c4e50041023627180208117137c010408989ba0082043c4d900410216260802080ff13fc010407b89fa0082039c64f04c1008e0e9802280db192c011406787ba036a032c3df07ba36ca030c1d11981005eaad8007802e001c00c405f8d161bc4a7c405b811a008200fc07301090016a6d801f0c12001201ac5a10041008e00b8022805f14bc03080208047008c00c40298932008602f8065004200bc02d80290d2e00d46854065804200bcb4c805a80bf0084017953f00b500beab4802e804300bcaaa8020805355740174021805e5574017805f0c96361c0148065252e20042358697027600841ee81252ed50086226805f252e2004235800319e639cc01083d906c20d6466989911e8236c2032d297005e0194aaf8ce280cb4a5c0338d5108d200bc23596b5110a221c061953f009e00a421780651cc9019e01782071b0e557409d868100cd017e02f9297005e11ac6c380291c9a10d4036807b010e000c1ee807f0d161a040278065191a5dbc779407f805e01fc03d4087805e1a5c03fd5b9043501ee036802f1b0e00a402f8c91006e5d6449a89910042192c74e406d886a00bc6c3802900be11ac03696bd0d161a0434b8ef9009e019468d406dab1a00ba033c1bd005206d46b6862680bf00bc2e39553005d0116b4c8002805f005c003802e806b00d432580451dae3a6477988470d96017a022c6d10d924a5c02280671aee396455595471db1019e364884700bf212c04483690051011632595691d1500d632581312abe000c095817f008a3a2c76b8ed500be01d43638b53019e24dc4e780671cb2022c098864b1d1655c4015803510960d7c0448de3090a00a476c83d7035e06b2033c0310262017c3258e8b16a624dc4e78939122e033c3638edd012e5a8c70980f12ae2212c0448de30052513c76c40458c96557c0bf812b00ea557c00186d11b0e557435d888d0052011407583dd1ff901960c783dd03d5017e03a8c8080b335c40108d62808326fc0c9804080af015c02c816d00bd015e0b18056808b01fcaf6402980ca555403280292ad23ac2014c0650c9639fc63b955f1a0200a40928e088053058c21880cd03fa01ec49c84131c9a259416580290f6a2184a2f4019813a019c00c929700d900660438019024a0112045c0eb1ff501e69cc8079270502268c38268810f00c400b800700b901be03781e71d8902163e880b081071b3c9fd407f8576033424f400f82c6003a02bc16500ad01f620d976480c301841458993023d00f6afd803c80df079c0c58d8c80d7171c00b40618516018427884d91fa901867e484e523f500feab984b724c200fa01bc03700c255a47724061806e556c0378d91089e3c0c035800300c2017401b864b001e01f471680cd00f501f601b864b001e01ac00182252ae23bfc42586630c0101be781806b0006361cb5a8ec910e6063c03787c7001d01be21a806b0006361c76483dd1e06063c0f5814480c301f40358003006e01fc6c886810d163c0c77f806100dd01fe03e865d00d6000c01b84351d9e3b241ee9005030e1ae43458efe80fb0e9c01b407b886a0922035d55f006d0176035807b187601f43158143191201fc64f846911a6074c439800f2f1e557c63f8c2d07ba198c0c7805c80fb01f4049407f80fe5574035407f8d1601aa02ec0c50d3a017203dc06b00f6557c616407b80d61b44aa3807b00fe32241ef843101ce024a03fd56900d501f6aad806a80f7003c325806a80eb555400b40618cc60182037c64b001d01861ef8167073101362dc86cf023a5a92023cf8f202e048c8264041937e3dc40e5905a807b3c6c78681bf1e4100e6794830f008e07e421581f708b200e41f883cb079a01e488240398666011c0fc84210d6a07dcbba8039009a554437b403983ee010401e966300710136199833b06720cb421082ea808f108422c95a4805b160435e400f809a003c6b4802d02623a52016c04d005a557c67e402d805a3aac02686d12a8e1bdc756865d0d2a178474e81b109325a64752402daa7e0132007c04d001e556c756400f8dba003c639802d1d2a01340238941126a5d6475293cd128224d4bac8ea50b720132023c00f18e65014136400f805a3a54227804d001e33f40238ead2d76250449a847b00c23aaa023ccfd009a54dc755817f02ca1a0402686fb20ee175c3378e9c8007000c023406d8006318a035c0031949019e0018c9680cb000c75f40638006365202fc0031a4d016e0018eda80b3000c67d405780063aa2026c0031d5d01160018c548083000c664403d800634d201cc0031b8d00de0018f04805f000c647402d800655a4757402980524fca015c6d1019100a613995a8804f01dc26a4023800602ea00fc58f29d1005e001806a801f000cabd806a801b15a4a7f4007800603d2002c8410bd9000e0188003001a4a5c0028003024a5bd2002d2970006007c4378003000a01047398038800b001c01e8017024e0494001800f000a333467a8cad128a308a003c36f0882001c0ef80e2800f000c0118003000e003604e800c800f1b144378003024e009c00382210009009e09386c510de000c36c8ab900ae1bac1b48125006d008e0938040803f) (ReplayFast.packedGroup 6 0x20a004c013006e028c02e80af001e002c004800d013e000c5588040801b019c3e893d3096e1c4c2ae80488013003c0338013006e028c057800908c2156c92c800d002e157402840178b0a0282006c037015e035a004c00f006e02bc06b805d006e003c035801f0026002c057800d026e0024a7880050146006c00b802f1476156c020807d009a000a017c00f00ce00dc02e80af096e15745ec939900f20f1200bd259042a08647f4842300fa28ec2b98353002e01a200fc04b00e1006e0078037015e53c4051805d05460a9c00d801f042a28ec99d8062803f5a6c04a88b080370c3c7f4400f806e02bc00780cd11cd003e02e8037015e006c0258055013a003a00dc037015e027425b401380260174b148037015e53c405181f7036a1084215839d1e423c6c7938a871e59004e21081f7006e02bc051805d00261f4401f40138842109c21583cf113a032a004c037014601749b280130856109cafd83cb0011004e05180af006e07a400980112ae60352009c0a3015e00dc0f4806109aa506438d8711018200cca6d4009814602bc01b9365041253c4002805d08561084b14839d00264aac0044013806e02bca78805d2c521084215839d014608249b2800500225f1c004c2a3002e3cb2002c037014602bc004937d00ea007c00d80c303d201849ca92612832005406080050072004a00dc03100ea006c004807b006e011c03a801b001201ec02e8045006e02bc061806d114e015c0e081c502fe41847b2809b1ed5007e03a801b00f6007c018802e803f007c018c8a70185007e01b80af29e201d400d800900f601740228043288605fc98e843d2ed1006e05a803700ba02cc004937d00620cfc199969f0036007c05d808e803f00dc05780d30096031a004c07b00ba028c01b80af0012007c22d80b5004611fc03a8061083a02cc01d8ab115c20a6c043401f8fa206d400f830d25ed002602e807b006e02bc018808d00ea05fc00440a5a0e241cc0458f5e80f7110403d80a300ba11fcaa7845b0369025604f960a811b028c02e8fd9041606d203dc0b5006201ac02e8045006e02bc9be807b013a0234059969f067e023e01b80a3018602fc43087190fbe009c094408d815e01740228041010701b40bf407b816a01ac22c833308fe02cc21e80d080b757ec058404380b6010a031d2611161016e02d9061037e072c04790b680b7010c06c906103823de40468f748087018c0219091011e4252007c0032f9e003c02d4009813a000c004807381563e22028c6bd24d201cc458404380c6025403d908e8043361c0518051004202bc02e8a3b096e55cc0214051804202bc02894ff27a61c4c32180a3277a07dc052402180ea280c0178647015e1c9c3219365125a57c4041803100120082052c05d0369011e0678047014a01ec85d40d99f6e3ed40468fba819b018401140aba0ea072c889400b80ce539402a86170aba002c35e8713019a055405585ec81af1d1c04f84b48143019c35e80a1152a1c4c25a40cd80aa5ffa058c067010202c401681bd01990356021808300a24f4c3898711042e17b2058c0670e4e160404f86bd000602c432140d38a3e2ac2031c0631ed100a603a939a803300a400c4095812a02347b440a18142298a068c17f0081022683c9073011241c201ec03d0005033e7bb8f7301363de2066c1590b124afc9b9409380ca024a02fc0310011001e02f8006819755bc00340838106001a026c04d000d0326aa98006805700ac00340c78452001a062d45f000d030e423800681835b2400340bfab46001a05ed571000d02ee950800681631a3400340af8d16001a055c683000d028e340800681431b34003409f8b72001a049c6f7000d019e378800680cb1b4400340618d9e001a02ec697000d010eb528006806f1a5400340358b8a001a011c6f9000d005e0328060801300dc00b80088033178433181b0802f00d401b805c8013019c00c95691906002461a8d87002e31e40218092801300640048131190500262348019001203fc627400988d200240118c6a80cf01b463540098032002400180671b0e31e204bd7d727b902467c188ad1f1501fe85580892145019603280ae80d346947d48095235500de05080a3006d018e7b5808d1ecd016e83a907900f63d7a02bc05b00ae027c04d8fba80b7475c7db80a523d9015e7d9807b23b5011e863809f217900860558f88801f06f40bf810b2ebe2ac425a8711008e015c0108031001d008601a80211fc23f92010c021037e025402d880f219648e4c0d922480b748d4911981b2191015e0238ab129fe5d7c473810b037a018c02d829300d2015c00780352285015e1a781b8808f2ac4473807f1f1a12d43a881bd00ae011cbaf86f11185011e03f8ab129fe5d7c0de80570b8e1714149800f0122161c2c4804710063e42048cab11f1602447c3407f837a015c02d85c70525018e0318fee80430734010807f012e42244739094810f02c405d9127010e44d205dc09b011a448205cd111221e022488b40b7a5e222c2058d131224602248a14045808a001a057c0611b820f6c6da40aba286029489140a981523e147c680891f0d029e1e980a6815302a4893808b226902a604a80a52241029e9b283d080c73f7c2a78f5c80b301646bd956900c501660538c37013a362cbac89351322361c0368058814f)) (q (ReplayFast.packedGroup 4 0x17405983f50075000e04e8065001e0024005805d000a00dc05180af0046000c00680068007000c035804f031a029c2c4821500b201bc00c81a0800f008c0078009001601740018041000e3cb40e28f0c801f019401b800b015e1c9c321805d2bf6536c35e853f001e00dc02e80a300ea50ec97b400f806e0174005805b13f60084051808126ca000c03a82a3001e017c039400f82a2014c012400980120036005803701464aaca20805d000602bcbeb80408013002c02e8003001200dc006804700823c84003c067014602bc2c0802d000e0554aca80b6801b00dc00580a300ee50641e988ce80170324035805d0006002401b80af001a002c05480b90382025c044400b800a028c035804f00ba000c00688a1000218d488881c1001641ca006c06b001a002401b805d21464294045807f1ee202cc14d909e801b002c007805d006e002400180c9001a02a44538005014601ac02780a503963e4c7c38f85010a00d4450800110720dfc9fc8a1f11da286492e805d0006072c01b94b301323df41438f7e801f00dc00480c9001a02a432e910f2222022c048400d80d600dc051805d25ee00543e8943903ee00342c28067014602bc028400d8146017401b806b25ee1f440fb8015287200ec23080b300ce02bc14488910b0a0122005c05d015e) (q (ReplayFast.packedGroup 3 0x42c38589006e028c9b2806700d6000c45595510186106c20f8328800b00d404f8001000622ac01b80a3000a007426a80bd0e320312002c03700ce0004057805d0146000c002809f000e0024016973b09a600ac05780a3006e019c0008007013e01740018005001200b42f687210e2600d445587df018900260fd81f9007a5f5c01240078b020054008973b1e521af2002c06700d600a401380ad0e36005479485ed0059000600188a5000201ac01b80a300ba001400380290166101c027859b213d001e00188ab115a00dc05780070151001603580af006e000c4568005015222ac003c1370189001600180370146) (ReplayFast.packedGroup 0 0x4980c9000622ac05e8005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34782 : (runProg 6 (evenMask 217) (s34782,get4 s34782 0) p34782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h63 h80 h103 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2840,(R Z6916 u128 128),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3794,(R Z7740 u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u124 Z1454 124),Z4654,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2159,Z5437,Z2159,Z2159⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z3029 124),(R (R Z7200 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1021,Z4068,Z1021,Z1021⟩,⟨(R (R Z1656 u80 80) u128 128),Z4849,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 Z2274 124),Z5589,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3357,(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z326 u39 39)⟩,⟨(R Z1170 u24 24),(R Z4271 u20 20),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1840,Z4992,Z1840,Z1840⟩,⟨(R u49 Z2492 49),Z5802,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z509,Z3589,Z7547,Z509⟩,⟨Z1325,Z4450,Z1325,Z1325⟩,⟨(R u103 Z2004 103),Z5264,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2628,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2873,(R Z6970 u128 128),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3852,Z7770,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z4736,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2184,Z5466,Z2184,Z2184⟩⟩,⟨⟨Z182,(R u124 Z3086 124),(R (R Z7296 u16 16) u80 80),Z182⟩,⟨Z1038,Z4096,Z1038,Z1038⟩,⟨Z1735,Z4889,Z1735,Z1735⟩,⟨(R u45 Z2299 45),Z5619,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z353,Z3415,(R (R Z7444 u16 16) u80 80),Z353⟩,⟨Z1196,Z4319,Z1196,Z1196⟩,⟨Z1860,Z5024,Z1860,Z1860⟩,⟨(R u113 Z2515 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z543,Z3635,(R Z7617 u128 128),Z543⟩,⟨Z1356,Z4495,Z1356,Z1356⟩,⟨Z2042,(R Z5316 u20 20),Z2042,Z2042⟩,⟨(R u124 Z2674 124),Z6802,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2927 113),(R (R Z7071 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z925,(R Z3986 u20 20),Z7827,Z925⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z4793 u20 20),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2217,Z5512,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z232 65),(R u126 Z3202 126),(R Z7361 u128 128),(R u65 Z232 65)⟩,⟨Z1113,Z4202,Z1113,Z1113⟩,⟨Z1774,(R Z4941 u20 20),Z1774,Z1774⟩,⟨(R u45 Z2330 45),Z5668,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z392,Z3462,(R (R Z7461 u16 16) u80 80),Z392⟩,⟨Z1239,Z4369,Z1239,Z1239⟩,⟨Z1924,Z5213,Z1924,Z1924⟩,⟨(R u49 Z2532 49),(R Z6451 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z568,Z3675,(R (R Z7659 u24 24) u128 128),Z568⟩,⟨Z1391,Z4534,Z1391,Z1391⟩,⟨(R u103 Z2062 103),(R Z5352 u20 20),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2760 u62 62),(R Z6838 u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R u124 Z2983 124) 126),Z7179,(R u1 Z91 1)⟩,⟨Z962,Z4024,Z962,Z962⟩,⟨(R u93 Z1591 93),Z4820,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2244,Z5537,Z2244,Z2244⟩⟩,⟨⟨Z286,Z3320,(R (R Z7406 u16 16) u80 80),Z286⟩,⟨Z1136,Z4230,Z1136,Z1136⟩,⟨Z1823,Z4968,Z1823,Z1823⟩,⟨Z2443,Z5719,Z2443,Z2443⟩⟩,⟨⟨(R u14 Z466 14),Z3527,(R (R Z7486 u16 16) u80 80),(R u14 Z466 14)⟩,⟨(R u29 Z1255 29),Z4406,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z5238,Z1956,Z1956⟩,⟨(R u49 Z2586 49),Z6750,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z601,Z3733,(R Z7696 u128 128),Z601⟩,⟨(R (R Z1437 u20 20) u60 60),Z4575,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2084 45),(R Z5397 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6858,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2845,(R (R Z6933 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z3811,Z7745,(R (R Z745 u13 13) u16 16)⟩,⟨(R u124 Z1458 124),Z4659,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2165,Z5444,Z2165,Z2165⟩⟩,⟨⟨Z146,(R u124 Z3033 124),Z7249,Z146⟩,⟨Z1025,Z4074,Z1025,Z1025⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4855,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2278 124),Z5594,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3378,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u103 Z333 103)⟩,⟨Z1175,(R Z4288 u20 20),Z1175,Z1175⟩,⟨Z1848,Z4998,Z1848,Z1848⟩,⟨(R u49 Z2497 49),Z5843,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z515,Z3595,(R (R Z7577 u24 24) u128 128),Z515⟩,⟨Z1330,Z4455,Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z5273,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6785 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2882,(R (R Z6981 u24 24) u128 128),(R u65 Z31 65)⟩,⟨Z883,Z3857,Z7779,Z883⟩,⟨(R u93 Z1493 93),Z4744,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2188,Z5475,Z2188,Z2188⟩⟩,⟨⟨Z187,(R u124 Z3093 124),(R (R Z7300 u16 16) u80 80),Z187⟩,⟨Z1042,Z4103,Z1042,Z1042⟩,⟨Z1750,Z4922,Z1750,Z1750⟩,⟨(R u45 Z2304 45),Z5633,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z366,Z3427,(R (R Z7448 u16 16) u80 80),Z366⟩,⟨Z1200,Z4327,Z1200,Z1200⟩,⟨Z1864,Z5038,Z1864,Z1864⟩,⟨(R u113 Z2519 113),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z547,Z3642,(R Z7636 u24 24),Z547⟩,⟨Z1360,Z4500,Z1360,Z1360⟩,⟨Z2046,(R Z5323 u20 20),Z2046,Z2046⟩,⟨(R u113 Z2708 113),(R Z6818 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2942 u125 125),(R (R Z7075 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z930,Z4002,Z930,Z930⟩,⟨Z1553,Z4801,Z1553,Z1553⟩,⟨Z2225,Z5517,Z2225,Z2225⟩⟩,⟨⟨(R u14 Z249 14),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7372,(R u14 Z249 14)⟩,⟨(R Z1118 u24 24),Z4207,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1791 u39 39),(R Z4947 u20 20),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5676,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z402,Z3488,(R (R Z7466 u16 16) u80 80),Z402⟩,⟨Z1243,Z4375,Z1243,Z1243⟩,⟨Z1935,Z5218,Z1935,Z1935⟩,⟨(R u113 Z2552 113),(R Z6567 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z575,Z3690,(R Z7668 u24 24),Z575⟩,⟨Z1406,Z4539,Z1406,Z1406⟩,⟨(R u103 Z2066 103),(R Z5359 u20 20),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u126 Z2768 126),Z6842,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z2987 124),(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z980,Z4030,Z980,Z980⟩,⟨(R u127 (R u93 Z1595 93) 127),Z4827,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2251,Z5552,Z2251,Z2251⟩⟩,⟨⟨Z296,Z3325,(R (R (R Z7411 u16 16) u24 24) u80 80),Z296⟩,⟨Z1143,Z4235,Z1143,Z1143⟩,⟨Z1827,Z4973,Z1827,Z1827⟩,⟨(R Z2458 u16 16),Z5733,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u14 Z476 14),Z3534,(R Z7502 u24 24),(R u14 Z476 14)⟩,⟨(R u93 Z1292 93),Z4427,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z5243,Z1963,Z1963⟩,⟨(R u49 Z2590 49),Z6756,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z611,Z3756,(R Z7704 u128 128),Z611⟩,⟨Z1442,Z4599,Z1442,Z1442⟩,⟨(R u109 Z2121 109),(R Z5408 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2818 127),Z6864,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2852,(R (R Z6937 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z767,Z3823,Z7750,Z767⟩,⟨(R u29 Z1472 29),Z4676,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2173,Z5450,Z2173,Z2173⟩⟩,⟨⟨Z163,(R u127 Z3038 127),Z7259,Z163⟩,⟨Z1029,Z4079,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4864,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2283,Z5602,Z2283,Z2283⟩⟩,⟨⟨Z340,Z3392,(R (R Z7435 u16 16) u80 80),Z340⟩,⟨Z1181,(R Z4294 u20 20),Z1181,Z1181⟩,⟨Z1852,Z5006,Z1852,Z1852⟩,⟨(R u113 Z2506 113),(R Z6026 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z524,Z3615,Z7593,Z524⟩,⟨Z1344,Z4472,Z1344,Z1344⟩,⟨(R u103 Z2022 103),Z5281,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2662 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2890 u128 128),Z7009,(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z3875,(R Z7795 u128 128),(R Z905 u20 20)⟩,⟨(R u29 Z1501 29),Z4771,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2198,Z5489,Z2198,Z2198⟩⟩,⟨⟨Z191,(R (R u124 Z3100 124) u128 128),(R (R (R Z7306 u16 16) u80 80) u128 128),Z191⟩,⟨(R u93 Z1077 93),Z4108,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z4926,Z1756,Z1756⟩,⟨(R u109 Z2314 109),Z5653,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3434,(R (R Z7453 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1231,Z4341,Z1231,Z1231⟩,⟨Z1868,(R Z5199 u20 20),Z1868,Z1868⟩,⟨(R u49 Z2524 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z559,Z3649,(R (R Z7642 u24 24) u128 128),Z559⟩,⟨Z1369,Z4519,Z1369,Z1369⟩,⟨Z2050,(R Z5335 u20 20),Z2050,Z2050⟩,⟨(R u113 Z2720 113),(R (R Z6828 u24 24) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2969 u60 60) u62 62),(R (R Z7080 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z934,Z4008,Z934,Z934⟩,⟨(R u29 Z1564 29),Z4806,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2235,Z5525,Z2235,Z2235⟩⟩,⟨⟨Z263,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7382 u128 128),Z263⟩,⟨Z1122,Z4212,Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z4955,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5694,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3495,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z434 65)⟩,⟨Z1247,Z4380,Z1247,Z1247⟩,⟨Z1943,Z5225,Z1943,Z1943⟩,⟨(R u113 Z2556 113),(R Z6650 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z585,Z3712,(R (R Z7686 u24 24) u128 128),Z585⟩,⟨Z1410,Z4562,Z1410,Z1410⟩,⟨Z2071,(R Z5373 u20 20),Z2071,Z2071⟩,⟨Z2773,Z6848,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z2991 126),(R (R Z7192 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z985,Z4036,Z985,Z985⟩,⟨(R (R Z1630 u16 16) u24 24),Z4833,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2260,Z5566,Z2260,Z2260⟩⟩,⟨⟨Z300,Z3335,(R (R Z7415 u16 16) u80 80),Z300⟩,⟨Z1147,Z4240,Z1147,Z1147⟩,⟨Z1831,Z4980,Z1831,Z1831⟩,⟨Z2472,Z5743,Z2472,Z2472⟩⟩,⟨⟨Z488,Z3564,Z7522,Z488⟩,⟨Z1309,Z4434,Z1309,Z1309⟩,⟨Z1969,Z5251,Z1969,Z1969⟩,⟨(R u113 Z2604 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z615,Z3761,Z7713,Z615⟩,⟨(R u124 Z1446 124),Z4604,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2140,Z5424,Z2140,Z2140⟩,⟨(R u103 Z2823 103),Z6875,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2867,(R (R Z6943 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z3842,(R Z7762 u128 128),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4694,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2179,Z5458,Z2179,Z2179⟩⟩,⟨⟨(R Z167 u20 20),Z3045,(R Z7277 u128 128),(R Z167 u20 20)⟩,⟨Z1033,Z4087,Z1033,Z1033⟩,⟨Z1723,Z4872,Z1723,Z1723⟩,⟨(R u124 Z2288 124),Z5610,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3399,(R (R Z7439 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1186,(R Z4300 u20 20),Z1186,Z1186⟩,⟨Z1856,Z5014,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z536,Z3619,Z7605,Z536⟩,⟨Z1352,Z4488,Z1352,Z1352⟩,⟨(R (R u103 Z2028 103) u111 111),Z5298,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u124 Z2669 124),Z6796,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u49 Z2895 49),(R (R Z7053 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z920,Z3976,(R Z7802 u128 128),Z920⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4778,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2211,Z5499,Z2211,Z2211⟩⟩,⟨⟨(R u1 Z195 1),(R (R u124 Z3104 124) u128 128),Z7345,(R u1 Z195 1)⟩,⟨Z1091,Z4196,Z1091,Z1091⟩,⟨Z1761,Z4932,Z1761,Z1761⟩,⟨(R u109 Z2324 109),Z5659,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z385,Z3455,(R (R Z7457 u16 16) u80 80),Z385⟩,⟨Z1235,Z4351,Z1235,Z1235⟩,⟨(R u109 Z1905 109),Z5208,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2528 49),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z563,Z3656,(R (R Z7651 u24 24) u128 128),Z563⟩,⟨Z1381,Z4528,Z1381,Z1381⟩,⟨(R u103 Z2058 103),(R Z5345 u20 20),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2750,Z6832,Z2750,Z2750⟩⟩⟩,⟨⟨⟨Z87,(R u124 Z2975 124),(R Z7144 u128 128),Z87⟩,⟨(R Z957 u20 20),Z4014,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z4813,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2240 u111 111),Z5532,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z270,Z3284,(R (R Z7401 u16 16) u80 80),Z270⟩,⟨Z1132,Z4219,Z1132,Z1132⟩,⟨Z1819,Z4961,Z1819,Z1819⟩,⟨(R u45 Z2383 45),Z5711,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3501,(R (R Z7481 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1251,Z4401,Z1251,Z1251⟩,⟨Z1948,Z5230,Z1948,Z1948⟩,⟨(R u49 Z2576 49),Z6721,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z594,Z3719,Z7690,Z594⟩,⟨Z1414,Z4568,Z1414,Z1414⟩,⟨Z2075,(R Z5378 u20 20),Z2075,Z2075⟩,⟨(R u126 Z2777 126),Z6854,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3021 u60 60) u63 63),(R (R Z7196 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1017,(R Z4058 u20 20),Z1017,Z1017⟩,⟨Z1643,Z4840,Z1643,Z1643⟩,⟨Z2269,Z5573,Z2269,Z2269⟩⟩,⟨⟨Z308,Z3351,(R (R (R Z7422 u16 16) u80 80) u128 128),Z308⟩,⟨Z1165,(R Z4262 u20 20),Z1165,Z1165⟩,⟨Z1835,Z4985,Z1835,Z1835⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z5770,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z501,Z3575,(R Z7530 u128 128),Z501⟩,⟨Z1318,Z4444,Z1318,Z1318⟩,⟨Z1973,Z5259,Z1973,Z1973⟩,⟨(R u113 Z2614 113),Z6773,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3765,Z7734,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,Z4608,Z1450,Z1450⟩,⟨Z2152,Z5431,Z2152,Z2152⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z6886 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2841,(R (R Z6917 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3797,Z7741,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u124 Z1455 124),Z4655,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2161,Z5438,Z2161,Z2161⟩⟩,⟨⟨(R u65 Z130 65),(R u127 (R u124 Z3030 124) 127),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z130 65)⟩,⟨Z1022,Z4070,Z1022,Z1022⟩,⟨(R (R Z1657 u80 80) u128 128),Z4850,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2275,Z5591,Z2275,Z2275⟩⟩,⟨⟨Z328,Z3359,(R (R (R Z7427 u16 16) u24 24) u80 80),Z328⟩,⟨(R Z1171 u24 24),(R Z4274 u20 20),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1845,Z4993,Z1845,Z1845⟩,⟨(R u49 Z2493 49),Z5803,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3591,Z7548,(R Z510 u78 78)⟩,⟨Z1327,Z4451,Z1327,Z1327⟩,⟨(R u103 Z2006 103),Z5268,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2649 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2876,(R Z6971 u24 24),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3854,Z7771,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z4738,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2185,Z5468,Z2185,Z2185⟩⟩,⟨⟨Z184,(R u124 Z3087 124),(R (R Z7297 u16 16) u80 80),Z184⟩,⟨Z1039,Z4099,Z1039,Z1039⟩,⟨Z1736,Z4890,Z1736,Z1736⟩,⟨(R u45 Z2300 45),Z5620,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z354,Z3417,(R (R Z7445 u16 16) u80 80),Z354⟩,⟨Z1197,Z4321,Z1197,Z1197⟩,⟨Z1861,Z5025,Z1861,Z1861⟩,⟨(R u113 Z2516 113),(R (R Z6235 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z544,Z3637,(R Z7633 u24 24),Z544⟩,⟨Z1357,Z4496,Z1357,Z1357⟩,⟨Z2043,(R Z5317 u20 20),Z2043,Z2043⟩,⟨Z2677,(R Z6805 u128 128),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2928 113),(R (R Z7072 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z926,Z3990,(R Z7831 u128 128),Z926⟩,⟨(R u93 Z1531 93),(R Z4794 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2219,Z5514,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z233 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7369 u128 128),(R u65 Z233 65)⟩,⟨Z1114,Z4203,Z1114,Z1114⟩,⟨(R Z1787 u39 39),(R Z4942 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2331 45),Z5673,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z395,Z3463,(R (R Z7462 u16 16) u80 80),Z395⟩,⟨Z1240,Z4370,Z1240,Z1240⟩,⟨Z1925,Z5215,Z1925,Z1925⟩,⟨(R u113 Z2549 113),(R (R Z6490 u24 24) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z569,Z3677,(R Z7660 u24 24),Z569⟩,⟨Z1394,Z4535,Z1394,Z1394⟩,⟨(R u103 Z2063 103),(R Z5353 u20 20),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u126 Z2762 126),Z6839,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R u124 Z2984 124) 126),Z7180,(R u1 Z92 1)⟩,⟨Z967,Z4026,Z967,Z967⟩,⟨(R u127 (R u93 Z1592 93) 127),Z4821,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2246,Z5538,Z2246,Z2246⟩⟩,⟨⟨Z289,Z3321,(R (R Z7408 u16 16) u80 80),Z289⟩,⟨Z1137,Z4231,Z1137,Z1137⟩,⟨Z1824,Z4969,Z1824,Z1824⟩,⟨Z2452,Z5720,Z2452,Z2452⟩⟩,⟨⟨(R u14 Z471 14),Z3528,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u14 Z471 14)⟩,⟨(R u93 Z1281 93),Z4422,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5240,Z1957,Z1957⟩,⟨(R u49 Z2587 49),Z6753,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z605,Z3735,Z7697,Z605⟩,⟨(R (R Z1438 u20 20) u60 60),Z4576,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2110 109),(R Z5398 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),Z6860,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R (R (R Z6934 u16 16) u24 24) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z3813,(R Z7747 u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨(R u124 Z1459 124),Z4660,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2166,Z5445,Z2166,Z2166⟩⟩,⟨⟨Z148,(R u124 Z3034 124),Z7250,Z148⟩,⟨Z1026,Z4075,Z1026,Z1026⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4859,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2280 124),Z5598,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z334,Z3382,(R (R (R Z7432 u16 16) u24 24) u80 80),Z334⟩,⟨Z1177,(R Z4290 u20 20),Z1177,Z1177⟩,⟨Z1849,Z5002,Z1849,Z1849⟩,⟨(R u49 Z2499 49),Z5853,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z518,Z3596,Z7589,Z518⟩,⟨Z1335,Z4456,Z1335,Z1335⟩,⟨(R u103 Z2013 103),Z5278,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2885,Z6994,(R u65 Z32 65)⟩,⟨Z900,Z3861,(R Z7781 u128 128),Z900⟩,⟨(R u93 Z1494 93),Z4746,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2189,Z5476,Z2189,Z2189⟩⟩,⟨⟨Z188,(R u124 Z3094 124),(R (R Z7301 u16 16) u80 80),Z188⟩,⟨(R u29 Z1044 29),Z4104,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1752,Z4923,Z1752,Z1752⟩,⟨(R u45 Z2306 45),Z5634,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3428,(R (R Z7450 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨Z1228,Z4331,Z1228,Z1228⟩,⟨Z1865,Z5042,Z1865,Z1865⟩,⟨(R u113 Z2521 113),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z548,Z3644,(R Z7637 u24 24),Z548⟩,⟨Z1362,Z4515,Z1362,Z1362⟩,⟨Z2047,(R Z5327 u20 20),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R Z6819 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2946,(R (R Z7076 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z931,Z4004,Z931,Z931⟩,⟨(R u29 Z1554 29),Z4802,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2229,Z5521,Z2229,Z2229⟩⟩,⟨⟨(R u14 Z255 14),(R u126 (R Z3209 u125 125) 126),(R Z7376 u128 128),(R u14 Z255 14)⟩,⟨(R Z1119 u24 24),Z4208,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1796 103),Z4952,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5687,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3489,(R (R (R Z7467 u16 16) u80 80) u128 128),(R Z404 u80 80)⟩,⟨Z1244,Z4376,Z1244,Z1244⟩,⟨Z1936,Z5222,Z1936,Z1936⟩,⟨(R u113 Z2553 113),Z6574,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z579,Z3691,(R Z7669 u24 24),Z579⟩,⟨Z1407,Z4540,Z1407,Z1407⟩,⟨Z2068,(R Z5363 u20 20),Z2068,Z2068⟩,⟨(R u126 Z2769 126),Z6843,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z2988 124),(R (R Z7189 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z981,Z4032,Z981,Z981⟩,⟨Z1606,Z4829,Z1606,Z1606⟩,⟨Z2253,Z5553,Z2253,Z2253⟩⟩,⟨⟨(R Z297 u78 78),Z3327,(R (R Z7412 u16 16) u80 80),(R Z297 u78 78)⟩,⟨Z1144,Z4236,Z1144,Z1144⟩,⟨Z1828,Z4974,Z1828,Z1828⟩,⟨(R Z2459 u16 16),Z5734,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u14 Z477 14),Z3536,(R Z7503 u24 24),(R u14 Z477 14)⟩,⟨(R u93 Z1293 93),Z4428,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z5247,Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6758,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3758,Z7705,(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),Z4600,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2122 109),Z5418,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2819 103),Z6866,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2854,(R (R Z6939 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z3829,Z7751,(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z4678,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2175,Z5454,Z2175,Z2175⟩⟩,⟨⟨(R Z164 u20 20),(R u127 Z3042 127),(R Z7264 u128 128),(R Z164 u20 20)⟩,⟨Z1030,Z4080,Z1030,Z1030⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4869,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2284 124),Z5603,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3393,(R (R Z7436 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1182,(R Z4296 u20 20),Z1182,Z1182⟩,⟨Z1853,Z5007,Z1853,Z1853⟩,⟨(R u113 Z2508 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z525,Z3616,(R Z7596 u128 128),Z525⟩,⟨Z1347,Z4476,Z1347,Z1347⟩,⟨(R (R u103 Z2024 103) u111 111),Z5292,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u124 Z2663 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2891 u128 128),(R Z7021 u128 128),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),Z3881,Z7797,(R Z906 u20 20)⟩,⟨(R u29 Z1502 29),Z4773,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2199,Z5490,Z2199,Z2199⟩⟩,⟨⟨Z192,(R (R u124 Z3101 124) u128 128),(R Z7333 u24 24),Z192⟩,⟨(R u93 Z1082 93),(R Z4190 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1757,Z4928,Z1757,Z1757⟩,⟨(R u109 Z2315 109),Z5654,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z380,Z3451,(R (R Z7454 u16 16) u80 80),Z380⟩,⟨Z1232,Z4343,Z1232,Z1232⟩,⟨Z1869,(R Z5201 u20 20),Z1869,Z1869⟩,⟨(R u49 Z2525 49),(R (R Z6339 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z560,Z3651,(R Z7644 u24 24),Z560⟩,⟨Z1370,Z4520,Z1370,Z1370⟩,⟨(R Z2053 u39 39),(R Z5340 u20 20),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2731 u125 125),Z6829,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2970 u60 60),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨Z936,Z4010,Z936,Z936⟩,⟨(R u29 Z1565 29),Z4807,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2236 u111 111),Z5526,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R u14 Z264 14),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z7398 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1125,Z4215,Z1125,Z1125⟩,⟨(R u103 Z1810 103),Z4956,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u109 Z2360 109),Z5698,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3496,(R (R Z7476 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1248,Z4386,Z1248,Z1248⟩,⟨Z1945,Z5226,Z1945,Z1945⟩,⟨(R u113 Z2557 113),(R Z6651 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3715,(R (R Z7687 u24 24) u128 128),(R Z587 u16 16)⟩,⟨Z1411,Z4563,Z1411,Z1411⟩,⟨Z2072,(R Z5375 u20 20),Z2072,Z2072⟩,⟨(R u126 Z2774 126),Z6849,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2999,(R (R Z7193 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z986,Z4054,Z986,Z986⟩,⟨(R (R Z1631 u16 16) u24 24),Z4834,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2266 u60 60),Z5567,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z303,Z3337,(R (R Z7416 u16 16) u80 80),Z303⟩,⟨Z1148,(R Z4254 u20 20),Z1148,Z1148⟩,⟨Z1832,Z4981,Z1832,Z1832⟩,⟨(R (R Z2482 u111 111) u128 128),Z5754,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z489,Z3566,Z7524,Z489⟩,⟨Z1310,Z4435,Z1310,Z1310⟩,⟨Z1970,Z5253,Z1970,Z1970⟩,⟨(R u113 Z2605 113),Z6769,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3762,Z7714,(R Z616 u80 80)⟩,⟨Z1447,Z4605,Z1447,Z1447⟩,⟨Z2148,Z5425,Z2148,Z2148⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6878,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2869,(R (R Z6944 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z830,Z3843,Z7763,Z830⟩,⟨(R u93 Z1484 93),Z4695,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2180,Z5459,Z2180,Z2180⟩⟩,⟨⟨Z175,(R u124 Z3080 124),(R (R Z7293 u16 16) u80 80),Z175⟩,⟨Z1034,Z4088,Z1034,Z1034⟩,⟨Z1729,Z4883,Z1729,Z1729⟩,⟨Z2290,Z5611,Z2290,Z2290⟩⟩,⟨⟨(R u103 Z345 103),Z3401,(R (R Z7441 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1190,Z4314,Z1190,Z1190⟩,⟨Z1857,Z5017,Z1857,Z1857⟩,⟨(R u113 Z2512 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z539,Z3620,(R Z7611 u128 128),Z539⟩,⟨Z1353,Z4491,Z1353,Z1353⟩,⟨(R (R u103 Z2029 103) u111 111),Z5299,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u124 Z2671 124),Z6797,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 Z2902 49),(R (R Z7068 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z922,Z3982,(R Z7816 u128 128),Z922⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4780,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2212,Z5509,Z2212,Z2212⟩⟩,⟨⟨(R u1 Z207 1),(R u45 (R u29 Z3124 29) 45),Z7354,(R u1 Z207 1)⟩,⟨Z1095,Z4198,Z1095,Z1095⟩,⟨Z1762,Z4933,Z1762,Z1762⟩,⟨(R u109 Z2326 109),Z5663,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z386,Z3456,(R (R Z7458 u16 16) u80 80),Z386⟩,⟨Z1236,Z4352,Z1236,Z1236⟩,⟨(R u109 Z1906 109),Z5209,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z564,Z3660,(R Z7652 u24 24),Z564⟩,⟨Z1383,Z4530,Z1383,Z1383⟩,⟨(R u103 Z2059 103),(R Z5346 u20 20),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2757,Z6833,Z2757,Z2757⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z2976 124),(R (R Z7173 u16 16) u80 80),Z88⟩,⟨(R Z958 u20 20),Z4015,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z4815,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2241 u111 111),Z5533,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z276,Z3317,(R (R Z7402 u16 16) u80 80),Z276⟩,⟨Z1133,Z4226,Z1133,Z1133⟩,⟨Z1820,Z4962,Z1820,Z1820⟩,⟨(R u45 Z2386 45),Z5712,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z455,Z3503,(R (R (R Z7482 u16 16) u80 80) u128 128),Z455⟩,⟨Z1252,Z4402,Z1252,Z1252⟩,⟨Z1950,Z5231,Z1950,Z1950⟩,⟨(R u49 Z2577 49),Z6724,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z595,Z3724,Z7691,Z595⟩,⟨Z1416,Z4570,Z1416,Z1416⟩,⟨Z2076,(R Z5384 u20 20),Z2076,Z2076⟩,⟨(R u126 Z2778 126),(R Z6855 u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3023 u60 60),(R (R Z7197 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1018,(R Z4060 u20 20),Z1018,Z1018⟩,⟨(R Z1653 u80 80),Z4842,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2270,Z5577,Z2270,Z2270⟩⟩,⟨⟨Z314,Z3352,(R (R (R Z7423 u16 16) u24 24) u80 80),Z314⟩,⟨Z1166,(R Z4266 u20 20),Z1166,Z1166⟩,⟨Z1836,Z4986,Z1836,Z1836⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z5796,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z3581,Z7532,(R Z506 u78 78)⟩,⟨Z1321,Z4446,Z1321,Z1321⟩,⟨Z1974,Z5261,Z1974,Z1974⟩,⟨(R u113 Z2615 113),(R Z6778 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3767,Z7735,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z4650,Z1451,Z1451⟩,⟨Z2156,Z5432,Z2156,Z2156⟩,⟨(R u127 Z2831 127),(R (R Z6902 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2842,(R Z6931 u128 128),(R u1 Z7 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z3799,Z7742,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1456,Z4656,Z1456,Z1456⟩,⟨Z2162,Z5439,Z2162,Z2162⟩⟩,⟨⟨Z139,(R u127 (R u124 Z3031 124) 127),Z7238,Z139⟩,⟨Z1023,Z4071,Z1023,Z1023⟩,⟨(R (R Z1658 u80 80) u128 128),Z4852,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u124 Z2276 124),Z5592,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z329,Z3373,(R (R (R Z7428 u16 16) u24 24) u80 80),Z329⟩,⟨(R Z1172 u24 24),(R Z4275 u20 20),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1846,Z4996,Z1846,Z1846⟩,⟨(R u49 Z2494 49),Z5807,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3593,(R Z7551 u128 128),(R Z511 u78 78)⟩,⟨Z1328,Z4452,Z1328,Z1328⟩,⟨(R u103 Z2007 103),Z5270,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6783 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2878,(R Z6972 u24 24),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3855,(R Z7775 u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z4741,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2186,Z5469,Z2186,Z2186⟩⟩,⟨⟨Z185,(R u124 Z3088 124),(R (R Z7298 u16 16) u80 80),Z185⟩,⟨Z1040,Z4100,Z1040,Z1040⟩,⟨Z1737,Z4894,Z1737,Z1737⟩,⟨(R u45 Z2302 45),Z5621,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z357,Z3422,(R (R Z7446 u16 16) u80 80),Z357⟩,⟨Z1198,Z4322,Z1198,Z1198⟩,⟨Z1862,Z5036,Z1862,Z1862⟩,⟨(R u113 Z2517 113),(R Z6290 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z545,Z3639,(R Z7634 u24 24),Z545⟩,⟨Z1358,Z4498,Z1358,Z1358⟩,⟨Z2044,(R Z5320 u20 20),Z2044,Z2044⟩,⟨Z2681,Z6809,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2933 113),(R (R Z7073 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z927,Z3994,(R Z7847 u128 128),Z927⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4799,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2223,Z5515,Z2223,Z2223⟩⟩,⟨⟨Z244,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7370,Z244⟩,⟨(R Z1116 u24 24),Z4204,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1788 u39 39),(R Z4945 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5674,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z398,Z3464,(R (R Z7464 u16 16) u80 80),Z398⟩,⟨Z1241,Z4372,Z1241,Z1241⟩,⟨Z1927,Z5216,Z1927,Z1927⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z573,Z3679,(R (R Z7666 u24 24) u128 128),Z573⟩,⟨Z1402,Z4536,Z1402,Z1402⟩,⟨(R u103 Z2064 103),(R Z5354 u20 20),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2763,Z6840,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u124 Z2985 124) 126),Z7181,(R u1 Z99 1)⟩,⟨Z970,Z4027,Z970,Z970⟩,⟨(R u93 Z1593 93),Z4822,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2247,Z5544,Z2247,Z2247⟩⟩,⟨⟨(R Z294 u78 78),Z3323,(R (R Z7409 u16 16) u80 80),(R Z294 u78 78)⟩,⟨Z1140,Z4232,Z1140,Z1140⟩,⟨Z1825,Z4970,Z1825,Z1825⟩,⟨Z2456,Z5721,Z2456,Z2456⟩⟩,⟨⟨(R u14 Z472 14),Z3531,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u14 Z472 14)⟩,⟨(R u93 Z1286 93),Z4423,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5241,Z1961,Z1961⟩,⟨(R u49 Z2588 49),Z6754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z606,Z3737,Z7698,Z606⟩,⟨(R (R Z1439 u20 20) u60 60),Z4593,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2115 109),(R Z5399 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2815 127),(R Z6862 u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2848,(R (R Z6935 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z3816,Z7748,(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z4674,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2170,Z5448,Z2170,Z2170⟩⟩,⟨⟨Z159,(R u124 Z3035 124),(R Z7256 u128 128),Z159⟩,⟨Z1027,Z4076,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4861,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2281,Z5599,Z2281,Z2281⟩⟩,⟨⟨(R u103 Z335 103),Z3384,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u103 Z335 103)⟩,⟨Z1179,(R Z4291 u20 20),Z1179,Z1179⟩,⟨Z1850,Z5003,Z1850,Z1850⟩,⟨(R u49 Z2502 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z519,Z3613,Z7590,Z519⟩,⟨Z1336,Z4470,Z1336,Z1336⟩,⟨(R u103 Z2015 103),Z5279,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6787 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2887 u128 128),Z7002,(R u65 Z34 65)⟩,⟨Z901,Z3866,Z7788,Z901⟩,⟨(R (R u93 Z1499 93) u125 125),Z4747,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2191,Z5477,Z2191,Z2191⟩⟩,⟨⟨Z189,(R u124 Z3098 124),(R (R Z7304 u16 16) u80 80),Z189⟩,⟨(R u93 Z1070 93),Z4106,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z4924,Z1753,Z1753⟩,⟨(R u45 Z2307 45),Z5639,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3430,(R (R Z7451 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1229,Z4334,Z1229,Z1229⟩,⟨Z1866,Z5043,Z1866,Z1866⟩,⟨Z2522,(R (R Z6306 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z551,Z3645,(R Z7638 u24 24),Z551⟩,⟨Z1365,Z4516,Z1365,Z1365⟩,⟨Z2048,(R Z5328 u20 20),Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R Z6821 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z2967 u60 60) u62 62),(R (R Z7077 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z932,Z4006,Z932,Z932⟩,⟨(R u29 Z1555 29),Z4803,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2230,Z5522,Z2230,Z2230⟩⟩,⟨⟨(R u14 Z261 14),(R u127 Z3255 127),Z7378,(R u14 Z261 14)⟩,⟨Z1120,Z4210,Z1120,Z1120⟩,⟨(R u103 Z1797 103),Z4953,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 Z2356 109),Z5689,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3491,(R (R Z7468 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1245,Z4378,Z1245,Z1245⟩,⟨Z1937,Z5223,Z1937,Z1937⟩,⟨(R u113 Z2554 113),(R Z6599 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z580,Z3708,(R Z7670 u24 24),Z580⟩,⟨Z1408,Z4555,Z1408,Z1408⟩,⟨Z2069,(R Z5364 u20 20),Z2069,Z2069⟩,⟨(R u126 Z2771 126),Z6845,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z2989 126),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z103 1)⟩,⟨Z983,Z4034,Z983,Z983⟩,⟨(R (R Z1627 u16 16) u24 24),Z4831,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2255,Z5554,Z2255,Z2255⟩⟩,⟨⟨(R Z298 u78 78),Z3328,(R (R Z7413 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1145,Z4238,Z1145,Z1145⟩,⟨Z1829,Z4975,Z1829,Z1829⟩,⟨(R Z2460 u16 16),Z5738,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u14 Z478 14),Z3538,(R Z7505 u24 24),(R u14 Z478 14)⟩,⟨Z1304,Z4430,Z1304,Z1304⟩,⟨Z1967,Z5248,Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6761,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3759,Z7706,(R Z613 u80 80)⟩,⟨Z1444,Z4602,Z1444,Z1444⟩,⟨Z2133,Z5419,Z2133,Z2133⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z6868 u128 128),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2857,(R (R Z6940 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z3830,(R Z7753 u128 128),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1476 29),Z4679,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2176,Z5455,Z2176,Z2176⟩⟩,⟨⟨(R Z165 u20 20),(R u127 Z3043 127),Z7266,(R Z165 u20 20)⟩,⟨Z1031,Z4082,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2285 124),Z5604,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3394,(R (R Z7437 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1183,(R Z4298 u20 20),Z1183,Z1183⟩,⟨Z1854,Z5008,Z1854,Z1854⟩,⟨(R u113 Z2509 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z531,Z3617,Z7600,Z531⟩,⟨Z1348,Z4479,Z1348,Z1348⟩,⟨(R (R u103 Z2025 103) u111 111),Z5293,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u124 Z2665 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2892 u128 128),(R Z7035 u128 128),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z3915,Z7798,(R Z907 u20 20)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4775,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2209,Z5494,Z2209,Z2209⟩⟩,⟨⟨Z193,(R u124 Z3102 124),(R (R Z7342 u24 24) u128 128),Z193⟩,⟨(R u93 Z1083 93),(R Z4191 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1759,Z4930,Z1759,Z1759⟩,⟨(R u109 Z2317 109),Z5657,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z382,Z3452,(R (R Z7455 u16 16) u80 80),Z382⟩,⟨Z1233,Z4347,Z1233,Z1233⟩,⟨Z1870,(R Z5203 u20 20),Z1870,Z1870⟩,⟨(R u49 Z2526 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z561,Z3652,(R Z7645 u24 24),Z561⟩,⟨Z1374,Z4526,Z1374,Z1374⟩,⟨(R Z2055 u39 39),(R Z5341 u20 20),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2734,Z6830,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2972 u60 60) u62 62),(R Z7107 u24 24),(R u65 Z70 65)⟩,⟨Z953,Z4011,Z953,Z953⟩,⟨(R u29 Z1567 29),Z4808,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2237 u111 111),Z5527,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u14 Z265 14),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u14 Z265 14)⟩,⟨Z1128,Z4216,Z1128,Z1128⟩,⟨Z1815,Z4957,Z1815,Z1815⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5708,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u65 Z441 65),Z3498,(R (R Z7477 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1249,Z4399,Z1249,Z1249⟩,⟨Z1946,Z5228,Z1946,Z1946⟩,⟨(R u113 Z2558 113),(R Z6706 u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3716,Z7688,(R Z588 u16 16)⟩,⟨Z1412,Z4564,Z1412,Z1412⟩,⟨Z2073,(R Z5376 u20 20),Z2073,Z2073⟩,⟨(R u126 Z2775 126),Z6850,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3019,(R (R Z7194 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z988,Z4055,Z988,Z988⟩,⟨(R (R Z1632 u16 16) u24 24),Z4838,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R Z2267 u60 60),Z5568,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z305,Z3339,(R (R Z7417 u16 16) u80 80),Z305⟩,⟨Z1160,(R Z4258 u20 20),Z1160,Z1160⟩,⟨Z1833,Z4982,Z1833,Z1833⟩,⟨(R (R Z2483 u80 80) u111 111),Z5755,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z499,Z3572,Z7526,Z499⟩,⟨Z1315,Z4442,Z1315,Z1315⟩,⟨Z1971,Z5254,Z1971,Z1971⟩,⟨(R u113 Z2612 113),Z6770,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3763,(R Z7717 u128 128),(R Z617 u80 80)⟩,⟨(R u124 Z1448 124),Z4606,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2150,Z5426,Z2150,Z2150⟩,⟨(R u127 Z2828 127),(R Z6880 u128 128),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2870,(R (R (R Z6945 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3847,(R Z7767 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z4696,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2182,Z5460,Z2182,Z2182⟩⟩,⟨⟨Z176,(R u124 Z3081 124),(R (R Z7294 u16 16) u80 80),Z176⟩,⟨Z1036,Z4094,Z1036,Z1036⟩,⟨Z1733,Z4884,Z1733,Z1733⟩,⟨(R u45 Z2297 45),Z5613,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3408,(R (R Z7442 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1193,Z4317,Z1193,Z1193⟩,⟨Z1858,Z5022,Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R (R Z6175 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z541,Z3632,Z7613,Z541⟩,⟨Z1354,Z4492,Z1354,Z1354⟩,⟨Z2030,Z5303,Z2030,Z2030⟩,⟨(R u124 Z2672 124),Z6799,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2916,(R (R Z7069 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z923,Z3983,Z7824,Z923⟩,⟨(R u93 Z1527 93),(R Z4789 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2214,Z5510,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z221 65),(R u45 (R u29 Z3125 29) 45),Z7356,(R u65 Z221 65)⟩,⟨Z1101,Z4199,Z1101,Z1101⟩,⟨Z1763,(R Z4939 u20 20),Z1763,Z1763⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5666,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z389,Z3458,(R (R Z7459 u16 16) u80 80),Z389⟩,⟨Z1237,Z4354,Z1237,Z1237⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5210,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2530 49),(R Z6398 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z565,Z3672,(R Z7653 u24 24),Z565⟩,⟨Z1388,Z4531,Z1388,Z1388⟩,⟨(R u103 Z2060 103),(R Z5347 u20 20),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2758 u62 62),Z6834,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z2978 126),Z7175,(R u1 Z89 1)⟩,⟨(R Z959 u20 20),Z4022,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4817,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2242,Z5535,Z2242,Z2242⟩⟩,⟨⟨Z277,Z3318,(R (R Z7403 u16 16) u80 80),Z277⟩,⟨Z1134,Z4227,Z1134,Z1134⟩,⟨Z1821,Z4966,Z1821,Z1821⟩,⟨(R u45 Z2395 45),Z5713,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z459,Z3505,(R (R Z7484 u16 16) u80 80),Z459⟩,⟨Z1253,Z4403,Z1253,Z1253⟩,⟨Z1951,Z5236,Z1951,Z1951⟩,⟨(R u49 Z2578 49),Z6725,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z599,Z3726,Z7692,Z599⟩,⟨Z1419,Z4572,Z1419,Z1419⟩,⟨Z2082,(R Z5385 u20 20),Z2082,Z2082⟩,⟨(R u126 Z2780 126),Z6856,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u124 Z3026 124) 127),(R (R Z7198 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,⟨(R Z1654 u128 128),Z4843,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2271 124),Z5587,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3353,(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z322 u39 39)⟩,⟨Z1167,(R Z4267 u20 20),Z1167,Z1167⟩,⟨Z1837,Z4987,Z1837,Z1837⟩,⟨(R u49 Z2490 49),Z5797,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3582,Z7534,(R Z507 u78 78)⟩,⟨Z1322,Z4447,Z1322,Z1322⟩,⟨Z1975,Z5262,Z1975,Z1975⟩,⟨(R u113 Z2616 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3773,Z7736,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u124 Z1452 124),Z4651,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2157,Z5434,Z2157,Z2157⟩,⟨(R u103 Z2832 103),Z6906,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2843,(R (R Z6932 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z724,Z3800,Z7743,Z724⟩,⟨(R u124 Z1457 124),Z4658,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2164,Z5443,Z2164,Z2164⟩⟩,⟨⟨Z141,(R u127 (R u124 Z3032 124) 127),Z7240,Z141⟩,⟨Z1024,Z4072,Z1024,Z1024⟩,⟨Z1659,Z4853,Z1659,Z1659⟩,⟨Z2277,Z5593,Z2277,Z2277⟩⟩,⟨⟨(R u103 Z330 103),Z3375,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u103 Z330 103)⟩,⟨(R Z1173 u24 24),(R Z4278 u20 20),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,Z4997,Z1847,Z1847⟩,⟨(R u49 Z2496 49),Z5839,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z512,Z3594,(R Z7567 u24 24),Z512⟩,⟨Z1329,Z4454,Z1329,Z1329⟩,⟨(R u103 Z2009 103),Z5271,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2651 u20 20),(R (R Z6784 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2879,(R Z6975 u24 24),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3856,Z7777,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),Z4742,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2187,Z5474,Z2187,Z2187⟩⟩,⟨⟨Z186,(R u124 Z3092 124),(R (R Z7299 u16 16) u80 80),Z186⟩,⟨Z1041,Z4102,Z1041,Z1041⟩,⟨Z1749,(R Z4921 u20 20),Z1749,Z1749⟩,⟨(R u45 Z2303 45),Z5632,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z360,Z3424,(R (R Z7447 u16 16) u80 80),Z360⟩,⟨Z1199,Z4326,Z1199,Z1199⟩,⟨Z1863,Z5037,Z1863,Z1863⟩,⟨(R u113 Z2518 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z546,Z3641,(R Z7635 u24 24),Z546⟩,⟨Z1359,Z4499,Z1359,Z1359⟩,⟨Z2045,(R Z5322 u20 20),Z2045,Z2045⟩,⟨(R u49 Z2682 49),(R Z6817 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2934 113),(R (R Z7074 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z929,Z3998,Z929,Z929⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4800,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2224,Z5516,Z2224,Z2224⟩⟩,⟨⟨Z247,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7371,Z247⟩,⟨(R Z1117 u24 24),Z4206,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1789,(R Z4946 u20 20),Z1789,Z1789⟩,⟨(R u45 Z2334 45),Z5675,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z401 u80 80),Z3467,(R (R Z7465 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1242,Z4374,Z1242,Z1242⟩,⟨Z1931,Z5217,Z1931,Z1931⟩,⟨(R u113 Z2551 113),Z6542,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z574,Z3689,(R Z7667 u24 24),Z574⟩,⟨Z1403,Z4538,Z1403,Z1403⟩,⟨(R u103 Z2065 103),(R Z5358 u20 20),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2764,Z6841,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z2986 124),Z7182,(R u1 Z100 1)⟩,⟨Z979,Z4028,Z979,Z979⟩,⟨(R u127 (R u93 Z1594 93) 127),Z4826,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2249,Z5547,Z2249,Z2249⟩⟩,⟨⟨(R Z295 u78 78),Z3324,(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z295 u78 78)⟩,⟨Z1142,Z4234,Z1142,Z1142⟩,⟨Z1826,Z4972,Z1826,Z1826⟩,⟨(R Z2457 u16 16),Z5732,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z475,Z3533,(R Z7501 u24 24),Z475⟩,⟨(R u93 Z1287 93),Z4426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z5242,Z1962,Z1962⟩,⟨(R u49 Z2589 49),Z6755,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z607,Z3741,Z7700,Z607⟩,⟨Z1440,Z4595,Z1440,Z1440⟩,⟨(R u109 Z2116 109),(R Z5403 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),Z6863,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2851,(R (R Z6936 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z3818,Z7749,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z4675,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2171,Z5449,Z2171,Z2171⟩⟩,⟨⟨(R Z162 u20 20),(R u127 Z3037 127),Z7257,(R Z162 u20 20)⟩,⟨Z1028,Z4078,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4863,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2282 124),Z5601,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3385,(R (R Z7434 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1180,(R Z4292 u20 20),Z1180,Z1180⟩,⟨Z1851,Z5005,Z1851,Z1851⟩,⟨(R u49 Z2505 49),Z6002,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z522,Z3614,Z7592,Z522⟩,⟨Z1341,Z4471,Z1341,Z1341⟩,⟨(R u103 Z2016 103),Z5280,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2659 124),(R (R Z6788 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z2888 u128 128),(R Z7008 u128 128),Z35⟩,⟨(R Z904 u20 20),Z3868,(R Z7790 u128 128),(R Z904 u20 20)⟩,⟨Z1500,Z4769,Z1500,Z1500⟩,⟨Z2197,Z5488,Z2197,Z2197⟩⟩,⟨⟨Z190,(R (R u124 Z3099 124) u128 128),(R (R Z7305 u16 16) u80 80),Z190⟩,⟨(R u93 Z1076 93),Z4107,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z4925,Z1755,Z1755⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5643,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3432,(R (R (R Z7452 u16 16) u80 80) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1230,Z4336,Z1230,Z1230⟩,⟨Z1867,Z5047,Z1867,Z1867⟩,⟨(R u49 Z2523 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z557,Z3647,(R Z7639 u24 24),Z557⟩,⟨Z1368,Z4518,Z1368,Z1368⟩,⟨Z2049,(R Z5329 u20 20),Z2049,Z2049⟩,⟨(R u113 Z2719 113),(R Z6822 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2968 u60 60) u62 62),(R (R Z7078 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z933,Z4007,Z933,Z933⟩,⟨(R u29 Z1556 29),Z4804,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2231,Z5523,Z2231,Z2231⟩⟩,⟨⟨(R u14 Z262 14),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7379,(R u14 Z262 14)⟩,⟨(R Z1121 u24 24),Z4211,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z1798 103),Z4954,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2357 109),Z5693,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z429 u13 13),Z3493,(R (R Z7472 u16 16) u80 80),(R Z429 u13 13)⟩,⟨Z1246,Z4379,Z1246,Z1246⟩,⟨Z1940,Z5224,Z1940,Z1940⟩,⟨(R u113 Z2555 113),(R Z6626 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z581,Z3710,(R (R Z7672 u24 24) u128 128),Z581⟩,⟨Z1409,Z4556,Z1409,Z1409⟩,⟨Z2070,(R Z5368 u20 20),Z2070,Z2070⟩,⟨Z2772,(R Z6847 u128 128),Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 Z2990 126),(R (R Z7191 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z984,Z4035,Z984,Z984⟩,⟨(R Z1629 u16 16),Z4832,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2257,Z5555,Z2257,Z2257⟩⟩,⟨⟨(R Z299 u78 78),Z3333,(R (R Z7414 u16 16) u80 80),(R Z299 u78 78)⟩,⟨Z1146,Z4239,Z1146,Z1146⟩,⟨Z1830,Z4979,Z1830,Z1830⟩,⟨(R Z2461 u16 16),Z5739,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z483,Z3540,(R (R Z7511 u24 24) u128 128),Z483⟩,⟨Z1307,Z4432,Z1307,Z1307⟩,⟨Z1968,Z5249,Z1968,Z1968⟩,⟨(R u113 Z2603 113),(R Z6763 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3760,(R Z7711 u128 128),(R Z614 u80 80)⟩,⟨Z1445,Z4603,Z1445,Z1445⟩,⟨Z2136,Z5420,Z2136,Z2136⟩,⟨(R u127 Z2822 127),Z6869,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2863 u24 24),(R (R Z6941 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z3841,Z7760,(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1477 29),Z4680,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2177,Z5457,Z2177,Z2177⟩⟩,⟨⟨(R Z166 u20 20),(R u127 Z3044 127),(R Z7271 u128 128),(R Z166 u20 20)⟩,⟨Z1032,Z4086,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2287 124),Z5608,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z343,Z3395,(R (R Z7438 u16 16) u80 80),Z343⟩,⟨Z1184,(R Z4299 u20 20),Z1184,Z1184⟩,⟨Z1855,Z5012,Z1855,Z1855⟩,⟨(R u113 Z2510 113),(R Z6098 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z533,Z3618,(R Z7604 u128 128),Z533⟩,⟨Z1350,Z4487,Z1350,Z1350⟩,⟨(R (R u103 Z2027 103) u111 111),Z5294,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u124 Z2668 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2893,(R (R Z7038 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z908,Z3975,Z7800,Z908⟩,⟨(R u29 Z1505 29),Z4777,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2210,Z5495,Z2210,Z2210⟩⟩,⟨⟨Z194,(R (R u124 Z3103 124) u128 128),Z7344,Z194⟩,⟨(R u93 Z1088 93),Z4194,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1760,Z4931,Z1760,Z1760⟩,⟨(R u109 Z2322 109),Z5658,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z383,Z3454,(R (R Z7456 u16 16) u80 80),Z383⟩,⟨Z1234,Z4350,Z1234,Z1234⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5204 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2527 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z562,Z3654,(R Z7649 u24 24),Z562⟩,⟨Z1380,Z4527,Z1380,Z1380⟩,⟨(R u103 Z2057 103),(R Z5342 u20 20),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2744,Z6831,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 (R u124 Z2973 124) 126),(R (R Z7117 u24 24) u128 128),(R u65 Z71 65)⟩,⟨Z954,Z4012,Z954,Z954⟩,⟨(R u93 Z1580 93),Z4809,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2238 u111 111),Z5528,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u14 Z267 14),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7400 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1131,Z4218,Z1131,Z1131⟩,⟨Z1818,Z4960,Z1818,Z1818⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5710,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z3500,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z446 65)⟩,⟨Z1250,Z4400,Z1250,Z1250⟩,⟨Z1947,Z5229,Z1947,Z1947⟩,⟨Z2575,(R (R Z6716 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z593,Z3718,Z7689,Z593⟩,⟨Z1413,Z4567,Z1413,Z1413⟩,⟨Z2074,(R Z5377 u20 20),Z2074,Z2074⟩,⟨Z2776,Z6853,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3020 u60 60) u63 63),(R (R Z7195 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1016,Z4056,Z1016,Z1016⟩,⟨Z1637,Z4839,Z1637,Z1637⟩,⟨(R Z2268 u60 60),Z5572,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z306,Z3341,(R (R Z7421 u16 16) u80 80),Z306⟩,⟨Z1161,(R Z4260 u20 20),Z1161,Z1161⟩,⟨Z1834,Z4984,Z1834,Z1834⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z5757,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z500,Z3574,Z7527,Z500⟩,⟨Z1316,Z4443,Z1316,Z1316⟩,⟨Z1972,Z5258,Z1972,Z1972⟩,⟨(R u113 Z2613 113),Z6771,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3764,Z7733,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1449 124),Z4607,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2151,Z5427,Z2151,Z2151⟩,⟨(R u103 Z2829 103),(R Z6882 u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2872,(R Z6958 u128 128),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3849,Z7769,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),(R Z4735 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2183,Z5464,Z2183,Z2183⟩⟩,⟨⟨Z181,(R u124 Z3082 124),(R (R (R Z7295 u16 16) u24 24) u80 80),Z181⟩,⟨Z1037,Z4095,Z1037,Z1037⟩,⟨Z1734,Z4885,Z1734,Z1734⟩,⟨(R u45 Z2298 45),Z5618,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z347,Z3413,(R (R (R Z7443 u16 16) u80 80) u128 128),Z347⟩,⟨Z1195,Z4318,Z1195,Z1195⟩,⟨Z1859,Z5023,Z1859,Z1859⟩,⟨(R u113 Z2514 113),(R Z6230 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z542,Z3633,Z7614,Z542⟩,⟨Z1355,Z4494,Z1355,Z1355⟩,⟨Z2041,(R Z5314 u20 20),Z2041,Z2041⟩,⟨Z2673,Z6801,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2921 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u1 Z43 1)⟩,⟨Z924,Z3984,(R Z7826 u128 128),Z924⟩,⟨(R u93 Z1528 93),(R Z4790 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2215,Z5511,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z227 65),(R u126 Z3201 126),Z7357,(R u65 Z227 65)⟩,⟨Z1102,Z4200,Z1102,Z1102⟩,⟨Z1765,(R Z4940 u20 20),Z1765,Z1765⟩,⟨Z2329,Z5667,Z2329,Z2329⟩⟩,⟨⟨Z391,Z3460,(R (R (R Z7460 u16 16) u80 80) u128 128),Z391⟩,⟨Z1238,Z4355,Z1238,Z1238⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5211,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2531 49),(R Z6446 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z567,Z3674,(R Z7657 u24 24),Z567⟩,⟨Z1389,Z4532,Z1389,Z1389⟩,⟨(R u103 Z2061 103),(R Z5348 u20 20),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2759 u62 62),Z6835,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z2979 126),Z7178,(R u1 Z90 1)⟩,⟨(R Z960 u20 20),Z4023,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z4819,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2243,Z5536,Z2243,Z2243⟩⟩,⟨⟨Z285,Z3319,(R (R Z7405 u16 16) u80 80),Z285⟩,⟨Z1135,Z4228,Z1135,Z1135⟩,⟨Z1822,Z4967,Z1822,Z1822⟩,⟨Z2435,Z5718,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z465 14),Z3506,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u14 Z465 14)⟩,⟨Z1254,Z4404,Z1254,Z1254⟩,⟨Z1954,Z5237,Z1954,Z1954⟩,⟨(R u49 Z2579 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z600,Z3729,Z7693,Z600⟩,⟨Z1425,Z4574,Z1425,Z1425⟩,⟨Z2083,(R Z5386 u20 20),Z2083,Z2083⟩,⟨Z2783,Z6857,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3028 124),(R (R Z7199 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1020,Z4066,Z1020,Z1020⟩,⟨(R (R Z1655 u80 80) u128 128),Z4845,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2272,Z5588,Z2272,Z2272⟩⟩,⟨⟨(R Z323 u39 39),Z3355,(R (R (R Z7425 u16 16) u24 24) u80 80),(R Z323 u39 39)⟩,⟨(R Z1169 u24 24),(R Z4270 u20 20),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1838,Z4991,Z1838,Z1838⟩,⟨(R u49 Z2491 49),Z5798,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3585,(R Z7538 u128 128),(R Z508 u78 78)⟩,⟨Z1323,Z4448,Z1323,Z1323⟩,⟨Z1976,Z5263,Z1976,Z1976⟩,⟨(R u113 Z2617 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3793,Z7738,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1453,Z4652,Z1453,Z1453⟩,⟨Z2158,Z5436,Z2158,Z2158⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6907,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34782 ok34782)
