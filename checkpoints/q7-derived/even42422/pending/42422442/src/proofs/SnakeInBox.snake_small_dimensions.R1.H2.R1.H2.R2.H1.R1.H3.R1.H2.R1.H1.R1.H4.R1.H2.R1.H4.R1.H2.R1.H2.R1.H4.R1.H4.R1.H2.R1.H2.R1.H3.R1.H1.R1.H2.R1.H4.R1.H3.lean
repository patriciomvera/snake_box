import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s24598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 524323) (lf 57349) (lf 57349)) (node (lf 136901614297269) (lf 12080119860) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 138005084798990) (lf 1810635) (lf 1810635)) (node (lf 66528440393833) (lf 1153052358839484472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154239495) (lf 109964249595944) (lf 3154239495) (lf 3154239495)) (node (lf 565315) (lf 1134992876326354972) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 1062957274601717828) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 9445881521099733975230)) (node (node (lf 15033680028) (lf 123156241842240) (lf 15033680028) (lf 15033680028)) (node (lf 127556839325892) (lf 1008918473160097832) (lf 127556839325892) (lf 127556839325892)) (node (lf 9076870068535266164902) (lf 882786895388639240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457325)) (node (node (lf 16308936883) (lf 10469310492) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 1144037459110920256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 738671708118220820) (lf 2007157) (lf 2007157)) (lf 3473761))) (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 1548467) (lf 139650191573046) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554777) (lf 972886377069412422) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339626117) (lf 136352529055788) (lf 99516339626117) (lf 99516339626117)) (node (lf 125907840344261) (lf 1008893184392413214) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1071965573368102982) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 125356406513826) (lf 1144024264971190339) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306960629957) (lf 139646432968748) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1044936275599491080) (lf 7449976939) (lf 7449976939)) (lf 3473723)) (node (node (lf 134702322573461) (lf 10603577374) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 6789149506826970382372) (lf 139104933028069) (lf 139104933028069)) (lf 3162487))) (node (node (node (lf 13221666949) (lf 900827138327379996) (lf 13221666949) (lf 13221666949)) (node (lf 4094074925) (lf 116561923440716) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1130538757407031332) (lf 14832738461) (lf 14832738461)) (lf 136904835801273)) (node (node (lf 100615985488019) (lf 138551552344110) (lf 100615985488019) (lf 100615985488019)) (node (lf 127008023044231) (lf 9371900839435329765406) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 17181139024) (lf 6778560549) (lf 6778560549)) (lf 3178773)) (node (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879004368910) (lf 1144026463994478638) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127590605) (lf 1044953867785797640) (lf 139104127590605) (lf 139104127590605)) (lf 3211591)) (node (node (lf 65424767508519) (lf 524328) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 16844980232) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511283) (lf 972867685371740196) (lf 69827109511283) (lf 69827109511283)) (lf 3539325))) (node (node (node (lf 1188972292462395396) (lf 918841536971112478) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 138001057972280) (lf 17114587351) (lf 17114587351)) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 918834390481076278) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 900819985864507432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231)) (lf 3440927)) (node (node (lf 59926403915789) (lf 1117010368419266646) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 9150593966940080570422) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105583) (lf 130849266335756) (lf 2105583) (lf 2105583)) (lf 3408215)) (node (node (lf 9076653869361651925142) (lf 15033172012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 138004279394316) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204444672183) (lf 891803991053746214) (lf 140204444672183) (lf 140204444672183)) (lf 10603749406)))) (node (node (node (node (lf 286739) (lf 13423108168) (lf 286739) (lf 286739)) (node (lf 16644513974) (lf 117659824472116) (lf 16644513974) (lf 16644513974)) (node (lf 1827019) (lf 1130504671472320532) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 7969885260326791331908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422724115) (lf 136350381572136) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 9371954881531346681884) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 1130538759554515012) (lf 843811) (lf 843811)) (lf 17249067261)) (node (node (lf 352291) (lf 138549404860480) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 963886874261880872) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 828752495148040200) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506479)) (node (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 9298113886230101524552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727597867093) (lf 882786896194338836) (lf 68727597867093) (lf 68727597867093)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 16644333688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564851) (lf 14362001472) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701)) (node (lf 141303956299961) (lf 1153040265150922822) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 810733704834072708) (lf 139651063988268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8412670172896167502018) (lf 7896026205547059920926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 140750777180230) (lf 1597603) (lf 1597603)) (lf 3326211)) (node (node (lf 30239724216359) (lf 954875276826345539) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137707210) (lf 1135024762163740716) (lf 129757137707210) (lf 129757137707210)) (node (lf 9224444023324234301610) (lf 972885277557686280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193)) (node (node (lf 134702591025317) (lf 109961766567966) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 9298276029010826690656) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 8707610890496253411364) (lf 136905641205941) (lf 136905641205941)) (lf 3309943))) (node (node (node (lf 1543577607) (lf 1135014318951071772) (lf 1543577607) (lf 1543577607)) (node (lf 8389107757) (lf 138552156323916) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (lf 9187586568371679461560)) (node (node (lf 118209782210711) (lf 954862082686738484) (lf 118209782210711) (lf 118209782210711)) (node (lf 8486466154191170060422) (lf 9371954882630858309662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1062968269717995608) (lf 15638241445) (lf 15638241445)) (lf 3162391)) (node (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513262256791060552) (lf 1144037459110920238) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438324271) (lf 1071986461069115400) (lf 69826438324271) (lf 69826438324271)) (lf 3391821)) (node (node (lf 65424633159703) (lf 15033172008) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 138004547862536) (lf 66526963769429) (lf 66526963769429)) (node (lf 69827109511223) (lf 1098968476817162276) (lf 69827109511223) (lf 69827109511223)) (lf 3441023))) (node (node (node (lf 1188989886728839174) (lf 1008895937332641822) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1130533261190987832) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 14832345237) (lf 1116992774085738550) (lf 14832345237) (lf 14832345237)) (node (lf 57730333745221) (lf 1116992771199516712) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 11068532865973856059404) (lf 1144031964036055126) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045637) (lf 1144026463994478656) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105577) (lf 1044925280483049486) (lf 2105577) (lf 2105577)) (lf 3211609)) (node (node (lf 1515577) (lf 12080021550) (lf 1515577) (lf 1515577)) (node (lf 1117015867454570708) (lf 17181925388) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310421687) (lf 1153040263003439142) (lf 140204310421687) (lf 140204310421687)) (lf 360483)))) (node (node (node (node (lf 1138821) (lf 13691543628) (lf 1138821) (lf 1138821)) (node (lf 499739) (lf 139650057355316) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 1130531059751780372) (lf 2056403) (lf 2056403)) (node (lf 66528305946681) (lf 972885277557784644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 10939269164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 963857187447570462) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 108862053679174) (lf 1925349) (lf 1925349)) (lf 17249067233)) (node (node (lf 1400995) (lf 139646432993344) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 1135030259721961512) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 1062939679260966920) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359031)) (node (node (lf 64324987412501) (lf 116558702215196) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 9372062992111659581512) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1071938082557263892) (lf 68727329169461) (lf 68727329169461)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (node (lf 2056371) (lf 17046683712) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 141303956283609) (lf 140753058463824) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 954862087519248516) (lf 13086752814) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8412670172895966150788) (lf 963857187447767070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 138004279394384) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 1008918477656555596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747527) (lf 1008905279020367918) (lf 7449747527) (lf 7449747527)) (node (lf 68726792429645) (lf 108857020432392) (lf 68726792429645) (lf 68726792429645)) (lf 3522881)) (node (node (lf 9002857885867424759972) (lf 123155906297886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 16844423176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664330421) (lf 828752496758816804) (lf 139104664330421) (lf 139104664330421)) (lf 3539321))) (node (node (node (lf 2617368583) (lf 86865915265054) (lf 2617368583) (lf 2617368583)) (node (lf 16980091037) (lf 136353669906516) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1062940781927301158) (lf 8523604055) (lf 8523604055)) (lf 1024123)) (node (node (lf 963870386419851410) (lf 963877534721294388) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 48933166964805) (lf 98959536537640) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 140754334449752) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 57727112224777) (lf 1135023665269669972) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 9150485879449511854132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718443) (lf 882795691481792524) (lf 17114718443) (lf 17114718443)) (lf 3244369)) (node (node (lf 93696104730989123407757334) (lf 376876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498056) (lf 17181925384) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 69826975031351) (lf 8707908128071660404772) (lf 69826975031351) (lf 69826975031351)) (lf 1597475))) (node (node (node (lf 42333143932939) (lf 1134993975838007326) (lf 42333143932939) (lf 42333143932939)) (node (lf 139650796011678) (lf 85764994301980) (lf 139650796011678) (lf 139650796011678)) (node (lf 1585320401457348688) (lf 140754334187576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399830) (lf 109964249595968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933703852041) (lf 954873077803057192) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 140754334679156) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 11142328850567594852390) (lf 1135030264486920288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 1135023662652096576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679251) (lf 1044936275599491086) (lf 7852679251) (lf 7852679251)) (lf 3440987)) (node (node (lf 35737953558569) (lf 13690830894) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 108862053597198) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 1153052357631524902) (lf 135805189939383) (lf 135805189939383)) (lf 376867)))) (node (node (node (node (lf 1138823) (lf 14227767363) (lf 1138823) (lf 1138823)) (node (lf 1007679) (lf 117659958689846) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543862660726840) (lf 8560262135479863541828) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10182981059645083369476) (lf 112163272884268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926090784102505085681668) (lf 1116979577059901470) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1130522267014070342) (lf 1925351) (lf 1925351)) (lf 17249018081)) (node (node (lf 24741763391493) (lf 963880284506996808) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928820162573) (lf 1135006070465789996) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 972868784883023880) (lf 136904835915977) (lf 136904835915977)) (lf 3277113)) (node (node (lf 64324987297813) (lf 138548935098396) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 9298122900026426048596) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320629) (lf 7305658333195195957270) (lf 136905641320629) (lf 136905641320629)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (node (lf 4362575925) (lf 123158724870216) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130531060825522212) (lf 14832804045) (lf 14832804045)) (node (lf 136905641107641) (lf 140753863868496) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447049751) (lf 123156241842222) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217821732469624815622) (lf 7896107270340352737310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 138004682096720) (lf 7315693637) (lf 7315693637)) (lf 3260681)) (node (node (lf 126456052375714) (lf 1135019267223158860) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449665551) (lf 123151745286190) (lf 7449665551) (lf 7449665551)) (node (lf 139104127639757) (lf 118753162035208) (lf 139104127639757) (lf 139104127639757)) (lf 3227973)) (node (node (lf 9002857885867424645268) (lf 360488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 137999849668616) (lf 1777753) (lf 1777753)) (node (lf 9150688575524852891828) (lf 882795692287361060) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 107212987432990) (lf 4765048839) (lf 4765048839)) (node (lf 4362592303) (lf 136353804124246) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999)) (lf 2056435)) (node (node (lf 253979) (lf 1144013269854871604) (lf 253979) (lf 253979)) (node (lf 57729796874311) (lf 900818886352863272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1130537662458789992) (lf 7449944167) (lf 7449944167)) (lf 3490077)) (node (node (lf 7181017131) (lf 1144030866671910996) (lf 7181017131) (lf 7181017131)) (node (lf 16309215443) (lf 1008906378532094006) (lf 16309215443) (lf 16309215443)) (node (lf 17248936173) (lf 91264834125836) (lf 17248936173) (lf 17248936173)) (lf 3424597)) (node (node (lf 135801968418967) (lf 13422362668) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 138001863180300) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204444672243) (lf 8560118003799113007142) (lf 140204444672243) (lf 140204444672243)) (lf 10469531676))) (node (node (node (lf 9887797112474035109892) (lf 1144021518340046878) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 175926223028284) (lf 1008892084880785436) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821471) (lf 138001863278660) (lf 17248821471) (lf 17248821471)) (lf 115457101795695841518534718)) (node (node (lf 1302685) (lf 117658683621440) (lf 1302685) (lf 1302685)) (node (lf 128106595147973) (lf 1135017065582231592) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 101158827966472) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 3691405331) (lf 1144050655733727352) (lf 3691405331) (lf 3691405331)) (node (lf 119311307415701) (lf 1135024762163740736) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 17180524558) (lf 16443662547) (lf 16443662547)) (lf 3318163)) (node (node (lf 66524279119913) (lf 16643981358) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007699) (lf 138004279394318) (lf 1007699) (lf 1007699)) (node (lf 9150697582724241866934) (lf 1153030368606601272) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 1335360) (lf 155653) (lf 155653)) (node (lf 12416630964) (lf 109963242962996) (lf 12416630964) (lf 12416630964)) (node (lf 2056413) (lf 138005219033102) (lf 2056413) (lf 2056413)) (node (lf 66528440393817) (lf 1153055657374416952) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3154370575) (lf 112163272884264) (lf 3154370575) (lf 3154370575)) (node (lf 581699) (lf 1144000075715313692) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (lf 9445881521099197104318)) (node (node (lf 1335331) (lf 123151745310784) (lf 1335331) (lf 1335331)) (node (lf 1044953874296258756) (lf 1117004865827602472) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 891794094777597960) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 12282388627) (lf 10469343260) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1144050653250650176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867123) (lf 1153011674492731412) (lf 68727597867123) (lf 68727597867123)) (lf 3490145))) (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (node (lf 1548459) (lf 13422362688) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1062934734277804054) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554745) (lf 1044943972181082182) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525670533) (lf 138549404860460) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377215173) (lf 1116979577059917854) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 125355399856260) (lf 1144024269602144328) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464516) (lf 918844280247222316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 140749836845064) (lf 16040960235) (lf 16040960235)) (lf 3506491)) (node (node (lf 103916265447573) (lf 98966650126366) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028053) (lf 747687703466000420) (lf 139104933028053) (lf 139104933028053)) (lf 3211639))) (node (node (node (lf 13221798021) (lf 918841536836894748) (lf 13221798021) (lf 13221798021)) (node (lf 4094074909) (lf 117661435084876) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 140754334023716) (lf 16980353181) (lf 16980353181)) (lf 9445854497302812360920)) (node (node (lf 118208171532435) (lf 900818892459933748) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575462789314) (lf 9150548917749667250206) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 17180876880) (lf 15906709733) (lf 15906709733)) (lf 3195157)) (node (node (lf 22542605918217) (lf 963886874261880899) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448841) (lf 1008923970718318638) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930598604) (lf 140751984590856) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3260743)) (node (node (lf 65424767508503) (lf 13422362664) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 138003205521416) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440377431) (lf 1044925280483409956) (lf 66528440377431) (lf 66528440377431)) (lf 3359103))) (node (node (node (lf 1188989884648439812) (lf 954852741804097566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1130522266074546232) (lf 14967038111) (lf 14967038111)) (lf 14020088513050138345532)) (node (node (lf 10478164998020038606868) (lf 954863182198366262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933703852101) (lf 954863182198259752) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130537662727225452) (lf 7449927751) (lf 7449927751)) (lf 3473695)) (node (node (lf 11068316684945203691532) (lf 1135024764781297750) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327403610181) (lf 9371954895824997842998) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919785) (lf 81369229328398) (lf 17248919785) (lf 17248919785)) (lf 3424599)) (node (node (lf 9076626847213796245654) (lf 16643981356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762026697) (lf 129752774836236) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775440087) (lf 1062940778772955174) (lf 136905775440087) (lf 136905775440087)) (lf 13087522846)))) (node (node (node (node (lf 548883) (lf 13422362691) (lf 548883) (lf 548883)) (node (lf 16644513972) (lf 123157382692916) (lf 16644513972) (lf 16644513972)) (node (lf 2056415) (lf 1130512368053829652) (lf 2056415) (lf 2056415)) (node (lf 66528440164409) (lf 8560181070686570725444) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5570207763) (lf 138551552344104) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 810734797835272222) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 140750642962500) (lf 942147) (lf 942147)) (lf 141304359002337)) (node (node (lf 417827) (lf 138546787147840) (lf 417827) (lf 417827)) (node (lf 630859) (lf 1008923970718318632) (lf 630859) (lf 630859)) (node (lf 13282196222757368004648) (lf 90165322481672) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277107)) (node (node (lf 31339638579237) (lf 10469507100) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9150548940839411433544) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 891794095449096212) (lf 68727597867061) (lf 68727597867061)) (lf 3195235))) (node (node (node (lf 872488965) (lf 16643981379) (lf 872488965) (lf 872488965)) (node (lf 1564843) (lf 15033172032) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1130504672546062372) (lf 8389369933) (lf 8389369933)) (node (lf 136905775456473) (lf 1044953867785797712) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848892909928580) (lf 100060054863918) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7822338331541218279556) (lf 8264961087021922041886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 140754334302278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 30239724199943) (lf 954875284275494988) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472097464516) (lf 1117015860944044076) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 1044942872669356040) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 134702591025301) (lf 112160789856286) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 9372063005305799114848) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641074869) (lf 9002758795676143108132) (lf 136905641074869) (lf 136905641074869)) (lf 3342711))) (node (node (node (lf 2617319431) (lf 1144021518205829148) (lf 2617319431) (lf 2617319431)) (node (lf 8389107741) (lf 139651667968076) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 137999850012710) (lf 794719) (lf 794719)) (lf 9445854497302006923448)) (node (node (lf 118209782145159) (lf 954870335466537012) (lf 118209782145159) (lf 118209782145159)) (node (lf 1035945575395639430) (lf 9298275992726942973982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 1130533263338471512) (lf 16443613413) (lf 16443613413)) (lf 3277079)) (node (node (lf 57727112241161) (lf 1117009266760155220) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 1144052852273938478) (lf 5839167571) (lf 5839167571)) (node (lf 7449960495) (lf 140753461166088) (lf 7449960495) (lf 7449960495)) (lf 3457357)) (node (node (lf 93696104730989123407855654) (lf 16643981352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 138004682096648) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440148023) (lf 1107975676206120996) (lf 66528440148023) (lf 66528440148023)) (lf 3473791))) (node (node (node (lf 1188989886728839172) (lf 1116982328389730334) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12819292319) (lf 711654505716105244) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1130534360702631992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445872513900345131196)) (node (node (lf 990895282651873428) (lf 1135007172595253302) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166948361) (lf 116553870213160) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 11068532865973856010252) (lf 1117015865977405536) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 963886874261880896) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753462198504) (lf 1062939679260966926) (lf 140753462198504) (lf 140753462198504)) (lf 3277145)) (node (node (lf 35737953558581) (lf 12214255662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117012018962530504) (lf 82471626653710) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204310323415) (lf 8707908129171172032550) (lf 140204310323415) (lf 140204310323415)) (lf 1335340)))) (node (node (node (node (lf 1204357) (lf 13690830915) (lf 1204357) (lf 1204357)) (node (lf 1007677) (lf 12214337590) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 1130533258775068692) (lf 1728667) (lf 1728667)) (node (lf 66527500640313) (lf 1044942872669454404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 13086752812) (lf 1220629) (lf 1220629)) (node (lf 55531042086981) (lf 1008893184392364062) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 108859906195526) (lf 1990885) (lf 1990885)) (lf 17249050873)) (node (node (lf 1466531) (lf 918844280247222307) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 1144037459110920232) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282196222757233557544) (lf 1098968476816801800) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424567)) (node (node (lf 31339638464533) (lf 117658213859356) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 9298113888429124780108) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434528969722038816768052) (lf 140747421122580) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (node (lf 2056347) (lf 112163608428616) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 90170356006948) (lf 15101305037) (lf 15101305037)) (node (lf 141303956283577) (lf 1071986461069115472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 112161125400622) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1008893184392560670) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 129752774836304) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 1008918473160097859) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436399631) (lf 963870381587218478) (lf 5436399631) (lf 5436399631)) (node (lf 68726792233005) (lf 972886377069330440) (lf 68726792233005) (lf 68726792233005)) (lf 3547567)) (node (node (lf 9002857885867424759956) (lf 136350046027806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 16844439560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513108) (lf 8560118002699601379364) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 878300893987373086) (lf 4764852231) (lf 4764852231)) (node (lf 138551150149788) (lf 138552693194836) (lf 138551150149788) (lf 138551150149788)) (node (lf 6376054815) (lf 1130533259983028262) (lf 6376054815) (lf 6376054815)) (lf 1040507)) (node (node (lf 963870385950048390) (lf 1116991674574110772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 100059182383144) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1062977065811017832) (lf 16443547813) (lf 16443547813)) (lf 3391773)) (node (node (lf 57728185999369) (lf 1135023662652096579) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430150867) (lf 8265096207105371308084) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 90165322481676) (lf 17114718439) (lf 17114718439)) (lf 3293523)) (node (node (lf 101717107859607) (lf 12080021548) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 137998641561612) (lf 123709622509781) (lf 123709622509781)) (node (lf 113039213253971786519593046) (lf 1153049058962374692) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 1335363))) (node (node (node (lf 24740957888517) (lf 1135014319085289502) (lf 24740957888517) (lf 24740957888517)) (node (lf 1441187619047702584) (lf 1008892084880736284) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 891820488761327684) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 2089087)) (node (node (lf 10551960982613777399822) (lf 112161125400640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 963880277192015912) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 140753998405750) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 11142328850567594852366) (lf 1144037459110920259) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 1144030862041055296) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852679219) (lf 140749836845070) (lf 7852679219) (lf 7852679219)) (lf 3473755)) (node (node (lf 66524816023607) (lf 14227767342) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 138001997414414) (lf 761931) (lf 761931)) (node (lf 9372063017957968363734) (lf 7305793459875714990136) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1335342)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 417835) (lf 123157516910646) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 140754333892628) (lf 1810525) (lf 1810525)) (node (lf 13872496542763149099064) (lf 1153040265016705092) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99516339626131) (lf 116559171977260) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926681079912863791333380) (lf 1134993975837818910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130531063107223622) (lf 1990887) (lf 1990887)) (lf 1157564759124410592)) (node (node (lf 88255274378863047984037892) (lf 1117002671837872200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 1008906378532012076) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016101) (lf 1044926379994693640) (lf 16712016101) (lf 16712016101)) (lf 3309881)) (node (node (lf 93089501971846011145191444) (lf 139648446742556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 9150593983432754987092) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 1153012774138593302) (lf 139104664576213) (lf 139104664576213)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (node (lf 4362575917) (lf 136352864600136) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1062939682415673380) (lf 16980353237) (lf 16980353237)) (node (lf 141303956185305) (lf 1153052360986968152) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256632915856606773254) (lf 136350381572142) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 127008023060679) (lf 7896161313535881281566) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 138005084799056) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 126455045701766) (lf 1135019269370642508) (lf 126455045701766) (lf 126455045701766)) (node (lf 12322920488879407054918) (lf 139646432968750) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16980484325) (lf 127550328799240) (lf 16980484325) (lf 16980484325)) (lf 3293509)) (node (node (lf 1499191) (lf 376872) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 138001057775624) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298262528114529304756) (lf 8560172045895129923620) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 900809546275553310) (lf 11208417415) (lf 11208417415)) (node (lf 4362592287) (lf 138552827412566) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 140754334040102) (lf 15101321431) (lf 15101321431)) (lf 2056427)) (node (node (lf 1286299) (lf 1144021519816441908) (lf 1286299) (lf 1286299)) (node (lf 44535120453641) (lf 918833285130780712) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079)) (lf 3522845)) (node (node (lf 7181033515) (lf 1008923970718318659) (lf 7181033515) (lf 7181033515)) (node (lf 1744981) (lf 7896107283534492270646) (lf 1744981) (lf 1744981)) (node (lf 1958125) (lf 140749836845068) (lf 1958125) (lf 1958125)) (lf 3473749)) (node (node (lf 135801968320663) (lf 13690830892) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 16844980236) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775538391) (lf 1153022670817132582) (lf 136905775538391) (lf 136905775538391)) (lf 13087506460))) (node (node (node (lf 2080497675) (lf 13086588968) (lf 2080497675) (lf 2080497675)) (node (lf 175926223028280) (lf 8264961085922410414108) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305049) (lf 972885282054144068) (lf 15101305049) (lf 15101305049)) (lf 141304358953199)) (node (node (lf 15100797085) (lf 117653516083264) (lf 15100797085) (lf 15100797085)) (node (lf 128107668906183) (lf 1144024264971190312) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 127550328258568) (lf 16577781959) (lf 16577781959)) (lf 3326247)) (node (node (lf 92487031301390908245950482) (lf 1144050657881211000) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771093) (lf 1144031961552699456) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 140751984590862) (lf 16577880275) (lf 16577880275)) (lf 3375457)) (node (node (lf 66524816023593) (lf 16912449582) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608356753915930) (lf 129752774836238) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957162926262) (lf 972878680488017976) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 12080144436))))) (node (node (node (node (node (lf 155655) (lf 548928) (lf 155655) (lf 155655)) (node (lf 136351858475188) (lf 112162266251316) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810587) (lf 17181925390) (lf 1810587) (lf 1810587)) (node (lf 66528440393785) (lf 1153056756886061112) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1204243) (lf 116561319460904) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 9298122869240100470812) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1130534361507938372) (lf 942181) (lf 942181)) (lf 9408965512754617893054)) (node (node (lf 303139) (lf 136350381572160) (lf 303139) (lf 303139)) (node (lf 127557845983430) (lf 1135019264605519912) (lf 127557845983430) (lf 127557845983430)) (node (lf 57731139051561) (lf 81369229328392) (lf 57731139051561) (lf 57731139051561)) (lf 3408175)) (node (node (lf 16308953267) (lf 10469359644) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 9298077857433082495048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 1153022669609173012) (lf 68727329415221) (lf 68727329415221)) (lf 3514795))) (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (node (lf 1548443) (lf 13690830912) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130533258909286422) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300009) (lf 140750776565830) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117110136348821) (lf 139648916504620) (lf 117110136348821) (lf 117110136348821)) (node (lf 125908377247941) (lf 1144001175226794014) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 1026919682161262724) (lf 954875276826345507) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960038027460) (lf 954875276826345516) (lf 120960038027460) (lf 120960038027460)) (node (lf 15906726091) (lf 891820483057057800) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 134702859493557) (lf 100066161770526) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 7969741127546529169444) (lf 139104933028021) (lf 139104933028021)) (lf 3252619))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 8389107765) (lf 123158993305676) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976408625308) (lf 1130504672680280102) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445854497302812360888)) (node (node (lf 100615985488007) (lf 900827139937992756) (lf 100615985488007) (lf 100615985488007)) (node (lf 963880284776317062) (lf 9298122870339612098590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 17181925456) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 57727112241189) (lf 963886881576763476) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223437) (lf 1117015860944044078) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 1062977062656868360) (lf 1957999) (lf 1957999)) (lf 3293511)) (node (node (lf 65424633258023) (lf 13690830888) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882121) (lf 138004279394312) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440377399) (lf 1062939679261327396) (lf 66528440377399) (lf 66528440377399)) (lf 3383707))) (node (node (node (lf 9740205152082650513412) (lf 954870333990141982) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243487) (lf 138555109113976) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1130531062167699512) (lf 17114587295) (lf 17114587295)) (lf 114852565098911132447113276)) (node (node (lf 10478164998020038606860) (lf 963870386754863158) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874309) (lf 963870381587218472) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1108015261108060268) (lf 7449927719) (lf 7449927719)) (lf 3490079)) (node (node (lf 11068532865973856059428) (lf 1135024762163740739) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933972254741) (lf 963880277192015936) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941737) (lf 828752495148040206) (lf 1941737) (lf 1941737)) (lf 3490135)) (node (node (lf 9076653869361651826838) (lf 16912449580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930377) (lf 138004547862540) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775308983) (lf 140748629082150) (lf 136905775308983) (lf 136905775308983)) (lf 1335336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423370312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516157) (lf 136351522422836) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 137998642053140) (lf 1826971) (lf 1826971)) (node (lf 66528306077785) (lf 9076689904751377694788) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 100066497314860) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 900806791724859422) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 140754334285892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249067257)) (node (node (lf 1351843) (lf 138551552344128) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 1117010363385823272) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 972867685371379720) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391797)) (node (node (lf 31339638579221) (lf 109961632350236) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 9298122893429356281928) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305913909) (lf 7969885233938512265236) (lf 66528305913909) (lf 66528305913909)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (node (lf 1564827) (lf 16643981376) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1130511269615927332) (lf 6241755165) (lf 6241755165)) (node (lf 136905775456441) (lf 1071975465952673872) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954862087519248530) (lf 10939269166) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8412634141899923931268) (lf 9371765731446508404766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 118757658394704) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 56628540203047) (lf 963882481382768716) (lf 56628540203047) (lf 56628540203047)) (node (lf 129757137707204) (lf 1135030259721961516) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792478797) (lf 1071964470836232200) (lf 68726792478797) (lf 68726792478797)) (lf 3473729)) (node (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 9372081019704308629600) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 1153012775078117412) (lf 139104664461525) (lf 139104664461525)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 89620801224734) (lf 4764803079) (lf 4764803079)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 1130522264866586662) (lf 8523620447) (lf 8523620447)) (lf 9445854496202495295672)) (node (node (lf 819742003734659206) (lf 963869287243235380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1646665) (lf 98959536521256) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1130537661385048152) (lf 15906676933) (lf 15906676933)) (lf 3293463)) (node (node (lf 31338833158153) (lf 1117009263874179139) (lf 31338833158153) (lf 31338833158153)) (node (lf 7718215763) (lf 9150404814656219037748) (lf 7718215763) (lf 7718215763)) (node (lf 8523735143) (lf 140753863868424) (lf 8523735143) (lf 8523735143)) (lf 3359055)) (node (node (lf 93696104730989123407855638) (lf 16912449576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 138005084798984) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975260759) (lf 140748494864420) (lf 69826975260759) (lf 69826975260759)) (lf 3506559))) (node (node (node (lf 1006739467) (lf 1116999920575774750) (lf 1006739467) (lf 1006739467)) (node (lf 17114325175) (lf 7822131141761518780444) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1130538758749208632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445872513900345000124)) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 123151745286184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 140754334629998) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 61026049777679) (lf 1135030262339436640) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 1008922871206674496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 140748494503950) (lf 1990771) (lf 1990771)) (lf 3359067)) (node (node (lf 31339772813353) (lf 524334) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570696) (lf 137999715434510) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323383) (lf 1153049059096592422) (lf 140204310323383) (lf 140204310323383)) (lf 548908)))) (node (node (node (node (lf 1335429) (lf 13691805772) (lf 1335429) (lf 1335429)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 1130534358286712852) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164280) (lf 1107993268392165444) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190509587) (lf 109962102112300) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412128261) (lf 963857187447603230) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 138001997496390) (lf 1876163) (lf 1876163)) (lf 141304224751841)) (node (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 123151745138732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016103) (lf 140748494503944) (lf 16712016103) (lf 16712016103)) (lf 3178809)) (node (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 9371954907919625748556) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 1153055654958497812) (lf 139104933028083) (lf 139104933028083)) (lf 3260777))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 9224227824150015983770) (lf 116561655005256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 137999715794980) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238745) (lf 1108015258624950352) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47830836371475) (lf 117658683621422) (lf 47830836371475) (lf 47830836371475)) (node (lf 5839069255) (lf 1116979577060065310) (lf 5839069255) (lf 5839069255)) (node (lf 7047258149) (lf 138004547862608) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 127005875298439) (lf 1008918479804039244) (lf 127005875298439) (lf 127005875298439)) (node (lf 7449747471) (lf 1008906378532012078) (lf 7449747471) (lf 7449747471)) (node (lf 16980484331) (lf 1044943972181000200) (lf 16980484331) (lf 16980484331)) (lf 3178821)) (node (node (lf 9002839869819446395028) (lf 138549069316126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 137998775795720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618513076) (lf 1153022670682914852) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 89620801388574) (lf 2617434119) (lf 2617434119)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 1130534359494672422) (lf 1040479) (lf 1040479)) (lf 2072827)) (node (node (lf 963870386419851398) (lf 1116999922052169780) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 40136939708425) (lf 109955994992680) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (lf 3440925)) (node (node (lf 3154485291) (lf 1135023667417153620) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 9150593965840568942644) (lf 16309199059) (lf 16309199059)) (node (lf 139654017663206) (lf 882796790993436684) (lf 139654017663206) (lf 139654017663206)) (lf 3342675)) (node (node (lf 135802102669479) (lf 12214255660) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 137999849668620) (lf 119311441764553) (lf 119311441764553)) (node (lf 113039213253971786519593014) (lf 8781713118765142343716) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 116561319460899))) (node (node (node (lf 42333143932933) (lf 1144003926154002462) (lf 42333143932933) (lf 42333143932933)) (node (lf 1441187619047702584) (lf 1116978477548273692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1130512371275055172) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14093884496544902398014)) (node (node (lf 86441664369572064459407374) (lf 112163272884288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57730333745161) (lf 1008916274136809512) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527)) (lf 3211559)) (node (node (lf 1466419) (lf 1135043456478969976) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1008923970718318656) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896979) (lf 118753162035214) (lf 7986896979) (lf 7986896979)) (lf 3490139)) (node (node (lf 35737953542185) (lf 14362001454) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 10402529294) (lf 761883) (lf 761883)) (node (lf 9372063017957968363702) (lf 1153029269094957112) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 548910)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (node (lf 94905178124558540946620442) (lf 136351656640566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130493676490096662) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300021) (lf 1153049061109858372) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 117108525670547) (lf 117658683621420) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681115941660810297348) (lf 1144001175226777630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1062958374113345606) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 88255274414891845003001860) (lf 1135017065582231619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 123151745286188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 1062940778772611080) (lf 16712016073) (lf 16712016073)) (lf 3359035)) (node (node (lf 93091568025198314593337364) (lf 10603528222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 9298167936022699835476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 1153022669743390742) (lf 139104664576181) (lf 139104664576181)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 107212853067804) (lf 4630814725) (lf 4630814725)) (node (lf 4362575901) (lf 138551887888456) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130533259848810532) (lf 14832803997) (lf 14832803997)) (node (lf 141303956185273) (lf 9076870070726705397868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777031044682629126) (lf 138549404860462) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 118210990497927) (lf 9150539910550412492830) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 138005219033168) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 1035927981061849222) (lf 1144026466477916236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322848423588385046542) (lf 1008918473160097838) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 15906676941) (lf 129749620490248) (lf 15906676941) (lf 15906676941)) (lf 3342661)) (node (node (lf 31339772796967) (lf 12080021544) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 138001863180296) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040562678857908) (lf 891802891542118436) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 900827138461597726) (lf 13355901063) (lf 13355901063)) (node (lf 8523358271) (lf 139652339056726) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (lf 2072701)) (node (node (lf 1302683) (lf 100066497396790) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 1008905279020367912) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 140754334580840) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 128654337392778) (lf 1117010366271782998) (lf 128654337392778) (lf 128654337392778)) (node (lf 48933972369429) (lf 8265060179407863906358) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248936169) (lf 1044942872669356044) (lf 17248936169) (lf 17248936169)) (lf 3539285)) (node (node (lf 7010591510958326464662) (lf 14227767340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 118757658394636) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672231) (lf 7305793449980110340134) (lf 140204444672231) (lf 140204444672231)) (lf 10603487262))) (node (node (node (lf 25840603750407) (lf 100066497314856) (lf 25840603750407) (lf 25840603750407)) (node (lf 175926223011896) (lf 963856087936139292) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821469) (lf 1130522266879852612) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106334)) (node (node (lf 1843359) (lf 117660831105088) (lf 1843359) (lf 1843359)) (node (lf 1044953874296258756) (lf 954875276826345512) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781927) (lf 129749619949576) (lf 16577781927) (lf 16577781927)) (lf 3375405)) (node (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 1117015860944044096) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 140753058463758) (lf 16577880243) (lf 16577880243)) (lf 3408225)) (node (node (lf 11511308765289750364200) (lf 17046683694) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827037) (lf 130852286480398) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 140749837041720) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 12215148598))))) (node (node (node (node (node (lf 548871) (lf 1597504) (lf 548871) (lf 548871)) (node (lf 136351858475188) (lf 116560312827956) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 66528440295513) (lf 891820483728162884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1543675923) (lf 117660831105064) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1130537660042870852) (lf 843843) (lf 843843)) (lf 141304359002361)) (node (node (lf 319523) (lf 136352529055808) (lf 319523) (lf 319523)) (node (lf 127557845983428) (lf 1144026463994478632) (lf 127557845983428) (lf 127557845983428)) (node (lf 66527500509225) (lf 747687700647411720) (lf 66527500509225) (lf 66527500509225)) (lf 3457327)) (node (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 9371864833728054919240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867109) (lf 7305793440084505690132) (lf 68727597867109) (lf 68727597867109)) (lf 3539297))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 2056381) (lf 14227767360) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 140754333909014) (lf 8389369941) (lf 8389369941)) (node (lf 141303956299993) (lf 8560262136579375169606) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 117110136283269) (lf 139646432993324) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747289221) (lf 8264952079822667284510) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 1026919682161262724) (lf 954875282128011340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129756131049668) (lf 1008923970718318636) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943787) (lf 107757508788232) (lf 16040943787) (lf 16040943787)) (lf 3375425)) (node (node (lf 101716973625493) (lf 10603724830) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 9298276023513268551766) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205973) (lf 8560036937906308562980) (lf 136905641205973) (lf 136905641205973)) (lf 3277175))) (node (node (node (lf 1006706695) (lf 1116999920441557020) (lf 1006706695) (lf 1006706695)) (node (lf 4094009373) (lf 136353133035596) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (lf 9445854497302812229816)) (node (node (lf 118208171532423) (lf 954862087988478004) (lf 118208171532423) (lf 118208171532423)) (node (lf 1035937878814244998) (lf 9371909846634584522782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 1130531064315183192) (lf 15638241477) (lf 15638241477)) (lf 3326229)) (node (node (lf 31338833174537) (lf 1008922871206674499) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223433) (lf 1135030259721961518) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 140753058463752) (lf 8523735147) (lf 8523735147)) (lf 3342663)) (node (node (lf 65425170161703) (lf 14362001448) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 129752774836232) (lf 53332287332425) (lf 53332287332425)) (node (lf 69827109511255) (lf 1071946878650286116) (lf 69827109511255) (lf 69827109511255)) (lf 3408255))) (node (node (node (lf 9740205152082650513412) (lf 963877533244899358) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523341871) (lf 139654620758136) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446814) (lf 1062950677531951160) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224719085)) (node (node (lf 85837127663780156267462668) (lf 963870381587324982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120437257) (lf 1008906378532012072) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663)) (lf 3522847)) (node (node (lf 11068532857727317475340) (lf 1135024766928781398) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327403610133) (lf 1117002666804314176) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105581) (lf 90165322481678) (lf 2105581) (lf 2105581)) (lf 3539287)) (node (node (lf 9076653868811560468630) (lf 17046683692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638600) (lf 138005084798988) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421719) (lf 8560262118987189125158) (lf 140204310421719) (lf 140204310421719)) (lf 548904)))) (node (node (node (node (lf 1106053) (lf 13690830883) (lf 1106053) (lf 1106053)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 1130522263658627092) (lf 1728715) (lf 1728715)) (node (lf 66528306077753) (lf 1153030369411907652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 107214597963820) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 954849988058611742) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 108857020432411) (lf 1892581) (lf 1892581)) (lf 141304358969569)) (node (node (lf 1368227) (lf 139648916504640) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 1117015860944044072) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1044925280483049480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424565)) (node (node (lf 64324987412517) (lf 112160655638556) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 9298276015816687157320) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329300533) (lf 972858889278717972) (lf 68727329300533) (lf 68727329300533)) (lf 3342691))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (node (lf 2056383) (lf 16912449600) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 891802896575283236) (lf 8389369885) (lf 8389369885)) (node (lf 136905775325369) (lf 140751984590928) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087049461892) (lf 4496818222) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670170696942895236) (lf 954849988058808350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 138003205521488) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 963882476215304259) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747531) (lf 1144037459110920236) (lf 7449747531) (lf 7449747531)) (node (lf 68726792478765) (lf 140750642249736) (lf 68726792478765) (lf 68726792478765)) (lf 3506497)) (node (node (lf 6936804533563976614036) (lf 117658348077086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138004682096667) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 7305739405685070168100) (lf 139104664461493) (lf 139104664461493)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 89620801241118) (lf 1543626759) (lf 1543626759)) (node (lf 16980091061) (lf 123159530176596) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (lf 2056315)) (node (node (lf 963857191810515078) (lf 963869282075697204) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120453701) (lf 123151745122344) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1130538760896692312) (lf 15906676901) (lf 15906676901)) (lf 3326231)) (node (node (lf 57728185999397) (lf 1117009268907638868) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704933395) (lf 1008905279020466228) (lf 5704933395) (lf 5704933395)) (node (lf 8523735087) (lf 5368823820) (lf 8523735087) (lf 8523735087)) (lf 3457359)) (node (node (lf 93696104703966975552176150) (lf 17046683688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900403601495457864) (lf 138005219033096) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975260727) (lf 8560262117887677497380) (lf 69826975260727) (lf 69826975260727)) (lf 3539327))) (node (node (node (lf 24740957888523) (lf 1134996726899245086) (lf 24740957888523) (lf 24740957888523)) (node (lf 17114325151) (lf 7895918118056491204636) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 140749837656120) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445872513899808129212)) (node (node (lf 10551816850382935736334) (lf 109955995164736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57730333810761) (lf 918844280247222312) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 140753864188020) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 11142112669538808283150) (lf 1135030259721961539) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762089264516544363790356) (lf 1117009263874179136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 140748628738062) (lf 7986913395) (lf 7986913395)) (lf 3391835)) (node (node (lf 66524279136309) (lf 13422362670) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 138001863180302) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 1153051258119880742) (lf 140204310192311) (lf 140204310192311)) (lf 1597484)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (node (lf 516123) (lf 116560447045686) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 140750642348100) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 46732801187861) (lf 109964249595948) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115943860034904130) (lf 1008893184392396830) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 972886381565771846) (lf 1876131) (lf 1876131)) (lf 17249050849)) (node (node (lf 29140078370853) (lf 954873085252239432) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 138546786975788) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 828753594659684360) (lf 15638257865) (lf 15638257865)) (lf 3211577)) (node (node (lf 64325255864341) (lf 136349911810076) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 9372062994310682837068) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320661) (lf 738672807629848598) (lf 136905641320661) (lf 136905641320661)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1130522264732368932) (lf 15101304989) (lf 15101304989)) (node (lf 136905641238713) (lf 140753461166160) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47830836371463) (lf 123151745138723) (lf 47830836371463) (lf 47830836371463)) (node (lf 6912794631) (lf 1144001175226941470) (lf 6912794631) (lf 6912794631)) (node (lf 7852630117) (lf 130852286480464) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 100066766635142) (lf 1117004870861127756) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449698319) (lf 1144014369366392878) (lf 7449698319) (lf 7449698319)) (node (lf 15906726093) (lf 140750776483848) (lf 15906726093) (lf 15906726093)) (lf 3195205)) (node (node (lf 9002857884217955877012) (lf 139648580960286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 137999715434504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618382004) (lf 7305793448880598712356) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 86865915412510) (lf 4764917767) (lf 4764917767)) (node (lf 4362592311) (lf 123159664394326) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 1130537658029604902) (lf 778271) (lf 778271)) (lf 2089211)) (node (node (lf 237595) (lf 1135006073083625524) (lf 237595) (lf 237595)) (node (lf 48933703852103) (lf 123151745138728) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 3020251147) (lf 1144030862041055299) (lf 3020251147) (lf 3020251147)) (node (lf 14295916691) (lf 9298167918430513791028) (lf 14295916691) (lf 14295916691)) (node (lf 16040960233) (lf 891803990382395404) (lf 16040960233) (lf 16040960233)) (lf 3391829)) (node (node (lf 135802102669463) (lf 524332) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 138001057775628) (lf 136903762043093) (lf 136903762043093)) (node (lf 113038991888536552793096246) (lf 1153052357497307172) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 10940022812))) (node (node (node (lf 42334217805837) (lf 1144001175226966046) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187619047702584) (lf 1134992876326191132) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321433) (lf 107762542051396) (lf 15101321433) (lf 15101321433)) (lf 14093884496544365527102)) (node (node (lf 999903581552459926) (lf 116553870237760) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502125765) (lf 1117002666804314152) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 90162369511432) (lf 16040911047) (lf 16040911047)) (lf 3260711)) (node (node (lf 3691421747) (lf 1135043458626453624) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 1117010363385823296) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 129749620490254) (lf 16577896691) (lf 16577896691)) (lf 3539291)) (node (node (lf 66524816023605) (lf 15033172014) (lf 66524816023605) (lf 66524816023605)) (node (lf 778323) (lf 16844980238) (lf 778323) (lf 778323)) (node (lf 9372063017957968232630) (lf 7969885253729721565240) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1597486)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 137998776270870) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 1153055658179723332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117110136283283) (lf 123156241842220) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747322053) (lf 918821190502826014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 98967120789636) (lf 1135017070347386952) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886871749) (lf 138546787123244) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 140748628738056) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391803)) (node (node (lf 101716973740181) (lf 10603560990) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 9371954912317672259668) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1153040261929697302) (lf 134706483601589) (lf 134706483601589)) (lf 3277173))) (node (node (node (lf 11074183301) (lf 107212853215260) (lf 11074183301) (lf 11074183301)) (node (lf 8389140541) (lf 139651399532616) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1130534359360454692) (lf 16980353229) (lf 16980353229)) (node (lf 141303956054201) (lf 1153056760375722092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777044238822162438) (lf 138546787147822) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 127007083520135) (lf 9298113863140357341214) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 17180524571) (lf 7852564517) (lf 7852564517)) (lf 3326221)) (node (node (lf 1035927981061849222) (lf 1144026463994478659) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879407054862) (lf 1135019264605519918) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484301) (lf 17180524552) (lf 16980484301) (lf 16980484301)) (lf 3162439)) (node (node (lf 31339772698647) (lf 12214255656) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 138001997414408) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 8560181053094384680996) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 918823944785068062) (lf 13356032135) (lf 13356032135)) (node (lf 4228309039) (lf 136354475212896) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 1130512370469748792) (lf 15101321375) (lf 15101321375)) (lf 14020088513050675347516)) (node (node (lf 1269907) (lf 900819991971561526) (lf 1269907) (lf 1269907)) (node (lf 48933166964745) (lf 1144013269854748712) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 59926403964941) (lf 1117010363385823299) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 8265105215404137693238) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958121) (lf 1044943972181000204) (lf 1958121) (lf 1958121)) (lf 3359063)) (node (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 138003205521420) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204444672215) (lf 882796791798988838) (lf 140204444672215) (lf 140204444672215)) (lf 10940039198))) (node (node (node (lf 2080497671) (lf 109962102112296) (lf 2080497671) (lf 2080497671)) (node (lf 1597507) (lf 1008892084880932892) (lf 1597507) (lf 1597507)) (node (lf 17248821465) (lf 1130531062973005892) (lf 17248821465) (lf 17248821465)) (lf 9445881521099734106302)) (node (node (lf 1843357) (lf 123151745286179) (lf 1843357) (lf 1843357)) (node (lf 118760746303684) (lf 963882476215304232) (lf 118760746303684) (lf 118760746303684)) (node (lf 15503777959) (lf 17179983880) (lf 15503777959) (lf 15503777959)) (lf 3391789)) (node (node (lf 12148170899) (lf 86871887822876) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1135030259721961536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 1108015258624950286) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993)) (node (node (lf 11511308769138242404392) (lf 100067638165556) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810643) (lf 138004682096654) (lf 1810643) (lf 1810643)) (node (lf 2039929) (lf 1153040264211398712) (lf 2039929) (lf 2039929)) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p24598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37240438f408d43354c03144898aee17ca05ec02d010e018c35a87b30d921af439287470d6e1ed43508283057202f4244807b00193e0e0878e7c871301ac2b785d71f061bea1c2c38507fe0e227cac289055d3e4e7bb8dc49f2306fc0984f8986f20dec7c48db88347068c0cf823480d7041c0354f75838206fc7ba8dca9f1f021c05f4f8d89e20a2c17d8f269e9f3d3c3a24f8b809a019a755c28b09de0bec7554f89897a37227c3c31f08313e1677580689edb17642554dc39eda370a7c1c7250f553e060b68d669eff1ed43c5848c8f431ecc3d04f7d86fa06ac2dc4ef7820e012c035c4e91ded01a6034800100d504f60ea813c9ef70a04018829c9ef30e6c4e34f778aee199c2d94f75875e365a7b9c6d30dbd3bbe77787369ee300c47a24f6f9e86371a7b6c5691b993dae08384eb02613da62798eb09ecf13cc7464f658506139c1c882b89ec706240fe4f618ade175a7afc47f07d93d760df860f032e1c547914f5b801e007c7acc4d11eaf0ddc1574f4b9e960fa27aac14b09be3d4e03386bd0e4a1e642864f51801e006c1bd81ab015d3d3e3bc86f89e9b18fc6e64f4b88fe37327a4c4af0a1d3d1e25085549e8b0a0425e836305393d0e19c8d669e83065c04c4f3f8cf637322b6c4db02a6175c0fe856d031216e236ec05f0db93cf61a983b49e7715dc26884aa9e730d9414e4e538512394a001c049017e000c0334f3783923c8a79ac2cd05ee143c799c4b31b71354e017802b1aa53cc61c98a369e5f139c1cd82b89e5b3c440268f2b8f2e019c0f2c7790d75078e0f1822903c93ca626286370a3d3b5e0828ed69e47041c7914f27874a0b22792c00f019d3c8e26f805502613c862bb86230bf13c7e14582c283731e6c36541b5837208840da4f1d81b2194c22682690cea39140784e7d80be39f278dc3a305852c6611f823904762c6206ac40307fa09b434040d181aa006c0684f198bc23aba78bc1f50b793c5612d844f1d9916f650681fb140116de2de84930b6d3c4e113821f0d161a0a380c79d0e013c4626e850e9e1f18746e6412789aa049a786c5770b693c2e2bb8f0989a216d2727c1730ca6393a783c7250f31046e082803502c2046a782c08d015d3c0e05281b28bf7195c32a869a8bef17dc24d85fa9e03043c7474eff851210c421982b09dfb1f24389c7af0e253bee27a867b0be93be62fa85f303b60eca1aac3550afd3bde0e081309deb0074255479f8506016415c46ed8dda1e6c3cf4ef3821e13e42554ef19ca21ad2777c7b50d6d3bb672887909dd71cfc3d986b49dd30bcc16c8bbe8f7b0db43de87598f5e1d622bdc4ab0cb215ec20c4ee7843a1c9c3e2871c9dcb096413a4ee3847a09da3d6c7bd0c2e1ab635687ac9dc308fc32f429b85020a6a76fc7b30e7d3b760e08ae09db7041408d465f8ca2197a76cc28109660b9414d4ed7832612d401c811c9dab12cc174850e8e2b07f437987b30e293b4e2d8866c9da302340554ecf88ca09bc3414ecd9d8611ba765c439053e0c92764c65708c217bc340476b81b2099404180f28b5b09643b5459b8b5a166c2554ec7849214cc3314ec588e23b0e13c8ec18f061e1439743a187423afe73c86e09d7b035c237836701c519be21f866e81631954336866f0aee132c25540ad815a004c05842ab80820aaa75ac05d1d693aee32b85d90d02101c2bf4eb988e219dc75bc7c30ef53ad614583af09f60b2a759c4b502353ac608781d302793abe136867e9d5b0dec1f44eab87460b22242c5d7090a143a754c18504693a9e21c83289d4b16ac324476b847e09e238bc04106fa02ba352c6eb0e2d0f3e352876b079d3a5606d8e949d47023406946858cae1a1238cc79b0e313a861a984188ed3133419082b0800b0014000876897fb2ffc5fe84189d3f1bac3c94e9d89aa010c156473b8ef21cea3b4c0990ed20f3a375c7b50dd53a6e0c482068de313c416346ab8d561bc274cc6ab0d8d3a5e3cd876a9d2b106411380ea9d230a2c16242c785160b1a36ec28b1d21028e05186dc867b0cf4749c6af0dc504fe32b813f09f213f43424e9189fe0b1a747c4fd02793a36087813e9d17023406640a38f8a1dea04ec0a3013a00a2744c43907013a1e14582ca9d0b0a2c27f82ca9d070d4c1c3474d8f8a1d32362c79b0d891da63b486c29d0319543374e7f8f6a1cda73ec4ff02791d7e3bd87c50ebd1d3e369877c8d5f1abc3a746ff8f761bfa73dc7b90ef91d963c287649cf31ab43b14e778e761de43774e75887e0caa3b4c7b50ed11c3e38787af0da919fe32b867e9ce71cdc3da87929ce3162c12286609cdf123c2fa4e6d84fa1efa735c4f50be939a63e187b69ccb090c7324e678222044c11a4e558ca23952732c651085e162c3304e638e521b4e3dd86d29cc3395c13a470d8f761c3272fc28d051e106272ec0930b020e0a72dc0d7085e038a72cc65103ee162c13a865f1caf1ee43944e55885e1982729c4d1055d39463d986f28f131f3c398c2750d671acc398469f8d3e1e242464e4f8cee39363e587078f3a1c1a381c7c50e05392e1a983828f731eec3dc4e498e4e391e3e286dc9c8b1f34372c7850dc91f0e3e287c28db309e4358c7c30f8a1c9a13ec6b10db109ee2258470841b09f4106827a9c87035c211823d01c5390606c844f04b603c223ac30d064511ce23a83ef08e5) (q (ReplayFast.packedGroup 6 0x1747cd8ea31b4606ec083804b02621bec39287990e2d3d8e6e18f071b96000c6e085031b7a0c147a5c39115e53c867838dcb1e861bcc0018dc11a1636047908dbd1f36368c0258d0b1e0e372c6c08dc309b63cd479fcf3f1f513c860268f651dd63ea2783cf431e6a1bcc68581d71e0e3604751804500ba36f47a58fae9e0f1bcc7a181d71e6a342c6e18f631b7a13ec02e8f211d6237246d184b109be012c2878f071f513d8e0268f4b1f513d0e6cb86f31e86368c79a8d0b000637040248f631f5d3e0673182729e630c147984f639b86137c35e86bb0e4a1de43cc86f90a1e3cdc2588dcb1ec637227a1c0031b821bcc6e185031f5636f4182839315e53cd637980031b82342c6e185ff0c0e18346e58dc91b9a15dc79a8d9703ae3c8477d84fb1b8e3d0c6de4f359b86181c6e5860d1b923cd46d1804b0bfe3d8c7d480671b0200c47be8db89ec7370c79a8da309be1af435d87250ef21d1c37c8f2303763c8427d8dbd1eaf0a0c7d34f3589fa075479046f3800637046858dc31b62184c799828b1eae368c26f804b1e6a1bcc6e584fb1ec51bce685804b00d63ed43794f639b8637047ac8db91ec63dbe3cb80698ef21aec0344f638fca3c3a7acc0311e563b5279acd0b1eae368c0258dc309be3ccc0018dc11b62184c6c08fa90d761de437c806b1b9613ec79a4485872a12127abce851e653cd635d87790e361af439287991b86143c7a484ad096237146e485771b9a187433385f91ec616d2787c0411b86143c7a484ad096237146e4857706fa3cec15885391e1e16ca799c0031b86140c18289c2859706ec0e48f831b45000e6e18d0b05960e2c79983a31b960e946cb8fb31b463cdc0e486f30dee1ecc3cd86b50d96000a242c60903863eb426d848485973ccc68582cb0f5e0b2c7998d0b1b863e046cb8f571f1e3d646e584db1ede01746e18ea30376074c6d1810702621bec39287990a1e3cd42588f891b9218e41f54f8f9eae342c6e185ff1eb2372c3008dcd1b923e647b74f599eae3ccc7c08d9700ba0b2c68581d71d463dba7abcf331f02365c02e82cb0516342c6e186b70d7a1aec7db87b50e4a1de46d187370f321be408384df026206ec75180d31b02004c0168f8f1b963d642878f35095a12c42598dc91eae36e27acc28b1b8618046e48fb91b720bdc7ac4fb99f26370a7c7c05d1d4636046e184fb0f463c8417b8dc91b7212c41b5829d85020a727a0c6391e813e067c782cb1b861aec3bc86f91f6e368c08384df1e6e04bc7918dcb037618bc7c04fb79e663ece087805f09fe04ea165cdb105963e3e0348d0a8597342c165867b808e359a165cf330516370c35e86bb0e4a1de43cc86f90596017433d8dcb09b618240358f351b4613fc164467b9b8613ec3d1867b1e6a137c7478da28cf7370c7c7867b0376076c6e38da309b23ec6083813085971aec3bc86f90d7a1c943cc8f330516370c6cb8fb11f22368c02f84ff05960b246e584db1e693e4608384df1f210b2e1658f329f631aec3bc86f90d7a1c943cc828b1b8618246e584fb1f1e19ec0dd8dc71e4613646d1805f05920bdc6dc8f93896614327b7cfa91b013cce6de8f3307163eda7a5cdc309ba3cfe35e87251f713cce7998dbd1f66342a799cf331b96370c28185ff0c0237346e4847f07da0fa41bb83009e6736f4799862f1e96075c2fb8f3f1edd3d2e6de8f331f0a368c6cb8f931e6618bc685804d00ce00c40168f4b1b713e4e0838f330c5e342c0268dc309ba1aec3bc86f91e4604bc0dd8f818bee3cfc7c08dc69f0b043c7bcc1d509fa04e2799cf791b4636c4685804d1f0a1aec79987791b961be40354f859f62342a799cdc309ba1af439287990a22370c2ff860f1b923e4c28683771e653de66e184dd0506342c0268f7907163e127bccdb11a16370c7bc8d971d1e372c3048fb39f66370c26e8fb98f3214427bccfb91ef2372a7dccdb11a163ee439286bd00d13ee627e8dc309ba1e646b383391b8e144433dcdc30bfe183c6e48dcd0aee19ec2f94fb79b8613741418d0b009a3e167c282b89f6b1ecc35a80689f671c9435e8fb1809a3ebe6a980669d1f016c08781db1d1d3e3e6e185ff0c1e17e42bb8dc89ec706ec7b144858f321eac2424e7d9b860bd40878e7d1f3606ec7c78d971f5b1c9435e86cf00053e3e3d587991b8606ec0ea8dcb09b6181c24246c980923ea43648f8e8e2f3b542878db9096237240d587169f37043c7cd4fab821e39f40ea8dcb072a271a7d4c02d00cd0b2e27d828b05953e9e1c982b89f4b01741644fa38516370c4e182ed1b720de402082af091e0b0a7d0c05d05893e766e1805f1eb6368c7ae8dc88f5f012c7ce810f1b450b2e02f82ca8ec70e741fd87630f5e1dc27cfcdc30c0237240d5820a9f3b012c0248da31b2e3e6e0e98e7c9f330dec23f83e89efb15dc2688f7c9e973d2c6c0413d89fa04f27a5c3791e953e4e6e185110a1a183c25684af1b923e4c6e64e8580be3a127cbce731e213c1e78386bc9f1b3bc40304eb980ba3e323d1c28b00ba0ebc1644389828e012c274860507111e2e2268eb88013138429085d70f461eac3da87250f161b3c2468009017d1c560a381c10e2a01aa7a0c37707d51c763e2871d04391b26365879b0d711b1e0e183770d923724363856f0c0a1c943d585d68d930d6c1bc83771b02) (ReplayFast.packedGroup 6 0x36407740f381b203ca332c6510cc90476082811c81cb035c07240e781ae039a14bc281052d0a66140829881eb036407a40f181b203c2099c10702650ae614182b8825f041c09746798ca619e233ac6530ce91c963288e708cc3194433046638ca2198a33bc6530ced1b9e39986e68db71ccc36d46cf8f0a1b3a391c7850f051aa639286a88d7f1c9435f46bd8e4a1af2364c7790d911a9e3bc86a68e431de43a246cd8ef21b3238fc79d0e951b2e3dd86ca8d471eec351471b8f761d22379c7c50de51c463e2871082f71e6c0bd47178f4a1d4234ec7b30d3912363c7848c8e171e3424643fb8eee0fea37dc77107f51bde3b983fa8de71db41fd46cf8eea0fea365c76f07f50d463aa83508d931d4c1a8421d8e460872363c72104391a8e38f821c82f71c2c0bd400d8d46003234ec69d00191a9e353800c8d531aa400644bb80b23daa093c10d024d0d5632c8354823712ec08d46c388ba3c4a337c6550cdd1aee22b876a8d43053c76b42ab85120aaa341c05b1d61024606f80908aff19642bf415d8222057233ec6570cf91a0632b86808cf7195c3414139821e04e2075c0db01d504960868124824304340904123821a048a09bc10f026d0ac614482b08a53196c294466d8caa19b2335c6550cd519a632a866885930a2c16441878226061a08fc10d023d03de06e80f68ce3195433845d784963952156c28905590aa614482a88adb13ec3d1451380b63da2285c26d1d910ea632b8ece82770a2474e413185d204ea016c4df020e00b4098438989f60b1a165c6011ec10b1627b82c685871c9437d408d811a3b440148441055f0c3c194413d9dda143209dc03b1daa39cc33d40bd82923d72016ceed0a1d000e6e18d0b0006054c6d8802d009a1ebc6de402d805a370c685800302963ecc6d1402d9b8636f426e82831a160b84016838b05721cfc3d986b50d4100b66e18d0b0006052c6d1810f02a636c401681d300b604da016cdc31a1636f417085031b2e04ec6e18d97017a3604685800302a636c40168f511b9236f40a58da31f0a372c1cd86011e9a2962016cd971b86342c6de82e10a0600b409dcf311b810216087813a805b342c6e1800302a636c405e8d811b7a0a0c170814b1b4600b46e58f2f0e861e6c365839b021e140c51b830106f2010409b81bb017e021405782011f3e296205ecdc31a1636f4001814b1b46043c0a98db1017a3de46e540bd9b86342c6b382e1073602f2016c10f0279000e6858dc300060b3417682e105ea36e46de8dc1051200b4022804b0092368c6cb84ff1e4d00b66858dc300060bb46dc828905ea37041708dbd059a00b41bc8041055e12b424784d11b920b0c1c583a3074a372c6cb84db059618042b785d70f4e1e6c3ca850a805b0e246858dc300060bd46e082e11b7a0b3401683a51b9a18fc7af402d9a1636040168dc300060bd46e082e11b7a0b346cb8087058a0e2c1d18dcb059602fc365879b0dee3c8c36e8da2858b370c685800305ea37041708dbd05da36e416683a91b960b1402f8da31f1a3cda162cdc31a16000c1708dbd059a0bb46dc828905890ea614484fb1e350e266858dc300060bb46dc828905ea37041708dbd059a0ea41bc8041055e123c1c48d97074a3e921c4cd0b1b86000c1768db905120bd46e083a906f20b3402082af09a2372424782e11b7a36c4289838b0746372c0e183891b46017c16345139a16370c00182f51b820ea416682e11f4636f21d4c003059a342c6e182ed1b720b846de82f51b820a241d483a51f410ea66d88d0b1b0200b400182cd1b860bb46dc82e11b7a0bd46e083a91b2e021c289838b0746372c26d81c30d8e02fc36786cd0e4a1de43d5871b0bae15bc6e484d11b9a18c42b6451380060b346e18d0b05c236f46d88d8105da36e417a8dc11b2e3e7414482c909f613fc6e581e3038626fa242c36d075f1df41d6c7bb0ead0ea61448dc30c1e18246e48dcb1eb60e8c27d82c88007342c3648da30096370c3648da309be3ccc14584850de6000c6e08d0b075e1b0c6c086bb1b2e0ea41d685131b861c5c76a46bb8d86360468580031b821bcc2428f330d92368c1d78dc309be3d646dc887d0a1e12c46e48d5300ce1aec3bc86f91e6e372c3118f7c8d87342c0018dc10de6121479986c91b460ebc6e184df1e7d0ebe1c58dc30bfe181c3068dcb1b9237341d78d970d8636047be8db9096600c47aa46c99e661214379838b0006370473e8d0a8d8715dc6e1802d1f521b2404386b70d7a06ec3da87251df61cdc36187991b8e136433d8db90ed23714257850c8ed313447bb866706b63c2c0c480988cf70a042598f388a2300c403344859a1619ec6d88f330516000c6e08d0b1b86184c3798511090a0ea41d783ad1b96136c7ac85139b72144c38bc7970ef21aec7d745138082370c61a8c330a1e3d2425684b11b8a37241be82b10ed23e1a242c6f31b86000c6e08db10c263ccc6858d97090a372c38b84fb0a220a2c43e88890906144a444cdc31eb23c3c6dc487d9ede342a38bcdb1021e368c7ba88890bca21f2288cdb11e66000c6e08d0b1b86184c3798d811f521af439287990e2e0ebc6e584db0a211c5e379838b1a1636c46e18d811f521aec3bc86f91e66365c7c886c91b4606ec7c146f3800637046858dc30de63cd47a18f071b96136c790808d1ec6))) (q (ReplayFast.packedGroup 6 0x9bc23283a90d02154c7b6474b8bf6331210ec26f0f0506f612b815504e608740de816e86430c7c1908418842b132c7db41d1806212cc26e80670e961adc35a8e7f1dbe0a741df8fb8839f074410a81ce98a300bc25a874a946f012c51b47af80821eba04fc149013d30ee26d86010a1d308e0cc811c827b04f4097402d837e00b25fdc5a30cd92f8e5f18c9719220b8c6394be397c631ec16b8c7697c70b441678cac978f00f42608eda8eeb0ce4648440d803e3bd2116c40d045a1a2c33d44e9807e3d72241c0431eb9105e05581b68827104c65943cf8c160f3a209cbe317f62f1c2098fb306663272209cfc9066a337c20b8db91de2104a20bc2f3082d104e0238c51066a337c2418c231b721adc73f8333193a104c79184178abe334a209c02b082e101419481bf18ce157c669876b1902104c7e68c3a88271014209813b008613546df82f71b6e04940d383828907314401580471f9233246dc86b70d6a39fc1998c9d090639447d881bb1f9d120e24184df09d2334c672856d05f21dd46404cc985b60bcc1788c9d19a63ae46644fcf81be03741998c9d00ba03327e4cfc9066a157c66f4fcd82860bcc26f8dba9f9711640794fc998a2052c66947178e2e0a6a7e3c4af029614327e2c42f0496198a650ce4904ed2ff65f8833506663282396c7010e592fd62178f2697e3105c206840508262fd45fe833117e11b1636280989f87125c0144fc18d0e19b27dfc5950afd3ef60c98a029f7708040d94dbd809a36f27dcc04d05713ede2918ef286070a2414583029f6b136c303850e9f5f01347d6c14d00cd38f61c88e3c80d301a408d4fab889e083a7d4c25b04ed071633c81c502e11cce21d824f0e650f3e1c883cf1ec93e9e0d481209f4b01dc0724fa38a6e14f42554fa188423c9a7a7c6931e9d3e3e23185e501920ed2063c69304a2110c7bb8e810b2a3e6a061c0c3018e00a223ac53f087e0d4c1ea829f1f1e0dfc23a859a9f3f113432980d708461b2a7cec289051a0c8a7cdc53b0a6a12aa2cec59d0b5e12aa7ccceb708dd3e5e24d848f0b713a761318e9c9f2303ac3c283269f1f145c15d82fc9f131e140754f87881e10241da420f81e605ae051846e82cf05ac10781669efb384c69d82d51c453de617382e51a8d387670b8d2f05e638727bbc2510cd937462218f4e9b5308ec0b44d119a2237440a58da89eeb177c23086809edf14fc191461783ee185a7b5c2751ed31ac433a4f638e0605ba09cc4fd02713d8621087249ebf09a422c86769ebb133c09146fd8e3a1bf40b241739ea605ca7acc05b026d3d5e26781209eab17843404f538dca1c227a8c12902dd3a762268e9c82d305540b44f4f84a23a0239bc42b0e6d3d3634a8f498b4a19b27a1c29505263cfe353870a9df7114477d4f3b84ba19d279cc1f51dc93cd612285910cc13cce0be81b29e6310241944f2f899a3e52796ce610cc13c9e13a8f219cae198a78dc3831e27103c1944f0f86160c72783c7130dc13bf627c81388ebb1f0c33b46db8db61d723d8c6b30f613bee2e38674839717240bb81290cea3bf40e546178b1a185a77cc12903953bb604981b4867f3a4c19f4eeb84d219d472280f29daf13ec78f4ed38a9e19da07ac45701720ad419e80f49da3109c2c486609d9f11547514ec98b12175a763ce690cc13af636787cc9d671d641b64eb18ba219d2751c2631d3b172433a4e9b82ee1c723b2c7650f9939f626981209cef0dec2db411f807e047a738c0b30b7e078272ac4c9024138fe02e8e909c7b012c16f84eb00ce3bac15c41fd9b2e06540fe4e35807a365c73b8f449b9b13ac097406980d21bba6e5c4df009628dc7d8817704be1a8c38281729b93117434046f78d5e1bda6e3c4df0c263b526e2c05d0769370e39382789b833a6c08e41ad807e134c0d681248f2b0bdc3ca4dbf89aa010c1584dbd89ba0b840178dbb896a3d4a293c2350a4e05726bfc02f00cd30be6178d7e8943128424885b89b7300ac02380649b6f06a4092478580821e126b3c4c71acd365e0ca8d969b6301743784da389820a6a6cbc4bf02393606260877495c30c3429446a582fa07820fec6a503f9147e0df8ae089cb1394025816d00ca3bc409742fb89e2190417d851e9aff38f46bf83351c69359e17c82ac9aa70c5c4e2405580aa06fc7d84d0b807a0b4c08e8e9f1e2130d61fe83b498671324091474389aa048a1e7c3cf0e8530be2b08e3e946f137c0a5812e865b012c0a58fa8864f0c9c200832c911312cc7cb876a8ee71dcc3b5487d80ae3d5a3e2c59509551b1e38086c68f7711bc365877c8f6b13f404247b3830a0d523d7c37d05611e9e07687a588d204023d1c3151db11e7621a86688f3712bc28447998de61b4204fc4b30c2600b2048c09f01211dae01b876a8f2b0de47ca478f843e079a244c4ef0c3e12223c6c3810e73103c19247178e2e1ce23c2c37d1ca51e0e23280f68ef330bc61884188eef0d1c5494775862e0a6a3b9ce731f251da63b48dbf05ca36da3b8cf93096600ec3c98e7f05391dbe1e18a368edb3d3c25d476b862e3b623b4c2d9059e36ea3abc4f901091b16362800c8eab13fc164475388463af23a8c4fd1df11d2e1708f2c8e2b012c38a413f821e04fa3a4c2891e751d161418f2e8e7f041475947378ca23b1a399c6551da5038e06b80e281df) (q (ReplayFast.packedGroup 6 0x422e0aa82410d45063e37f86a3031e0592844ce491f4d1c3e121870f20cd421e2c68b9c9d37097c74d50318b9240c2824c25d209142068408676a03308e483e46658a5616043324e5b9cb6175c0499018a10b1b4c8335083a0ce39b479a508184961f1c3e78731832e1cc25fdc43b17f51c3e04b870ea0ff137c7d8501384ce404a0c8c7b70da2090c72d81910bad41be8378726a0fb097483dc1f704ed41e629f8668a0ef1c9c3e18efaa0eb095c12e8b62a017057c38e4541887e15043e2c5a10cd119be136900a8a7310fc337866d0a7215043e24fef89e212aa363c5a30cd1185e1df8616831b09ac7f74163832606343638162831709040c550198b0240ba380c68d20311b5e0bb8b58832f092c0cb418b8da21b5c38e87010436062c0b1507387c61932838c1850b2e0d52837ce471f9541b629583269ad305346b44e899d12103c765506b9da6298a834c55f0751419e1218429012e038a7d3c25704ed3c1e1308fa6832f1b4c3dc8e5b032e175a0e6c0b908a6073478380f0a0cb13142da502b847e2e8681582728e1f1c3c0ce45a78b4e12aa5afcba116be2d8a5d0cba11756172c5d24ba18b9217445d05031a0621c9a831c23b02c941862b38670a0bf12d408e505d84ae172422a8f690419416e22c826901e1416612785b1087619c266fc26919bd3f2e1348fcaa0af10e4195840f070d415652f8a4f079628e27f5cfeb1455403e8078a2aa0a73f340eb821ca0a30ccc6b94eed8b023bb2827c4551d4709dc3588ea2a09b024c075504b87aa0d4c744c29f1d1141263c48676a08f0d4c1ea8439053e0dfa822c439205d3f0612785a51f813a8621c8ea0a043110c06d8dd12042148c1d450438b061a7a68bc1291a2d39be2bb8e6f0b6541063b2839ca07f08ec13c4f038b623c0a80ac26b202940d62d5843d206940f63dc8ed09ce311641348e470f8639c27aac26d1ea940ee0d784d3036540e62c0864ca06f09ac0ef4faf82fa3eba81ac0a5205d3f7e0d884cf1fbd3f567ea8234a06710fc29f8670a0631f0c6df412d84ba09e2095c12d02563cfa08ac11502c53b4e1338ed2a05f0f5c725411581260452816c5e103c140ae72b85d6a0530c546d14fef88c6032407b4f5389f617d213ec27d0f99346e7f781629a2f3d4c0b74d079a2e341c0a78d1aa04f154c33f50258822100c1c0502388ca397a67dc4ed19f50e862e5834b08a60e82810c655192e0ea423284f520093f867f08a2aa03f005c01380aa96c3092c72d459986b2176c2cc818096bf2d842e38b5e9fff0b4c6984d4782fa077268fc24b085e3ffa67dc4ef0d0933e66a38d1e99ef33dc67c814f19f5407627785f4a003114c1348db9017240026edcddb1a3e05346d6501b82fa17840ef50198bc2325a80bc3670cc13ede7db87c0a02b179406481e0a0271f0c7694fa1887a3e82808c42b0632198a6a3cd15028a351a78dc4391e35403e50d81f1139104fe232826f027d403611f8660a01717bc3424fe19fc2297a804c5a5200f1a4c77a4783875215443c150059cbe02c2801c53f0cdd3b4e22a8ed2a00339140784e719b7e39c40784115822a06d27fcc25d1ff13ffe3318e6d18e53ff61fe8f309ff708a410f81b29ff31edc3e08cdf0e613fde0aa81649feb1ca413c4ff38d1a3c6277cc7110e0604a40f88ef89fe310bc12580e31cda175a6d4cda91fdf1c0436b4ef99df2086c0b74f6380b60212050c2590b5a05547b187268137026c05080289fbb09b40be851d0d1a3f7478c85e11fb2142c2a88553192e077c0f0840d1de6009c0674fed8b6606d27f5ca5f03e6286a7f4ce6304f13f9e72482789fcb0a7c1934f03849a3c0a7f1ce4901e53f860fd89c8827f04fc02d80f6830306042bf4fdf836206cc01f81229fbb06042cc8eba9fb705fc0144fd98b5219127d2c439053e3e941bf41738d7609940b94fd7888203aa7e4c5ed1f913f56186830f02b93f4e12d825715553f4612c8257166903be05c80ee9f9f00840694fcd88ca09bc3424fc98bd212aa7e3c2571cc13eee2eb80930b020e127dbc6b304f13ebe13582349f4f02e422980f09f4b103c1914fa1814a03aa7c8c7030e4d3e262208f9081eb098407a478b8ca61e2a0e8c2d303a13dde26f8fc69ee308fc7d04eeb85be3eba685c4c11a15222616c88888ee70b943b9409f85d2027a758c5ab1d610aa626882a8987713643cd44b1896230ea611c4bf1845371e22c8eea9b7b05246e3432d85ea0cb26c0c1511b7900d601a8d808edf0f343b746c9850e1b221a8c28706a105ee085817a9db7091c76d4dbf88b236fa6dcc2631b7132061278c8098e7092c6394da3807a368a6e6c0591b993d3e2218f4e9edb134c7d34f35884e3cd2791c2eb1ee11e5602087948e8b015c3a24e59847e39623d7c4d10f5d1d0e02187429deb110c7bb475580be1d52093c043024d3bc61348e470f8611646df80f10b7e02cc1da4edb885a3e9275cc42d04ee398c7d24eb182fa02947dd4dbf84d219d26dcc4511d6136de22e826d0d013396219848085530aa42208f8899bf116472387c301e2070c33a4cd3889a11ba664c449084611ba5efc68d07512f765ef8bdd08310e861d080f08d8b01b401986c4996711bc64eceb70ce9325e232826f0d0132467608470990316943354c7b847e3b42639c42f01c9319e2ee8f6c8f07) (ReplayFast.packedGroup 6 0x37a45de82df18e937a616882eb177d376e1bd85b29b3b31c43048cf49b0b0e9471f4d678c0e184c63642d385a60b641728c7485a732541698c789a9b312c02c8c949a8718243038c629a2b13d42aa4297896e0d8c18a82968e2f326c63f82d517890d2618a84b90e2e0d222c9c363097a164a637c4df0a1d1ce621c8739070d04f626f813c8ea7097421090f28de3096c2278ec48c4b093c21a8f4c87571ca439782ad8da61ee439187530bad05060f98fa680c706ec25d4043859a18ac312804321ee0dd2021c6250c56018c15683ab0082187c3168043001e13bc0a081b5059a0dd415982c90bca26f44df8e391bd20bc46a681951a290dd63788c6f06ea38a2637c2df05e23892378cd431a7e0b5c69b41419bb6051c0a08d1487570ab400784ef059a18ac31282c705f30be47128e0f05c638a2156c6250c560ab41d58d2f1a860b8c69f43ab87560bc41758e168757386c1738e2e855b1894315851b07560b347ca82ad08721bc46378e288de30b34312862b0756359c178851b1f2a0ab421c86250aca1bc47124d678a363e5415684390c4a34dc637c5650de10eae1d582d705be34fa1d5cd4306eb0b6c71742f985f2386c1678e2e85f30acc16b910480c7018c31686250c5637fc69182f11bf9018e312862d00c636746fc406380c6146c17c86250c3e18b46c28f9509de359c7018375087231bc63886f106420eac78f46f18a3613bc1948ed70de20c342ed840c9c0736147ca8439205e3c7a6c2ce030082010c0da8d851b6a06645014d9da0a237f2031c6250c5a37d43158dff0c3e380c6918f230e7a1af401890ff220e36740248062a20f18943168dfd0c56441c75a82fea20f15b46fc855f066238023cfc4eb0f3d43fe316862521fd441670b82d11c491bb6376811ca2073fa47214f6984ba11447b490bc9bd338a42b68f831b3e06fc6f450ff8c5643fa880c6d316c142c622690b11e7543fe6ff8df505d6348a87ec43106fd43ee207840106fd43e62038480993b113464e4e39800638e40ca8dfca1ef1d542f28f82a1eb1d3c2364e4b88620f4c725506fa0de0832879c23f19a62d943be87870f721acc878d00d0c0a09da3d6c7ad201943362d290cca1df14fc87450ed8a7e1a2433450eb822e000a874c6930d8d439e28c82fca1cb09a477d507b847241ea19fc083067d408622483c308dd359612180e299ef33dc6b2501b84ce2d927eec25120413bae100901a9d6308047ee41d1809a0742628c15118a1372e0178eea963f08f458f40ef84c203ba611c24d1d611c2601c8c2283db052c6e541bd8e1206f20e5c1ed0395437e11e90de8ebb11343ae846ea1b30e9486c50e384ba096412b8b36a1c3091c0724da5860636941834b1f848e2c7a48bd0e112320eec48b50e187820f1c4a250df9f02039286ec7af035d39b673687369dc7096c77150db8efa11c286cc05d0591435e27f84aaa1ab09a43c550d394ce0f3451f50c19c324302868c23d1d89430669490c11a81433e2078401070543361278670a16342c43e64c9d993a11c23aec75d0ef5432e237875f073d43262268f3aa18f113412e8ec4a18b110c33850c386020a2415084aa9f4309743c54b1f84962c7a1abc24d1f4102461ab80909f5f03747d750bf847a039270cd0bf1c320b5471350c185a634ca85fc2e105da38224aac421083a255285ec23f025942ee2678542a173131426481b096e3108420e8b70a16f392481f4fe384ba3b327e1ca27077628a275cc25d1f6d38ae52983bb14b5379e6f383c307922aea6f3cabd07762b0a6ecc41f083a24aa6e7c2471d7132ce127859d0ce12d962268cb286471104191417f96ca0f345bb409182fe02426d9c25b04f1369e10f86849b4b3f0c1584da19c4238ac1708d389a4308a410f81b696470c6c5914a77847a08ec11f8a7682d7113c0b580f09a1f096c7f14a4da16e0f0c1e48a4c9a1311242374d079a1e3464684814502a2341a68ccd0f02a605246834d099a12052c6d04d0f9a1e34640a0814d1a0d34666ec81431a41343e6d98da7028e343a686cdcf1a1a05140a88d189a1b34340a58da49b9f373c6a081431bcd42de52c83bb14a142d612c8fb696df2dbc5bb83c916d542ce11d823f11453f6e12680db1cce3f6c11a50b18e4611c2857ce57041942b64d983c913593ede11f8fb7201942ae63d823f1cc142a6227825b014711c405180f2a14f328407950a584b216b481f8a9a96df0f0c1dd8b6ea147289c1e48a2ca143278c1e189de841f113c12d820ea13f1dbc52c83c114753f3e39184729ee711241ce401980323f3a2d3d0671ee63c1a2cbc5970b4d427676d8e63207d1e2612e87891df51b1e21d86c6a137097412d8ac8a10f05540b84f578e863d5c19350058876166c336470f8b1a1c3a6bec08503c535ee06d844320092d4e26985b48a4f149c8438b568a4f162c5a941839af635f43098d72804300840c1852683b309bc06d865704a2399c810408f83b2023a6b8c4610cf535a60fa81f916f933de67b81531ad135966b28d7102a233da0c3c113004a007406781e6811f023c2be8186a13305dc0e6c2610399425e21d837ea12b132c2dd50938f1236e20c5ce571dc9058e06b818b02c6039a848c4631e792d4e2c48b529cfb39f47ab866aa11f05dc387508d847e198a1acc5db06b20ec22bdc4fb0af5)))) (q (q (ReplayFast.packedGroup 6 0x3d942b785c30b9a32bc65d8635172d133e00b8c328533018c2ae8cc480c7018c2b08333180906ce27c8554824b2cdc01f4063966e0cc4031803f19c1018e1988037000a2cdc09d84b9062a2f2c018829b0e6a39fc76f879300c615a4676406397960acc32b8cd7060213740a9814b0f362e1c7dc8c6b18aa17fc2e38c8719d500fe32d8655217500de63c833317dd00160028b370cb6195401b90bb190500de0028c79166e04ec01b803b15dd00de3908005006d00ee18c8bd8806f31e4646855d06623212002cb370276196c32c810d007e018c2648b0500c6132401f84b9006e00ec09d810d024a00141ad829d0e7a1af47c58bc0800b196432a85b30b7617fc31a861f0c6e06246578cbd18c20d9400241258126196c32c840308220e1c65d863b06d622143a54063807e00dc01d813b00c600fc59b82b30276221c65840638972137428687931cfe1e8c56d8bda807f00dc09d86590caa00fc65a84cf138a32c426e877106b60d941b58caf197616cc3188cc4807f00dc04982b30276196c32c810d007e409403184d30a0a17fc09281b306ca2bc4442876c8367196c32c8cc70a2a147444084aa824b1054205840308221374098888917b9018e01b8093007e4094159813b00c6140c17e8af106ca0dac6664063806e024c01f9025166e04ec0d9403f806e2cdc09d803f00c604940d9cd5317ce0dac578888517ca196c32c810d099e1d2c5f0412589ba1dcc01b803f00c6140c159813b17ce0dac1808af080c7196432a84d30b6617fc318863519ba22245f4403f806e024c59b813b080610441c3803f024a018c0d98aef07c62c0a0d9c13b024a018c1a281b315ee0f8457a41b387c60f7c587412587aa0f4c577834515e9018e09d865700c604940d98af307be0d1458541b38cae171c57d83df068a2c4a092cb070b8e2bfa031c4d30cb619542a1865719aa1224617403f86b613743b84037966e04ec2018657082204940d681b306b60dfc274803f006e0c5c5778883160e0a641f183d50e6a2c0c57f8e510b8e2bf403184dd0ee52bf632d8659021a13243a540638cae336c88a85f700c6313a01fc4e9024a06cc59b803e910f0c541808aee807f00fc1ad813b17622bf45f0403f807e221c264813b0cb619640868b05862a2bbc441874b8a2e12aa274c125035a104420181b306fe2cdc09d84e9196a2f6c18d8aef07c60f7c3a54afda236445a0d9c125007e2cdc159813b03662f6c57e830115de0c6c7ae8cb495fb06b465d813b0cb6196432a810d0992271465a831b0c762c144418afd0956162428c8b028c7719545788af906c616246578af70c76331256dc03721e527162b18cc4836704940d98315062e00fc443cf5d17c91c86159830083672cdc4e24125966e0acc09d8c0d110e2bbc0d9812515fa0bfc32a8b0516a6305c2c48b030c7e306a0d9cc0d110e2cdc09d840308220e1c812872103663042443c31717a51c8631a865715de2c0c58383d515fe12242e38c18836713743b98bd2824b2cdc60688870e42303c32c8655024a16cc3188c1a824b3034159813b0cb6196411386550462043460b81b3176a049400b84ab06020cc42768c14910f089c20186550462104426784d32076304c60b8387062a2bf4582859115b51c8660482b30276089c32a8231021a0ee4812872109a6132481d8c1705fa2ed2390c3b90566196c32c840b08221c841d88c190722182c4438af3161a1db687384aa8e433bdc1dc90250566196c32c840b082244241d98e8f180e1db43cf8c110e421e5c6de476d8cb6196427784ab0eda221430f8363182d44264438af3095613bc17e4ef787720e2c606865b0cb2195c1988c1509ea12ac2f9888106071474181450589a614121e7c1a9204a16ea002c391000a0f3a774c63f0bf5321e32c865709fa07542fa4bb595f22bc42c88ad8966733743008cf0828f051c77b45058cb219540d690250b6504ee1668b33027614145da82db05aa31e25dacbc1059e2ef2282c2cd166604ec2828bbf18ea0b9c64a4b37882a100c1924b33882a100c3a1832495d32f1464d82db19612b4e7748bc105c23252282c505224644841668ad318fe04ec20a840309060ca2569d12305e62b4a304c5ff0cb2195c63e8609221e3222304c5ff0c12180462e9109190d2b4e3a18c78915707045744505a2461d0c5de42c19772041c27b8bcb179e135c11786570462011402e82c1176a079c5d981c902da2ccc59b813315a622ac2a385cd0dea14147bf5123a2460b941768bc0a24744848288bc4a24304342648fee9c7f196432b84fb1c7d14460248510a23f00c43d150d78cb6196414590d6a23b0e9c88c511b9ce63dea88cc6590cae13f40ed85fca22b196432b9114a22f13747c9511589fa17ca889c6590cae18bc8874f538cb2195c7a951098cb21954884511197820bbc5e1510f89f60e8c2f9510d8c1a3b527bdc4b305da3dea885c2ed18f12d4e32c8655035218e45a9510983522d4a3b6c6590cae17cc2fa838b03761db2883cc9b19ae0ce45fc51058b8e33d23b6c76d0f3d3fbe32d865905163fba87fd0ff17ef32e419c8bf6a1ff0ccc1988bfea1ef00ac03250f386360a6a828c2e719610dde1bb85b29e9b31542b08c5a8a230bb42884e3f874617f271cccc705c22f0a701cc8d05aa2f426f4cde91786326416a8c7c9bd3) (q (ReplayFast.packedGroup 6 0x21416c82db051234ac04282db051215741988d2c86370b8c69282d71a4d0b8e17182d11a610a5e1758296853b39b476d4085853a0214413429986be1bca042c299010a0a6e23f847708f633046628e5e810b0a641cb8085195e32b41c08e2e810b0c6c14d8084872f0c6c0428299072e0a6e14d881a872f11f4717438188f2397a18dc80d06360f7c1c0431b904e0a7614c842f04f618ec042829d0efa0c4e36987b918e60c6c7e2429d853210bc13d4085810a20341458289053a180415bc51d05f90a7614c8289010a10bc15b84b905390ade14c880d085e0a2425f8508853b0a2c14c82891c0e31dc63c8e17010a0a7421780e101ae1974328827f088a397c22384710ef61df436987b916c231cc2eb8fc5006612dc40a80710a5a0c4c379808b0ae20e5c1b086c906a21f5438582b70d510e5e1cb838d1c2a189c70844bf87c612fa042c299053a10bc413808518e61b4c284c77d04f5021614c829d104e0214144842f089611c43be87b90a2112e6193844b0a5611c473d8fc4810b01dc4508299053a209c217827b00e201d43bd877d0f72175c7e28583062614b43dc8fc50bae12dc3698b6105320a74413842f01ae194414582891c0e128c24e849504fe129422586f3011602146ef810700b213ac79f43cf8792206a14ec2891c2e31e463b8542853320342c9829d079e180428485c30496164c1e786010a120a644b5903d097118061f288268a13134c25c881b0b260f3c1ef88268973197424a84a506b616cc416877d0b260a242c48e1f08fe18021e7c3450a12182214ec80d0b2612e41e7829d053210bc306863b8efa14263dc8fc505121422306c3b90b990a762c983df053a24aa14cc949053224d21e7c4b9101a0f3c304c77d0b8618062c983b9085e209c2e6c44b08dd170e14e88148b270a2c14482fe8ac7097413b429d88660a722a1c47908fa397a288cfc50a1314ac19388148a0b20b41e1882089d3206c1e4882c89a7092c36987b9202231ca267c345102913261a28936897f1b4c3dc8fbb16c112e618b83151a3d0f3e36987b916c20dac2eb438185120a3c21883cf070212ce2c080931fe10f3e144828f21f90d9623d82cb8cae117472f429d851a0a24192429b86c60d947f84299851a0a2421c8324852f0a2c14482f105be381a032c4bf007a1bb42c94047808e0bcc03241ad809206b20d9c4b50a1906b60178fac810b103404241a98c1e07f209dc869010622e2092c03d0539047e638861319b9018e6a18d67199d00fe1258bf480770804752403788fe3ba2002c743000900c667683311955001609d810d006e0a640029121006200ec27f8f8300be435c0dd84d30eae1b74743830707160e8c01f8063190a0cd45f74063a23e1cd473f87a10f26018c67483351801018e031833519d6136c165406397fe300c3008c3a807700148908037007600fc2b08cdc807f2fe419a8cd6807700c414c8037027600fc62384df0296012c7bb87911ca23ec401d81bb000a448459b813b0cae2bbc5838307077238fc3048c89160617441ee8afe807f00dc0188005053204ec88f8e7f0f263ddc08f8153188a018c62b803f0f360a5c3008c4d2226316208fc13b053200c401b911f1cfe1e4c7bb8f93007f13647a64031806e00c40928c83062e2f92018cb37099e00148908b37079e0a640188005224200dc0d48307166e195c2598ed90e6a1cf473f8e510d7a1e4c01f8b07024a12cc01f8005053204ec08f8c5309be012c6378fb10376172471f8c2e823f12cc01f8005053204ec08690d709a6338c2588c2f223a047a01fc00505322cdc09d8153007e31a4031911319c630bc26d86010a1106a6002912105322cdc09d8aef007e33540a586dd18a5001659b8005035200fc64f41a9800a31d40d48c9b096600dc14c830105022cdc09d865b0caa195c18a911f170a244c57787351cfe054c0a5879318be312403181b3194a328c29084d9208630ea0d4c00518ea00dc2748c9f062a0a64018813b09720a6c39a8e5109920a0432d8659021a39546198017095613bc27981ad194e312465281470352317a274c0052242158c6554299853200148908bbe8533001414c8bbe89af0cd45f94299966e0a6401f8bc8899f00fc64143cf807e335214bc2970c1a39fc3c9879a85330a6414580370276196c32c810d178a2f2c5de84f70956134c5e683cf176212bc3b58e7f0f26142426f8bb900be1d5a1e7c6010c1a183c5e78bc322262eea14cc037066a2eca0d6c4d709da13bc2798ca3194e3124290856f020e1a7a031c6590caa134c0d68062834f3d14739910c823f1444612406396a60f3a01bcc79000a32548908cb109662cdc09d810d17b600fc65a8adb1cfe1e4c01b8cbb09a6435c6258f77178100de01b8c7909662b6c73f8793187632e42b08cc4806f1804307860d197a31848898cae800b018c5ed8b37000a00dc03182991962133c65d803f196a12cc26e82830276196c32b8adb1cfe1e4c274811f034e31840a4860f189630ec0d98cb889d312cc56d8e7f0f261cec18d8cbb080619542088c0d070e0dac5928925172614bc38585830a11133e7b68c6102a62f0214cc063138a13240318037166e0acc09d865b0cb2043465a82991972138c29084cf095613bc2798cbd189635345ed810709720a0c32b831b15b61cd476f869f0f3e) (ReplayFast.packedGroup 6 0x1cd406d8e5e85ff10843b642b7884209ee11f8f1483a720f404288c0819b0b8469340a5814a201c145828904f603340e984a9052e11b42a182b7108208f417f44a983a60294066846905160a241f3851d0601074e052827b0d1a11a41b4846d03a6188434f446d85160a2414b82b7097d074e13d80a50d1a0da41f184bf0fb6108c1dc880705120a3c225834708da1df43698e430126074c1c34369804e005c144828f0876168c35e42ff922e1cd448c891508920d14236877d0da60da4072427b8d5209ec12882fe819b1a34066427b8d5209ec25182ff85fe03e43f1427b88ca1aa4052868d100e09ec2c08ef50fc60bfe39e8807102a0d143b6883484f71aa440a844707fa107c1a28471083e009c00b877d0f72403441a900917f603ae05780ea814b201c254827b014a1a247ee84a308c21f8c1288ef50886400c075850508d23ab43f7829705160a2411d8f15083e0bfc48a40a584f61aa440a873d100e09ec06d84c90e421dc406d8721068a112c40384710ef6391c05288730d762302052c44b068a11c43be87b905120a3c11f8c7b201a1c942c086f110ca214c05283868ee30d144bb886d0edb08fc37844c984f610f41a2844b100e11c43be87b9105a20d463d881a879f3b0413b4299868a11c213dc2cd08d2040406e87210876407c2a1868908360a2413d884710862114225830b079e0d142378d93198632fc14c8e1684f710ec20d876d0da61df413d83cf0b9909ee264827a8edb201c11e841b01ca205403b882d100e08f421d868908d20f3c1a284731c5e1e1c1f486b30a160504447476b84de3dd23a5c6af0f0211b23a2c53f1ba11cf6210841f12751cd6211841f10851c8632b90228ddb418477a46db8a7e3d3a35ec73301520e1a2a1c43f0a851aae83386db06e103367ba826f0516009c00f828f0d1a142c23085df019a0eda0b9c155010605ca354c28d05121104192469f992e040231dce571f51152e12e854a8c1b0944075460982fa09b481645558b12139a2a5c23920ee41f20e6c17703de172c0e644e7847e3cb225ec2451cc23cd2251c65501b6110c72f449d9cc6038a1bfc7db03a710ec0e943699082245403b889686c7099c3ae41338266397c112866d01b60b363ed81d3810a20d20ccc2f907be12fa099c3630512323400282270caa195c118849d004e005c252813306b60dac0cc8c1b015602bc0d881d3059a17cc1f48cf506d216244be85c712cd0da632b84a5093a17cc67a828b1956009c00f89610736309c07d80ce859b0014621828b19560a24646849d003e17fc100864119ba3a341bf8d0a83a704cc1ad8027002e0a24646836b183602bc1b1828b195618340998289191a0da41b183b903a60f64166896b0cae25ec226865512ee241c11f8fe2859b0f641ad8027002e0a24646836b183602bc1b483b90caa195c2c4897112fa0b342df890d04ba2d92166c655044e001411881b118860a2c14783b719ea2ccc2898c5b17a2050c44541d38caa18ec48f8589123504ce1b18289191a12f40028227046218240998199119606c40e9863b07160a24646800518860a2c655849d051e049439a8edf0f3e316c6438683076d074e4a7865712b2127425289450be64412099c609051232340028c43007a12f41458cab044e195c118849d004e007c252828f070e04cc0c481b1014a128c16683d5024a17cc39a873d19ea3b7c3558745023a309c06981d318b6050c5e844a38caa18ec25f41338266128c1ea863b1189128e32b88db11aa127425285f3220a2342099c005188604141448c8d097a0a2c65586570946127413f8027003e12940ca8c710d3e0b341ea81250be61cd439d8cf51ca23b7c273856f0e8a1c2c61380d303a606ec62d80590266152c2aa8cec8d3f195431d891f0b16246a304c60907c6203431dc28b19560a24701460d8bfe00146218227046206240d8864119ba2f440a88d0a8c13001462182270462127400f8199119606c4100864119ba2214746837f828a316a0ccc0051886009c00b8189033202bc60d436385123234147837f06c6334220cc28d051e33bc67884188c031df43dc8f348b8709b477545939d6e11aa14cc2990ef515c612d8dce8abb164c2844543851a0a247b7445f851a0a24425808512fa10d422f88a910f2096c84e8f6f1281117e21a8655051a0a3c22f452d886a117434584808a23036c21b82ca8a130a5c40644bf923e0214420445f81ba117c20c44b99f9e1efa1d7c3af06dd11f670c82df05ea0bac70542d185a20b7469543818b4611f214bc297070111f6144828f212d0d8e1b1881a87030a2c14483811a5234cc1678d3887030a2c144838105b60b9c704438185160a2470882d51c410c4e2198f9c810b021418982f987020a2c146828f05f20a6c23f847708f60b3c6548cab08310be6145828908fa2f8c17c447d85160a246f442f985160a242a182f887030a2c1468289051e0c6c17c847d08f237a45f1841886370a2423f847708f632346458e5e86270c4c0428297852e0a2c144831a86270214145838106260b9c16782e51a6e15a469a431387020c4c413439785da3ffa189c28908e61df43dc83130a210e0614483811c2e0a2c70380851a4e0b842b48e1287030214145828907020e5c705844585e634921cbc28b05120e042b48e0e8703021414482db1a5e))) (q (q (ReplayFast.packedGroup 6 0x15467a83b703860e6c572405580be32ac5e880051886196c32c865709fa10342fa851b0bfe314466e4045802e011400e8c710cb61054119840b0806316c1668cf500aa32ac02e8e3f1ea615ec6138cd10a36193426881bf19ba027c6464055859a33d462d8c71000a310c5e8814d0cb6195c02a86f91b9a30140b68d1519d9015662d84eb059a33d4638800518862f440a6802f0cb2195c0f2873b1b96334417c8cf11b2e1ba47288dcd00aa309c1d38c050bfa05b427a8cec85f3195432b86211cde3d6c14b835b191a3dec66e42cd98e200146218bd1029a00bc62d80451f1a01aa030c1e500c10a6e0028659044e1954118829a8597001462186590caa06240ca8cf10c6a419214dc4c50f02419214bc6590cae4072147cf0d06f606ba146c005188619540c48195032633c460d86211ced0a2e11782310b7e077c76e4289802e0014621865b0cb22f440a8814319ba316c08784f30aca12ac2638c8d198a0b9c13fcc8d19ce0014621841508062fa41958161164503967f480e4845b09442218785063e19c20b3c11702cd074e4e089cb03ee26f20cccfc31455048e0098f2482333b4c72286ba814b08f40a040858b8e3cea013c4211d71007e12e844d00fd005e08c80170aba0f8c1dc801f01fa209c07c80a5004e0a6c42087cd068e3f3a013c55d0772007c07e88270896108c7cc801f01fa209c07c80170232009c052844b05120a3c0e983690702168c1dc83870246024c3be86d31c86021208cc027003e03f441380a5089603e406e81190caa397c2318505051a048e23785430e69046620c801e804f007c00b80f906fd007e00f80270a2202960528826804f007c00b81010aba08b40cc401f802e007c2ae83b907aa0f4c4138101004e0a3423940278d521f5200fc7e3002e007c47e845704b615741dc8027104e040423384a312ce01fe21084be804f0f7c17c8918803f157400b801f104e0f7c17c880c803f114c2ae83b908d2040423384a30d521cf4146846e802f048c413827f002e201c225895508de1e1c35982cb217a20d200bc8070a8604640918827002e040423184cf104e09fc00f828b004e01fc34983e91c420ce4716407f803e0a2c71283391c6d009e6ba8d790d260fa200bc0170246209c2a1844b1bb209fc237877b014a03e421b82cb0fde194c013820f0fc5009e1458289066e0ce46478e0706be1bca00bc543102a048c413827f003e0a2c0138017068a01fc0558d911b160ce46b1427f852e13a203fc81b0246209c2a18dd908960d1423880f905963e842a3877b0f863cec270865306160a2c13f82890fa21f8c06c820f0de601fc03d8339069e0d347a18e068597048c3b988268233046416685430596048c413844b06c90b2e0918827014a0a36146877a8233048c413811901f2128c35482cb014a106c40380e9104e112c1dc846f0ef61f0c21b87e3088a1a7c41d4445904e112c145828901b2083c19c83371b16324c70387bb06bf0d7c40d44378f360d1412d820f12820c0e19a875c8597209c052801f05161424181869b09d238bc71483311c75048e2ae847b08ee046608c8e5f003e048a116c01f045a0b2a20cc0f90599021604286931219104e22e867c83a7074c264436588da133c2384323847a158a18dc26d0cf5074e76981d2862b108c238428d8f860a32189ccf9028605446f6429b90963b4c41e428d90763b4c3fb42259a7e050c6f2413385b21112091d0ff003e0a2c65184d71929046600f828b17fa2fc43ba8cb6803f158400f40fb9cd21cda00fc0fb051a209c00f843701b6089472f81330cba157424a828b094a0a2408c8c8d19563314167829b11e103ee1468827003e03ec0918225026619741468827003e10dc288855d092a129417c847f1246046414dc3df07ca16ca091c25d026608941468827003e10dc2ae854505f20a6c23f831b0232160418987b70f86048c7af83d910b90c4e11f855d0cbe40342958315084e0c4c48a83df12550896146882708ee1572099c225106904660998418803f1dc400f8119108610bc112893a8233007c215842d044a212200fc01f051a209c45880fd10b21aec36f86d30e41007e14688270aba0a6c00f8118844b0a34413855d08ee11ec23f86551cbe08942ad8e8082330a3441380fd0aba151417c831b02320f6422f825d02461f1c3698323062e2052191d0bf0fb5048e7af867708a2219a08cc923122a210442e8317047a3d7c13e80e4803f0c8c14688270d22125400f80170512156c2af87570eda048c1b287a102320c6418a8d5d1aaa05146a84119802e1254091801f0eae157c1458289113204643b4830112290466146828b051204640b08821028a35542098d5690430a3414582891aba357c209c2cf06910d9614688270aba104c1b247a19106222c299887a86470a34413829b0ab90a5e1dc829706062032146c8070f421dcc1468545064620523f7cfa121aa21623eac345068e24523d0c28d099d1e6e1a2886081d7110c2d180ea8f03376c0d74773814a20ea191c41f1f410a3614682890ee2156c19147718a860b323b6c435059608947404721907e224c76d88f4859710d416547179ef2387234fc75d1ebe1a7a35ec24f1e910b4e16987168d3f097442c446d88da195439e44c992fa021442544bf847e3b32254c1eb04724224783446d8836) (ReplayFast.packedGroup 6 0xdc02a405b80b60bcc1728bbc80b7442c5e040598cb21954268837680af422c3944055808a32c466382f11789011688882f305ea32ba01cc0270ac200b436e8039220d010e66b8331193500e636e803917ee325201cc6dd007200141988c3f1b022f2a01cc4d7194500c65698ae8805b15a4013c289004e00b46558bd105b63312013c03919ba00b465580270cae01141c580430062316c88a8afb220a2bda021c62d0c8233d41c88cd08063005c01c8cdd006233b42768045071600b46558027000a310c32d86590caa195c43f8af915f63ca42558cf1095a131c64680430dea12ec0dd85d10bfa33d2018c02d0a8a00c46624045807233740168cab004e2bcc0228ced09c601543a382c300ae316c02c812f0cae153c57d40578816104428983b7076618bc64340558f3e0ae462d80570a26309a022c01715e600e466e802d1956009c0028c430cb619642058655082213b443f8af91e5212ac67884ad098e323402187410f3e316c28983b70a36321a021c03d1cfe1bac0928591023900e60168cab17a20b840028c43007213740d982e1009a0014621802f1e5500e60028c4302a22f42016c289004e010c6688045005a337426382fa805b00b466282f317a100b60028c43096a01140218cd1005a33d4013841508060154613805b0072306c3ca8379099a017e19482aa80b71ba43758e510f263cdc2588c5b19e2043c26890d68073001462180390cb2195408e8709031233c431c8f0880ab010c6688045005a33d40138005188643641d2848f1e821e546788c1b09623a7c3844045808a2fa46628c8d082a100c18b832515dd01166468bd105ce3312021c02d19ea102c117823108220ee40218c8d008a309c1da83950eaa316c0f381c916b60bac5e84045808600b467a80451b623372022c00518863234260803d004e196432a84db0c0e0ba40d381311daa33c460d8793035639fc092835b212a09fa021c04309e23374022802d008613fc2788c5b00b62f42021c3b9005a33d40028c43081610440218cdd096a01547da87911ca2017c61383b51e6e1d5462d405f805a010c02a802717a2016c3418c5a80b700146218cf519ba12d47da87930dd600bc08e81890f2e07943c88e5109b60ee4013804b065a3ec460d81bb0f0a190c103405580863374022c2f517a1010e32d8659098e1034163402d805a0a244e1402d804e00b466e911319a213ec1c4865b0cb210345e884c705d63232016cbd10ada309c013911319a20014621802f02a2012417a80670d6a394401685ff190e3d4c62d81bb20fd00b6013911319a215b46138005188600bc17a81510092019c0f28797096a31bc36e8c5a804f00146218c7117a20534022802700aa010c66e84b500b6017c6558e3f0ada334461382f5009200b47808c5a80bf00146288c4280b70014621804319ba009c02a8bd100b61b746288caa80b7010c67a805b0c8a3374638800518862f440a68c5b028e0a2c37a82ed0dd6323435087851835016e0218cdd004e01545e88005188631446558f8300aa31c40028c4317a205344558c5a8087009c02a8c71000a310c5e8814d044e08c402d8cd1008633d402f8cf10362191c0ca856f16a2234c38a806505be316c6468cab098e435a02fc017008633d45e88c7100b633440028c43029a00bc32d8659098a017c2558fef09e632ac71e8c5a80bf010c67a8bd118e2016c668802700aa0014621810f18b6070438a88df03260bac60d87851919010e00b802718e20014621865b0cb2089c11884ef052e146c30f8043095633c40d881951185016e013805b19ea18ac14b405b804e0114638800518862f440a6802f00b618d46788d970dd239440a38f6718b5016e00b8c710596009c02a80050cb619641138231053606c45a88b4d11a607040e18c5b184e13cc86c84ab1956131c701405598e217fc02a829719ea18143058cf10536334202ac5ff18e2001432c82270caa195c1188cdd023e183c6ce8cd119e217d4737848f051d009e02a805b19561d5402f8cdd004e047c6ce83a319a1009e5e8805f19ba0154087805b1956435c0028c4318e200bc0a681bb035233c42688c8d05da1d541c584ff045e195432b8231013e309c0f081ad0746179435c8cd117222e3c38c8e9703fe009c1e8409f8ada43643258a3a80bf0154087805b1956435c27f804518e200146218bd1029a00bc1178231098a131c6788c8d1b2e1bbc39d8f2319a23aac86c81e080b7005c02a810f0cb6196402d8cdd09e6027c255405b85660154638800518862f440a6802f0cb2102c11786570462104417084b500b6309c0f081ad18a21adc2ff86eb0ea20a3408e405b800a310c5e8805503b636746284055837631c40028c4317a20534017822f0cae08c462d81df03ba15b465584bb0dea1be437581e51b2e372c6788cd1051a0e9c08e8489096a3372022cc71000a310c5e8814d005e08bc32b8231008a06ec02a805b18b60774065805d195612ec37a86f90dd607946cb8dcb19e23344244828d20be337202dc04518e200146218bd1029a196c32c840b045e195c02f805b026a03dc655840d013e33741708afb15aa0464546409f98e200146218bd1029a089c11884c5098e42e46788e03032a2b6202ac22f0462077c02d81e0808b31c40028c4317a205342058411008a017c02d8cab184e)) (q (ReplayFast.packedGroup 6 0x3cc033cb610d8a31ca032c34b08920e7a00bc0171965018e00b8fda80c3005c802405f802e026a02dc0170b2d016600b853880ab005c3c14053802e3f22028c01718cd013600b82148097005c0614049802e031a023c0171f35011600b8474807b005c7d14039802e167201bc017013900d600b808c8063005c2cd402d802e02c2014c0170955009e00b8028800b11842ef867c800300040138005006200dc01680390002009c3188627082a102c1178403082211fc2b38ad300b6361407b803507ae040402f8e94806b2b4c6c2805b1d223c7c24782c10f2a0bcc0248c4a806300e4023400588fe17ea000c001005a00dc002803100c630aa018c005029e054c5db402f8f6a078409b4001808a1b7400b802f00960114087802d006e001432d84150cb2102c201841100b200043bc84dd006200d427e84ab095a3c443c88edf0572014c5f6403588221054002840b08061de401883b115e500c6002838b07220e4c62091191839000601b803d00960014113823100021e140d78ad9002e00dc022804b0cb2196c087803d0002134425587850822102c27e83b1005e00c47a580348087404c3db403598be064c6054031806a31b2000c017005a00dc0228059007a012c08785030cb6196400084cd095613f43248af6800300141188227006e06c401684b5008a0164017804b0a0600c46348c9f19c6137478881950f261e445a886eb1dbe192408e887d0002309415c838b223100c601b802d096a011402c804b008600c478887930dd6046c5eb819517cd010e0028231044e00dc0d8804b15b100be01e804b008a00b401b8005186e318c25a814f009a326402c8f110f261bac3508c0f0f0a33346cb802f178500f60258045005a00dc0288c7d0dba001461b803d18c6053c25a86590caa326402c8d0b1e22062402187931cfe04941ad85bb0996332c3d18cae80a3012c022802d006e009c0268051096a016402a8c5d18ea053c788879703ca372c5de405580aa317c030806382a22eea030c1d11775016632c840b0cae10442ff875100c5015625a86590816195c2088613029e38d402c81d1194a015401e84b50cb2195473f86eb024a04741ad81890b76132c64f87a31929016625a8659081619542088bbf179a342c78881890f2639fc37581251b462f1c1ad85bb0b6e132c30e8bc907622f3c2998391171901563c98fb5194e18743a84051800a10542058403082230ac6168779176e054c0e8404d8dba0112025c02d008a012c36e85031c723262025c2f505ba1b745df4045805a0114023c037005a270c002804b008e30aa025c005029e052461440499976318460f80bd1819011e0a781451889010e6318195199900c6652819518bd00b60168030806b00146208193183100c60028c39006e31940138bc5029a00bc0218c4f009600d4018804719b601ac37a86eb1b2e336465882f105ce331c63f863100b1011e6278005187200bc632814d0cb208bc32b82310ada13ec61081dd037e17d42ff861d03fa336201ac0370086313c0028c6518722f140a6822f04620a2c66d80350ada30840ee851e806b00dc01a8c648087005c0028c39178a00bc632814d0cb619640878047184201240d686b71cfe1bac6cb8cb119b2013486b8ef3008501360028c3909a2132c63f902919a901265e28047006201248288c7e8093043c86b8c65184201240028c39005e05342688cd91b2e01843774047821e2f14023856d0eaa435c1d28cc7009a0bc4658404d99b63194663860b000a30e41138231009a31fc26881b119b219240ca8b50809b001461c814d1c6a33642658cd500d22f82023cc65006200d601a8005187231941138231008e1e140d88cd9032a280a023c005187231941138231035e3ef46084035978a326c0268c7f05a62f840028c39029a32c401a8eef21ed00de013800500aa00dc25a84af026900de02880270072158401b8055013e019c082804b03760014023812f0f261e443cb86eb1dbe07940328d7f1881019600286570c5201942fb838b0f3e30c40178dc0825f137c286404780aa009c01c8561006e014404f8067020a137c02387930a19011e098812f00aa009c01c8561006e014404f8067020a137c08386eb008e3dfa098c0270072158401b805500a2027c0338105038e137c0f486550cae248448e85c90a1e23bc3c8823f04ea39443939013146d04be01c803700aa014404f80670cae173c57d411f9dce09d2023c0270072158401b805500a2027c03381050cae2bec26f80050c9e172428787910f2e39440f28a370a92056c65c8c3f175e00bc08e873f008e09040f641058376027c0028c2918aa041425a811f09b206cc003804d0f2631240328c5902623dfc290812e8263195c2b785c50b9e315c3198b90813f00140a581511851019e0288055006e009c01c8561000a027c61f8c5509be012c033409f80a2015401b8027000a136404f8130826b159c61e413180aa136401b8039004e001461481b30f261bac5ea811b025f159c629411f800a30a401784d91b75027e0258fb11ca21e4404f85671eee30f204fc4d900cf3ec472887910365014602a8037004e00e42b0800517722f2c5db84b5028a01445d940658c523d4a028c16d00a204f202ac02d178a00b401380370072313c2b08cd7000a30e40a1802f09ca2fe201bc027005a) (ReplayFast.packedGroup 6 0x1ff205bc10f022604340d7821f1a8e077c2f7827f016d069624b8015004a129c08680ab1fd902a6418810300d21f5c24b8015004a129c054410380d21f5c41887eb08b60a741bb8810819f096c14740b580d21f5c08185bf019e0a2410088310ffa095c144820103d208f400a8025052e2e8405585810169033e3eb806903d208f407e88310fbe20a412d8fa921562e8439488170b02033a081c10300d21f5c418822f051208040f4823d002a009414b80ab016a16040d28633174233cc67a82551ccd02d61448113021a06dc10f80b50d3206c214bc289085e116c11e801d08620d4c2d5902f02620ed40498e8b0e5204d415c8fa711d908be3eb8069106208bc12e825b020608ca13fc25704ba0a5c06488ec84671f7c41b8691192d08be0f4823d04ee2e8439485810da61ee45b080931c9608bc7648828845f08f413b87270f86076c1af883703c7115479d410383d201a43eb8103051208042ef8629036223ac12b806908b61f5c67281e2836310bc0f4845b047a125c00a8ce501a60ac40d8825d026a2e840ed836b06ce386a0edc927053a226a0d8c93d053a2292054c5b50152392c0d84103820607a410687270f8620dc6df828e820701a42f7820881a710c419240cf8da60bf205bc42f047a09e40978fb6816b1a3c7ba40699062034c3eb80fd004a0074067823d020620a43e9881d0fbe096c229822f03b63ea485581c703121c9c39480b5016e391c3698068845f20a40f481f304661ff20edc42f047a076c3e0822f0cc1076e11e86b31f521f7a0d8c2cb05923fc2069c0d30d1e11741448015004a043413f821f0d02076c1f080ab0361076e00e849f1d0e1a3c22e8497002a0094086848108623bfc05581db036a18b4183832283b7007424f8e87021e0434311861f060e076c683887e84ff1a3c144845d093e125c00a801d004a044c086827f05f212042188eff015606dc31b83071d0e0c8e0ed880885f309fc00a8025022604341f08639082d06c63178621036904f61a580c281a720c441b813d0512034c0f487d7021a10bc75c90bd025f1604394812f036906be089810d036212cc0d740d3827a0a2424f810f003a0094253811301a617f4100827f043e077407e80ce830f097411e842f030d034e09e828901a61f5c11e881d01fa0a5c41b82770e4e1f0c17c41e39146373c49c418797423bb409a40d3821e0804069413d8fae0c8c41484a7093e17cc087813d03d2034e06981e2827b20dc12e8187027a258a0c3c83704ba129c24f85f3047a043c089810d085e0dfc5d081350b02162c04988cd036e087c07e818686ff097409e43238fae0c8c4b488ed12f202943938e471e0e03f443a432384ba0e0419187270f860dfc77d8ecf11c90e0641481f311d623942e38f6886ff25746dc88e886bf11741af437988620f4c22e869109010dde34c8ce486d308fc7e3866086cb08fc0fb863b0e490d7e3488ce486b739ec810434d88963b3219fc4212019072605c81c886731b4476d4331887e43b2196c3c900d50cae12c8dce864b116c1e98480863f1aec45e4317884211ba17ecb610126392a17dc44d0ced0be66dc87fc85d7258c496873711390ba67c3832885c710847db42e1921e046445642c98592205a16ac6b120f90b4e221860c85a31ec430c40eb802a009407542cd859625d446b858d12a10b2e16588c70b12234a165c58b0b22252a164c7f9012e1f5a069c10f003a009408980cf206e034a160c1eb04190ae6347876a852f096c12e8874851303fc14b80ff01fa1a643fc88170fae200c3ef824307c20ae412d881d08a60b0405887fd051202e40e342c18fbe20dc08c87f2857310c4155c45b09010a6e21883e109010a5e14b87f91062420c3eb4297893e125c00a801d004a0a5c1f083db07ca02bc7ca82c9053620243fc80ff0fae025c15582b91b160b9c6c342b985aa0b6c6c442ab9a0634041678d0485370a5c1f08816852f03fc3fc8015004a02a414782970fae205c14d8695086a007404b849f20ce200c368825b1c8e1f0c240852d088e116c41b80f101e620747438393072a362c19a86788537025c34a8435093e007483388030da2096c72384811b1e111c22d80f31d0e0ccc6c642978d2a10d42d190f907050a3e07e87de851b10d4672853f1e610a2e2d1902e85131fe40f5880284ff00540128113021a06c40d785ab015508ce24f810f094e044c0ee81e304da17ca118c421204108be41487f90b1620c2115cd0f0419089e2ee85d9008e43a210ac1eb213107fe29a81ff0cf60ff42048e81044614a20ffc21f04563a04200852883fb014c75741ed8bd604920f2c1eb211d076e23e90c105c60b4469241d18052027c27682fc83930efc1d041c7994203c20d9c651084e1b2a0d6c259213906a608286d0834f107c12d815b8a6604da0a9c5ad029f392435d414d889201aa0a3c5eb0bce00a209ecefb0d620c8a09bc23f1e4209e209ac23d093a0c8a098c6d30f72396a097c09322010496230867c823b1b4c3dc8b611cba198208dc68b049e19b2082ce470d7500b622e84350d0200b433d40c7867e1aea061c429012e1aaa05ec66d07fa10143408e6700a100b627a8e810a4600b2058c5e11b6d027e29184f7005102761f2851d0c85026e5fd90e90442087c75d867f0aa6011a046c23f1b6501ae20e846e80d3))))) (q (q (q (ReplayFast.packedGroup 6 0x114c06c828705060a1437d86cf1cf21efc1ce85bf013a1604806880485730ae441542f781720e7c3b386e71e0d0ae641982b905d710bc170c0ff0fb107460e8876521c90ae606c84530ca20a1c14182850d961b3c39487610f7e0e7440282ab847e096c878429781b20ee41f283d907be207c415881908a607243ff8297106606ce21381b2852f114c06c828705060a5c1ce87611cf2046c3e484290fb2094412a90e510710a5e2df85c710721a2c6db425584da00b20d9c281050e0a1432885891d661bea08dc285050e06cc4198435075a0a040f3836d0ca616042c6883902361fea118c28501b208c422b82870ca21b2c215841b0366020c14184810812117435d86e30d5e0d042a7893f1d96255a118c6df0d75047e12e865302aa08ec08f42259e2e074a0fec3db0555079e14282870d9507461f883ef0b8e0e720d3c4391fe2024c3c6416d8a3a0c1a0a8c1f303de28020a3ca0d03d628b20a2c251088614fc81982d51ffa0ca47c4840f1f0e0bdc1db414384ba08fc3a9842104ee182c3088ec7219104ee11d90c682271a3c2094111840636d2087c4cb0a4a00a2000c00106ed043600083548137000404d410380020a5a075c00103f9027e000809e81d300040a340df80020742016c0010059005e0008016816f000486140618002018202fc00100bd01a600080de80b7000402d40598002016202ac00100a9014e000805280a30004028404b8002012a024c0010091011e0008046808b0004022403d800200f201cc001007100de0008036806b000401a406380021d22018c001006100a60008028804f000401340258a9e05ca00ec43f20f100561338e4e80031f9400085670aca0f3a000c001021e005400e85691bdd008e2b49068802b000400a855f004600940a18cfd066a3522012c10d1ad60cd46ea4023821e04346f18003028634f200ec001002b043c0868d11002a37ac0a18d44802b05440a28d1c80030894000810f021a15a434b81031a0e03ac0804001844a15a4295810f021a0ae400a800108f23ff41d0801d041a1c9c723831f05fe0d140a988b2803b0f544484015821a08942b4810f1a0e0ae42b0852b002a0074437884f109a21ac0b68855109e083439387290f861ee41cd8ed318f621d443186911fca21a41a3885a803b03f41d94015821a08942b4810f05721a343f98803041a1c9c3e18ed3106d0006112852b00d21a341708569021e0434683863f1a1a1a3434c84570c52036407682b9093e005400e8025022642cc106825b0456071c393872f027602cc723831f0ca2108408080010402079c01180e9015e3cf4743830500c60ca418486cf071e2072031c20d0e521ee40768457045604ec17581a707822252011c21f1fae0ed2000c569002a044400e8025004609c4101824d00c60d5c1cb841500020ca46d24069844a02dc11880690d3508c61128569021a043c15c80b7041a1c9c723831f0e5e1c8c68385610d2208c4337820884631aec45d88b5046222e205bc561115a242420086bb02320954723890f0d0a1dec34885ef1202108405b4401915a224446e81550106099468b86ba87ab242429988f2874325b444f85331261089611283a10abe0f3a112c10d044a0f5419a8d6c87ab043c112833519fe050c6b74225821e0434112800282db043c086800307aa05846a78d6102da35621eace331bc605b46bb43d38d6642f20ebc1d7040901a607f8068835707d46e740eb830e094416981ab01d6082a1e8c0771b523b6a176ce1d0e2e38c41768d3e879f043c0868312876b208c3ef88030fd6069e41881a710210ece34d90530411040e32a810f022204342b486930206341a1d1c533085604da1d0c10f021a37c46eb81431a950c4e1898cf91b5a052c6e9439b90be1cdc426439788061014733439388620f7c240439184b2162c7db438983f615521c0c3bb1d990dfe1a983d307690dde02d843d006e40ba09ccefd027219f2155c69905550dae34a879c86cf021c027869c86ab10ec2d1869321d214ec29a866d0c86088428a835500510c962d190068647094486242fd898a130c33442f984ba113484042e5847a3b32113c1f704fd026e34382270b46026a16ac53f064d0b3612f8ef8813b1a6404e406587760192146c6970519072613081c8810b113404242cb85ca0e5a0ffc68903fd0a2e21d828a831f080430440b18d1e02c20b1c241031d04ae1238162820f041c09541bd8e5e06f206fc6551af5008606f80208397097c0e542c983e6417215cc1e91a3101563468054852f11840a38680851f1a1c5fd42898d12400a13fc3cf08dd00b6345802c84ab09b41704233885a437a117c58103c9076e2258ec4836f07ac6e741b1847a440a0d7c1e904190696344855f0cf5061e12884430dd904be11c82d48207082c104824f1f5d033e2108136816f23e48108904816b163c2c2848c815707c413b40a987823322034c015004a01a405483d3015602d416483db07a60b3424b84a70b6611fc6ca40b58fae20c4217806901520f4c1ed81a503d2125c00a83d91f2a0ee405a88292156162412d825d0f5a16fc11940b583b6033c836803e815301a43eb80b5020620c4054810f0226043405b8187035e04bc10f81df0bde20da097c10d030e04bc44688ed053a0d7c470412f847a095c7d3812f174102de05b882903e6) (q (ReplayFast.packedGroup 6 0xac402c82a8825f0a041418e0e81bf037c09781c305a504be140828303821a1c70740df88c20ee409782b103821a1c1ac8ef51ba200142d0852301bd04be12883b903821a1c02cc0590a320c12005c00b011a0c94419400b811a20cc4158007011a0b0c1ab821307721fec18e880504ba04bc3f0844d0cea3a742df87ff0016424218ec007079a202c2268653050e0a1406c80451026107c379877b05310b0e41582178786207a109c833107220ac1e18213103d070640c83c9105505261dd881e817708fc762408d817610843288287050a036422786f30e4e0234402406b80d6257c1e4894280d70f0c1dd894c800f001c0c5806b003e2012035c833000e062c22687d90292024c0e0806b10320944140837b2065070e02087851e5e0c8a0e0c813089a194c20f81c282930b4c3ec406b85020a1c20e83af00d5001e04e8825000e20ac0e0841f0292204a109c6891ba23bd429a80310423154c0f641498fb20524108883283a31184137804b809603da0e0c805038207ec3f341c18896084a005c0c90fc1001e3ec800b013a001c41c81c11216240c47d84210ca20a1c14182850bbe1a340028c97115e151442b844b0106036437b8340838305244b285df013a25bc14182850d1a001464b88bf06aa1514438844b01060d0474980f2829305240c5c09d104905260e880ba809b062c39b4007800e1a1c41c400784a2110c04e86bd17f6001c4b988d912ae10744538241122202744b98f1501f221da003c217000e1d14497400784a22fec77a8dd10886001c14482b0800f165426585ff09160a0400384870506177c002809f009a155c7068e091bba382c2e9839b0f5637cc16181c102923ec210bc311013a0a0414382851e9e0c9480380490d2614ac10b858106de0db43ad871f063a0d144ad82f712e50dbe4a1895705ef154c00241d1889e0742175c72f0e46334a10bc09d042e251c2128932842f107420f892883a3036414282870ca21084365877d062d002e04e88250fb2002c20e8421103220cc0e883251055074607c87e1013a2094005842110660a0c20f881303a2084641c806584a20a22005c09d104a0a0c143800b0b7e0192005c09d104a0a0c143800b00cb3dcc73c877f1a11002e04e88250892002c419821110720194343882b0b961ffc343882b100a0274412821306f207a40fb88190ff605f47814211813a209422486530387085c05dc0f90fc1019604e882508920a1c14181d90fc2019413682f70ffd0196128809d104a19fc2a28065013a20941a282891025019614182850e960cea005c00b0ffe02744128449050e0a0c1b7839f03860f2c402400b80ca194404e882508920a1c14281bb05d60f3c328809d104a122c0058007050e121c14280ed01761b3423787bb100a1ea43be8211079617543dc86050cc10dbe04e83b510490bae04e83c510490196328809d104a1124140828705060bac2e8882b0ffe0f4c40c83770ff6093410083d5016601943b083ad06de0db404985811e650f560be809d104a078413582170fc10f4e04e882505d620ac2248c230ff609147f18804842f0a1c1428216879f1f8410bc0d90f75084e143828508de085c3bd821304221bca1e5c421047e085a1adc42106b61c921bdc37b06fa0c9c3338e1a842f0a1c142827f042e08643dd43c585060a1c22490ca876b39e43bf846e85630b4c02087af05621334191439b8c7218fc336438f850e0a0c7b9875f02990dfe09481ce86f31074128844305020a1c035877d075a41341b742eb86f2085c17543798ca60a1c141828508a2171c3b1433d9ebe0cd47e5409d813a2012170c30d00510ae65b0842f0f31046e05287fe813b027440580fd0fc20b8419e811b07720d7c15c83b90bfe0e3c1cd883908b60d4c77883b48237046c1bf88390d220f1440f837910310f1622b828705060a143fa86bb01061b8c37086af1cf20d041cbc39d0a8a16fc209437f88ae096c15c8397076a391c3e180f11b7e02cc2df881f1032116c1bf43b5847a096c6e1411b88520ae411e845704b6036408d8ff487370f2c40c42b990560ae44098433076a0ee4183839b10710ed615c881308660a1c14180fd0fc20e6c41c80b1060e1ffc1ed881f0767114c17b43a19d7e0e7a1cdc0fd0fc204643fa4395872a36fa19ec813057303f41aa833d0fc21fd41a182b8872f0f14175438f903e0f14415437785020a1c79a85910f790d5612c825b10a10cf604e880a8573020c15c409d81fa027219cce6503ee42ba18fc0c90bde4242061c58d01850bae143828308a2171c8208efa852f05f480a41a7853e069c2c090fb1d9508c62c086630a563e9204ec7e1013a0a5c296823085730a0c1428457067a03ca118c839052e0274118828d102508c622c865301b20a1c14282e1085a1bcc19c87ec836708fc7d4409d88ae20cc04e82b9100a08c441582eb03650ae64198839057220120d9c23f0ca2036414382850de61c9c3db8fa90c22403204ec09d01b2207c419831f10560d54069881908ae06ca1aac09d103e20cc18f882b100a0ddc1aa881886ef0a041438589084e1ef463d435588b60a5c1a983550d2220e21aac833100a3bc439390bc863f2014118883908b20ae606c82eb0ca20a1c14283d307f508c614b868f04621fd204ec2b910660bac04e430788ba1a3c240409d8ca2) (ReplayFast.packedGroup 6 0x1a921a8c9f908e21e1c359840b13d5084e0f68125083e076e04190a8824b022c4d5808b134207b404581da80d3027c3448461024a01a46b841db84b2107c4cf823b03b507b610989ec80d307b410f806902010aee34380048427022c51289a7083e070613283c4817709644cd8a4b1b9e279a045c35506ee070407c8213071602ec20f89850fe227f44fd80d708960c2c3298fa121620a642a3854d0ef61df437986d30f7215d4721908d201a022c2988361057502ee12c841f0896070c05d8a6884270a041c58213130a27e41a889fa8427107c2258299031a1e1c3598212838303e40e0440d84b240fa0e0c40d06ee10444f8898f1496108c0e04411881a0ddc20f841108960a6420bc77d0da6274476d89848823107c0e189e7035a266a206c40d06ab112c07c837713e20d544c7440d883e112c14c818d0f0e1acc07c835906ee084c4c289eb014a27e2109c40d0816084c4cb440d84262622205c1f304190aee36482ba880f093c2d7866a86ef03e420343518ca2035c185844b083e0ddc14c877b0efa1bcc36987b918e62d8439285d700ea022c04c85831d320d42086c3d7021a43a2203c98b144a112c20f82990efa1b4c76d89d6880b07cc74e86b1080708ec772404d847e0132200c5931da50ff62cc85a90051017e02f82d287f7032410e43f788c2142c09c43f59cd613d47a343f188c219ba1f7c3ff076d0f1e4f983c713dd0f5622689b687a7108420f8b3e879f027c07480290aa604921e5c24504862a02156c24b05590f1604180a2855b1f1c15687cc876b16a428d864c8237046c17143af86a60ec402e8f3c873f097412b8aac87370fdc1964017887e005a1c7c5891f6d0e0e0f48fa886f70f2413f4379889a324480c43779d920f2425c436fa08e12cc825436d88c21a1c7aa43678842108c54043598d0e1daa1aac423042708f4109419f833e1922051c44f01450d064fc83c913e5051e1a0814714250d060a38a1d03ee27fa18fcc970ac23f3214bc201052d05461ff8c34828f05440a340cd9efa0b2c0668e068557108420f8a48815f28840f58a108023004405782d28367299c1e48a5480130aac3e18dbf1c8e390419f908d036615bc25b8cdf00110c7655783c91569006e00d800f015d0c5e5268a56837315140b940e5847a039205fc0bf0372003215cc2b905750b1e21084711cf61cda161c6591d51001e0038366816b001c05a4067800e019a083c007020d0036003800c8013001c00442bb800e1c2a15cc0070d4d0ac63588ed2855310cc147c3e5060d0a1e148836c82db0a7c1f1816c82c71ee4328908d1dc20fd40b14285853e0fb48674283834e427a11bc423150908c61188660833b14ac1e840598b0201640ce421984ba08ec36c8ed2842f3b4473d832c8427096476241c3868a07062a78fa083231c9c3bd87b704ee0c5c308833e8317096c85b86ba825b0644845411b8b02192204ec45904d208e413c87270f8619dc7238fcb066a0bfa035c439054e1e32003c2170432084c10b83b9025a0274035831f0316086400384230896070423887870d66046c40241c18316112c1a2806b042e062c10c83cd1026202c02281c3106501ae0c5821700d6070210cc06b1055085e4028237042d070e32880070316108c06b8287050a1eec1dc81c280d701ac0964217800e08f40c5842301ae0a1c14287bb04323b32035c09d05020a0c0c5828f055216fc10b806b11ee0ae447d42178316238c15c88e680d7001c11e806b055216fc141821703163e9c0f582b10572232405e895285730eec1c742b180d6259446780bd8d0e02f2035c2830316112c003865100d50aa604e868d192d0a3e380809c80d7062c21180d7050e0a1403587ba85070a0c04d883285070a0c14741c3800e092c328818b0846035c14382850de6070c3db80930bae198c2c0852b1e350a3e003824b0ca2062c21180d7050e0a1440f84490f761bcc0e183b907821b443bd87b70126202c639847120223a244094283813a0a06346876a842f001c0c5842301ae0a1c1428727051e1ca4369800703162014721809305061cbc391821705160ee414042838316001c2118285050e1c9c06b809d0e5e1c8c141876b0d0e0a3e419865108961bca141c18b000e01ac140ccc9103d08de225818a84571acc6d9412d825a20e210bc5a30876001c0c584230d0e0a3c363821f046e038c04983850706133420386810cf6148c028409d800e038404e81008427085c0c5412d900a062c0038287050a3e7c394823d025907fe21d80310cd107be75a821c83cf016c322851b20e200a20c2c5e11eaa101c0c280d51e32154c2a880470f8a00a20c2c1851f7d02f632a8fc11902093c2d283ff07fa14ec29a80bd00a208a42bf867d0aa6011a086c10d0a7614d40ecc5e30bb600a20e1c00701ae0a1c14282b8829309b42f48684825f115c041822a81bf05dc0f7870e813f15440ff408d8c06198202cc09305a5012e34381d8800f001c0c5404988c6012a005c7431a0d001e3ec80070016201407c825d089a194c40c87e1083a03640f387c70dbe1df433b8fcb066a11c2003c839000e0234005883300b20124035c1491031012603582bb00920702035c06b0772118434485350a763bd4074812509ee027c16385791b8901ae6e886870381016612883b901be01ac3438ef5025e))) (q (ReplayFast.packedGroup 6 0x27c21a81890d223a0473e853b0ab615942098d070b7e03a44e089bf042a271a03ac09f0a5a10d43488db704aa142c2f485ed00a609b4110804705fa19a40ff806307d6082c1808e851d6a077202cc0771a363b6a025c075145629144fb804b14c201644f0853307a204ba0adc42b02b5016651589f700b2278450d89b101b2194435d80830dca049202bc25903d605dc02b840280b326c4215865113ee08cc06c868d1fe6142c2f08f550a8a154c2a88a57088e0c2c35d80c70dbe0d0c3658a39069614740ef8a4e809701d45158a4507460f4c50d89e10d2609640258a630ca606740aa823b04b207ac0bb812b0806265439490070e1a0162025c04b017a26540db8a0a87a728ac0bc8a630ca61a4c12c837313c2282c0aa812f025710b403b812b1b9d0e8e03a8a2b148a26c41d18a1b07a62782117c22f149d0f4e06c869307a6298c1f7819d94164024640819d13290fbe0f58177023d0f4e05e8a0b0d7607ac0c743a380ea26c40bc823394c600944f0407580ea291209aca632062406203ac07513c101f651582b1203101d64fb8a2b00fa01d2097c0f9132901f607c81ad132901d64d8812f13c101c6216825903ee152c80c8233026a1c9c03a80711c8e1f0c03e412f945627dc12c812f07462982097c9f71456046453183d31fd604ba1e9c689002226540d4c1a91db50f3e4f989e913d6169c4fa43cd930e26244bf84a913250f2e4ea84a913bd021e0fb89e280fb416c7e58dbf010e01f42e480be878b04644f643ab9316289c04b8a0083f307e451641e593da26144f589e903ca27ca1d3c9e7053a266a1d2c0ff1331019e043806682b709640ad439f8b1607dc81543798bbe044a008cdd10a76110c04f825101b6195c13683610021008664b80210bf10dde210908c86c31a2404f81ed04ff123c13f42c38bd2014c023840684ff154c075417d8d1a05f20c7ce490805018678c85c304fe063a010c3a90aa2325c13780dd0cae15f411a836102b9004607585530042018402382c3002205720efc05b07c6190a0bec17d04da17847f98eb1040215442a981e707ce077a1b9c24f0b4a3204100817d1fbd0db608b8ff686d316ac8394361803208721acc63f0c7a34320e0c34503810d5654e840d1549086e3498732833708e408b90630436066a0f0c55b0ac237420efc64b03c2077c28a8f6282871c9c81f408d847e097422687530286064439487c30f720234864430384d20c0c7d54351a07e267a1a7c98313aa274c06f89dc85ff278c76d899685ef025c6c142c784ba40fa03dc07b15050aee12f8129210d0ae61e6846a85330d1487a410780de041a14ac54f068e1e2a149c9e3079227720e7c44b0e9e073a13fc4f91ec5084e4f783cd13f1080e4fe86bb136d076e20689da839f107c14c41c7874a08720dec689079d05361dd814c835f08e41e5418584b60e7a0c0c68d05ed05e634481848263092c0984125847606f2086c25b038d040e12583aa8133096412d8a9e80d3096412d8aa28013096412e825b1549001e1098009000e0d1c5194007813206bc003821300d204340458102821b26ac12d844b13e2292452386bb047e391c0c84073884201ca081c2bb13e101a603480988143020c7d540398d12027c01c40698426001c23489f1023201a452540998426001c4d5408b8a3a0f7423085df0d1a19f4321864b0a160bdc2a883fd040501ce11f827e8073093c0f6803907fe19ac29d804701d20602003c213035e001c140812513e1001e0458213035e001c225829313e229245238a4b047e404c0c840078116084c0d7844b13e22924155880f148e0964328823f0322085c38883fb142a07cc0a083691ee209fc39485830c06161c2c586d301f2263c4ed80d721be390c0aa852f0e3a01cc03781790132041c36080a1000e073a045c21301f2040c1ac83dd13e2263c5258ed3021a1a4c28e87c71482076c04541038426040a149c25904ba2d02081c1af13e2291c0818125949608644ed410384de027c344812502060f24247853b03fe2902109c345001105c60b8833502dd07b612780390cd9076e2d285991902190c2f18046835f03c4004412586b21a24285826f013e040c29d8407028e081c64b8dff074e0872078c3451449022e8428a0480f73b6c590400981160e2c0d781db03da01ec1e989fb13fa268412e844d1f4242c485484710ef61df43c38e470f721acc078804f001101ee0f681db024a084c03d844f13e2107c23887870d6640244f482391f5207d44dd407b8526194c10981ed024a096c22780d903b627c43f889f9083e0de423890a91f4242c44f4877b0efa13842e083571c8e1c6c1d689f301e20f24027830b00f60d3c365429383b606bc4fe421381161e9203dc41f00f6151c1098f0f0a560c8c169858101260dca109c29505260ae20edc1ed035e022c10981db083e0aee08c8a4a83b706bc0f6808b03b6084a159c2390de1084e4d589b70387107c0e141af824a06bc109844f13e227ec16389d0842706bc09281ed04260bfc52441af835e27c40d78125011611a4034c0690a8a05cc4ed41af842607b4092825b089e107c238877b1c8e03c405987870d661d3423081af0bbe0db415d89eb0a8a0b0418589e906763f0415983ee835f02cc20f84710f0e1acc4fc907b13d2107c23887870d660d442f7826d035e) (q (ReplayFast.packedGroup 6 0x54c54b417584da00b409381f5022e36d47fe86810cf607542af831280d305940fa80311632044408b8187162a01a458d4111805a049c088416583ea00c458c802d0a56156c2b3853d0a6e03ac7e882750e521bfc0b28b2d06da2d1a0b2c1f5005a14f42b3855b0a6e03ac7e8852b1cb205d40b289e082eb159c5a281d315410596122811702aa05d40b241d38ab63fcc59a855b000a12a45a140039a0e3ecc0018cf6839b2c547698b2e82d308843c7416782d2059c59841cb82ba094c11a41c58ab6159c1d441a59a0e33dc7d98003022e06920d5cd3b1b420b74698418783562a5a001c187000506f65ab8b31169e054c55341a5952e020c58a4187866636ba0a0cfe70d7502ce05985bf028a0402018c9e11456069407c81870476265406b825d0062093c01690330b0210fc29f90cd20b2297c527842900e2295c0c68a1b0b92050439387c303c501c622883bf06963bec03887c706120eb41438e74834b061c0de89b0830f00c4127802d0512298a010c68901aa093c1d480390aa60082065c0cb00bd060e72682ba80a310fc349853f0cd21654801821f0a82027c0289027005104d629f8689013e0a240ff821f0aa619fc277856a824f049c193409981322b5a06fcf97043e014a04cc33521d5014e7fe832700c61a02018c9e1141628ac09a8099006200b44ca8a1b087e14fc0298a5f0d2643bc117866880a7286c06b802d0a7e037c527818314c6194c02941838d12027c64b83a909ea07fa09ac1010133060c505803104a203e40168a2b14be286c4d88289026900c65158187006205e44fb8a6304ce00b45058995139243bc04c8a4e830f00c40c1c6db005901f60128a92806301f40e2818704163f84531826b0d12027c18f846504fe07bc0d2803103062d145aa8a87161e2e6c12c809883071a24285809f04fe00c41f48183060a41546fd83331bed07160808187830e082c16981c505aa00b20e2c04109a20df478285b91f2e006c2bb8d7c80fb282c4fb807d14bd06f64f0802513ed00463448010836f11542a786530f861c0c0e2871c80d309640f580688357045c54941a984ea3b9412e8b48817f0ee41744027864e0ca4153830f004d025604a80be80a7286c4fb80571415011e34983728063027c34481ff006214ec0298046831f063c35d40398d12084401c40d5813e1a241b080d50bda0b0a0cec25d2125039621680e4813308f404c419583ee429a029c0530f65042e1a583bf01850426084810b0e3905ee4bf80b9131103ee07d8efa801b05ec006419383f61e220c2c1fb04e905d6396840282b71a347aa414f8d762742097c9e30b8e277a095c9f90b8e27d208fc9970b8e264a08eca650b8e296a07ac98903e22602069c2cd0e4e02ae12c80aa81770464518409b878a28c203bc24b023901c6329834b1d7a3bea025c219149500b60258071005901d607f898480e303f40388a2513b627c40c589aa80e303fc03889d1053a2612038c07113ae047c4d3407182b6054c4cf402d809603f4025802d00e228bc4f289fb149226d412d8075004a29a203ac0b101fe287c4cc8dcf03e22732038c07101fe01dc4ed89f100ea26aa04cd06703ea3e0203bc62500ee269c4cf89b712fe26844d1800902aa05d203bc62500ee27b44e8898513d2096c0d589ba80ef189403b8a11004a274a03bc12f0472099403b89b903ea01a203bc26502aa051c069812b03ea194c4e740718c4a10d405880ff0a5a026c14781fd077201c451289ab140a28542548a4280e301dc4d3899f12fe26844d289a304ae01c203bc077079e261203bc09900ee262c5138a130b4e28a204cc9ff140628241858083068603d203bc265079a0f2c038c42d047205540958edb1b9e01641fc86d503d606540c9875906e2285a016c04b005a292451289db13e202644d5823b00e201d60128a4a80e3291c5128075142a07cc034c14f04e500b6016806900e228bc4f289b504b642741d24071886a1a5c07f819d00ee02ec4f689d100e2261205dc12f049e3a0429580bb1306051e012899a81770f4408c89e680ef28044e9898700e3096c84e4069805a01a451789fb105e26d45328a6900e20e92034c1890d2e03fc0ce8069028e01dc4f689d1130a06146e740778312051c132807713ae034c4c5407784ca06240a38239017609cc22c87290da60bfc03b8989039626020cec9a7133e25fc0d689a080d31a5c03441758ca604aa097c9d7023f06a44c54069831201a411281f903a501a603489ed13a215c44c2406984ca01a406989d70fd2279c03889e281a7090c0aa8dcf00b2045c4e040698312082c06c898b1306266c4c0811f0806045c0ba87271b6a39c410f8e7c805b03fc034802d13ca27ec4da81a9133100b607f8075005a269c4d989a503e604ba016c075013e14b421a80ff0d220824069824f0e6607b4016866d1d02126c2478553045215940de841307d613ec180848321b9034e50089d3137a16f42b8898680eb10d41b0807480d303fc0348a2f13ca26d4532899903ee15c203bc07704c206240e680df033a034c1a78dcf144d06765148dcf13bd01de509825b1426373c4ea4069831201d4103814701fe04bc03b8a2d13c6265c0348dce825f269c4cf897f0656268203bc45d0d2204e404f8435031201dc36185450aa6156c33481ff0b020d3c0b981e480ef) (ReplayFast.packedGroup 6 0x27ec4f9826f0cae118c06e843900d63a841dc830f01f61b4c3dc8e4301260cfc2c08e83054e0122048c9fd0846113412e808d13f614fc82c89f3079203aa025c021009627e404880c581f22612048c00713e227d40708091023a02de20b8cc88123024410d89fa81230a744e8404b81f200844c28021009602444fc8469016d02464fc80b5024e024408e89fd003e27ea048c11f020e1df43c387b90d66024421c826b02ba0ddc2958ffd004e031407b415d96960b1c58b4127847a438c0ae811d024d057687180b5047a047c093cec3020d047e1dc89fb13ea069c1e089ee823b27cc1dd89f481f7108c3be85cc80970084025828113f1012e010804b052e27e2025c0210846035c871811d020e112c0258471012603ec4fc812713a227f44fd89f30ca6050c1ae82ad0de60cbc17d411da1c608f476141078846173207dc0b513f1012e87181b08043008402540c188ca09bc32b80dd1d42030418780a70091033e76d89de818310fc0ae402184b203042ff8021019e03ec07c844b1332264c210823f07863b3207dc5ff0042096400380fb0896063407c8999131207cc03940fb81f20ee41e4806b1321033e0608259084608f4067844b1d9a047411e84230bfe008412c844b1d9a17fc1dc83c30ede29340d38a5a819f17fc060802101820634003823d0846035c12c844b01d60ee41e4806b14a6277450b8651028605540f987030362434417180cf0e3a437c0198171096e160c2978089020d030606080fb037a030407d800703523b4c1e187cf023e1acc20f81da823f17fc80d80f9023d03ee08e80fb0399047600385ff078642840d68a4281f711340a440c1818203e429f8175018241642ff8259084608f407d81b3069903ee21185ff01f60634526821903a903ee226825901d617fc1e48293080a285a07ac5ff011a296c08e83c32035030612c80c1000e03d407c898f1332266c4c180fb132503d615580e101ea02341d38a4a818303e453b80c103a6068a0eac12f2035074e211825904f21c9c39787c30e4640847698a5c818329dc06081a384b209e439387c31da6266a060ca770896096413c872f0e4617fc19680eb05622954869836f14d1012e0258103018105762d8905906a60c847414103817a008207aca49035a2792060c0c101ea070c0e940f58896096438080f90206263c4cc898301ea0132081c00701f229dc13c872905563b34762815d1c56134c0818a4082bb1c0402a868d192e001c0f7849104de195c06e821d003205740d183b901d5068e2d483b503d2068c13b83850e5e0a8c391847106ea05961a28a32818311a405b81d304b2059422580c1149a03aa060c1d502910246060809083ab0ee484f81a714c905960b2844b02920a4c2068a51020629920b2c06b0772112c0a4c25901d501ae232865701ba3a8418781d1014e01aa05bc70100aa0a04346813f0926123c248851b0a7a325c0f780b7064e061c1f3874306ea0c4c4e1404b82ca012c0a4899b2012299a0a4c149039b292c0d689e6829302d4533404b809605240e641d381f2265a0e6c0f9043229d20a4c047016a402400389831312264c11d81491301012e025821913c5070e4f181ad148d012e05a804b0386276a0dec0f91335039611e842301ca04dc18c8ec48353001c0e18a42834b0f8c118419b88420ee41dd83c1132208c44c6416581f205940bac9830432266a0b2ca7702ca012c0b3c9db0386279a025c1ad00950596211825902ca112c4f289e71da6153c156875d0f1627741dc8347034e27620b2c42304b210340d88093056229a42258fb7026e040c76685810a5629541dc8f1a82c716c48194159878633243bd87c3010a27f20abc5c716c9052e3dc8230829307c40ce412d85323b6a093c5ab208903ae21182e4816b1a4c21f86bc813310e4098407d8bda17a401e818680f310bc3288143007e402c86f40698a563a9a001ca0b00f201a458e8b3900062e040188b7f01f229fc06b865304ce3b4c3e387c3025901e600189c900622c640fa81a90e4e1f0c83589f680d301a4559800317022c740128b3880d3000c0348acf15ae01f4589406980622c6400181f503521c9c3e18069175a3b4c5a34069800607d40188b1903521c9c3e181cd03ea000c0188b1903521c9c3e1806902a63b4c564406983ea000c84d8031163206a439487270f8600b418888b716922a846df8f5f09c201a429581270f863d7c0fa809920dd01a63dc870d0dfe07d40b1819b02ce197c7e2815902ae00cc05a86bf00f1000e016800315ba044400180310379000e4e4802d006204440348b1d16722dfc559811702aa194406c826501d6049c0a4868d0ad235a41058002829300b4093811115662ce40418d6c81d70904295855b0ace14f429b86fd01d61b5a088c21d063e07140118e8f024e0c4c683868d03ad01a60fa8031005a05940938069165a2d1c201872b0d5a3ff4088868d0ac205d45d4814904da0fc43428ba30b7e17b430b8187173904460168165006201a4596811703ea3ff40938db50222056c1054069805a059409381f500d21a342b4856102ea2784136802d024e07d40188117000627dc12c8403097a1cac3568ffd064e1a140a48f0b0b7e17b40ea81871736149c30a8dab0296344a0c3c3271d4e0a9417041758ad21a3410281a480d305940348175162a)))) (q (q (ReplayFast.packedGroup 6 0x5c15f85170609031e01c807100422ddc22780c714fa108c0bf8b790496085c5b5826501061aec7d586df0772052c0ab417f849e0a2408c8b7a818f09941ab8b6b16de1074050406b82aa3d4201cc175007201ac05a80710042031c0a98107823229a2063d0350b3202d4132844f0d1a177c0c0811d000a0ee41ee85450aa200a428d8fd903d201cc08783f3083a031c1a38b8880d700e40108071020e02ec05a836700d5041e01080bb016a40d45b8806b84ca04741dc80a08073003c010807100d600e4083835308720d5c0be810f0d760ee436f8e470e4e10344c1807713c905f621084231331041e065810f03160a4a065c421083a294a01cc0390122032c081c1070206043a083c423083a2642081c293004a06ca035c0710042041c0be8103001e01aa0bec265012205f420e80a1079204645c1417d82322dca083c071004200e4083835706ce10e41a9817d07721aec36f8a2f00ee262a0bec2650141041e01c810280e300840078071020e2ac405a8ac50b5a1c9c38187c304b2108409b852b047e112c7698ec5158e0d1c3468ab91d6214745488aa90ad604a42a290871529041e007802100e211a408390350201041e007802100e2003c083802082eb003c3d24107934e041c1dc811d133e10343938e470f863b4c101411d8b321a342ef8181000a15441fe80290a36190a083c9a7016a047408383d508de1dec3c387c30d663b4c1aa41078b3202d4234868d0302001401e8551064e00a41fb87430a360a84852872f0e460c4c2398777151901c60838ab104b22b0c0ba835714de108c11e81b104f2024c394872f0f721c8c0488ac500e2047c55c417595862aec6f3841d089611bc3bd877d0f861ee47698c7b158e2b141278288820f01ac4d38107215a047412c81751532112c56582491d9905d608e89ad0b9a1df43c387b90d6631ec2068a9a820f05d429f9059007242b406589b7020e108c20e8a6c820f0bac07440cb81b6093c8198039087e14fc16a8fd70f0a3ff419481a1081e0c3c186810700be005c13882bd0be2032c1db41758a7e416401c8aaf156e0c7420e83630072153c55b4163884208da096c41d021d0476210841d157d046e1ab81008223113c07582b71509043e041820e820709945b890a3014103a612c835081670eec78a40958aa20ff2033c04f00ce038a037c24721c201bc07180330129008601089e8814f11840ad4021801e11a4080800f134227b4010900913f602cc07489fd014e27b480489fb01660ee44d0825b06ae04741e3851d020608042f2811a820727b480489fb01660d5c08e83c701d227f44d0824d1fae147422083b9047e036c13889eb1ff20ddc19f852b0b020c9c19482a1061a041c0ec819e81d327b480489fb01660d5c34683b9023a0f1c2ef8181000a14742a883fd0c8502ce11f84211e2a2682053c00713ea04748008c2313d50296346850b02f901c614f8fe50cca1ce2010c00f13da01c400389f5134227e44f8802104b6107c0b58127017227f44f580d504f627ea038c9ed00e226844fd80a5089e096c1ab898501d60ee40d3821280e311a44f6824f0a7e0a2482c8009068226844fc89f313fa036420e807116ca05ac05989f4814b26844fc89fb13e6113c11f821680d70d5c3d24021871602944fc400f804227b400780211401009e3448732801f0444010844b004e03e44c5842313ae003c514815d00d604b4512406b93ae091c2258a29145a108c2348103145e085c8108a2700261df2007c0f91316275c123844b004e28b40c6813f000e040c0078a2f042e289a013c28101f2262c23489d700aa1c045ef8493091e146c09f8a130a8a097c4e08129210e1c143698edb144a14f41938187054213540cc83e71a19004e21c86d30f722d842eb8fc5012616042958329081e058a007c43908ca09bc32b80dd1d4201ac187830d038e0744009800f014e0a9c01387390a7a167c08780e919f6154c280416388720a141c3415d878628b20abc17f07860f045b340718a7e40cc2c08070824f0f0c0ab41118042044407c898a8223108c01084690896049c0888a311da61f3439180b50d26001c5128733068a0664235415986160562088c44b145a28c476987cd0e46044404890a308dd049e2258423004228c42a78ed30f8e1f2c3e686af0e46049c0038a2514520d14185846b02b33e7c1c6833a824f00840938a2f1462092c2118ed30f8e1ee43e6872308960c541a38a23034a0ab451341278896108c5168a2f1462092c76987c70f9a1ee43918ec90cc6289c295811f14463f94088c007144a0444514411f88960d1c15c4111868a0f0c2354107882a3f5207dc7b9034903161dd8a5481830ee41e080b7834e28fa024c3b905050086024802113d1012e344804a80a70a9c0e840498042012450280f9130e06b44e9404b8752325c27a826f013e0cc429f8052809301240108111137901260108a110432274a010c0210096031402480e1000e02944fa80b713e1012607c8049130902461278162809302440818048814b0f0c4fa4049809217fc0528a4d020e1df43dc89fb18f627ca052c0910092047c08380a500fa325c7e685530ab2061c2cf87b2814b1e1c35980a513d50246024815913e90126048818d009203044f983c913d6112c12b80ea809327ec02483c918f61ee407d40498122) (q (ReplayFast.packedGroup 6 0x1ee01d807b00e2008203dc03b089e08e40528011008e01ec0ac823904b6052c059868d1fe617840b1855100e2056411c825b029602cc22781a113f611c409d878713e61acc1c181e680f701ec01d40b394ca06f40bd40118076001c008805993ea01c40b54011802e011c01d80ed0022016401089d3017a27fa02cc03b01da011c008844f047201640528a14802311a4008810080b300ec2278239014a096c023841f02960164008807b80e227aa02cc05902f227ac4ea81ad1311011e01d80b30076026c01d807b008e00ec096811902b200ec00389f50ca6113c06c81a108e23274185877b0de6391c1cc8e40808f00ec02380b3949601c44fe40478076026c01d8007008e04644fa40478076011c03dc11913e1011e01d8119083e011c01d8007004206a411c8325016627ca02cc0e913f1011e3d3803b8076268401d8007135e26ac20f80171346269c11c825908920d14762403b81f211a4080819f00b208e4023831f004600ec225807b03de09647628ecd03460ee41e0830502c9016651289d713da262c4e08155022e0162069c9df13ce152c4f1407b93e2261407589d0808f071c023807b02ce03c203dc7270f860d147698a4a808f112c01d84710efa1e1c36986b3008e059c512807b01a6262a0b3c40d02cd071e4f6898513a227f40d08126838728bc1ad8a2c838327d44fd835b13f106ce3c386b30366065416089970e0226220dec345148d06ce3c386b304b205fc0cb89cc83331dec3e180d51da628c44cd819914d103563c386b30efa06bc4f6898513fa03544fd41a993ea27b44fe854b13f1069e4f989ed13fa26ec4fd825d03ea164427341a3868a05aa0d0c34513e1034e2a7840101a63b4a0cfc017001e268a069c7c70f961abc069419984b2065e121877d0e621e1a0cac25902950646121842302950636227825b0329019e0338728830f09640c2d07b1cae3d820bfc2391e7105ee21082b281430eec05040b5885e02d202cc24700b105de12c818482d7001c521406b84be01aa096c25b0259058e24c827e82b30aac0164157884e0e3a088c25b089e04420a5c4490786089a09dc6010299021655e81f7010904b61348265167501e612b807882071b44369810321b5049e211813a822307dc1bd407b80f6073c5b4410f84ce0a52081ce470f860cf207ac653078201fa075c1cf1db5028e1328083068e028a072ce470f86038e1ca905a80f308f40bb8078814b07ac05240d5832e158a069c44902b101e60f580788187419c369877d07920e6c06140cf8a0615aa063c23b030902f67838e490819019e3698e470ca20364079810900cd02d612586d30f72405c0714085841a1c9c39787c30e46053456080851579029605c810c80f701ec5b440a1883a05341a58484812326bc1e089a880ff0364237877b1c8e09a43ae8b651f96416c1cc83370f75012612d82611425011e0038a43019e264a01dc423083e263a01cc2db1c4d009e1ff8f12802f062400b401f82fa11241c5902108de29940248996802f00e400780210076005c00f84690236009c0238107056e04640624047804e09648048047018e02d2013c44908d202f4052868d004e108411f807f07720eec1e08a17146a3c1c05c851d0dbe04343dc81e92072403203fc421021d009e1c58e2b01a9007e00b80210076096401c8449001e009c4db8091135a086c4da801f07720f044d4835712fe069c07289aa804f003c3ee8017007600e4224838b004211a405e80a50d1a26d406889a5084208fc01389ad0b5601fc1dc83c1135214741b4864303d216fc7c28fa7133a1ca406981290da6366c033835702f5009e11f842104b211241c04017807600e4010800f08d2009c050811b002d03a60e18996802f0e2c52682b70716293400b8a5114ce107478a901b047604ba00bc38b002e294c534841d01e9005e1c58a4d08d203a4211841f083a264400b8a4081d30964224812708de1e1c359840d13cd02860078021007200ec234811b004e0e2c52680a1056e0e2c52680d5825a294a050c38b149a11a41f4824f0512035434480d11b3e02e450b8a15083a0702013c2591366009c4db8127084610744bf83571359009e22489b3078601fc4da8027014101fe12c807e814326b4048c14d0f0e1acc074403b8042003c4d38265100200e4224838b08d202445178421020602841dc83bb07820664511851d01d628c48008a130076308c2df898b0cea3c746e3824b04fa019a075c51d0b56269c052868d142603ac1b4864301721b840f485bf0e260dfc4e040a184ca024451784210141040e1328091145e10840ae80a08123024402380bd142640045184091945a040c5138027012228c4512841f024d040e20e81c9024e284c06a8a3081d7269c7838a12818f112420e83bb02d602e40bd80eb142502d650b900114a9017e57080288073017c010800f007226bc038c41f038100e602f80391485017e0038039804201c401c805f1452054c05a815680bf00e40388021018e017c081814b0206058c132844f02ae08fc08883b90d761b7c72387b90ef606441188471068e2e2a0abc18b1651052e0b18153029504461328110829709945d38b9907920282081c26508d20d5c18b80a1084210745cc405f88d2024400b824f0512040a00bc24f206610fc29f83e906523e24187830d00be) (ReplayFast.packedGroup 6 0x27bc00789f3008a0dbc4fd400f8022006c4c2800113fa27b412e8017001e00ec0d840118036007c00b800f006a004405e80368023005c007801f003600d400880410042113411c90ef0a9e086404390488083005c007801f003600d4020804304322772021c267012e06c2020c01b003e00de10c8982806b099c0c4898b0a9e3b4c00884230eba1f1c08783b90da6288c6b280931d120eaa010c21913c9007e02380110002005c007801f0036266c8418a55087209640c2819714ce008452e80c11991008600b800f048a0624000835302620f5c3948f8f015e09da00fc01b00020044534899b0846007c518825913ce103439781b100121c8c0498a5d20960a2c51f811f14cd007e000801b1336005c0078a55012e28c412c81b0803703e400bc01f1342007c0108017003600d44da84210022269c04689b302da043c4d44035802200d44bf8423001226bc0878045135100d602580108037268c4d6801b136a010c79a401b935a268c00d897f20ce404c368401b8022002400d89ae804300dc00fc035003e0104010809d13d9010600f8035002227ec02089850846014429f90ef13da3f944e882130606049a028c4230042113c4f9810320cd01060088041009627ca020c02113da08e4008841d02221b6c4fc401f803e00d608c8001008e062c4f3401b8a7e0b5412886db05a640cc00d80411f2e128401a80630289012e29f82d505a63f941168ea6808f0004518403b812e261201bc001136d007e4fe8001802e000200cc68d00c100060008021033e007c00c800102a6283a00fca010003007c000803b05021c0400480191452296c4c98a1913be035c03c401f8f4a0006008803b0d1a014400480f9006e007c0258001008e26ba025c03b006e004407c80090d1a014400f80cb009626b44d085912169012e01d8037002203e4004868d00a2062400f8441089e096c02385df014e3dd4048821f03d63f5c7b8807300363a2c29580be808f054c4fa401f936a007c52d8545000900de07c80468003177c23080db0cae0d4c75083d707620c3418783af000200dc27b8da71fad011e023803b0d1a00142a2805a808f0024514403b808e00ec0258010808f11a4023810080af1aec4f940478022019401dc0570076108403889e3145a27e420687271c8e03e435d804680e300ec210805700e20d9407c804680e300ec7b087b700ae01c407c89a680e304144f6403b80ae03e44fd803b145d015e02b898b130a265c0c3899880af004406b87a5035e002403f8651011e01c451689f913c6015c50e40718ca2035c7b087b7067201c44eb408f811e026c1cf825907f6070204dc3fb14b1023e1fd8a2880ff00240be8a2f14ca279403f89fb14b60964206872f03621c8c08f8093209628f2038c9ed00e2284a03fc99914ca030c529407182aa3a6a02dc9a713ae05cc4f6405983de325a00fc9fb02e6279200cc0110096007a004c0170022002450080591422006403280f9141e268c02d80830041016e12d823f0842005c224801101e6083c36f83c107860eec3dc8a0300b6283202cc00900b1016e0d28a0680b3067c08c8020803305d4004c0110032002402c805100b6275c4d38a2f13da0904210813b0d76028c51386df01f6288a02dc0110012016400c8449047201c4210813b00fe029404780911fe6016c2a2817313e502460a989ea80b71a347f9815b0bc2058c2a88ffd00b61ecc01e408f802227444ea89dd02b6028c2048ecb13b101fe2108449071600444d089ad133e096420687291d9a1ee40d2809080e301444da89fb0d76391c393840d13c9016600480190022112402c80711462269c5178421048a04ec51380f500fe288c07287b70349021604d89a680e3016400c807080ff1084328844900fd01c60388085136e054c4fe4085813a01ee4d08219133d01c64da810713f501660048019002211a436d810080130064004801f03860e2c00c8009003e070400c8009003e00ec1ad8153136500ee11c8a65136a020c0c6401f802211a40328100801300641c581a9001202ec4d34009871606a400c8009003e00ec2a581191365007e00c838b002214fc02c840d0e4e1cbc3e18723029a007c12882d51fae0c8c1be808514a2439452a401f881a1c9c3e18e470892007c03881490322038c4d9401f9336152c4cb401981f2037400b8011071601ec32b804b04de007c3468bdf0e02325c2a8821d0032023c0e5401f81f2004403d804b035e0e2c0e081c30022012c0be81b3032a053400f8a5080f703e400b801100f63d5c050898b13ae270408b80ad145e04ec513816d033202a451140ad931643bc34980ad05ee289a050c07b01f200442248239014205f406a825901663b3406983b9078229a405b80c481ab05f4008898501aa069c054816d13dd0286008853f087e43bc34983270cd20a442c080a113e6277410c8a5481a708644f280bd8a9e0be2059c25902fa11244c1840d0e523b343dc80110336266203dc0f9071606a403d825900e2086402c407b945a262c518815d0b8e108c80d407193360644533405981a6275a023c9a113660e444d3403b94d20d6c5334011802227b40088a2500e200ea008c03b000e016400881590076096c00b8047089e01ec4f88a05149208e40a5813b014a291c5208a150d1a178478c81630aa2079c0f48083214d))) (q (q (ReplayFast.packedGroup 6 0xc03980a1022e1e22007c4390046071410e831f1fca0c9c1578eb500a60fb4017400b801e008c0e2821d063e0c9c03e8e8f0412002a007c00106ae000c007804b014a030c10c8040801f040c01d8031001e00545178087008e3bec00987c6802b003c08b803b006229dc13a81930e52010c009807e801f038c06e821901b5000e2318003019209ac07b400d801a001400080e906ae016414b803b023e02dc0a4800f011e029c028804701da3b4c2a78182801f001413a87270e521f0c00780611da601fa007c7b90da61f0c14b80b7000a3f1404c8c73001e00547698106802b035c14e815f01e200fc031400f806e0a74022400d8002003c016800d01d202ec0188a77003200ec13c87270f86005407d8ed30085005653b82790e521b4c2d58201085e04dc5b0852b012606d43a190570041003601882010032052c01d81bb00a2039c06e80470b56114404380d7014e05540188a2f085e052406281891da6153c3e380150da61ee4351802b00da02045b085d70ae60224019800c805b00b4000400f8002003c016c35701d1003e08080cb01d202dc0a48111023e09d439387c3001e1a3402680f51da603aa007c00f0059013602680a1033a01ca026c11104ea1c9c381806901c6016c06d854f057500b607a8091015a00b410c80ea801f02dc0a48111023e09d439487b900de026c04e80a100e201340ce8fc500ce01cc295800e80df02dc0a4811f005a0304034c19d0179016608d8000805b008c18f813f00b200bc016862f001500f60b1831b1d5e3ff42f4803c800f0ef4003405f8a0e001a02ec005022500d601a803080ab10a4037403f84be06da014c6910825001600284610d1e0f6c240800506f20f6c23085df07fe05441d8805d01160b12002c001007e00a40f482010d1a0a0405b80050a8a052406580d304e61c9c723870300aa02a404b80d50576041202ac6bb020500a6014868d000a3dd402f8ffa805300a41ee811c80531a347ba821f045200142cc85df005219143c2805480bf060404a405585da001a014c4ed21721544014403f87b6047201cc2b5000d00d61278697200500be1828039000d00b618080cd000d00ae37f86d30069004621c842f0f7201dc7e2840f00d1001e00380e102820042003c007015d003e1938013054a0152004c02100121a4c29f856b0a2a146c0048693003a400c2ca822300bd002601880090d2610d4240800f0041002600485570c6a0daa004c6930012007401040098d26189401685a10c4210d42ad8e81043e37240f080fd0a8a04ec090821f044218e4310858107c20f941dc8e531eb6048c01781691a0e00ac01f800914e2260c0b98a6a807f2bac5718b0909522a3a015ca8b15a22b340128ade801304f44e3400781fe2632001c0b7024e03e40a48003000e021c079807f00f204c482740078b7e052432e869b000e049c21780090056011c0208037026209d479385550e521cac295853301ca1ab40228353087201dc1dc861907ea033a015c14904c6032c2df814304e90026076813301d5000e05b81490cba1a6c09380f9029a00fc05b865d0d36049c1048009007635cc6ad8dfd1a4600ac13a80030e4e1f0c08a403f81da011c2e480c28007348c05b803f06660cd40018df91c0237d47c1855f0015001e09380070bee05361048e04829308fc12480a682871c9c3e184550ce9045608a807e826711540a141159da603d4164804a807304540998039029234ca01dc03b00a2099c023403b84ba096401d414b8ca61944021402d88b60f6c0164011944627bc4d480111319052609982d91a8104ce08a803905de0b5c69a403985e60bc401c410f82a6043a08ac1ab1b420bd416f8e22819b045406682cb026505162138388822b033408a82e7059e34d208acd2b05b6382a069c11500a2099406941139e3e3b5c27b8112828709747b540b7806202da0a0c0fd015d04ee193802080070b9c09d40018002000a018c001006104ee00083488263000483a412780023faa08fc001201d045e0008fe0822b00047e9411180023f42087c0011361043600089e0820f000458a410580022a82081c00113ed03ee0008b4681eb000459a40f3800229ea078c00116b903b60008b5881d700045b140e98002293a073c00116d903960008b9e81c7000459340dd80022dd206dc001174903560008aaa81a7000455940cb800228aa062c00111fd030e0008b7c8183000452b40bf8002286a05ec00114c502ee0008994816f000453040b38002297a057c001147102b60008b1a8153000454b40a780022c72052c0011655028e00089c881430004585409d80022b5a04dc001159d025e0008a9281230004573408f80022bb2046c0011621021e0008a7e80ff0004544407980022a1a039c001162501c60008a7280cf0004580406580022c3a031c001167901860008a7880b700045a1405180022ce2025c0011689011e0008b80808b00045ca404380022eb2020c001175500ee0008b48806f00045974035822a039a016c4350d2a1202010c0010059007e76986b102fd006e228825d0ca6035c21781431c8e1f0c82d8fcb1b7e3d7c1cc83370de5005e12d842f047a3b8c08680670e4d004612d823d0281003e29f8ffc801300045878b130b922b9a003cb5f0003002400889f5000e00044fe89ed003626144e88127068e) (ReplayFast.packedGroup 5 0x4004800d0d16002a004c021001200d44e589f9003e2832005c00d0006117433e89e3037227e2003c0050002001c07f80191b661c9c723814e800f005c0028007031627ea003c5bf000a00040108007001a1a2c6e4821f2005001e003823b0bfe001412d80d900220ee401080010ca6116401585c71b661c9c394872b1c8e042436986ad1f96416c027802700aa1a5c01a801d00ae0054112858107be002a013c02f0009005e0028001002e03fc0a98984802f096c217839f02ae3edc3028457002d003e002815313a100160008027001e1a440008027001e117400980031366267c11d80110772008421980ff12fe26744d0825902ee1c9c38180290b7e008c1ec8393000a26bc4d689b5021600d44d14029805236dc2a282bb1349009e009807a8023000407f80210026000400889a7004e00cc008c02d00620044010803713ca00944fd4037851a0002018c02d0002009c0104011805a00040108011004f0d7c0064011805a009c00889d3004a27a2008c02d0032008401790831b661c9c3948e470022015a017c983004a2612013c027005b004c4d3899f000200841af89a1043226da013c001004200b4295802f0062009c01d801904b636cc39387c3006e116477886750d3204ac012812e806f0004010802d0a5600dc017403b804200b4295802f000200cc01bc691001900ce0098673010900c60008021005a14ac23c802f800210cc7fe8480805b00b44c1802100020d7c0a38984805b008401a8b1f004200041af800f025a0f1413c87290f723f144f2821913f500ae0f98ea28047017c06381fb05a1006611e823b1305002e02f861a800b12041ef81571359000e007801300020084219830707721174347829b000a02c406882a900ba006409c800b13d627d400180b900723662005c45700921aec3708e790016275450c8a1702e600e41a5839680171aec37187070106000c011815502dd000e0058083004600ac5148003144d00ae35d86e5010603640c78125037e2faa005c9f513e600e4005402393be000c4ee401980420aa402e845d0d1e001405889a7133e26bc4d0823b02aa00e44d08259134a04e44ce8129015637847c88170802b020c4dd401381fa0002007c00d136e03f405e400d93ce27f40c58a3080170d2c1d9400781fe0002001c457000e0d2c05c8039074203ba000c021016e032c00580010006040c12c8149084e04dc13c8fb702ae14ac39485810da600341938ffd0e8602ec5b080b5217e028c08680b3012605840da8d21040203dc05f8f5902520d646d6400d8202002e08180f9021d000e074800d00b20084018800b011a023c0328149001e)) (q (ReplayFast.packedGroup 3 0x275c00989a7004227044f6808502e6020c35d85450dc600f4383806b1425000e0048003000e001412d801107720004006800b13f627e44dd8023028a0f7c4f9400b80160036004800f13c9002601080010006001400a800d0d16002200ac00101fe0064003800504b6116433a822b0f9d002601a813505120cc429f809f01bd000e002825b0006116400386750f9e1acc3e48e79207e004400083e507c20f6c1dc89df13ba0d2c01c839c800f001c00280150012278c01289f8801300540048005002200041ed801713f627444fa801b00e9005e00a811900090056003800313f2278c005c18b0009002600385bf000a) (ReplayFast.packedGroup 0 0xc008800108fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24598 : (runProg 6 (evenMask 217) (s24598,get4 s24598 0) p24598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s24598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1443,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1443,Z1443⟩,⟨(R u109 Z2315 109),(R Z6160 u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3054,(R Z7729 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u39 Z319 39),(R Z4276 u84 84),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u104 104),Z6550,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3260⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z4534 u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5385 u84 84),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2626,(R Z6754 u68 68),Z2626,Z2626⟩,Z3531⟩,⟨⟨(R u93 Z1287 93),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R Z5746 u96 96),Z2184,Z2184⟩,⟨Z2946,(R Z7207 u104 104),Z2946,Z2946⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4100 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1485 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3081,(R Z7769 u104 104),Z3081,Z3081⟩⟩,⟨⟨Z502,(R Z4360 u86 86),Z502,Z502⟩,⟨Z1750,(R Z5230 u87 87),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z4587,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1967,(R (R Z5463 u86 86) u96 96),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z6833 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3594⟩,⟨⟨Z1343,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1343,Z1343⟩,⟨Z2212,Z5854,Z2212,Z2212⟩,⟨Z2983,Z7490,Z2983,Z2983⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1505 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6396,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3098⟩,⟨⟨Z550,(R Z4416 u87 87),Z550,Z550⟩,⟨Z1811,Z5297,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩,⟨⟨Z991,Z4620,Z991,Z991⟩,⟨(R u39 Z2003 39),(R Z5558 u87 87),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2777,(R Z6863 u68 68),Z2777,Z2777⟩,Z3644⟩,⟨⟨Z1369,(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),Z1369,Z1369⟩,⟨Z2247,(R (R Z6000 u68 68) u104 104),Z2247,Z2247⟩,⟨Z3000,(R Z7539 u104 104),Z3000,Z3000⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4220,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z6504 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4478,Z671,Z671⟩,⟨Z1828,(R Z5353 u84 84),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3463⟩,⟨⟨Z1114,Z4684,Z1114,Z1114⟩,⟨Z2146,Z5699,Z2146,Z2146⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7012 u70 70) u104 104),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z3718⟩,⟨⟨Z1409,(R (R (R Z4961 u12 12) u76 76) u86 86),Z1409,Z1409⟩,⟨Z2280,(R Z6080 u70 70),Z2280,Z2280⟩,⟨Z3032,(R Z7597 u104 104),Z3032,Z3032⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4082 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R Z4985 u12 12) u76 76),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2319 109),Z6192,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,Z7734,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z414 1),(R Z4302 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z6564,(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4546 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1871,(R Z5397 u84 84),Z1871,Z1871⟩,⟨(R Z2649 u56 56),(R Z6795 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3542⟩,⟨⟨Z1307,(R (R Z4909 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2188,Z5772,Z2188,Z2188⟩,⟨Z2958,(R Z7249 u104 104),Z2958,Z2958⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4110 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1489 93),(R (R (R Z5006 u12 12) u76 76) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3085,(R Z7781 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R Z506 u76 76),(R Z4368 u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1759,Z5252,Z1759,Z1759⟩,⟨(R u113 Z2520 113),(R Z6598 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3327⟩,⟨⟨Z941,Z4595,Z941,Z941⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5497 u86 86),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2731,(R Z6841 u68 68),Z2731,Z2731⟩,Z3615⟩,⟨⟨Z1348,(R (R Z4927 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨Z2987,Z7496,Z2987,Z2987⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4184,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1509 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3102⟩,⟨⟨Z557,Z4443,Z557,Z557⟩,⟨Z1815,Z5306,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6634,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3422⟩,⟨⟨Z998,Z4656,Z998,Z998⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5580 u87 87),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2802,(R Z6874 u68 68),Z2802,Z2802⟩,Z3672⟩,⟨⟨Z1380,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1380,Z1380⟩,⟨Z2254,(R Z6012 u68 68),Z2254,Z2254⟩,⟨Z3006,(R Z7543 u104 104),Z3006,Z3006⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4234,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1569 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,Z6516,Z2435,Z2435⟩,Z3205⟩,⟨⟨(R u80 Z710 80),Z4502,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1832,(R Z5360 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3488⟩,⟨⟨(R Z1119 u24 24),Z4690,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2153,(R Z5724 u96 96),Z2153,Z2153⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7089 u71 71),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,Z3726⟩,⟨⟨Z1413,(R (R (R Z4966 u12 12) u76 76) u87 87),Z1413,Z1413⟩,⟨(R Z2291 u76 76),(R (R Z6100 u64 64) u70 70),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3038,(R Z7617 u64 64),Z3038,Z3038⟩,(R (R (R Z4061 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4086 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1471 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z6212,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3068,(R Z7741 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z455,(R (R Z4326 u86 86) u96 96),Z455,Z455⟩,⟨Z1712,(R Z5202 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z6570 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1924,(R Z5410 u84 84),Z1924,Z1924⟩,⟨(R Z2653 u56 56),(R Z6801 u68 68),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3572⟩,⟨⟨Z1317,(R (R Z4914 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2197,Z5787,Z2197,Z2197⟩,⟨Z2965,(R Z7268 u104 104),Z2965,Z2965⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4114 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1495 93),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3090,(R (R Z7807 u64 64) u104 104),Z3090,Z3090⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4380 u87 87) u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1763,(R Z5262 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R Z6608 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩,⟨⟨Z960,Z4602,Z960,Z960⟩,⟨(R u39 Z1983 39),(R Z5516 u87 87),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2751,(R (R Z6848 u68 68) u104 104),Z2751,Z2751⟩,Z3619⟩,⟨⟨Z1355,(R (R Z4932 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2236,(R (R Z5956 u68 68) u70 70),Z2236,Z2236⟩,⟨Z2991,(R Z7514 u104 104),Z2991,Z2991⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4199 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1536 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),Z6430,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z561 u76 76),Z4448,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1820,(R (R Z5327 u84 84) u87 87),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6652 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3451⟩,⟨⟨Z1005,Z4666,Z1005,Z1005⟩,⟨Z2107,Z5614,Z2107,Z2107⟩,⟨(R u120 Z2815 120),(R Z6949 u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3691⟩,⟨⟨Z1385,(R (R (R (R Z4952 u12 12) u76 76) u86 86) u87 87),Z1385,Z1385⟩,⟨(R Z2267 u12 12),(R (R Z6028 u64 64) u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3018,Z7552,Z3018,Z3018⟩,(R (R Z3898 u12 12) u76 76)⟩⟩,⟨⟨⟨Z256,Z4247,Z256,Z256⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5074 u84 84) u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6532 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3209⟩,⟨⟨(R Z747 u16 16),(R Z4516 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1836,(R Z5375 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R Z6708 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩,⟨⟨(R Z1170 u24 24),Z4704,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2159,(R Z5736 u96 96),Z2159,Z2159⟩,⟨(R u49 Z2901 49),(R Z7122 u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3737⟩,⟨⟨Z1418,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1418,Z1418⟩,⟨(R u45 Z2298 45),(R Z6134 u71 71),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R Z7629 u64 64),Z3045,Z3045⟩,(R (R (R Z4065 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4095 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1476 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3077 u64 64),Z7748,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4336 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1734,(R Z5219 u86 86),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6576,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u120 Z3307 120)⟩,⟨⟨Z895,Z4568,Z895,Z895⟩,⟨Z1940,(R Z5441 u86 86),Z1940,Z1940⟩,⟨Z2662,(R Z6811 u68 68),Z2662,Z2662⟩,Z3585⟩,⟨⟨Z1327,(R (R Z4919 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2205,Z5841,Z2205,Z2205⟩,⟨Z2976,Z7323,Z2976,Z2976⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4119 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1501 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6380,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3094,(R (R Z7816 u64 64) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z531,(R Z4402 u87 87),Z531,Z531⟩,⟨Z1789,Z5271,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R Z6616 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3355⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4614,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u39 Z1996 39),(R (R Z5537 u87 87) u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2768,(R (R Z6856 u68 68) u104 104),Z2768,Z2768⟩,Z3635⟩,⟨⟨Z1359,(R (R (R (R Z4937 u12 12) u76 76) u84 84) u86 86),Z1359,Z1359⟩,⟨Z2242,(R Z5980 u68 68),Z2242,Z2242⟩,⟨Z2996,(R Z7523 u104 104),Z2996,Z2996⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4212 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1555 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4467,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1824,(R Z5342 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3456⟩,⟨⟨(R u29 Z1051 29),Z4672,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2121 109),(R Z5658 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2868 120),(R (R Z6963 u70 70) u104 104),(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z3710⟩,⟨⟨Z1402,(R (R (R Z4956 u12 12) u76 76) u86 86),Z1402,Z1402⟩,⟨Z2273,(R Z6064 u70 70),Z2273,Z2273⟩,⟨Z3026,Z7582,Z3026,Z3026⟩,(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4252,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5110 u87 87),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2471 80),(R Z6540 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3237⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4530 u96 96),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1847,(R Z5380 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z6737 u68 68) u71 71),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩,⟨⟨(R u29 Z1266 29),Z4726,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2177,(R Z5741 u96 96),Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3756⟩,⟨⟨Z1428,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1428,Z1428⟩,⟨(R u45 Z2307 45),(R Z6148 u71 71),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3049,(R Z7704 u64 64),Z3049,Z3049⟩,(R (R Z4070 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4078 u12 12) u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R Z4981 u12 12) u76 76),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2316 109),(R Z6164 u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3055,(R Z7731 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R u39 Z320 39),(R Z4280 u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3261⟩,⟨⟨Z830,(R Z4535 u96 96),Z830,Z830⟩,⟨(R Z1868 u68 68),(R Z5387 u84 84),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2628,(R Z6755 u68 68),Z2628,Z2628⟩,Z3536⟩,⟨⟨(R u93 Z1292 93),(R (R (R Z4906 u12 12) u76 76) u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z5751 u96 96),Z2185,Z2185⟩,⟨Z2947,(R Z7214 u64 64),Z2947,Z2947⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4102 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1486 93),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6274,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3082,(R Z7770 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z503,(R Z4362 u86 86),Z503,Z503⟩,⟨Z1752,(R Z5232 u87 87),Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3323⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4588,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1971 u104 104),(R Z5464 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6838 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3595⟩,⟨⟨Z1345,(R (R Z4924 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨Z2984,(R Z7493 u104 104),Z2984,Z2984⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1506 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),(R Z6400 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3099⟩,⟨⟨Z551,Z4430,Z551,Z551⟩,⟨(R Z1812 u103 103),Z5300,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z6627 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3413⟩,⟨⟨Z992,Z4651,Z992,Z992⟩,⟨(R u39 Z2031 39),(R Z5572 u87 87),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2785 u86 86),(R (R Z6868 u64 64) u68 68),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3647⟩,⟨⟨Z1370,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1370,Z1370⟩,⟨Z2248,(R Z6004 u68 68),Z2248,Z2248⟩,⟨Z3002,(R Z7540 u104 104),Z3002,Z3002⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4226,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1566 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6508,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z694 u16 16),Z4487,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1829,(R Z5356 u84 84),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6680,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3464⟩,⟨⟨(R Z1116 u24 24),Z4686,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2150,Z5701,Z2150,Z2150⟩,⟨(R u120 Z2877 120),(R (R Z7045 u71 71) u104 104),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3719⟩,⟨⟨Z1410,(R (R (R Z4963 u12 12) u76 76) u86 86),Z1410,Z1410⟩,⟨Z2282,(R Z6082 u70 70),Z2282,Z2282⟩,⟨Z3033,(R Z7607 u104 104),Z3033,Z3033⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4083 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R Z4986 u12 12) u76 76),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2320 109),Z6200,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3062,Z7735,Z3062,Z3062⟩⟩,⟨⟨(R u1 Z415 1),(R Z4308 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),(R Z6566 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3293⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4547 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5403 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2650 u56 56),(R (R Z6798 u68 68) u104 104),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3559⟩,⟨⟨Z1309,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1309,Z1309⟩,⟨Z2189,Z5776,Z2189,Z2189⟩,⟨Z2959,(R Z7257 u104 104),Z2959,Z2959⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4111 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1490 93),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6360,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3086,(R Z7797 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z507 u76 76),(R Z4375 u87 87),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1760,Z5253,Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R Z6600 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3328⟩,⟨⟨Z953,Z4596,Z953,Z953⟩,⟨(R Z1975 u70 70),(R Z5500 u86 86),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2734,(R Z6842 u68 68),Z2734,Z2734⟩,Z3616⟩,⟨⟨Z1349,(R (R Z4928 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2232,Z5867,Z2232,Z2232⟩,⟨Z2988,Z7498,Z2988,Z2988⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4188,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1510 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6420 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3103⟩,⟨⟨Z558,Z4444,Z558,Z558⟩,⟨(R Z1817 u103 103),Z5310,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6636,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3427⟩,⟨⟨Z999,Z4662,Z999,Z999⟩,⟨(R u45 Z2084 45),(R Z5586 u87 87),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2803 39),(R (R Z6880 u64 64) u68 68),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3675⟩,⟨⟨Z1382,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1382,Z1382⟩,⟨Z2256,(R Z6016 u68 68),Z2256,Z2256⟩,⟨Z3009,(R Z7544 u104 104),Z3009,Z3009⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4242,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1591 93),(R Z5057 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2456 u64 64),Z6520,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3206⟩,⟨⟨(R Z722 u70 70),Z4506,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1833,(R (R Z5366 u84 84) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3489⟩,⟨⟨(R Z1121 u24 24),Z4700,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2156,(R Z5732 u96 96),Z2156,Z2156⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z7090 u71 71),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩,Z3729⟩,⟨⟨Z1414,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1414,Z1414⟩,⟨(R Z2292 u76 76),(R Z6107 u71 71),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3042,Z7618,Z3042,Z3042⟩,(R (R (R Z4062 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4087 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1472 29),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z6216,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3072,(R Z7742 u104 104),Z3072,Z3072⟩⟩,⟨⟨Z459,(R (R Z4328 u86 86) u96 96),Z459,Z459⟩,⟨Z1729,(R Z5203 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z6571 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4553,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1934,(R Z5411 u84 84),Z1934,Z1934⟩,⟨(R Z2654 u56 56),(R Z6803 u68 68),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3575⟩,⟨⟨Z1321,(R (R Z4915 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2198,Z5800,Z2198,Z2198⟩,⟨Z2970,(R (R Z7271 u64 64) u104 104),Z2970,Z2970⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4115 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1498 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6370 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3091,(R Z7808 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4386 u87 87),Z512,Z512⟩,⟨Z1765,(R Z5263 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6610 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨Z962,Z4603,Z962,Z962⟩,⟨(R u39 Z1984 39),(R Z5526 u87 87),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2754,(R Z6849 u68 68),Z2754,Z2754⟩,Z3620⟩,⟨⟨Z1356,(R (R Z4934 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2237,(R (R Z5960 u68 68) u71 71),Z2237,Z2237⟩,⟨Z2993,Z7516,Z2993,Z2993⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4204,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5040 u12 12) u76 76),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2395 45),Z6432,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z562 u76 76),Z4458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R (R Z5328 u84 84) u87 87),Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3452⟩,⟨⟨Z1009,Z4667,Z1009,Z1009⟩,⟨(R u109 Z2110 109),Z5633,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2818 120),(R (R Z6951 u70 70) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3704⟩,⟨⟨Z1394,(R (R (R Z4953 u12 12) u76 76) u86 86),Z1394,Z1394⟩,⟨Z2269,(R Z6036 u70 70),Z2269,Z2269⟩,⟨Z3020,(R Z7556 u64 64),Z3020,Z3020⟩,(R (R Z3899 u12 12) u76 76)⟩⟩,⟨⟨⟨Z264,Z4248,Z264,Z264⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5083 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6534,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3211⟩,⟨⟨(R Z748 u16 16),(R Z4518 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R Z5376 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6710 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩,⟨⟨(R Z1172 u24 24),Z4707,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2162,(R Z5737 u96 96),Z2162,Z2162⟩,⟨(R u49 Z2902 49),(R (R Z7127 u64 64) u71 71),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3738⟩,⟨⟨Z1420,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R Z6136 u71 71),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3046,Z7688,Z3046,Z3046⟩,(R (R (R Z4066 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4096 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1477 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z6232 u64 64),Z2329,Z2329⟩,⟨(R Z3078 u64 64),(R Z7753 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z491,(R Z4342 u86 86),Z491,Z491⟩,⟨Z1735,(R Z5220 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6580,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3313 u96 96)⟩,⟨⟨Z906,Z4580,Z906,Z906⟩,⟨Z1943,(R Z5449 u86 86),Z1943,Z1943⟩,⟨(R u120 Z2665 120),(R Z6812 u68 68),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3586⟩,⟨⟨Z1328,(R (R Z4920 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2209,Z5844,Z2209,Z2209⟩,⟨Z2978,(R Z7331 u64 64),Z2978,Z2978⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4120 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1502 29),(R (R Z5018 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6382,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3095,(R Z7829 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R Z533 u12 12),(R Z4410 u87 87),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1799,Z5292,Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R Z6620 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4616,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u39 Z1998 39),(R (R Z5541 u87 87) u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2771 120),(R (R Z6857 u68 68) u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3639⟩,⟨⟨Z1360,(R (R (R (R Z4938 u12 12) u76 76) u84 84) u87 87),Z1360,Z1360⟩,⟨Z2243,(R Z5988 u68 68),Z2243,Z2243⟩,⟨Z2997,Z7525,Z2997,Z2997⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4214,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1556 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z6448 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4468,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1825,(R Z5343 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3458⟩,⟨⟨(R u29 Z1057 29),Z4675,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z6991 u64 64) u70 70),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z3712⟩,⟨⟨Z1406,(R (R (R Z4957 u12 12) u76 76) u86 86),Z1406,Z1406⟩,⟨Z2274,(R (R Z6072 u70 70) u104 104),Z2274,Z2274⟩,⟨Z3028,(R Z7587 u64 64),Z3028,Z3028⟩,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R Z4256 u84 84) u86 86),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5133,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2474 80),Z6542,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3242⟩,⟨⟨(R u80 Z807 80),(R Z4531 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1852,(R Z5381 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z6742 u68 68) u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3506⟩,⟨⟨Z1278,Z4728,Z1278,Z1278⟩,⟨Z2178,(R Z5742 u96 96),Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R (R Z7157 u64 64) u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3758⟩,⟨⟨Z1431,(R (R (R Z4977 u12 12) u76 76) u87 87),Z1431,Z1431⟩,⟨(R u45 Z2312 45),(R Z6150 u71 71),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3050,(R Z7705 u104 104),Z3050,Z3050⟩,(R (R Z4071 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z4982 u12 12) u76 76),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2317 109),(R (R Z6168 u64 64) u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3056,(R Z7732 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z406,(R Z4288 u84 84),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5181,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6556,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5388 u84 84),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2644,(R (R Z6756 u68 68) u104 104),Z2644,Z2644⟩,Z3538⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z4907 u12 12) u76 76) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,Z5759,Z2186,Z2186⟩,⟨Z2953,(R Z7247 u64 64),Z2953,Z2953⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4103 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1487 93),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6276,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3083,(R (R Z7775 u64 64) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z504,(R Z4366 u86 86),Z504,Z504⟩,⟨Z1755,(R Z5234 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3324⟩,⟨⟨(R Z933 u84 84),Z4593,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5474 u86 86),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6839 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3613⟩,⟨⟨Z1346,(R (R Z4925 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨Z2985,Z7494,Z2985,Z2985⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,⟨(R u29 Z1507 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2381,Z6408,Z2381,Z2381⟩,Z3100⟩,⟨⟨Z555,Z4432,Z555,Z555⟩,⟨(R Z1813 u103 103),Z5301,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3417⟩,⟨⟨Z993,Z4652,Z993,Z993⟩,⟨(R u39 Z2032 39),(R Z5578 u87 87),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2787,(R Z6869 u68 68),Z2787,Z2787⟩,Z3649⟩,⟨⟨Z1375,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1375,Z1375⟩,⟨Z2250,(R Z6008 u68 68),Z2250,Z2250⟩,⟨Z3003,(R Z7541 u104 104),Z3003,Z3003⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4228,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1567 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6512,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3183⟩,⟨⟨(R Z695 u16 16),Z4490,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1830,(R Z5357 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3465⟩,⟨⟨(R Z1117 u24 24),Z4687,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2151,(R Z5711 u96 96),Z2151,Z2151⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7084 u71 71),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z3722⟩,⟨⟨Z1411,(R (R (R Z4964 u12 12) u76 76) u86 86),Z1411,Z1411⟩,⟨Z2285,(R Z6084 u70 70),Z2285,Z2285⟩,⟨Z3035,(R (R Z7611 u64 64) u104 104),Z3035,Z3035⟩,(R (R (R Z4058 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4084 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1468 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z6204 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3066,Z7739,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z434 65),(R Z4322 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5198 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6568 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4548 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1905 109),(R Z5405 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u56 56),(R Z6799 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3564⟩,⟨⟨Z1310,(R (R Z4911 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2191,Z5777,Z2191,Z2191⟩,⟨Z2962,Z7258,Z2962,Z2962⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4112 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1491 93),(R (R (R Z5009 u12 12) u76 76) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6364,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3087,(R Z7799 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4378 u87 87) u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨Z2522,(R Z6602 u104 104),Z2522,Z2522⟩,Z3333⟩,⟨⟨Z954,Z4598,Z954,Z954⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5501 u86 86),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2742,(R Z6844 u68 68),Z2742,Z2742⟩,Z3617⟩,⟨⟨Z1353,(R (R Z4930 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨Z2989,(R Z7500 u64 64),Z2989,Z2989⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4194 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1532 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6424,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3104⟩,⟨⟨(R Z559 u76 76),Z4446,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1818,(R (R Z5314 u84 84) u86 86),Z1818,Z1818⟩,⟨(R u113 Z2554 113),Z6644,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3428⟩,⟨⟨Z1003,Z4663,Z1003,Z1003⟩,⟨(R u45 Z2089 45),Z5595,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u39 Z2804 39),(R (R Z6882 u64 64) u68 68),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3680⟩,⟨⟨Z1383,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1383,Z1383⟩,⟨Z2259,(R Z6020 u68 68),Z2259,Z2259⟩,⟨Z3011,(R (R Z7545 u64 64) u104 104),Z3011,Z3011⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4244,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1592 93),Z5066,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),Z6528,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3207⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨Z1834,(R (R Z5368 u84 84) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6700 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3493⟩,⟨⟨Z1167,Z4702,Z1167,Z1167⟩,⟨Z2157,(R Z5733 u96 96),Z2157,Z2157⟩,⟨Z2893,(R (R Z7094 u64 64) u71 71),Z2893,Z2893⟩,Z3733⟩,⟨⟨Z1415,(R (R (R (R Z4968 u12 12) u76 76) u87 87) u96 96),Z1415,Z1415⟩,⟨(R Z2293 u76 76),(R Z6116 u71 71),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3043,(R Z7622 u64 64),Z3043,Z3043⟩,(R (R (R Z4063 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4088 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1473 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6220,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3074 u64 64),(R Z7746 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z466,(R Z4330 u86 86),Z466,Z466⟩,⟨Z1730,(R Z5216 u86 86),Z1730,Z1730⟩,⟨(R u113 Z2509 113),(R Z6572 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3302⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨Z1936,(R (R Z5426 u86 86) u87 87),Z1936,Z1936⟩,⟨(R u120 Z2659 120),(R (R Z6805 u64 64) u68 68),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3581⟩,⟨⟨Z1322,(R (R Z4916 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2199,Z5810,Z2199,Z2199⟩,⟨Z2973,(R Z7291 u64 64),Z2973,Z2973⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4116 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1499 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z6372 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3092,(R Z7810 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z525,(R Z4398 u87 87),Z525,Z525⟩,⟨(R u39 Z1770 39),(R Z5265 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2526 49),(R Z6612 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨Z982,Z4604,Z982,Z982⟩,⟨(R u39 Z1987 39),(R Z5527 u87 87),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2762 120),(R Z6850 u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3632⟩,⟨⟨Z1357,(R (R Z4935 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2238,(R Z5968 u68 68),Z2238,Z2238⟩,⟨Z2994,(R Z7521 u64 64),Z2994,Z2994⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4210 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1553,(R (R Z5041 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6436,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z563 u76 76),Z4460,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1822,(R (R Z5330 u84 84) u87 87),Z1822,Z1822⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3454⟩,⟨⟨(R u29 Z1044 29),Z4668,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),Z5644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2839 u87 87) u103 103),(R Z6961 u70 70),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,Z3706⟩,⟨⟨Z1395,(R (R (R Z4954 u12 12) u76 76) u86 86),Z1395,Z1395⟩,⟨Z2270,(R Z6052 u70 70),Z2270,Z2270⟩,⟨Z3021,Z7557,Z3021,Z3021⟩,Z3946⟩⟩,⟨⟨⟨Z265,Z4250,Z265,Z265⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5099 u86 86),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6536,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z750,(R Z4520 u96 96),Z750,Z750⟩,⟨Z1838,(R Z5377 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3500⟩,⟨⟨Z1254,Z4722,Z1254,Z1254⟩,⟨Z2171,(R Z5738 u96 96),Z2171,Z2171⟩,⟨(R u49 Z2907 49),(R (R Z7145 u71 71) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3739⟩,⟨⟨Z1424,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R (R Z6138 u71 71) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3047,(R Z7696 u64 64),Z3047,Z3047⟩,(R (R (R Z4067 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4098 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1483 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6240,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3079,(R Z7758 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z492,(R Z4346 u86 86),Z492,Z492⟩,⟨Z1736,(R Z5221 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6582,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩,⟨⟨Z907,Z4583,Z907,Z907⟩,⟨Z1945,(R (R Z5459 u86 86) u96 96),Z1945,Z1945⟩,⟨(R u120 Z2671 120),(R Z6813 u68 68),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3589⟩,⟨⟨Z1330,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1330,Z1330⟩,⟨Z2210,Z5845,Z2210,Z2210⟩,⟨Z2979,(R Z7352 u64 64),Z2979,Z2979⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1503 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6384,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3096,Z7844,Z3096,Z3096⟩⟩,⟨⟨(R Z534 u12 12),(R Z4414 u87 87),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1800,Z5295,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z6624 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R Z986 u84 84),Z4618,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1999 39),(R Z5554 u87 87),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2772 120),(R (R Z6858 u68 68) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3641⟩,⟨⟨Z1362,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1362,Z1362⟩,⟨Z2244,(R Z5992 u68 68),Z2244,Z2244⟩,⟨Z2998,(R Z7531 u104 104),Z2998,Z2998⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4216,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1557 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1826,(R Z5347 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z6672 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3460⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z4682,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2140,Z5675,Z2140,Z2140⟩,⟨(R u120 Z2871 120),(R Z6995 u70 70),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z3715⟩,⟨⟨Z1407,(R (R (R Z4959 u12 12) u76 76) u86 86),Z1407,Z1407⟩,⟨Z2276,(R Z6074 u70 70),Z2276,Z2276⟩,⟨Z3030,Z7588,Z3030,Z3030⟩,(R (R Z4053 u12 12) u76 76)⟩⟩,⟨⟨⟨Z317,(R Z4266 u84 84),Z317,Z317⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5142 u96 96),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2477 80),Z6544,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3258⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4532 u96 96),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1865 u104 104),(R Z5383 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2616 113),(R (R Z6743 u68 68) u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3527⟩,⟨⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z5744 u96 96),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3759⟩,⟨⟨(R Z1437 u12 12),(R (R (R Z4978 u12 12) u76 76) u87 87),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2313 109),(R Z6154 u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R (R Z7711 u64 64) u104 104),Z3051,Z3051⟩,(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R Z4984 u12 12) u76 76),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3060,(R Z7733 u104 104),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z408 1),(R Z4292 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6560,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3291⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4544 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5389 u84 84),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2648,(R Z6793 u68 68),Z2648,Z2648⟩,Z3540⟩,⟨⟨Z1304,(R (R Z4908 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2187,Z5760,Z2187,Z2187⟩,⟨Z2957,Z7248,Z2957,Z2957⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4104 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1488 93),(R (R (R Z5005 u12 12) u76 76) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z6292 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3084,Z7776,Z3084,Z3084⟩⟩,⟨⟨Z505,(R Z4367 u86 86),Z505,Z505⟩,⟨Z1756,Z5242,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3325⟩,⟨⟨(R Z934 u86 86),Z4594,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5494 u86 86),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6840 u68 68) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3614⟩,⟨⟨Z1347,(R (R (R Z4926 u12 12) u76 76) u96 96),Z1347,Z1347⟩,⟨Z2225,Z5860,Z2225,Z2225⟩,⟨Z2986,Z7495,Z2986,Z2986⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4180,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1508 29),(R (R Z5026 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,Z3101⟩,⟨⟨Z556,Z4442,Z556,Z556⟩,⟨(R Z1814 u103 103),Z5302,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3420⟩,⟨⟨Z997,Z4655,Z997,Z997⟩,⟨(R u39 Z2035 39),(R Z5579 u87 87),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2801 39),(R (R Z6873 u64 64) u68 68),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3651⟩,⟨⟨Z1378,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1378,Z1378⟩,⟨Z2253,(R Z6010 u68 68),Z2253,Z2253⟩,⟨Z3005,(R Z7542 u104 104),Z3005,Z3005⟩,Z3882⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4232,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1568 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2433 u103 103),Z6514,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3195⟩,⟨⟨Z696,Z4491,Z696,Z696⟩,⟨Z1831,(R Z5358 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3467⟩,⟨⟨(R Z1118 u24 24),Z4688,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2152,(R Z5714 u96 96),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7087 u71 71) u104 104),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z3724⟩,⟨⟨Z1412,(R (R (R Z4965 u12 12) u76 76) u86 86),Z1412,Z1412⟩,⟨(R Z2290 u76 76),(R Z6092 u70 70),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3037,Z7612,Z3037,Z3037⟩,(R (R (R Z4059 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4085 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1470 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6208,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3067,(R Z7740 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z446 65),(R Z4324 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5201 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6569 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3296⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1906 109),(R Z5409 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,(R Z6800 u68 68),Z2652,Z2652⟩,Z3566⟩,⟨⟨Z1316,(R (R Z4912 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2193,Z5786,Z2193,Z2193⟩,⟨Z2964,(R Z7265 u104 104),Z2964,Z2964⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4113 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1492 93),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6366,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3088,(R (R Z7802 u64 64) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4379 u87 87) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1762,(R Z5261 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z6604 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨Z959,Z4599,Z959,Z959⟩,⟨(R u39 Z1980 39),(R Z5502 u86 86),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2743,(R (R Z6847 u64 64) u68 68),Z2743,Z2743⟩,Z3618⟩,⟨⟨Z1354,(R (R Z4931 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2235,Z5938,Z2235,Z2235⟩,⟨Z2990,Z7513,Z2990,Z2990⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4198 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1533 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3105⟩,⟨⟨(R Z560 u76 76),Z4447,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1819,(R (R Z5322 u84 84) u86 86),Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z6648,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3430⟩,⟨⟨Z1004,Z4664,Z1004,Z1004⟩,⟨(R u45 Z2090 45),(R Z5603 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2807 39),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3684⟩,⟨⟨Z1384,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1384,Z1384⟩,⟨(R Z2266 u12 12),(R Z6024 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3012,Z7546,Z3012,Z3012⟩,Z3886⟩⟩,⟨⟨⟨Z255,Z4246,Z255,Z255⟩,⟨(R u93 Z1595 93),Z5067,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6530 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3208⟩,⟨⟨(R Z745 u16 16),(R Z4515 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1835,(R Z5373 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R Z6706 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨(R Z1169 u24 24),Z4703,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2158,(R Z5735 u96 96),Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z7106 u64 64) u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3735⟩,⟨⟨Z1417,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1417,Z1417⟩,⟨(R u45 Z2297 45),(R Z6132 u71 71),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R Z7626 u64 64),Z3044,Z3044⟩,(R (R (R Z4064 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4094 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1475 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3075 u64 64),(R (R Z7747 u64 64) u104 104),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z478,(R Z4332 u86 86),Z478,Z478⟩,⟨Z1733,(R Z5217 u86 86),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6574,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u120 Z3304 120)⟩,⟨⟨Z894,Z4564,Z894,Z894⟩,⟨Z1937,(R (R Z5429 u86 86) u87 87),Z1937,Z1937⟩,⟨(R u120 Z2660 120),(R Z6807 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3582⟩,⟨⟨Z1323,(R (R Z4918 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2203,Z5815,Z2203,Z2203⟩,⟨Z2975,(R Z7312 u104 104),Z2975,Z2975⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4118 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1500,(R (R Z5015 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6376,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3093,(R (R Z7814 u64 64) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z530,(R Z4401 u87 87),Z530,Z530⟩,⟨(R u39 Z1784 39),(R Z5267 u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2527 49),(R Z6614 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4612,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u39 Z1993 39),(R Z5531 u87 87),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2763 120),(R (R Z6855 u64 64) u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3633⟩,⟨⟨Z1358,(R (R Z4936 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2241,(R Z5976 u68 68),Z2241,Z2241⟩,⟨Z2995,Z7522,Z2995,Z2995⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4211 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1554 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6440,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4462,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1823,(R (R Z5335 u84 84) u87 87),Z1823,Z1823⟩,⟨Z2575,Z6660,Z2575,Z2575⟩,Z3455⟩,⟨⟨(R u29 Z1050 29),Z4671,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2116 109),Z5645,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2867 120),(R Z6962 u70 70),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3708⟩,⟨⟨Z1396,(R (R (R (R Z4955 u12 12) u76 76) u86 86) u96 96),Z1396,Z1396⟩,⟨Z2271,(R Z6060 u70 70),Z2271,Z2271⟩,⟨Z3023,(R Z7563 u64 64),Z3023,Z3023⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4251,Z267,Z267⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5100 u86 86),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2468 80),(R Z6538 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z776 u71 71),(R Z4527 u96 96),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1846,(R Z5379 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R (R Z6734 u68 68) u71 71),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3503⟩,⟨⟨(R u29 Z1255 29),Z4724,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R Z5740 u96 96),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R (R Z7147 u71 71) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3741⟩,⟨⟨Z1426,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1426,Z1426⟩,⟨(R u45 Z2302 45),(R (R Z6140 u71 71) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3048,Z7698,Z3048,Z3048⟩,(R (R (R Z4068 u12 12) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4099 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1484 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6264 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,(R Z7767 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z495,(R Z4350 u86 86),Z495,Z495⟩,⟨Z1749,(R Z5226 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z4584,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1956,(R (R Z5462 u86 86) u96 96),Z1956,Z1956⟩,⟨(R Z2678 u84 84),(R (R Z6817 u64 64) u68 68),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3591⟩,⟨⟨Z1336,(R (R (R Z4922 u12 12) u76 76) u86 86),Z1336,Z1336⟩,⟨Z2211,Z5846,Z2211,Z2211⟩,⟨Z2982,(R Z7382 u64 64),Z2982,Z2982⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4148 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1504 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6388,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3097,(R Z7848 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z536 u12 12),(R Z4415 u87 87),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1801,Z5296,Z1801,Z1801⟩,⟨(R u49 Z2531 49),(R (R Z6625 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩,⟨⟨(R Z988 u87 87),Z4619,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z2001 39),(R Z5557 u87 87),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2774 120),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3642⟩,⟨⟨Z1368,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1368,Z1368⟩,⟨Z2245,(R Z5996 u68 68),Z2245,Z2245⟩,⟨Z2999,Z7533,Z2999,Z2999⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1564 29),(R (R Z5048 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z6500,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4474,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1827,(R Z5351 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩,⟨⟨Z1105,Z4683,Z1105,Z1105⟩,⟨Z2145,Z5693,Z2145,Z2145⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7003 u70 70),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z3716⟩,⟨⟨Z1408,(R (R (R Z4960 u12 12) u76 76) u86 86),Z1408,Z1408⟩,⟨Z2279,(R Z6076 u70 70),Z2279,Z2279⟩,⟨Z3031,(R Z7589 u104 104),Z3031,Z3031⟩,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4274 u84 84),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1659,(R Z5143 u96 96),Z1659,Z1659⟩,⟨(R u80 Z2480 80),Z6548,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4533 u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5384 u84 84),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2617 113),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3528⟩,⟨⟨(R u93 Z1286 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z5745 u96 96),Z2183,Z2183⟩,⟨Z2942,(R Z7165 u71 71),Z2942,Z2942⟩,Z3760⟩,⟨⟨(R Z1438 u12 12),(R (R Z4979 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2314 109),(R Z6156 u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3052,(R Z7717 u64 64),Z3052,Z3052⟩,(R (R Z4075 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24598 ok24598)
