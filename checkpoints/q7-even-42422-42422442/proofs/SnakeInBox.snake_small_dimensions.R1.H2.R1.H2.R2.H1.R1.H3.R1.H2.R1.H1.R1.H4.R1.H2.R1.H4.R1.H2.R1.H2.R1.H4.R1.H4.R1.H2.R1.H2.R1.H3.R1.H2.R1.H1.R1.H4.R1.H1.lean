import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s29585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 1098981675319574692) (lf 100067101294636) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761883) (lf 1117004865827618892) (lf 761883) (lf 761883)) (node (lf 9224480056519836713138) (lf 1098969576328445974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 13087703092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 2039929) (lf 891820490170613828) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113556504708) (lf 107214598307894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 8855337967672552390696) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 1130517868833275972) (lf 136904835915977) (lf 136904835915977)) (lf 141304291885296)) (node (node (lf 95119232770189) (lf 14362001424) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 918833286473154612) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574767) (lf 140750642249736) (lf 69826572574767) (lf 69826572574767)) (lf 3211577))) (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161190) (lf 11677581358) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1126021967398977738) (lf 1117009263874277460) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 139104933028053) (lf 1107994367903711254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11678113930) (lf 14227767363) (lf 11678113930) (lf 11678113930)) (node (lf 581699) (lf 131955623329876) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 16845766678) (lf 16443613413) (lf 16443613413)) (node (lf 141303956283625) (lf 1044942872669356088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322024707362447522) (lf 1135019269370642508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710789) (lf 8855392010868080934952) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1130534362313244752) (lf 7449976939) (lf 7449976939)) (lf 3211529)) (node (node (lf 11142328850567594852390) (lf 918833285130780688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16107839692) (lf 1080963973643878454) (lf 16107839692) (lf 16107839692)) (node (lf 9372026984762366017710) (lf 747675606019391502) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 1007677) (lf 136351522422836) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 16845766664) (lf 6510338127) (lf 6510338127)) (node (lf 66528440377431) (lf 1044925280483213348) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1252030384766599174) (lf 17046683715) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8412670172896167502018) (lf 138555109113976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631)) (node (lf 14020088513050675216444) (lf 7674737355146901635140) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10920940896786378424328) (lf 1080980466318344259) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 130306155323589) (lf 819749696624312364) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 1130538762373087342) (lf 62129722466349) (lf 62129722466349)) (lf 3326229)) (node (node (lf 8781505959783715651726) (lf 109957605818384) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443416787) (lf 1080976068271767616) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107185) (lf 140749300678670) (lf 132507192107185) (lf 132507192107185)) (lf 3539279))) (node (node (node (lf 40133315338247) (lf 10939531280) (lf 40133315338247) (lf 40133315338247)) (node (lf 2056363) (lf 639040) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 137998104985612) (lf 827427) (lf 827427)) (node (lf 136905775440087) (lf 891803990382542886) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29140078370853) (lf 918841537910636588) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 7896026211044618059816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 138005219508342) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304358953151) (lf 1153052360450097232) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11745468587) (lf 1117024657037197379) (lf 11745468587) (lf 11745468587)) (node (lf 61028197556239) (lf 918829987938271278) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091565) (lf 891803990382395400) (lf 139104396091565) (lf 139104396091565)) (lf 3457321)) (node (node (lf 16308936883) (lf 1117024657037197328) (lf 16308936883) (lf 16308936883)) (node (lf 16577650887) (lf 1144050653250650176) (lf 16577650887) (lf 16577650887)) (node (lf 141303419117745) (lf 114354578456596) (lf 141303419117745) (lf 141303419117745)) (lf 3408225)))) (node (node (node (node (lf 286727) (lf 3162479) (lf 286727) (lf 286727)) (node (lf 65424767508519) (lf 11543363628) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 9298113888429124780108) (lf 680011) (lf 680011)) (node (lf 68727329415221) (lf 114361021104150) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13758472331) (lf 524323) (lf 13758472331) (lf 13758472331)) (node (lf 8523341871) (lf 136353133035596) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 16845766676) (lf 7315726437) (lf 7315726437)) (node (lf 66528306077753) (lf 1044943977013116998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811084653856798556166) (lf 963880284506996808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 7822338313941447966760) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 1130537660042870852) (lf 132506789388457) (lf 132506789388457)) (lf 3187075)) (node (node (lf 103915728511117) (lf 16912449552) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 1116991671688233012) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 140751447654408) (lf 69826438094895) (lf 69826438094895)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558569) (lf 131953073193006) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 1144046255204073568) (lf 8389402717) (lf 8389402717)) (node (lf 139104664461525) (lf 1108015258624950294) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361898505) (lf 1335392) (lf 44531361898505) (lf 44531361898505)) (node (lf 1630403) (lf 14362083414) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138002668584982) (lf 16443547813) (lf 16443547813)) (node (lf 1153058410315284712) (lf 1044943972181000248) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1384489) (lf 117653516173379) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 1080956277062631464) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059)) (lf 3195149)) (node (node (lf 97318524510375) (lf 100062001020944) (lf 97318524510375) (lf 97318524510375)) (node (lf 7718215763) (lf 1080963973644025910) (lf 7718215763) (lf 7718215763)) (node (lf 1144045712696983726) (lf 936826793187524622) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 1007679) (lf 109963377180726) (lf 1007679) (lf 1007679)) (node (lf 8523604047) (lf 138002668584968) (lf 8523604047) (lf 8523604047)) (node (lf 66528440148023) (lf 8560226089090658467876) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1548429) (lf 900827139132686376) (lf 1548429) (lf 1548429)) (node (lf 8412670172895966150788) (lf 774711499179786280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513900345131228) (lf 8560226106682844512324) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104984289445) (lf 1144030866671910996) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793800333) (lf 918828888426643500) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 140754334695542) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293463)) (node (node (lf 132503030849709) (lf 954875276826345488) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 116553870327872) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363537) (lf 1153030365788028942) (lf 141303419363537) (lf 141303419363537)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 139646432993296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8389140541) (lf 16107044928) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1130531059214909452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310421687) (lf 1153035864956862502) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414891845003001860) (lf 1116999921515298860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 9297978760649094119464) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 138002668585016) (lf 66528037642281) (lf 66528037642281)) (node (lf 9445881521099734106334) (lf 1153055660595642472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8633859947400709554314) (lf 1135043458626453624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100948774286038799349235726) (lf 7379517383576880857140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 107763951239176) (lf 139104127393965) (lf 139104127393965)) (lf 3457325)) (node (node (lf 1482805) (lf 100066832859176) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 8855355999663247949896) (lf 16711868629) (lf 16711868629)) (node (lf 9445818464107209818288) (lf 1108015258624950292) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407855638) (lf 131952938975276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1144026463994642508) (lf 1810635) (lf 1810635)) (node (lf 68727329169461) (lf 134148203675670) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891447050372) (lf 13422362691) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 139650796011694) (lf 14362001486) (lf 139650796011694) (lf 139650796011694)) (node (lf 7852630117) (lf 138002668584980) (lf 7852630117) (lf 7852630117)) (node (lf 1693419988264484920) (lf 140753059053672) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 96218610196615) (lf 1144024269602144328) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638077641) (lf 9150503887250951602216) (lf 15638077641) (lf 15638077641)) (node (lf 132506789159081) (lf 1130531063107223622) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 8707709976289488486564) (lf 918826688060915728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 100062001102902) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735787) (lf 140753863868424) (lf 140203907735787) (lf 140203907735787)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 66524816023605) (lf 100067638165556) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832804045) (lf 138001997414427) (lf 14832804045) (lf 14832804045)) (node (lf 9298276040563618513108) (lf 7674593222366639472676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1225023080250834952) (lf 16107044931) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412161093) (lf 139652339056726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 138005084798998) (lf 7449944167) (lf 7449944167)) (node (lf 1007731) (lf 140751447654456) (lf 1007731) (lf 1007731))) (node (node (lf 31338833174537) (lf 131954482479182) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 9298239969427482083368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613)) (lf 3375377)) (node (node (lf 131403519221927) (lf 5235015696) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 954873077803057216) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 7674584203072756809742) (lf 62129856913489) (lf 62129856913489)) (lf 3342663))) (node (node (node (lf 2617434119) (lf 548880) (lf 2617434119) (lf 2617434119)) (node (lf 1548467) (lf 117659958689846) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 138005084798984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975031351) (lf 9076734923155465437220) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 954870334661230632) (lf 303139) (lf 303139)) (node (lf 98530627489893313900199942) (lf 9371720700947792756776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 16845766712) (lf 16040911015) (lf 16040911015)) (node (lf 9335178535360133824700) (lf 1153055658179723332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127554691580068) (lf 131952334995552) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707800064226900869260) (lf 1144008871808598060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 747687700647411720) (lf 132507057873101) (lf 132507057873101)) (lf 3309861)) (node (node (lf 131953275027628) (lf 1135019264605519888) (lf 131953275027628) (lf 131953275027628)) (node (lf 65427317907479) (lf 139646433083456) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507057856721) (lf 1153051256509267982) (lf 132507057856721) (lf 132507057856721)) (lf 3424599))) (node (node (node (lf 1138699) (lf 11543273516) (lf 1138699) (lf 1138699)) (node (lf 12685058221) (lf 13422411848) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 140754333827084) (lf 1876163) (lf 1876163)) (node (lf 140204310192311) (lf 107763951239224) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517145063557) (lf 1144009973803499566) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 92365419708456) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 138005084799032) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9408965512754617893054) (lf 1153056760375722092) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11068316684945203691532) (lf 11677319184) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750412365) (lf 954862082686713908) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368015970476) (lf 17181310984) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457327)) (node (node (lf 64324987297813) (lf 117659019165736) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040023) (lf 963880277863219272) (lf 2040023) (lf 2040023)) (node (lf 7986913395) (lf 96768163627030) (lf 7986913395) (lf 7986913395)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 1107989974220161190) (lf 98967723868206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056415) (lf 1144031961552699470) (lf 2056415) (lf 2056415)) (node (lf 139104664576213) (lf 1044943972181000214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81605370723237347941498886) (lf 13691805772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 175926223028284) (lf 16912449614) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 138005084798996) (lf 15906709733) (lf 15906709733)) (node (lf 16712130805) (lf 140753864360052) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875364007) (lf 112156629106755) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 1080956277062484008) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1130538759688732742) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3482023)) (node (node (lf 61026049810471) (lf 810743593928343568) (lf 61026049810471) (lf 61026049810471)) (node (lf 101553901283135817486237712) (lf 9150485880549023481910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735727) (lf 1153035863212032012) (lf 140203907735727) (lf 140203907735727)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 11511308769138242404392) (lf 116560312827956) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810637) (lf 137998238859272) (lf 1810637) (lf 1810637)) (node (lf 9298262528114529304756) (lf 936845490522816548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801122309) (lf 16912769148) (lf 46732801122309) (lf 46732801122309)) (node (lf 97926681079912863791333380) (lf 17046683744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 137999849816102) (lf 7986864231) (lf 7986864231)) (node (lf 2056427) (lf 1108015258624950328) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999397) (lf 963886874261880899) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 9372080988917983051816) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 1108015258960576620) (lf 62129722662989) (lf 62129722662989)) (lf 3178773)) (node (node (lf 131403384938639) (lf 138546787123216) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 1144024264971190336) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 7674593210272011567118) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 112163272884240) (lf 13355835527) (lf 13355835527)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 193520556802128) (lf 137998104690700) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775538359) (lf 1153055656032239652) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368227) (lf 1116999921246863400) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 7822230227550390878248) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 138004279984232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544365527102) (lf 9076861042636729712710) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3154485291) (lf 138546787385411) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 819750796135940142) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 1044925280483049480) (lf 139104396091621) (lf 139104396091621)) (lf 3227943)) (node (node (lf 3691421747) (lf 138546787237904) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 131948912312384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 132507057660081) (lf 936838887815544852) (lf 132507057660081) (lf 132507057660081)) (lf 3440987))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 16980091053) (lf 136352864600136) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1130511268139532302) (lf 1892547) (lf 1892547)) (node (lf 9372063017957968232630) (lf 129754184122424) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6641602578041397330052) (lf 1116991674574110772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 900812289685913640) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 17181925432) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 141304224751857)) (node (node (lf 11068532865973856010252) (lf 13422362640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62127843434569) (lf 7896107282434980642868) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 127550328602632) (lf 69826572574827) (lf 69826572574827)) (lf 3424565)) (node (node (lf 103366241173668) (lf 138549740404776) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040009) (lf 954875276826361932) (lf 2040009) (lf 2040009)) (node (lf 16443662515) (lf 936839987327189014) (lf 16443662515) (lf 16443662515)) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 134153036538020) (lf 11543248940) (lf 134153036538020) (lf 134153036538020)) (node (lf 778315) (lf 1135019264605536332) (lf 778315) (lf 778315)) (node (lf 2007157) (lf 1107976775717404694) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017446539126980612) (lf 12215148598) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523358271) (lf 117661435084876) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130534357884059662) (lf 1990851) (lf 1990851)) (node (lf 66528440393833) (lf 1044942877501489220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368103) (lf 1116992774085738550) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9150485872852442087464) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 1130531062973005892) (lf 136904835915945) (lf 136904835915945)) (lf 141304291852528)) (node (node (lf 103915728511141) (lf 786448) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 98962489589812) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 936857579513495560) (lf 62129856700463) (lf 62129856700463)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 35737953558581) (lf 116559910174766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1135023662652194900) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 140750776483862) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11678113926) (lf 14228676692) (lf 11678113926) (lf 11678113926)) (node (lf 614467) (lf 136353669906516) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 16844783638) (lf 15906676933) (lf 15906676933)) (node (lf 17249018101) (lf 1098986069003108408) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486285992611741450374) (lf 1144026463994478659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 9298113868637915480104) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 1130537660848177232) (lf 7449960523) (lf 7449960523)) (lf 3260681)) (node (node (lf 11142328842320922066958) (lf 98961281417232) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16107839688) (lf 8855401025763917086774) (lf 16107839688) (lf 16107839688)) (node (lf 1080995317913796782) (lf 78069083848718) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3293509))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 16844783624) (lf 8523620447) (lf 8523620447)) (node (lf 66528440377399) (lf 140748494667812) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1252047976952643590) (lf 17047249022) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 7822338331541218279556) (lf 139654620758136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663)) (node (lf 14020088513050138345532) (lf 8560181070686570725444) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 97318121824421) (lf 1117009263874179139) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 900814488306450476) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 140754334629998) (lf 68726792429645) (lf 68726792429645)) (lf 3162391)) (node (node (lf 8781505959783715618958) (lf 1080973869248479248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804037) (lf 1117004865827602496) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363561) (lf 936826793187803150) (lf 141303419363561) (lf 141303419363561)) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 131952334995472) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126004373065187498) (lf 14227767360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843843) (lf 1130511268005314572) (lf 843843) (lf 843843)) (node (lf 136905775440055) (lf 1044926379994841126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 55528894341157) (lf 94568939372588) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 819747497601056808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 17181925552) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358887647) (lf 1153055658985029712) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15772000427) (lf 1117024662070427760) (lf 15772000427) (lf 15772000427)) (node (lf 61029271330887) (lf 1080959575597514798) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057627309) (lf 1044926379994693640) (lf 132507057627309) (lf 132507057627309)) (lf 3522857)) (node (node (lf 12282388627) (lf 94569274638376) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068487) (lf 1144052852273938496) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014928) (lf 134148203675668) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3440993)))) (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 65424767508503) (lf 116559775957036) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 963882476886474828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727597867093) (lf 17181310998) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11610988677) (lf 1335360) (lf 11610988677) (lf 11610988677)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 16844783636) (lf 7852597349) (lf 7852597349)) (node (lf 1693419988264583272) (lf 140750777352262) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88859811120682653817520134) (lf 1080973874818842696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 7896125290236420390952) (lf 14027399365) (lf 14027399365)) (node (lf 128108474212521) (lf 1130538759554515012) (lf 128108474212521) (lf 128108474212521)) (lf 3195139)) (node (node (lf 130304007577741) (lf 17046683664) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 1135006070466150452) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834670) (lf 140753058463752) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 66524816023607) (lf 136351119769646) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 1135043453861691488) (lf 6241820749) (lf 6241820749)) (node (lf 139104664461493) (lf 792724804888477732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 786499) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 138004279394326) (lf 15369543845) (lf 15369543845)) (node (lf 2056315) (lf 1098987168514752568) (lf 2056315) (lf 2056315))) (node (node (lf 31338833174565) (lf 117660831105102) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 1116985074618466344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819)) (lf 3244301)) (node (node (lf 131403519221931) (lf 1116992771199516688) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 1116992771199860790) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1044913185855029262) (lf 1974385) (lf 1974385)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 138004279394312) (lf 17114587351) (lf 17114587351)) (node (lf 69826975260759) (lf 8707800041680603316260) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1810573) (lf 918826688060915747) (lf 1810573) (lf 1810573)) (node (lf 1630279) (lf 7379472340983537303592) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 140754334040102) (lf 15638257831) (lf 15638257831)) (node (lf 9445872513900345131196) (lf 1153035866970128452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 96768366002340) (lf 117654187327555) (lf 96768366002340) (lf 96768366002340)) (node (lf 130305886822541) (lf 954857685445673004) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 140747017928712) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3326231)) (node (node (lf 132503030849705) (lf 112156629106704) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 117653516173376) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 1153035863346249742) (lf 141303419363505) (lf 141303419363505)) (lf 3424597))) (node (node (node (lf 9740205152082650513412) (lf 11275624488) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094074925) (lf 16643981376) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581)) (node (lf 135805995245751) (lf 1153049059096592422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 9371765736944066543656) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 138004279394360) (lf 62129453998121) (lf 62129453998121)) (node (lf 9445881521099734106302) (lf 1153056760107286632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1417261) (lf 1144050653250650179) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 7896026217641687826484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 108863462883336) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506477)) (node (node (lf 31339638464533) (lf 11274813480) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761493) (lf 9298077857433082495048) (lf 1761493) (lf 1761493)) (node (lf 9445818464106941382832) (lf 140753863868436) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 9150666036628746534988) (lf 2056413) (lf 2056413)) (node (lf 112434528969722038816768052) (lf 17180327958) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702584) (lf 786510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 138004279394324) (lf 7315693637) (lf 7315693637)) (node (lf 1693419988130267192) (lf 1108015262517346412) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 127005338443943) (lf 112163272900684) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044949476249747652) (lf 9298077839840896450600) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835670185) (lf 1130533262130511942) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)) (node (node (lf 8707709976289488486540) (lf 92364211552272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 1135007169977516086) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 66524279119913) (lf 12080119860) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353237) (lf 138005084799003) (lf 16980353237) (lf 16980353237)) (node (lf 9298276040563618513076) (lf 8560036937906308562980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 16107044960) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 138005219033110) (lf 7986815079) (lf 7986815079)) (node (lf 2072827) (lf 1099005860212703288) (lf 2072827) (lf 2072827))) (node (node (lf 57728185999399) (lf 136347495546947) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 9372026945722454507560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 1130534364192292972) (lf 68727060930667) (lf 68727060930667)) (lf 3457297)) (node (node (lf 105015240155279) (lf 116553870213136) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 109957605818432) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 8560027918612425900046) (lf 62129722695761) (lf 62129722695761)) (lf 3457353))) (node (node (node (lf 4764917767) (lf 1597456) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 12214599734) (lf 1548459) (lf 1548459)) (node (lf 193520556818524) (lf 138005219033096) (lf 193520556818524) (lf 193520556818524)) (node (lf 113039213253971786519593046) (lf 1153035864822644772) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 319523) (lf 107213658783784) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 7379481348182792060968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 138001864065092) (lf 16577781959) (lf 16577781959)) (node (lf 2089087) (lf 8560226107782356140102) (lf 2089087) (lf 2089087))) (node (node (lf 127555161366694) (lf 131954482479200) (lf 127555161366694) (lf 127555161366694)) (node (lf 8707854109071898132620) (lf 810743596881182766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 96768029392904) (lf 132507057873069) (lf 132507057873069)) (lf 3326245)) (node (node (lf 131953275027624) (lf 116553870327824) (lf 131953275027624) (lf 131953275027624)) (node (lf 65426780905495) (lf 1117009263874179136) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 1153052356020912142) (lf 132507057856689) (lf 132507057856689)) (lf 3490135))) (node (node (node (lf 1006739467) (lf 13087637548) (lf 1006739467) (lf 1006739467)) (node (lf 1548469) (lf 116561655005256) (lf 1548469) (lf 1548469)) (node (lf 1876131) (lf 137998238924814) (lf 1876131) (lf 1876131)) (node (lf 135805189939383) (lf 108863462883384) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229469349) (lf 819754099167117364) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1116985074618204200) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 138005219033144) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304359002361) (lf 1153055660998295662) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11068532865973856059428) (lf 12080021520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843434573) (lf 98962489475124) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298226494919463764140) (lf 107756703383560) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3522863)) (node (node (lf 93091568025198314593337380) (lf 11275075624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 1080973869248675912) (lf 16711852233) (lf 16711852233)) (node (lf 111830139851395719213236274) (lf 91263223513110) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 135252682399922) (lf 100067235512366) (lf 135252682399922) (lf 135252682399922)) (node (lf 1728715) (lf 131948912312398) (lf 1728715) (lf 1728715)) (node (lf 139104664576181) (lf 1062958370958917654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95667109314694) (lf 1335374) (lf 95667109314694) (lf 95667109314694)) (node (lf 175926223028280) (lf 17046683726) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 138005219033108) (lf 16443580645) (lf 16443580645)) (node (lf 141303956300009) (lf 140753998577782) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 127005338427527) (lf 112163273048140) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 1116985074618318888) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 140754334302278) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3514795)) (node (node (lf 61027123585063) (lf 1116988373152940048) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178579145) (lf 9298059833138968330294) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 9076861010750892507148) (lf 140203773485231) (lf 140203773485231)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 516157) (lf 117659824472116) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 16844488712) (lf 2072797) (lf 2072797)) (node (lf 9298276040562678857908) (lf 1044931881579905060) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1243022085866012676) (lf 16912449603) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 97926681115941660810297348) (lf 136355548954736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751)) (node (lf 2072701) (lf 1099009158747635768) (lf 2072701) (lf 2072701))) (node (node (lf 57727112224777) (lf 963886881576763476) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 783720899605282860) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722662957) (lf 1130538762238869612) (lf 62129722662957) (lf 62129722662957)) (lf 3195157)) (node (node (lf 7010555477762724118670) (lf 139646432968720) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879364) (lf 112155421147200) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 1153012773601722382) (lf 132507192107241) (lf 132507192107241)) (lf 3539277))) (node (node (node (lf 13356032135) (lf 5235040272) (lf 13356032135) (lf 13356032135)) (node (lf 2056383) (lf 139650191573046) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 137998104707084) (lf 843877) (lf 843877)) (node (lf 140204444672231) (lf 96768163774502) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1400995) (lf 1144006672785104936) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 810740298346299432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 138004548419692) (lf 1908841) (lf 1908841)) (node (lf 115457101795695841518534718) (lf 1153049061915164752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3020251147) (lf 138551552344160) (lf 3020251147) (lf 3020251147)) (node (lf 44535523106831) (lf 9150404811357684154414) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 140748494503944) (lf 132507057823949) (lf 132507057823949)) (lf 3260711)) (node (node (lf 7717969971) (lf 1135023662652096528) (lf 7717969971) (lf 7717969971)) (node (lf 14430134471) (lf 136347495694400) (lf 14430134471) (lf 14430134471)) (node (lf 141303419314385) (lf 108863462883348) (lf 141303419314385) (lf 141303419314385)) (lf 3473755))) (node (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 2072765) (lf 138551887888456) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 1130512367651176462) (lf 1892515) (lf 1892515)) (node (lf 9150697582724241866934) (lf 130853695766584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8412526040113757855906) (lf 900827140072210486) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532530700077023300) (lf 7822320299542938452008) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136905372803303) (lf 891820483057057819) (lf 136905372803303) (lf 136905372803303)) (lf 1157564759124410608)) (node (node (lf 97318390292645) (lf 13690830864) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523123217) (lf 900818887963639860) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856929839) (lf 134148203675656) (lf 62129856929839) (lf 62129856929839)) (lf 3359031)) (node (node (lf 1098981675319574692) (lf 139649252048936) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136353804878024) (lf 963882476215320652) (lf 136353804878024) (lf 136353804878024)) (node (lf 16577880275) (lf 1044926379994693654) (lf 16577880275) (lf 16577880275)) (lf 3260777))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 954875277631717452) (lf 1007711) (lf 1007711)) (node (lf 66528306159701) (lf 107763951239190) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887797121270128132100) (lf 12214362166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228309039) (lf 13690994764) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 16844505108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 66528440393785) (lf 1098986073030033476) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 30239724216359) (lf 1116999922186387510) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 9298059825442386935848) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 1130533261996294212) (lf 136905372803301) (lf 136905372803301)) (lf 141304157634800)) (node (node (lf 97318390243469) (lf 16107044880) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 954862083492184116) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 140750776483848) (lf 69826438324303) (lf 69826438324303)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3277175) (lf 1597579) (lf 1597579)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 1135024762163822678) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205941) (lf 140751447654422) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9346855575561) (lf 14362001475) (lf 9346855575561) (lf 9346855575561)) (node (lf 680003) (lf 138552693194836) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 138001863180310) (lf 15906676901) (lf 15906676901)) (node (lf 16712114409) (lf 140750642249784) (lf 16712114409) (lf 16712114409))) (node (node (lf 8486322021408760414342) (lf 1144026468625399884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 963862685677174824) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130538760359821392) (lf 16040960235) (lf 16040960235)) (lf 3293449)) (node (node (lf 11142328850567594852366) (lf 98962489376784) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131955422757064) (lf 9298122883533751631926) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788374702) (lf 882783596853772302) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 516139) (lf 139650057355316) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 138001863180296) (lf 6376054863) (lf 6376054863)) (node (lf 69827109511255) (lf 7674728330355460833316) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044238822162438) (lf 774711497837576227) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412634141899923931268) (lf 139654889193596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463)) (node (lf 141304224719085) (lf 9076689904751377694788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 128104447402149) (lf 1117009268907638868) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 1144008871808335916) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1130538762775740532) (lf 68726792233005) (lf 68726792233005)) (lf 3211543)) (node (node (lf 8781505959233624260750) (lf 1117002666804314128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482325) (lf 1135019264605519936) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 140747018272782) (lf 132507192074449) (lf 132507192074449)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 131954482479120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362575925) (lf 14362001472) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 1130512367516958732) (lf 876611) (lf 876611)) (node (lf 136905775308983) (lf 140748628885542) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88253503491431971867082756) (lf 94568939520044) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 8855256902879259574312) (lf 1646665) (lf 1646665)) (node (lf 57731139051561) (lf 138001863180344) (lf 57731139051561) (lf 57731139051561)) (node (lf 140204310388959) (lf 1153056758496673872) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11745452171) (lf 1135039060579942512) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 1116988373153349678) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 140748628738056) (lf 139104127590605) (lf 139104127590605)) (lf 3391789)) (node (node (lf 16308953267) (lf 95668786282536) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 918844280381472840) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464107210014896) (lf 17180327956) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 1080976068271931468) (lf 1827037) (lf 1827037)) (node (lf 68727597867061) (lf 108856349229078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758472325) (lf 548928) (lf 13758472325) (lf 13758472325)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 138001863180308) (lf 7047258181) (lf 7047258181)) (node (lf 13872496543863466164280) (lf 1098992670099800144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811120685952352403462) (lf 1135017070347386952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 918826689403387944) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 140754334285892) (lf 136905372803273) (lf 136905372803273)) (lf 3219847)) (node (node (lf 130303739076749) (lf 819747494782369808) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 900819985864589366) (lf 62127843418129) (lf 62127843418129)) (node (lf 110620845065368920025317422) (lf 1108015258624950280) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 1144052852273938528) (lf 8389369941) (lf 8389369941)) (node (lf 139104664330421) (lf 747687701855387684) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10035389073414974177288) (lf 1597536) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 138004547862550) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1024123) (lf 140750776483896) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 10939531342) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 1144006672785342504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1130537662458789992) (lf 16040943787) (lf 16040943787)) (lf 3162383)) (node (node (lf 105015240155303) (lf 109955995140112) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 9150666024534118629430) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 1071934784021905422) (lf 62129856946281) (lf 62129856946281)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 131952334995523) (lf 1543626759) (lf 1543626759)) (node (lf 94905178124558540946620442) (lf 12214452278) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17047478486) (lf 138004547862536) (lf 17047478486) (lf 17047478486)) (node (lf 69826975260727) (lf 8781587017975575740452) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14765490316) (lf 918841537642201128) (lf 14765490316) (lf 14765490316)) (node (lf 47834058006599) (lf 7527046293573482151976) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 11811618843) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345000124) (lf 1153049061109858372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044931881915957412) (lf 1080981571400237142) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132676) (lf 1080958476085887020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 91262015422472) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3195173)) (node (node (lf 132503030833321) (lf 1080976068271767568) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426781003847) (lf 131948912164928) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507191877809) (lf 1153049057485979662) (lf 132507191877809) (lf 132507191877809)) (lf 3473749))) (node (node (node (lf 9740205152083120300038) (lf 13087604776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8389107765) (lf 16912449600) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1130534357749841932) (lf 1925349) (lf 1925349)) (node (lf 140204310323415) (lf 9076861025044543668262) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413531813) (lf 1144008874291871788) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 900812289283194920) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 138004547862584) (lf 66527500509225) (lf 66527500509225)) (node (lf 9445881521099733975230) (lf 9076870070726705397868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 59926403964965) (lf 11274616848) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929432590) (lf 819754094670823476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 127555160834056) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522861)) (node (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868617) (lf 109957605867592) (lf 16711868617) (lf 16711868617)) (node (lf 9445818463007429755056) (lf 891802890870751254) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 135802505322663) (lf 138550008840236) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 9298239989218691383372) (lf 1827027) (lf 1827027)) (node (lf 139104933028083) (lf 891820483057057814) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 43431850270731) (lf 13691543628) (lf 43431850270731) (lf 43431850270731)) (node (lf 1441187619047702584) (lf 16107044942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 138004547862548) (lf 7852564549) (lf 7852564549)) (node (lf 141303956300021) (lf 140753327489132) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100616656707719) (lf 954875276826345539) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 9371864816135868874792) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 1130534361642156102) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3416479)) (node (node (lf 8707709974640019669132) (lf 92365419511824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 900819987475267638) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 936825693676175372) (lf 140203907735783) (lf 140203907735783)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023593) (lf 112162266251316) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810645) (lf 138005219033115) (lf 1810645) (lf 1810645)) (node (lf 9298276040563618382004) (lf 1153012775078117412) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14094319763) (lf 16643981379) (lf 14094319763) (lf 14094319763)) (node (lf 46734412128261) (lf 16643981408) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 17181925398) (lf 7047274567) (lf 7047274567)) (node (lf 2089211) (lf 140753058463800) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241161) (lf 136352529055822) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 9298275998224501112872) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478797) (lf 1130537662727225452) (lf 68726792478797) (lf 68726792478797)) (lf 3490065)) (node (node (lf 131403519221903) (lf 6442975248) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 1117002666804314176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171728) (lf 1153011674090078222) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3391821))) (node (node (node (lf 4765048839) (lf 109964249595920) (lf 4765048839) (lf 4765048839)) (node (lf 2056381) (lf 131953610063926) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 17181925384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 113038991888536552793096246) (lf 1153049058962374692) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 352291) (lf 1080956277062172707) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 7379508369780556333096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 138001998282822) (lf 16577781927) (lf 16577781927)) (node (lf 14093884496544902529118) (lf 1153035867104346182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127555161366692) (lf 136350381572192) (lf 127555161366692) (lf 127555161366692)) (node (lf 8707854107422429315212) (lf 7379517380278345973806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 90163711868936) (lf 139104127639757) (lf 139104127639757)) (lf 3162407)) (node (node (lf 131953275011240) (lf 131948912164880) (lf 131953275011240) (lf 131953275011240)) (node (lf 12618104422856248672326) (lf 1135023662652096576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303419347153) (lf 1153055654555844622) (lf 141303419347153) (lf 141303419347153)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130494775464869902) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968363734) (lf 114361021104184) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99517413499013) (lf 954862082686738484) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 1134999473396121640) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 17180327963) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304359002353) (lf 1153056760912593012) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11068532857727317475340) (lf 12214255632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523155985) (lf 1116991671687970868) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 108856349229064) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375413)) (node (node (lf 93091568025198314593337364) (lf 131952670539816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745097) (lf 1117002666804510792) (lf 1745097) (lf 1745097)) (node (lf 16577896691) (lf 882796790993436694) (lf 16577896691) (lf 16577896691)) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 135252212596902) (lf 11677466670) (lf 135252212596902) (lf 135252212596902)) (node (lf 2056403) (lf 963886874932985940) (lf 2056403) (lf 2056403)) (node (lf 134706483601589) (lf 1071965570347876374) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9597698182) (lf 639043) (lf 9597698182) (lf 9597698182)) (node (lf 175926223011896) (lf 117661971955796) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 17181925396) (lf 15638241477) (lf 15638241477)) (node (lf 17249018103) (lf 891820483057057848) (lf 17249018103) (lf 17249018103))) (node (node (lf 127005875298439) (lf 1080976071694614604) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053954476615417994) (lf 1144006672785195048) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052579047833768) (lf 1130531063778312272) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 61026049777679) (lf 819754091852234768) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027423944) (lf 9371846809433940754486) (lf 14027423944) (lf 14027423944)) (node (lf 140203773452463) (lf 1153051256375050252) (lf 140203773452463) (lf 140203773452463)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 499755) (lf 12080382004) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 16844505096) (lf 1826911) (lf 1826911)) (node (lf 2023543) (lf 140749300858916) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 16913031292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 117111747322053) (lf 138554572243056) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719)) (node (lf 14020088513050675347548) (lf 140753863868472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999369) (lf 116559172075604) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 9297969755648862617644) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 140754334613612) (lf 68727060930637) (lf 68727060930637)) (lf 3277077)) (node (node (lf 8781505959783715651750) (lf 918844280247222288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 954875276826345536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363565) (lf 96766553161742) (lf 141303419363565) (lf 141303419363565)) (lf 3359055))) (node (node (node (lf 108862792384647) (lf 13086867472) (lf 108862792384647) (lf 108862792384647)) (node (lf 1466539) (lf 13422362688) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1130494775330652172) (lf 942181) (lf 942181)) (node (lf 140204444672215) (lf 1044931881714122790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 7379517376979811090472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642343) (lf 138004682637422) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358953199) (lf 9076861048134287851600) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7181017131) (lf 139648916504672) (lf 7181017131) (lf 7181017131)) (node (lf 61028331806735) (lf 9371765740242601426990) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 96768163627016) (lf 132507057823917) (lf 132507057823917)) (lf 3309863)) (node (node (lf 12282405043) (lf 136347495694352) (lf 12282405043) (lf 12282405043)) (node (lf 16577650899) (lf 1117024657037197376) (lf 16577650899) (lf 16577650899)) (node (lf 141303419314353) (lf 127555160834068) (lf 141303419314353) (lf 141303419314353)) (lf 3318163))) (node (node (node (lf 24740152582155) (lf 12080930868) (lf 24740152582155) (lf 24740152582155)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130517865209397262) (lf 1990891) (lf 1990891)) (node (lf 9372063017957162926262) (lf 134152230699064) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412490009117514285188) (lf 954863182198366262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532530700077006856) (lf 7896107275837910876200) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789404873) (lf 891820486613844036) (lf 132506789404873) (lf 132506789404873)) (lf 1157564759124410608)) (node (node (lf 97318390292621) (lf 638992) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150485879449511854132) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 17180327944) (lf 62129856897071) (lf 62129856897071)) (lf 3424567)) (node (node (lf 134153036538034) (lf 95669054717996) (lf 134153036538034) (lf 134153036538034)) (node (lf 778333) (lf 112156629123148) (lf 778333) (lf 778333)) (node (lf 16577880243) (lf 1062940778772611094) (lf 16577880243) (lf 16577880243)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 9150539935839179931724) (lf 778267) (lf 778267)) (node (lf 68727329415253) (lf 108863462883350) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11610988683) (lf 13087719478) (lf 11610988683) (lf 11610988683)) (node (lf 8523341879) (lf 131955086458956) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 137999849668628) (lf 1876069) (lf 1876069)) (node (lf 66528440295481) (lf 140750643134532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88858040197222780681601030) (lf 1144021519950659638) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 9371846801737359360040) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 1130534361507938372) (lf 132506789388489) (lf 132506789388489)) (lf 3162371)) (node (node (lf 130304007577765) (lf 16643981328) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388905489) (lf 1080962874132398132) (lf 44535388905489) (lf 44535388905489)) (node (lf 61030076637231) (lf 1044949469739221000) (lf 61030076637231) (lf 61030076637231)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3342711) (lf 1597587) (lf 1597587)) (node (lf 66524279136309) (lf 11677728814) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 1117024657037197408) (lf 6510321741) (lf 6510321741)) (node (lf 136905641074869) (lf 140753058463766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 14362894422) (lf 44531361898509) (lf 44531361898509)) (node (lf 1614019) (lf 139652204838996) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 138001997414422) (lf 16443547845) (lf 16443547845)) (node (lf 17249018089) (lf 936857579513495608) (lf 17249018089) (lf 17249018089))) (node (node (lf 8486322024707295297670) (lf 116553870327875) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 9150548923247225389096) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 140754334384208) (lf 15906726091) (lf 15906726091)) (lf 3326217)) (node (node (lf 11142328850567594819598) (lf 900819985864507408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 891790796242731022) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 516123) (lf 12214337590) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 138001997414408) (lf 8523604055) (lf 8523604055)) (node (lf 69827109511223) (lf 7674737337554715590692) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033059334) (lf 900812289282998307) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 8412670170696942895236) (lf 6715389554328785485864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375)) (node (lf 141304224653533) (lf 1153030369411907652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 128104984289447) (lf 1144030862041055299) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306960629957) (lf 900814489917128748) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 140754334679156) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277079)) (node (node (lf 97318524526761) (lf 112155421147152) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416773) (lf 1144026463994478656) (lf 16443416773) (lf 16443416773)) (node (lf 132507192074417) (lf 7674737325460087685134) (lf 132507192074417) (lf 132507192074417)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 136347495456784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362575917) (lf 786496) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1130517865075179532) (lf 942147) (lf 942147)) (node (lf 140204310421719) (lf 7305793449980110340134) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274378863047984037892) (lf 1080971124496269356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9150404808059149271080) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 138001997414456) (lf 66528037642313) (lf 66528037642313)) (node (lf 140204310388927) (lf 9076861061328427384936) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15772016811) (lf 1144046255204073539) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465414) (lf 1144009971320225838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 11811618824) (lf 139104127590573) (lf 139104127590573)) (lf 3440941)) (node (node (lf 8929043885775664726162) (lf 98967321215016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150857) (lf 918844281589432392) (lf 14430150857) (lf 14430150857)) (node (lf 8892402629997261095088) (lf 140751447654420) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407855654) (lf 11543511084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 1117004865827766348) (lf 1810643) (lf 1810643)) (node (lf 66528305913909) (lf 114354578456598) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13758734477) (lf 1597504) (lf 13758734477) (lf 13758734477)) (node (lf 17114325167) (lf 14227767374) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 138001997414420) (lf 7047258149) (lf 7047258149)) (node (lf 1693419988264583224) (lf 140751448440912) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 100617059377319) (lf 1144024264971190339) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 8855355982071061905448) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 1130517868967493702) (lf 136905372803241) (lf 136905372803241)) (lf 3252619)) (node (node (lf 6936768500368374268044) (lf 900812289282998288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 918834384642506806) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361574202983892762670) (lf 140753326931976) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 35737953542185) (lf 139649654702126) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 16844546070) (lf 8389369933) (lf 8389369933)) (node (lf 134705544077493) (lf 7305658340891777351716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1225023080250851340) (lf 16107462768) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 138004682096662) (lf 1892455) (lf 1892455)) (node (lf 1040507) (lf 1098992666072973368) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241189) (lf 131952334995534) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 9150666016837537234984) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244303)) (node (node (lf 97318524477583) (lf 112155286831120) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 918844280247222336) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 140747017994254) (lf 62129856946257) (lf 62129856946257)) (lf 3293511))) (node (node (node (lf 4764852231) (lf 1335312) (lf 4764852231) (lf 4764852231)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 138004682096648) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 65428660084791) (lf 9002947946860493013028) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1335331) (lf 107213658636328) (lf 1335331) (lf 1335331)) (node (lf 47834057990151) (lf 9150359772062875484200) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 11812167736) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513899808129212) (lf 9076861041537218084932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1044931881915957412) (lf 1117010366271782998) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8117504253868195217548) (lf 1116987273641721900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 108856348950536) (lf 139104396091627) (lf 139104396091627)) (lf 3260709)) (node (node (lf 97318457409704) (lf 1117004865827602448) (lf 97318457409704) (lf 97318457409704)) (node (lf 65426781003799) (lf 136347495546944) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347177) (lf 9076861011850404134926) (lf 141303419347177) (lf 141303419347177)) (lf 3359063))) (node (node (node (lf 9740205152083120300036) (lf 11544059948) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8389107757) (lf 17046683712) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130537656284774412) (lf 1990885) (lf 1990885)) (node (lf 140204310323383) (lf 1153055656166457382) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125905692598437) (lf 95668451147822) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 954855485616947240) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 138004682096696) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9445881521099197104318) (lf 9076897092324469669996) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 59926403915789) (lf 11543085072) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 900818886352961588) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 134152230699016) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359023)) (node (node (lf 64325255864341) (lf 11274928168) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761481) (lf 1080973869248528456) (lf 1761481) (lf 1761481)) (node (lf 1990771) (lf 936838887815544854) (lf 1990771) (lf 1990771)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 104465887019174) (lf 139649520484396) (lf 104465887019174) (lf 104465887019174)) (node (lf 1827019) (lf 9372062994310682837068) (lf 1827019) (lf 1827019)) (node (lf 136905641320629) (lf 936857579513495574) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 43433863553039) (lf 13690830915) (lf 43433863553039) (lf 43433863553039)) (node (lf 1441187619047702584) (lf 16643981390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 138004682096660) (lf 6778560549) (lf 6778560549)) (node (lf 136905775554793) (lf 140753461706862) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059360903) (lf 954875284275494988) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 963862685006020648) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 1130537660177088582) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3449251)) (node (node (lf 1433647) (lf 1144006672784883728) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487368) (lf 8855337975369133785142) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192058031) (lf 140746884055052) (lf 132507192058031) (lf 132507192058031)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11511308765289750364200) (lf 12080234548) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980353229) (lf 137998104625160) (lf 16980353229) (lf 16980353229)) (node (lf 9150688575524852891828) (lf 96768029556772) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926090784102505085681668) (lf 16912449632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 138000521805862) (lf 7047274535) (lf 7047274535)) (node (lf 2056435) (lf 1099008059235991608) (lf 2056435) (lf 2056435))) (node (node (lf 31338833158153) (lf 139648916504654) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 9372062974519473537064) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 1108015258624950299) (lf 68726792478765) (lf 68726792478765)) (lf 3522833)) (node (node (lf 131403384971431) (lf 136347495432208) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1135017065582231616) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 747675607227482126) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 112155286855696) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 136351656640566) (lf 1564851) (lf 1564851)) (node (lf 193520556818512) (lf 1130481581190922252) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204444672243) (lf 9076861023945032040484) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351843) (lf 1080971124227833896) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 7527082322370501181480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 138002669371472) (lf 15503777959) (lf 15503777959)) (node (lf 14093884496544902398014) (lf 1153049061244076102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400875) (lf 136352529055840) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 7896026214343152943150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 936838887815544840) (lf 139104127639725) (lf 139104127639725)) (lf 3211559)) (node (node (lf 1466419) (lf 136347495546896) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 1144030862041055296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419347121) (lf 1153056754067488782) (lf 141303419347121) (lf 141303419347121)) (lf 3391835))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 1548461) (lf 13422559304) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 138000521609230) (lf 1990887) (lf 1990887)) (node (lf 9372063017957968363702) (lf 127555160834104) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229502117) (lf 98962489499700) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 17180876856) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 141304358969585)) (node (node (lf 11068532865973856059404) (lf 524304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53331750412361) (lf 1135006070465888308) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 114354578456584) (lf 1957999) (lf 1957999)) (lf 3391797)) (node (node (lf 134702322573477) (lf 136350717116456) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040021) (lf 1144024264971386952) (lf 2040021) (lf 2040021)) (node (lf 16443662547) (lf 891803990382395414) (lf 16443662547) (lf 16443662547)) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 135252682399910) (lf 112161863598126) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056395) (lf 1080980466318442580) (lf 2056395) (lf 2056395)) (node (lf 139104933028069) (lf 1098987168514752534) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95667109314694) (lf 1597518) (lf 95667109314694) (lf 95667109314694)) (node (lf 565315) (lf 14227865684) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 137999849668630) (lf 15638241445) (lf 15638241445)) (node (lf 16712130793) (lf 936856480001851448) (lf 16712130793) (lf 16712130793))) (node (node (lf 6715398561535624495238) (lf 1080976073842098252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 954855486422417448) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 1130533262801600592) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178761)) (node (node (lf 11142112669538808283150) (lf 98960341893136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955422757064) (lf 918834385984782390) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788374758) (lf 738668406630432782) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 499739) (lf 131953475846196) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 137999849668616) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511283) (lf 936838887815708708) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 47832446984211) (lf 17046986878) (lf 47832446984211) (lf 47832446984211)) (node (lf 125907840344261) (lf 139654083887216) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663)) (node (lf 14020088513050675347516) (lf 140753998102584) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10920724715757726105608) (lf 116554675683395) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510062301381) (lf 819749694476828716) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 1130537662861443182) (lf 68727060930605) (lf 68727060930605)) (lf 3293461)) (node (node (lf 8781442908838841073806) (lf 109956397858832) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509879316) (lf 112156629106752) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107217) (lf 1071953477867782158) (lf 132507192107217) (lf 132507192107217)) (lf 3457359))) (node (node (node (lf 22541129293831) (lf 116553870237712) (lf 22541129293831) (lf 22541129293831)) (node (lf 2056371) (lf 13690830912) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 138000521592844) (lf 827459) (lf 827459)) (node (lf 140204444672183) (lf 140749300875302) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351717) (lf 810742501865848876) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 7822239234749645635624) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 138005085290612) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304358953183) (lf 1153051260938453072) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7181033515) (lf 139646433230915) (lf 7181033515) (lf 7181033515)) (node (lf 61028197556295) (lf 918829986730311726) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 91263223513096) (lf 139104396091597) (lf 139104396091597)) (lf 3326247)) (node (node (lf 12148170899) (lf 138546787385360) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 1135043453861691456) (lf 14967038151) (lf 14967038151)) (node (lf 132506789224625) (lf 17181310996) (lf 132506789224625) (lf 132506789224625)) (lf 3375457))) (node (node (node (lf 42334217707533) (lf 12080144436) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362592311) (lf 13690847308) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1130531059349127182) (lf 1925315) (lf 1925315)) (node (lf 9372058511608756486326) (lf 17181311032) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8412526037914533249156) (lf 963877534855512118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 900812290893873192) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 1130512371275055172) (lf 132506789404841) (lf 132506789404841)) (lf 141304291885304)) (node (node (lf 130304007577771) (lf 14227767312) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412305) (lf 7822338320538517733428) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 936856480001851400) (lf 69826572574799) (lf 69826572574799)) (lf 3178809)) (node (node (lf 134152566751396) (lf 98967589650476) (lf 134152566751396) (lf 134152566751396)) (node (lf 761931) (lf 1080976068271784012) (lf 761931) (lf 761931)) (node (lf 16309182643) (lf 1071947978161569814) (lf 16309182643) (lf 16309182643)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p29585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151e78087de82df0a3c0934061893a0b02004c49f028a1462003c0ab008e012402580450086001c70b8da71c0e37dc0d78da51c32018470e8db91c1a0024343816e8013011c003804b008601246fb8e07008a369c0d78da51c3203640308e1d09a2048c0558e171b720024259816f9c421b747114061808e001c0258e070156385c030816f1c1a151c6fa8e228a8f1a04023804b008601246fb80451b4e06bc6d28e190d12387c711830b0bc21c1470a86bb0d8a386c19485210b5a151a0b7c047000e012c02180491bee381c0228da7035e369470c84b10156385c004816f1c451c4614686ea82df17840e94009808e001c0258043009237dc70380451b4e06bc6d28e190156385c02f8061001200040a18ded091e13d43fb870d0e9a039c0b5816f03a2176470d40078156011c02480430552001c6fc84d705c60fbc38741b38e221cfa051c4cf1b59001e0248db3008e010c0228da10146001c0248db3008e01146d08df103661a04024804700861c4c6fd8df31b8e1a243438e011c060f842698752800f01246d98047008601146d08007014537d62f083a2800f01246d98047008a36846f881b3000e371e02182a9043e134c1f082e2800f010c003806105520c1416e83f1173136e62e685a49b67010c26b8dad860a1c3a6d5c5df060e14726d4c3e105c1369606c84cb028e048a22ec65508ba13d26cfc021013920260f282628f07077410c478184d20a62395c8470f011c260f78e4e8de305ac0e8431b84ce3bf2093c6b50de1047e4068782800f0814055805f00c2011c024804b008a010c0048001000e0c6c70b8da71c2a381c6fb81af01b2049c08f846b08ea12bc26a84cb0286388470c8ded1c1a123c34384f50fee1c343a680e702d605bc6cf8e1a863708140238049008a010c18d8e091bf21cac7a3431b840a011c024804500861c246fa8df11b420bfc38784cf09a637fc70188091bfa028c024804700861c4c6fd805f00c2065c18d86871be51c2602380450086135c7a387091b4a38126d1c2a701ae01040144d9f868217642b749ed867e0e72404c341073f17641cf47ed90661cea384c2ff0e1d162e255804105890c6e25c800b001212242d6852109ea1fd438487ed101211a4326858a800f001c102805f00c2011c024804b008627b47038df701b2049c08f84d509a2132c0a18e211c3a38646f6831b1c1927b61028007008e012402280431e8e02846d0484790661d3218dc68706351d4e2fa867a8e270c1c264870e863712c4246800900023cc427a807f0ffe039c0d6c7130ea506a60d681a904c5001e00380ab008e0124022872b008e3822003c00700be0184023804900960114021884713da0c6c1cf870f0bb2072c26b8dfd06522bda18dc04500960124023831a93db369c0d78df6908f011c024804b008636ca3d1c2a905b91cae6d481af1bf10c6e3d181af060a369a003c0ab00f6001c0b582af040a01240258045008610e47178847069e0c6c04e8dc71b72135c06c872b0249211e02f8061108e0e8c0e589ec908f011c024804b0736075439587a3860a37da395c31f00be01840238045036206bc0a381431b5636b46cf8da30f463cc2387c2a905bd021626784d70379001e18f82050156017c030807b0016001c0008439010a1cac387879f0572123424b884704ee0332717c0470092012c0218e091b67381c6f88f5b140b0aa47ab4847808e012402580450086211c21c82af1b660d3c18d809d1b8e36e406c84d7140a04926d9cdb31596072c1d14db3873607545028dfb060e05247174a05835e050c0a38db2908f38247ad8a048d7b1ab435e47bf908e1efa7adc04700960c147034f5984f603326d2c1af1b493d5e26b82de9eab03640934f5394c63d4621a80cc9e9f05840e04f4d85520b8a7a5cf3508a93d2615484d705c53d1e06c84d7024d1e8e11387a29e6312c4798473d8e7a02f2799c48d1e651ef642187bc9e7b203439e45478016000424982b91e7a151a402c82310093d162fa86309e871acc3674f4190661e7279fc4d702493cf640288230f3d3cee3ef87cf90861f3a79cc57706d93cde3f08765906e1d9279acf030fc11f4e3f487d28f47002c0048001092e0ae407487a30fba1d42799c4930b711bae35a86ea9e63002c000848d057213d4797c79d10661fda796c60d04da1b02795c5250ad9204640885b490831de441588388eeb210442187748a3f05840de451d8a3a11ac28f4f2988d611b42cf4815899a19da408c8411086204238cc71910293c9e35784490afe1b52792c25d03893c8e06d80dd04c53c860b081929dfb1abc2bf8efc9e3f13a42db421184fe084239acf0d05291c6e3ca80af0e361cd278ec0ed04e2063a3bbc8370eed3c6e15582ad08413c661d383be9e2f0e9c1ec4813902616e278ac53f02ed3c4e0ee8f1182c209c41314f0f8d5a08c430682950d7e3c36781878e842307641084f0b90621d522d3c07b015d16962d284750b4d0286050801901451e5e42582950e3b1c743cb47738e3a1dca784c7090fda11a23b8c7710db1211e40b88469e0f06943b8c847102e1dc23b7c8430edd3c162da86c31027204c781c83710693c0642188409dff09c40c84efd8506112436c8efb85323be642088430f193bde2208a9688b30df414ec44108a90a6e14e823b0535115e22c83fd08ad) (ReplayFast.packedGroup 6 0x12c7ad845f08b6062403487270e3e1e2c41887b10e860b541e584871f9a393c24a8e451fca38527e6c5f50cf608147e98dee9eb7392c2498e45054e3d6c2648fdc9eb73d6c7234fb38e4e1e2c3d88fcc9eb7392c2498e450922393c22f845b0096062418783c700d21c9c3c587b11f660b5215cce491eb60ae27f7c78b104d3fb641987ef08d13fae36287049fd312640948e16824b03640924fe789920c0c24e851a9eb73f6c7ad4fd19c6204c471f4f5b85a638fa397c51d0bba394a169ce4700960a8409481311c6238e406c84cb02463efc7ec81af032e39346d884bb05a61e9c3d5883110461c7c39780990006019a15cce491fb60ae2037c0d3009201b62608f5a800301b4000806e9f9f0c0c28a4f5f853e00cc15d42b985723d7c7184fcb8a4a168a7e4ce3f0e4a08243ee8fc78eba3f5a7afcf5f1c7d3f062dd84c50b45161e26180d30212065c15085869ebf391c261804b1f8e37ba15cce491faa38fc72484cb01b23f2c15c82051f810ae6723804b031201a439287dd0f0a1c9c3c587b10e4220cc3ce82b905423f3c0c48499046e07a47af8e4f03de37627afc5f51fa10ae672382b91c7d161e2638fc908fa17bc23485871c9a16ec2d14e179fca145a15cc68100960a840c480690e421c9c392871f10661e2c3ee88310fde1ec43ae82b91c62034c2618f311fae042470b82051ca2131c7e485ef08d2161c7268e530b763d7a15cc04b031201a439088330f3a132c0c48681054212647f28e151c8a0aec15c83b7063e3f9c72886851c9e394c3628fa70ad53f9e2658fe503120a8424c86811c2a391415d83b71ca63f9c72783b91bb13f9e2fa86c50c613f962e78e529f9739247ed8fca8d37130434d8e509fc7034c0858107097a065c72685c30dba16927f0c16704c53f7e7228fdd86060b7a7edc4c905520c2416f4fcb9c96391c7e58e489fb33efc0d78e4d06ca36c27e8c637076e0f1c7e84fd781a6130c0854fd58d4e394a7e8c2bb1c893f2e025818900d23f2c7188def1fa21c7c4188743040a3f4e6ec80b301813f4626580d91f813f2e025818900d21c9c3c587b105423f2c7e7ce511f9b3e546f74fcb8986034c025869f00da1c947e587dd040a1d740854fcb9f8638e27e3c0d3040e042c7e387549f87131c26180d305421c8439387251f8620cc3c587dd0b8e1fbc3d8875d1c9a3f2429085ef08d13f2615080d30986042c16a8205079619ea7e1c4c301a60a8439087270e4a20cc3c587dd0fde1ec43ae82d502120f2c0cb8fc30cf53f1e418871f00d93d7e36e84c301a60a847af867908fa0f2c2d082d5032e3f163d78fb102113f0e23e85ef0b4611a42908e4c9f833e940924fbf8362369234dc69b1ca53ef60f482369edf034c7b74fbb827a38fa7cccf990ebd3ee6103868903de1dfc7c04fb7801e007c25383c7058d3ed63d388310e3e01aa0c4c02f1bb105f60c4817d04c53ece1e583fa9f631f743ae4fab8f5e3eac2774faf882e0d327d6c48909e93eae3ee87fc9f5338043fa4fa788fa18c27d2c1471c713e8e0f780bc9f4312cc09e8655046e17bc0f48636940b016c5024f9f853e014c17483d30f5b3e543d680c49f3b011c062800500d53e6e1068f809f331e2c3ff84f09f2f0b9418084f5091a39123d6cf7b0f593e5625f83d305a93e4e7b8804b1f231ff47c7c06b043f1f74392421d843a095c10f4f8d89361a9428d4dfd81a237f27c5c63103c215d27c0c0d31f013e2606982090266042c70d84f69f0f208c3974f8581a604c40848f839c3e01aa7c0c4b700a2042a7bfc2a905b53df606980b3040e042c062875b1ef720343a3420380b20b7a0ffc20304a207fa79fc05b1e7d3de61f082da967b09a4132826716793dde209840d051a1bb231dc65f0e2118d606b803d01f115d631d846f0c6915c62ba846d0ae13dd6356842f00fe37cc2a2817710761da640b87689ee718343078bd48edb1e643b64f71896a13d27b7c7550f4e042404b8f309edb05640d24f6b895604027b4c5f50c653d9e145821697fb0e041ca838d17f91dc60d286af0ee13d963c587fe813701d404d4f638dbe10827b0c075012119f635a86b30dfd19e633c84770cf91df6415877c9ebf133436e8676875b0eb43004f5d80ea02726cfc04b1b3d3d6e104810a9eaf00742424f3189863c1615082d29c5f0a8402a82d49c4707741314e2181b213442424e1f9e161c7a70ec0690e9b1d3441987209c373c2c3fa4d9f85420b4c03488398f4e20c438f401b8036367a3e5c3bb107220ac3e54e198d5a3c122fdc4850d6e17ec2104e178542034c3aa87a70216192416a4e15861e1452706c4c50a2d20d614082948e2b20d438a87e108a5382641c88298d1e1c5e38b88289c0f09a435f4e0588521af2701c29f0571380641887a681cf034407346bf8d5a1afa2fbc6b70bed37fe14f848d05e60ae22fbc5f7084137f60f5848f006e03a23bfc2370eaa20c43bf4dfb8c5a1b326fcc317084e0cb26e3cdc708a537d635a844b0ce21bb23c0c2810f0118663148619090937ce13785450d8537c61348429087e37b622a8dc785320cce3f387e90f290cbe19783ff066536ce35984330c421b426d6c42f0a7a3c12367c4370d9d369e35986cd0d9e17d425084848e1b1c84006870d0e153686295831c8ea71ad432b86ed082a180239fc4550db2)) (q (ReplayFast.packedGroup 6 0x394c2698d931e9208147268f81096238c402d82e10602391424684f30b5616b47f58e4a8183034c39e819d1f8900167238e3f0f4e38c46f78d5700962de41038743000a1d6c406874701811e9e6ab804b00be12d415087a71bde208471f805f0f62394434383d3164e0fe457e47b1904238fc6ab804b1c721ec43c587271f991ec626a80d900be12d43d887ff1c2e048c02b8db10e7a39347a48fad09ee392c2d58fca9e93017c34086891c9e394c2fa8f3f8dba19d2410cd570096017c25a82a110421e9e1e587a705a9392605280689043355c02588211f99385e0d781b11b621cf47264d9380be1a04344867b0bea393a410cd571c7e37bc02f84db02a2012c15087270e4a1e2c3ee87b10ffe1e147ca8e5109aa20847b88487091612347278e450d3217d41e3867b0c6e08147de482180be136c0a88d5700960a846f787270f161ec47ca8e5109aa38fc34086891c9e394c2fa86750cf61b740878e4d1aae012c393878b0f621cf40508db088bb1ffc413845c90171e2c393874b1f39200e017806a85c7134c15482e28fb338fc154805f1bde1f4417084d309ae394410e868704162b9a3e8c05f00b63edc7188fb91c9d0b8e02d82e28f5b1f4441587d88f5701647a6477f80b63d2216fcf2f1ee10b6e3938f6509e5062670f8064818f01447be405f9c923f5416f8e311c7e355c0248e49018e126c727805f1ca21d546ec405f80be39240c484c905520b947bc40c79c7e355c0c48def05be38c410381310092034c72484c90552017c172851b0a2a052c2e38e4d097a042c3ad880d0e8e0b6c1e580c68b1f04c402484c10d0a163a16fce4903121324154805f05ca016c16f473f88861cfa3aac1ef0d0a1cb239dc833100506260c48fd51c911cb609882090efe01b2384c8310e591a6e411880a8313355c72387551c6237bc724805f05d6391471f81310312130c02a87430eae20cc39d869b1bb23df405983cb07a6394426387ab0e1202ea3c3c75f0c261e2c41047559c92132c02f82e51c72051c28d849d1c8a0bac6ab474190861e1c126472f84160f1c34d8e4f0e8217c4342878b104e195234dc3b7078e376472780b31f45017e724805f0e5e016c7188d571bde010c00f8e3f0f5a1a6c103813101a6132408587550eb620c4406871f0e8e01ac7ce80330796391418182da8f5b38c471f81311bde081c71c87ad098212f47288e4d0b8e364c722803300d61c943ee875d1fc6394a6c9c4c91f8d1eb6098820701a63e0c085472f80be1cbc72447a18bea19d215cc36505721cf625d83651e091cbe6ab8e471bde1cbc71f804303120c3c1fc83ef07ea39146c981891c7e0a8402184cb1bb202cc39e8e5107a6082c3d6473d9bb238fc70b87ab0f42393c40681ef07721cf270bcdd90f56393c24a83b905751eae24d85f50c6e18c433d81dd04ea07e2397cdef1aae391c3d58e3f008606243978d939c622de6098806b1c3e1d0a397ce3f09963e347278e391bb207fc0f7872f0d3e0fc472883d316f11eae0948def1aae38fc021818900d61c943ee875d0e863e947184743840e3f5a02fc05f1aad1c2e06c8f3e8b1f01b42f886551fde1d7a230c66504390b1e15382c6857302647c387aa817f11b42d1407190621d0a02fce49057238fc7ea807100be118409880be88c337bc02f80711f66011c03587250fba1d7422f80bf9c6238e42648487028e3d6c7f380be88bf118422d809f840e042a038c09f1c8e017c24381890d4a393c71f8491092a392c722830f05a6364c7d88e391c6204c403842d3854e00fc70b40bf85a6392a04fc09f017e3f42169c4931c8902fe723809f1c72012c2c7409f9c8e38e47df8e3e80e3012c02f846108be116c03587210e4e1c9438f88330f161f74418870b0f621d7416a82d31c623dbc0858db1013e01c400680bf1bdd0b4e1698da49f7f0624025805f08c2116c0358fbf0e4e38c43c58da50f620b4a7dfc04b00d61c943ee875d1f7e042a02fcfd500bd01b6069806c8f4f1e9c418871f00963f327dfc2071bdd3e0e0c48f82869314842a5405f86923f441a4805f025238e42c783090e5d163e7df8e4d099603640948123032e391c7f48fd905a612ec2c78e4a9f87011c6f74fb389920aa47e14fb1814a38e43f78db086930d247ed8e468fdf06bc6d2434983120d2204fc0d30e4a1f743ae809e86930d2402587ef00d536a6150820d1f2a3f5c407cfb10f5d1fbe02582a11f6639422c7c7af0a421f74407858f0b1a1b4c2d587031ca5161e025806a869336a471c84c7069212647ad8e310092161c0c4804900d5161e39087270e4a20cc3c587dd0fde1ec43ae85871e611e763ce88330e4201aa70bc34b05890d2670b8da886770d2419d84209f8f12747e74fc380663f7a70bc1891c2e38c40248e4b1c7201ac3928fc30fba08147e3409f8212065c04f4e179c2e36a672382a9098e0c246d44e1781b2131c0258fa50246385c7e6c18900d5385e02587270f161ec471c82d39f7e3f6472684bb1e090ae672482b91faa385c7e88e170252121c265851b1c7e0c241694e179faa385a7e4c6570909385e7ed8e169eb7051c2e98516842b084c10a82629c2f391c0258e170996131c7188e5103123f240344e179c8e3f34728804b031201a439287dd0eba385c7188fd7041238fa70bcf5b090e3e9470b4fcd9c8e) (ReplayFast.packedGroup 6 0xae46cd803d1ef91c2600780130022363474987131d9e0bd438485df1db91c4e6c68da31ef91c2617281291b1a0bac76c84c90a323ae424f81371cad0ae67498e531dce00ac0078d8d1f0236343f78da51b9e065c0228073014a0ae476c80670e3e1c243894e539f123632041ceed1b1a3dd46cd80831f263de472b82e50252363469d8eb902623a4c7368e530012016c2ef8ed905de3b727bccf791b1920e66c68fe71b563b3c17a8edc8107363401688391db23e0c6e78045014a019c390871f0e521c247c98d8d014a01cc02280831cae04b47368e9300b636940cb871381320d743898edc810713246c6802d0252127c07e816b01060c7c7ca8ecf064a3b7418385190bbe3a4a7cac30305893e0e6c68f951f063b9a7cac0590252363409a8e6d1d2606bc7c2c4d7024520e66c688391b9e3e147c9cee71f1304f475c4f859b1a3e0e74987ef1f0339b40988eb8907300b405288389eeb36347ba8f7d9cae3de609b8eb89e27363417282ef05d63c4a41cc04510713dd675c81291b1a04f47498ee71edf061479648398e7a20e4033445d88ba3c127b5c03903d603a27b2c051040e1c927adc4a901fd3d260ee828b04353d1e235870e9e7f11ac07e4f3184e23c82796c49f01f906b63d281ad01d13c562468ece9e273b74767849d0fe5394e265849f1ca3049409180ff0fa203f2727c4ab01fd393625580fc9c97061407e4e478b963bc2722c0c71c5138fe79e874e9bdf0d0c1d2430185ca0c041828ecf1dba16c441b4357896e04d4084435186a210441ab42df891a0b7c419469b83721a6a6d6cdad106514a630a848482d314a40b447c3806a0c943e147c588a61c1c3f047c387321f143e18f411c0237ba71cc1dd03f138c632a87d70ff50eb60f283ac9c37059c2424e179f563c1270ac52d02d301dc0b44dfd864637fa6fdc28d04c537e624485b309dd027e028809e8f9317d434a87c89beb122c34484f4906700d44194995892a0aea407c6a713291e86103880e8d2f131c34b87a089f31f1c3cf44f789f2116c27b48258d0e20924cac5dd0a39264e4c98377132937ce1928e029bdf380c22d8f049bb31a941e44dad9e5e20da6d4c837091a00e43fb8f410575210e25a8f04906f1234279480f9aae203c6d04833864a37fa418c1b10d371344091458d8d361632170c4d705c120ae26482e0904b12dc7c4482380923e1240dc2f11f25205e3568dac8e9312dc3a440c189760302396c0490e5920361378f74901709bc78a47f3854e202a2c7c2090b1d1d56024875488bf014422f47f180aa36a23f4c2a11f291d0e02a87428fcf1ab46f947dd8d6637ea3edc3711bf103ae24e8e1481a3034407540e581a20392074c0d101d10ade14f82b68423088c108410d81a60432083c0d3020d0b5615082d48213034c08446db8d5e1b6a36bc6af0dad1b5635786d48f331ab479646c18d5a1b02168c2a105a10b5e15082d68d871ab436146d98d5e1b623b1c7990ec51cde3cc87368f731fa43f3478b8fd21ee2393c78b0e4d1ebe3ee87ae8f6f205c3db47b3902e1eca3b0c8170ec11cce40b87328ef320ac3bc4707906e1c1a126c83704991ed641b87b48f13210c3c4477b90861dea3ebc80d10491f1e41187c68e5320cc394400d906200322f9c81b0be511a63f984688fab1fc4234440b8fb6102a3c4c7d508151c1e3eb840a849b1e24126400d8e0e00326d8c4c300aa0d6c782473d809e1cf26d0c0551fad080e15482029b27035c7b543ad8d6e0eb26abc0551e612de61558da08d9f1acc3674b27827237f2030c2a700c1002626580088c031adc300416981b605a2374c6b50dd11bb635a86ec8ddf1ad4377412381b2048a090c0d902410c76155831c8203035c08040ff81ae03fa07dc0d701f503f606b80fc85870a9c16142c9854e0b22297c6b90a5d1b3635986cc8d971acc36546c98d661b22170c2a905c1079e06e81e6876b0ab41da40f981ae03e2368c6b30da10b1615382c485830a9c16047ef80ae1fba57ec28d1be9208602d8f468b170a9c2c5480b86860b12397c25d04b20862085c4b701a61cbc08547ff8b5a13ba16ec2a907960b723ecc4cf0e1d0b4e25182d28fa30a2c789475f8f161d7a04fc133013d1f262668f3e8f5b386c2794785889605ba3a5c1331f710f6620587ad07b11d26099868700da1cbe70d84f488bb3ea4279441b84163e7a02fc41b07c9001602f8d571f76355c7e1800487a3134c7bc43cf80b61c3a002ce3f1aae3764017800505ca017c17b8e4505e2391c22e8def01660f3c1e583e11ca212cc105872f018a1d2c3a4878b0fba209c3c286550be2393c2538e530d463e821e7c00505ca017c6ab82f11c8e38fc6ec82f71c8a37bc3e882a709b60b8425784d309ae394410e8e3102a2082c3aa8f7d0fb20f3c1e883f715c62b7c21284510f630eec3d3c7e10e8f20dc3e4445d854e017c34486871c9e39447db83e109a60b82171c03300d500166ab805f000a0b8c1e583e11ca237bc71f86870416202c259845c85770a7c15d42e385c63f0c6ab42e39c7e0b8c7e68d5685c7355c7e182e28e4b034c08542e38e4a1f743ae87270f161ffc00282a900be37bc3a3809f1c62016c26b82e305c239442598f96813f034c25b809e85c70b8c00247478e4a1f743ae87270f161ffc154805f0d021a243438e4f1ca2))) (q (q (ReplayFast.packedGroup 6 0xc69d8eb9026e395c07e80ff030605ec0ee8263051a1692003c0030362001c77381470b8e074a003c00309a2373c6c680bd000e0b9417883cf1db1001e6c68045000e366c15c8e57006201aa15ccd8d0286061401e80fd09560b8c76740bd800606c42688d8d1b9e011469d871f1c0202f472b814302460484007805b1db20bc425a8f0506b63b742e68db90b460a34236852d01fa03fc0c18e22817b1c844238eb9164e37a2041c47d08da18da001c0031c51001e01680451c910006003800080070ae46c680bd1b3600b4041804700d60cd472b8d8d008e0ae405e8d9b1dda000c77384b101061c8410f8f410ffa0cfc76e872b05b620cc76c848709163b3c777804106020f1c163433f843e1ff419a8e57078616ac19f43c385723bb40018ee70962020c2798837090e122c7678eef06160d8e1e3835f80820b1a19fc7211e82000c77383a3067e0c2c78a433f8572363405e8d9b005a0d7a19acd8d008e0ae405e8d9b005a3bb40018ee70962020c24782db1dba0cd427985ab067e1c847a0835f87420e8c18f830b1c063b3a19fc0830572363405e8d9b008e00b40354335808e00b47c842db805a12c405585b105b601a215cc0031dce38a415c8e57091e0d8a15ccd8d1c52011c05e8d9b05ca000c77382f91dba0bc476c82f71d9e0ae401680831a76162c19a833f061e01943d1871f1e160d7a1b1c0bd1b360b940018ee71b1a0be476e82f11db20bdc76782b9005a020c02380651b1a000c77382f71d9e0bc476c82f91dba0b9405e8d9b005a020c69d87210e3e211c78580e906be0d8c1e1830f066a1c3c2358475058a004418e43c3867e0f0c16084a71bd207c4777435f80063b9c7768d8d00b601641af43639b1a000c77382f11db20b943d1435f9cda102c6e7430f87be0f6c21042b99b1a34ec0528dcf00b21e8c4f6839d07be0f6c19a8420817b000c77380831b1a0ae417282f905e20bdc76e8ed91d9e00fc1a183630b160b0c24384a71cae0edc77780311bd238a40f880b3017a03a215cce931b1a0ae40228dcf009239b402181af01350ae60018ee70572395c247830f010636340358721108e03a475c81eb1bd10ae618780831b1a0ae46e7804500d60ae46e7835f1d250ae615c8ed900b23d7222ecf3d0e450d7e6c68045007a000c7738eed0e3e087c78587fd06be39b4205c19d06ad0d8e17f830686bf3bb40018ee70962020c0c2814301fa121c2548eb909ea1a24777430f861e363215ccd8d05720c3e0178de885730ae4767835f061e3b721afcd8d00963bb40018ee70962020c1ac8fb51e090c3e185834307390c3625885b106b2117215ccd8d0096020c3ce80031dce12346c6804b00f63bb425880831a6e34e4035871f1c023c1416a835f06c60d6415c400380063a4a183c03f0fe50ae615d8e0308560e9c19887b70815062624d86a10a29000e0418eed1b1a20e40018d9b005a0ae40a38eb91cda12f418683071b9e02940ce818902110c1e17283071db2016441583cb1c8a37a2183c2e51b1a0bbc1838edc861b3bb418782b88607125c70142b986060ae2183c5df07450c0e1838e57061a0b946c680031b3600b441c80831dda02ac03487211e821bc41818ece8de3125c6f943079b1a000c6cd80831dda1bc418384af09923b643958edd06220ae2183c49f060e3b742ef8519060e0c361888edc860f0c347678d8d0006366c041836f060d0c36378849f0006366c0418eed1b1a1cf41868edd0156263c181c3031db21d6625d872a861b177c18685188e7b1bc40018d9b01063bb46c684af0992132c76c8e6d0e563b741868da28e5700b405583591b3d1bc617282b886330c64297430786a202ac1928990800736343d08003005600c47b78e568007000c3d085df1072020c7768d8d060e39b425e872b0e3e01ac17286f11db2132410185191b9e127c0ce8e570eb20422395ceed097a3ae40418e1e860f3ae400187a10bbe20e40418eed1b1a132c3f78dcf0e5601ac38f87231c02047c39e8ed9060e36ac38580090a321a041028e57093608dc0f68eee8e57132c17286f10a3a002428c8ed90d02395c243849b0e163bbc10281ed01d21cac11b48399b1a01240228e6d0fde373a05ece3f01791e8677681471cda12f46c680490292395c75c80030bbe020c6d287599b1a00c43ae821f0e2701ac17283a28de3363478982eb007e3b3a001c0831dda363476e80030292051c72b8eb91cda00c425e86f105ca0bd4767803f093a0b1c6f483b71c5202cc0f58f65017a3cf43ad46f19dda000c187c1471cda12f46c680490292395c0188eb90106394a184c6f101c902660cb882280073b746c680031cda1fbc6e780a9013236343f78dcf008a132c0418eed061e3b3c01980690e3e380439e8ed906120ae2187c03f093a0c3c16383f70a3502666c682e505ea0bbc7678ed9007e12741638fe700b61c4a001c0831dda363402484bd0f42373c054835d033a04243ac875d1f0e087c04c800300c91e8677684bd1b1a012475c80831072368c3d08ed906063b3c0198e5380d61c7c70fcf0b1b4b3d9471447a19dda020c1ac87a11c51368e0818eb91c5208741038adc9073363417282f505de3b3c76c803f093a0b1c41c80590e270fa44154709897a0124054819d00d2387c08442b9901e3bc2041ceed1b1a020c7298ee70e12) (ReplayFast.packedGroup 6 0x123c40d47ff89121ffa7f5c4c71fd5400e2929001899e167a7ffc6c50df53ff6259868309e93fee02a830c8f5b1eb40844ff9840e042a7fbc6210d990d061a0856a818301540604f57803e3d5a7b5cf6b1f1e1d427b5c4971ed53fd62468e029fe719c41f24fef85fe3fba7f8cf4b0d853fbe1a0858a9fd71a7c28d4f05807a3c12773c0411dcd3fa633882209e0b12940c680fc9dcf061c7734e1d85d63c12073c497007638740734fe7836a02827f2c3f5017d3f8e02c809c9fbf122409a84f29fbb13bc79788329f0b016c7c24fdb8ed21e4a3acc2ef0eb13f062928fc09fb31bcc366474d8e9a03927ebc6150c013f56262859e800300b40004fd380960b527e8c5251c410c2e251830b06820b125afc19d16bd019e02580ab00cd3f3e24d86a50a293f3619482f71c053f1e1f0821a8fbb10cc13a87dc8ab7043c0a945518aa2156c24247798df21de27e2c6f904f610ec7ca8f430c2a3ef23bec77d0f2114ae35c852b08413f0e15382ab06993efe2138e449f7b15642a784849f77186c31584849f73110c23e854708a51dc60ac80970ee13ede23b846b0c6d1dc614485890ee13ece0e5810f1ece054c12e85c3037911f6143847c9f63115c05787378e6e1faa7d5c06301613e9625382c702f30234066417582f208f40ba4f9783963e5a7d1c44314dd361e7648d8705d63b4a7d0c2f505e6362a7cfcecb1b020be47664f97821e06fa08ac11504393e5613d86cc9f2702f42104f8988761de27c3c2671c513e0e25481009f0304440a541c38cba112c37641bf838609640df47e7884e3d2c3f34f7d874e1e227bcc10f04392e662cc8f6e96fb19c410d4b6997322df41158b68973308c41118b989eeb15d474c472f821e1cbc0de4f6f851e1bba783cef90dad1b6e2c48f070db53d9625480fc824313540904f1588521e62789c159101939b61198e6c9de313a43494e799cf21b1473e4eef81be3bb603d81709dcf129407e445b834a116c1b54edd885e1b0a76cc65f0dd93b3e082819e9d7321040f94e938662100c2274e6d81c205cc12581f29caf1dbc0d24e53884a113a724c4a9094a1b4223ec44308f938a60ac81768ef309ec7a14767885e1f9a0fac2671c521e3c14a8245048605dc0fa87790ecd38a63b287771c51391e37b85990c75391618b83309c7f15d475e4e2982ee092c0fa4e1f8c461b323f7c4490fdd37de08b8f669be715742a98484964f111c5934def85061b5a5bcc44916f137a613686110d8120b622787b91059373e11782949b7307746d5c0ed03f136962c086d89b4703b40a54d9f83ba07f26cdcf0d0d81363639a86c09ac33c3436143cf879e0caa6a7c4d1024135362cc828f037a015c0e04d3b885e1b0269ccf010db10ebe0f183af016934de0968e5c96f315fc36c4b278c8a1b5a4f6c4a501fd265627485b8908f03b40fd4845820a083a41cc31706d520ae2c087ee902315847a147f38f72113a3f7c8110db11f4e26686748f43134c7bf47738f7e0d9a39ec5890db11cae36c87bf06d51ca612e81908e4710b430586c08e271a3c38b884487830f0421046f18ca21b5a34dc28708fb191c36b445b8ee61f021efc7d310910f3e3c5883c81f712a407d43c3863a10821b1c83b0f6e0cc21afc10f03750d5e24f80fa867f0cfc1ab805500a635321abc33f1ac201446a7433f808e01240258df6800f130c0844001800201aa001c003000e0cfc0da8e92867f0284003433580b21f62184c5c50a310c061f78f4c85730ee44ca418389560c2c183408180ae1a6a039c03d01f9001e6f48d8d1d72001c7368131005e373c022818308b60ae476e80a900ca1c8438f88471e1604247498197010207440b5807305b6395a040ce47000501ce6c68de9005e001c7368eb90262373c02280a900ca1c84394816b030a366c03980808573060c22d8de91b1a3ae40038e6d026200bc6e78045066a3a4c15c806b10461c840cb8729108e07440b582db06be395a16dc1eb01c90ae67498de9066a060c2438d8d1d72001c7368131005e373c00182e505723b9c262833f0a321c8438f8149108e3c2c72b830103d6065c18442b985ca121c246848f09163b3c72b83631ddd060e6f48d8d1d72001c7368131005e373c02282b91dba0cd416d8ee706ae019403580a505ee366c0c18ece86af001c73682db1dce0ae476e8e931bd20cd46c68eb9005e373c02287210e3e1ca44238f0b164e0d5c72b819703a205ac1afc1851b3601cc052808085b70ae476e8e931bd20cd46c68eb9000e39b4098802f1b9e0cfc390871f108e3c2c16d819706010cfe6c680450e250c060038e6d1b1a04c46e7804506010cd600185cd1d250ae66f48d8d1d72001c7368131005e373c02280030152019410f87fd057216ac74985c71dce12dc17c84f285733a4c15c8ee71b1a37a401780071cda3ae40988dcf008a02a4032871f1e161c8442382db032e0c0608382071c510b6e0e981d1029205ac0738e56857336346f4802f000e39b475c81311b9e01140548065043e1ff438f8f0b0e42211c25b8b2705f20d5c3928e571d2613d40cb81d303a2089c11580ed133d060e1858dee82f712ac1af4123807e0b0a003c0071d2502fe2558041059102f603c8b78800f000c6c68007017a171c7c940bd800606c426880bf000606c426881290246003c09081291b1a)) (q (ReplayFast.packedGroup 6 0x9cc35880cd03f202347b246e783ba0a3c35a8f10857f166435a87d1057e20fc38e8a0f101a2a141cd89510dce0a6c0e585068dcf17ac2888e7f0a0f08d44f942bf8d6a1f440ee8269057e20345428951201a141c29886bf0c061ac2283c39b201219a433785991ede105c206828f0d6a178c1a68fc30a0e0af4285893d0dcd25461cd90090cd219bc2cc828f0d6a25544ab90770bc6141c28586e7a082413a2b8c5310d7d06b62178545209903ce51e8ab901e60fe438281ad213d11be1408a26835b1c1413486b508de1b9c266857120ce0a643c78f0312a23b745a581d1035a2d025a5c6b50dce09c45a684cd03c20fbc33d495184d2419c14c878f1e06309c5d4900d0456307c73f905703a115c623784cd0dce15dc38286b503ba19a44a8905503a215c441f871d0f022cec406853f035a3a522b8c2691dba06b474a853f057f2d3c80683f5169506b617285711e56121c25282bf093206b282ac1dd04e22d3682a826292a32d8c14087810f1a1dbc4a8909716992546138826302c6254407b81f888df1c1423790a7a0c2028455a909b1b8911be0ee828d043213442379061014207446e0443188623c6a852c2690d62428e30186270d7e1b04298842d2086301284fcab320c202846e98a27213b160c549509782b20694846c0971835414e30186270d8210b460f446f84e21ad40ee828d20a6098a079ca3d15720a3c84680f307f21c147b786eb0896425c237846b0cf6077484f849b093e427284fc46b051e1bac7b7844b08de19ec0ee86b108d60a3c3758f6f089611bc33d848705ca128425484a7213e0754850c10f02a1427e74b8e911d2a06b42d685451699427613981faa13708ac52950978e0a22b414786eb04d241d48378817a0c60a62285c25d04a6386a256c25d04a607f2079cab9147a42341728817063e0fe4382909d212e121c15f909b12a6427c8508b4103aa03cc28584aca1370afc243831f05ca428a84bc7050b361674846828f0d6a15b484b81e10cd217d484f8b410356426a5a0ce951cfe14fc5a0822b169d427e6138ba904563af41fa860b183d42763828817063e166c2ce8577211a0a3c13486b505ca1bb420a840d082e427c3009097090e0afc84e906f05321e4c38c8ab3214a42862528499214142961a6836f0b6a14fc507509d83ba427410c460183c2180284fc28f102e0c7c2cd859d211a1ad4172909f212e121c15f90a38952126c850c1ad03aa06c40a8509f8c0609a40f0861d213a086483782990f1e3c0c55986bf0d8214fc2168b4aa13b06dc84dc27304c5426613f829892a7077435841ad9c7a39fc7438e91060600ec09c81ac92a325444a98484a12f22b44548484902f15dc84682690ae24264382909717fa205c5a4853f1c3210b41f98c04a1330e84134909717fa205c76f853f1691425e606880d16991d4e0f086170ea54236840908ca12b1b0c849d03d107d42460c580cca11f18940ff47858cba1e12846c6b50fa209a483782990f1e3c0c845cab321133b74542508782c209c428f81c11e62064406c807500ae03b407a8e511e2211e4842c1df0051420e480822911a542061389039887240e283fc49b03fd41f62cd859d051e1ad483dc2711e223c8c0f08484a0f301ec066507792aa255c2a8504f8cde413a834c1bd20d2070283ac27303ba41c2839c165038941c614786b50cde19a470dcf231c36098a837c27f14a541b601e8f2c8b4f169c066506b814241846e050678502419a834c0570249419e13f8b589e9f0a3c7a7506583c2098a831c78f1e060fd455a900d153d40ce237846b0cf508068198200817f06147a880bea0c3289c04b8a92a0bf00fc164505d868a0e8282dc08f181941661d08bfd1d1d068612581a0a0af09c421a80cd02fa07841f3867aa0ab1334829c1630b4541462ce8484a09f19a4242504d80fe412e1ba8e44a09309fc39a50478b062e0a822c3810b69410e13b808f032541062cd8318a07f16640e485e4901b09a43b3880d107e091481ec71d0531392e01e8e4a902714f41c688131db940ee0ee901aa073023c0664edd8a7a3b72394c1cd0e5112b615f84aca06f1214817903582320862819c25d0329181e3038feca063037c0ba502f8cb2198c242502d839a03b40aa502b84e2072407b902982c20642813c5930b2e1212812c439019920ae144882a8f870b9c3e1473f8d5e1cfa7ffc6a31ffd3fee1768ffa9fbf12dc7ef430d85da0c3216fc2ed05bd36b61798daca047189c6cf4fa5894e3e926d2c2891b491ffe25887fe9ffb122c7fe4e1d809638725bec28d16f93efe1b88fbe8ee311243b846b184e607f216dc03705b5102e024840a8be71ac42f95021838e4082378c2870de1403e13a900e860700ec181400780aa001a3bcc43b0ef137a62168de8857300e415c43d185520f423f4c0530fd13c3e1348f0e9c9b01047264f9588763e52170c05b05c1364e0208d92a0430a3c2ce81130a3d407e213838908a9407613a862d03f9406e0878f668de3111c378501984ce0a4a7d2c2c108723e9280bc44308a54056114829aa027114c808c5470dad0d7e145835ea01f188c365484784ba094407681908e5309c40768729108d40361348722a01715a43675009851e16643754fc98cb63f221a3c67d1a4d0ce619c83470841401e2508fd0a00b0a3c050448f8062) (ReplayFast.packedGroup 6 0xe1c73f8f930a1e17ac1a285e4870f41bc13482990f261ccc37b8f9314ee2a4c1bd838701611ca606f86e78c0607fa2d3d06f04d20a643c9873304e6283c4068a850872033403d8a7713e62a4c1bd8faa8ae3143c2f243879cea1ca42ed8a051cee0bc473942c581ba42120cfc1c902c20a3c2cc900920d2135428f413f858a04fc1418269108d04fe05f81c9058a0a0c0b0826905321e3c781813f03ba1f443588ce30c0619f4360842f214504fe134828305321e3c78185a703921b4c0b086bb027e41dc1c3825704be067a1c3c2690d6242943018d3a833f09c47888f2303c2067c4569026833f09c440b8531033d0b1613880bf04d21aec0f480f30dce0b145fb870118520e4c81c83a518223a3c40981c709d62cb2162c6bb03d203cc373827120720e9405f828f0d6a3c443e88269070e41bc14c878f0f263c0c399857111a641dc1628edd173e2c345f38229072639d21c3c6b5017e1f44134838720de0a621c3c6bb017e1b9c13890390d6a1f440e381e901e609a43c787931e061ccc480907721120b161d2826917e62ca45d48c0d20a608a4031842f070e3d9405886c3058a0ca474f4901874a1c142188eb1150a2ff41c38bf291a71c14469457181da15c2373c0bf15721ad414785990dce205c298906f04e209a414c878f1e06067e73d86c2817f289c05f819f0f021e3c3b28f0304e62544559419f817e09a40cf8283108f0a643c78f0304e240e4845419f84e202fc0cf826916ce30a43c0878f1e063b7481c8c10817f067c05f884703ba2404513826905060a643c78f030eca077413986b103f2180c50780df0d8205640b8842320f124061348b6716a21e0440681590f1e30443b2827320c5211e58f80be901710bc6cd41638d72058c13141fb84e203dc31281fa817f289c05f819f1572283c3b88a92827f1bfc46940bf944e09a43c0878f1e06169c138819f0d7639ec36186c10c0607fc55c80bf14a6037c3c087930ec21e3478083f907e204fa05fd0390dfe10c46f28e7f030a02fc0668d971d4a10d41dc8329180904fe3788b25020a2fc4592822900c604fa2d3c271039a03b4423419f833e24042d381dd051a1ad4134846f05321e3c3b28f0304e61ac4131860302ae1b0421180cd00f62acc4058a0e8b4f419c480819f04d20a643c787651e06169c13989571dba254459d8b610a7e10e435f80cd0c0601ec6dbd03103fd25461348a0f211614fc4a88f868b4f419c0cf826905321e4c399878f1e061d9448086bb03d21b4c079827315663b742d3853f0d86108c066807b1c52289a2d3cb4716920e4c21c85a696c708ac73f490192022c7e0ee846f04e209a414c878f1e061ac473d8e9492af42345b14901833e0284830906704e209a414c878f1e06294c73d86c10c0607fc07681d313e608a46de48d3886239fa0cfca270d7607a436980f3033e41841398b1f0f011d4e3c78298833f1aec0cf828d03ba09c435a895704c61bdc32f8c1f1eee03320cfc19f144e028483082710b2a164484390770ea6095c0fc81fd01ae03b430b8d4f090a240484188d3020a36da3a9c6f704e21ad47918753115a1212843c0a120c23e4c6e285cb1b7941de07b908e833f1aec0f486d301e6067c830827308de09a414c8b1f8f1e1e4c3da8733163d067e0cf90250d76255a812c6f70c75067e83086bb03d21b4c079819f2049418e0fc843920af037c816ceed01994096833826905321e4c399878f0f6a09cc58fca77141e2a4c1bd81ad015e2a144a8c07b20491ca673a85db02a517a61bd82cd06d1067e0cf86bb03d21b4c07987290dee1bac3748257081a09c406681f9011e06340c2839d0bd11ca65138269033e25443948a5292a3419c14c472984e2419c134878f1e0639ec36186c10a62180c39484310d622c7c12b81270896254455a484783f215c60ff88470c0615c20cfd06120ae40b431e8a2720ce067c3c68a5304d20a4c11489f2833f27cc0cf8a52a05b143c816419f8ef61dbc0828229033d415e35d81e90da603cc513906704d20a643c987610f1e3c0c31e82711cf61b0c36085310c0607fc39480df08622c7c5718b951756050603184ed02812c7e35881d70f1a1dec1078103163d39ee211842f019a023c5424b1f8f1e3c0c3c6877b04e209a435686b103fe075c73d8845030a3d4458f5055839a211a826c1d70e81092e1258199041d3f0e0ef8f109ecb03d40ff4b419cd238941038eb08dbf077413986b103f212a483880fd02de00f436f40f3947a2ae40798b411eca0fe47c9d09b15693d961fc826920ce418c14944319e5610c45954f2b846a08a45d54b1f9656403458f419f908a092c0cf409b8136003c7b04e958c061b0273dce7b199a396c0cc8740983f09c45a6c18103f12d2e065808f1f252d065a0846f051a077413486b504e61ac413181f90c06055c06f82990f1e1d9478186c1084603347768a0e96830fe44abc271051a077435a86b104c607e407b8181019a10d431886690435255631881fc902f0724815908681e703cc1fc906f04d2205a4a8c649155124f67ae86df881a0332218c22b15c50afe301868e81e70fe40798ab9147a1b9c15f8a0f101a24f436f8430923714442adc1cb0ab510c633481dd0d6a09cc35881f9095241c43188431123524f60ee86e7141e20342cc828f02de0864206810f150a)))) (q (q (q (ReplayFast.packedGroup 6 0x354e21b855f0da1354614182989a7705640b8430386460c0a69bc4e70b71333e26a867696fb07745be470d8e1a01aa666cd5f1aa204e46b14c2d831605524adc4c512b530a61ba8c1f812e02ba60ec161038e0642602c4db02a12fc65f88e3b1a6e35b25f8cbf1026a04ec715472b88921caa3fcc8050ff115ee311857a831b09c40c680cc8b4f169c0c84bf79ae2397c0968e3c97e3354c0978d5c8a0f09c407a850697cf11e423f859e975313442d04b67830e07fa5b2c25703f92d8e3c2844b0e0a3dba5b0c2e91b052d666208cd1027a3362586ccd1196e04c4620495b898e049a218c4311ac9211e402854a902f33e4698813d18a91d4e28b8e0d098e1baa3a7c3b508411b5e1448b268d8b37141038dae8bd739946b281371c6902fe05f8a668abb157481545078116063a218cd5b025e362a0fdc1dd03f61f4435b895a85b709a436042918ce2049a0d2c62302af1be47ca40bf834a02fc1418291034a205c13a843b0f1e1d940ab86231f2a1b14368415782ae069440b82750876033405f86d305b618ac21881dd0bd607e2218c0bf0f1a3c041418ab514a6191c36b844915250b6e13a843b019a1ac40ff8f950da2095c12e803d0e06157c2eb85bd1ec207020abc1a5102e10ec13a80bf0506055c3118f950da20a443c787650d89055e0d280bf02ae0a0c148c29904ce283a0abc1a5102e09d421d80cd00f61e343c78765156a283c0ab826703ba07e406f817102b2289a0abc0bf0506205c0d28a0f04ce09d421d80cd00f61acc369829102ae075c78086af144e294c0ac86470e82101c36b415784ce055a0d2c81704ea10ec066816b0d6602fc36981e90af6180c31181a50fa210c43818f89031606346ef8e7f1c7a00dc79582db0e9e3cf405d80b31c1510c635987d102c209d42b081c9032203b4218829b0f221c5c5298ab50c8e1a3a0d2c8170af6188c05f8507034915ee13a8752834b09d421d80cd0da61c0c7c485570316063473f81f903ba06942bd84310b023a5c2d084c502a9141e40b827508760334045903900f6158459d8f890da2180c316862b05922c340ee81f901da0614423829b0a0e2ad2423c7930e662ad42838e791ce22a141918846961b205c59d82750876033435980bf05061b4c1488b5903ae2c7c2188b0d0f1a0a6a586cab514a6191c3bd8b0d041d2d6660f826296a303b40ff4b3b8ac21be48074b1f8ac24152586ca27020a27ca4adc1dd0fa20a2c35c903692af044c0de49519c9a07fa480c62703fd204e13390988ea710ec0ff80cd031a1b4236fc6230de63e520dbc6230d6105a6146865f043502fe05f88170c463e543798ab8823714c40bb40bf817e0e1c139811b03ba1ac40fc84a902d21f440db843b019a17ae01e901b01f906de0ee8273070e0a2c13187d103f21ac42548c2d12b641c410c810f036e1b7a0b4c11b03ba09cc0fc80bf070e2adc21d80cd00f611bc2f58f890a6206340b48263051a2d9c5a8873d9f0e099c3b287528bd702fc08d8ab7070e2ae40ee82730876033414686f504c6307c70a81d1014241846df8a27213a2aca08dcab9102e046c7ca862b0c363e24139843b019a02fc409873d051e17ac480856f08ea166c7b786eb089619ea480c345156a294c5598a9304560e0475845eb9f1209cc21d80cd2072062c1d089010bd639d2480cbfd20b6234e1ba8c1a8237205c05f88130e7a0e1c08d87028d8b1b14507411b920241bc139843b019a01ec55a8a531566283c115826720321e3c3c987650e661b14368811b0c5a2a142a088d2823709cc21d80cd0112023403d8ab315260e040578093141e22b41478f230da2055c12e811b208216747dd415783f2098c06f815702e1046e147825d03be41040e2802902363eea480c2730876033481c83a100f62ad45298ab304562ff414d87930f221ccc38c8717015e024c48086d10a62062c2da85771e9d24063018e75038e3bc44f9473d84e61cf455b843b0fba04fc7c480cd0a62158403d8ab511a741bc5298a0f150a2a7c549822b203210ac3c787b520951cf639e8ab69027205c4098ab511a607447c982730876033403d829b0f1a1e3c3b289008d8b09cc21d80cd00f614c43624901a0ce289c507826702b205c406f8ccf199a41340fc48d3a1360a6c3c9873304e640e421d80cd00f62acc542838d108f41840574817817e2ada409c0bf156e429c39ec6f515711ca607881f88d8b05d436280df03fd17ae138900b086206940e390588af72d945b18b58834b2ea41158c2682bf057c2bd81a48b4f1b140ff43878d6a1acc616413f8abe1b3a079c4490e7902fe07981dd0d6209cc0fc84a9017e04fc80d80fd007a283c066880d08722a12079c13f01e609cc134906f05321e3c3b28f03141e1d9c5428439019a2acc03d853f0b4d03ce09f80bf04e603cc141838703ba1ac40fc86030952406c13480fd053200f43c780cd1e06108c36045a78d7e1ca40ba4387817e04fc1c380f30b4e072c141826905321e347808a530de217ac1f88aa88bd71b4c35d86ff1f2639fa1c3c0f3050609a414c878d0f1e3c047818a530de20fd41f783f9183a403455a40f3827e02fc0798ab903ba166480d81dd0d6209cc0fc84a90dbe005c07e40f3817e04fc35d81e901e60e1c55c45e58e1607121c3c2730b4e072c2cc8a0f101a2a1421c80cd00f6) (ReplayFast.packedGroup 6 0x43c72f8049020e1d7410f806b005e377a026c0bf009a3e547c484a104f61fbc35a80eb215e0a3c79186eb0356098c2fc88ad1fb103ae0268f95004e18f43018ab514ce28f411880d5853620a43c8404d817e1fbc02680d5051e1bb422586eb0362009c0e38ab5032e299c5078a3d04623afc07590a714a641bc55986491e1e3092075c1f1156903568308027009a02842478dc51bae2ad43428dd507ea15d2026c0bf004e05fc0e381970c7a03ac5338a0f167a2ad451e82310726294c83782950f1a1e443bd87170422013406a84db0d2103560ec82310c7a009c59e82950f1a1dec107810319ea33dc3a0815d01aa04a40ad8eb50bde12dc55981091e1e137c3ab89591fd90e4e3f78ab514ce28f411881c7032e19a408781f182b605248288ebd1c8607c46f2415b82a2364c5c3815b0a5a0fd41d18bed1c4a39a4758909d1db5056e75e8e6f1b223ba4768815b096e2e42075c7ef156a03ac5b68dc51fce2d8c8198ab71ed23af43068a3c81d71fbc3378669021e352c55a814920a203ac6c7852d07ea123c1d18bed1fce3b82075c7ef032e15dc7b78415081a0e4c29680eb07910e4e75e8e6f1b2239640ad84bd0062208c172839307463b8a6a5c7ef038e2ad40a88d93170e352c6c7852d086a0f241fa8415091e3f9c7b74d8f9baa3f9c7794d4b832e1fbc2bb8f6f082a10346a583c90a59352e75e8e6f1b223ba4768815b097a2e4601984e710452e1e25486328a5b14b45c88b8a8a5b18345c3417f817e418401387ef014237145b6866902fe05248288db51baa07b451e417f804e0744050817f1b8a2db46e687ef0cde371413b81290d6a352c7e585a3091e3744236852d05ca12247b482151baa36ec6d7868900923fe20bfc7ef1b8a2db4334815b04ee1ad46e9848f05ca352c0bf8147029241446dd8db51baa12f401881ed208e208a0bfcdcd1b1e16b410a817f1ba13dae0198f6a8d8b121400b8100804f009c1fc909e891f0e8c82a40278fde123c14781c71b3a02fc36286eb0aee06ac0138a0f14ce2cf4837829915661e4c38c8ab7152614fc8224027851e1ad413d8f950c3e18547918263004e3f62362c48f0fde0a3c6ce81c70d6a02fc32b865b115a1b145338b3d20de0a643c78f03216642326e4cde920a51b1613d843b1f2a187c79185291c360dd401080130d7d123e8308d9d0d0204a452980a10d8a36ec0a38143104237346a58db5091e372282acbed1b95363e0a88dcd030a061c2d68d8ea07309dc21d90911f1136763f7905503a209dc3f790610c763f9c81c88d30742372a6c7cd8f1b3a02946e850bf8022003c04e4753893e1d4a85ec22f04662f6a731ce63025a35e285dc5670c3e1b2a5ecc0e11c6d21162258f6e82b7056c5ec43758bfa079a0d0c449012e0dd2082c105045a068442250b983d6001285bc62703f92e1e3058b8482b72e1c1188c2680fb056c03e81769e1f14fc78747ef8fde2ae285ac3f9074942ce8298de9156d414e1fb8a9e8fdf299c8298ab305063e2429887ef1525414e53380bf21662e2c1349052a167299c55982651dfa2a4a858c18b03a142be7c4827b087642440e8508b8f1e3c0c855908b156d42b613486c2a15709dc81c45fb89a617ea6afca85141e05646af8a92849b0564135824ca087158c82143758b120dd2805c27920151df60ec827f05261df410750a984f21854366508f84f2098a0a6c0ef0299308e252856a8afb15f426e85b69757192434748078ebe201a5c8c60f184517fe2ff83b303cd2db65c88b73211e2db25c8cb91211e2eaa5c8cbdb044e2e42853c1e5043142960ec81f2a147071c087828b0a3d427e1d18bed1d1d42763a58de6804f120c01381e6a137099484c47f98ff2152a7fbc4331fed0dd618b837506d5086e0f1821aa1330a0c84bc231052d423e111822b17112eae1188baaa11b02fc51e4fb385163eca38dc71b0535301606f8c04a10710dc84150898a1e054a829cb7320a62e1a843c5310c061b4208dc7650235420e2b2907f8c3e1b22148c28d052114a621b86cf0d9a15542b28528a0e713242425067a0ce0d7a838c1bd20cf097480d506583c6406a831c2812031416e0b08f210322416601e849f01fd415632f863b034f06c410e41a3834e09140d150539dfa2e0a727c0411c9d414624d8632a09b39fc112c22516da08bc5c84225844a08a45b950378326064401e8f5aa06300f40fc4c0d8c5a303460d502b822607127f0c28316f105ce13381729fb3166c82847138c8e1c4a7d5c26702ed3e4e7ae805906253cae4568028981b3c140ff48d397fa234c60640198032003c04841259eba049260dc2750c5a10cc3684bed9e56306c1c98bec9e570e047954f6588f2133483980289acb04cc6b2429384fe0a4a35fc091019905b60b686be9e7b127c83f4f2b86f62fca778cf6f0dd6112c76cc4d50cf53a5e13980731ea1015e0e081bd00ae3d7273dc1f91ac603f2715c4a50ad9189608981be8c2f07743128617206d385635c8fe08fdf15fc1c087ee9b7f1adc8324125838206ec268812489f309d43118fd8872f13e41cb4179887209cc0bc43df87be0f52394c2730e51366e13382989b2f07f46b185f70c6101ce6b1807303f1360e1468ed89ac707e425481fc9abf0a2404b858908920dd418b845a88131ed43a3832d08120eea36dc4490db5)) (q (ReplayFast.packedGroup 6 0x2e9c2c08ba285af01b43ae87af05ae328247fcb5b16ae19145ae42d784121ad41e982d7174e2e8c063857f192d23ee68d87879a1a0bac62a451381ae097c12d821702a6127c34f86b90d6e106420e9099090a0aa41f288fb0d4a1a9c2898787120e242468d88ff05d632946728d0907a6163a47fcc43187a08241e988fe91f7054c20c841d05520f9412f825b042e24143c3890711f624266298d1905d6342a47dc6b511f608241068ca2920f30fc65e82eb19752416154825f04b6085c09482e50a221f5c3f88ccb0832107415483e50d6a352410488fb920e23fc32289048fe31acc35a86fa8faf32e46518ce70fe233ca3c3c419083a0aa41f2825f04b6085c35a88fb121224443288cf31992081c659469f8d6e1ad4263869f0ced195664d874b1a89182684b8609193e32f46438cc704160f4c0f78b6a8c131a1c104860919623214653848b03de17c43c38da08c131a1c04f875b0fae18241e98d170e96323a304c2090d66031c5d28b6b0caa182464c50b399f21a1c6a450af8d3a346a84fc4cf19b9427634e8d30a1331ae435b80d7054e12ac2425097896a12dc65e50939a22340c1758c4a872f12342458d0886070c0c19183969e1b0e2429e8f0ca12312341748f70a11b12dc27a42d780a60f4c16b47ad896e1eb2149d01706660a4a82ac28308524152845c425202d42162c0873e88bf09bc29f8f0c81d308ac1494037816600dc05d873903663c2c3a8845f01d13e46059803901753c46019813d096a3e4441b45eb84e23c440b185a287c70f8c3d0412b8bd604c40958d5a9c5f07ac0f68dea8987061483640d1898638ba01dc03b01a141ae216861115e93c1e14184471e0e3542830c2e1042d417e82f89c30706273282fc39107162fa2731c4431cc526f61c783951379416e274822d0d25415613490171b2e1f843f58f030e3a0b6c34282969c13382416d50518c1610bc35683a7087e394c3ef87e10e8e3c0c1dd86c10d7a08fc19087889ac309a429f8d611b3521263118848a09b0df42bf8459208f16d4822c7190fc941068098298a04709947f85013870a1e52808c28f0dd53ffe1188e5a9fe3115c199909883e3099411881f08aab155418c4fed8456396a7e5c5650c521b427d3c265212d3a061448d969ad735ac17b82f11d013da62ea8ffe9e5709e485d4f1382ce4102079c28901e53c3e13990229cdb09ac7364f0d88523fc269cc4431a72114a779c26f0d813aa622189fa9d43291c3788a6e9d13110c21f8ab09d070f1c0fe4e6f8886262a4aac4d709090d2e1a589549aeb109c2128b089ae735cc1748d749adb0bdc7384d6b9d060bac74442c39d420bac754420184020b0a6b4cd6d1ad20ba46b5484984ea1b423f9c7f31091398e80884549a7334e43ef4e5f888637ba72ec443050637b272dc4571c830ccc14d4e338042004c0484e2d88761b426fdc2830e7d379612e81dd20d1375e1398f509bab158460d4dd3884e10945de4d5184d235426e8c4a50ae5373641b8f2f1fe902d61d980b49b8b109c21289c8932308a414d45ef932217bc4c74dbb89423e9c2b94d4b9a9627126dac429084a2f526d7c28315e908060208200922f109c21289169b3b09d47dd86d09b2f110c8094d8f9b2e1d3e0ef825f03c21d3a162c273058a07f26aec4390699356637f867d087610826aac0d701b20542251c0d70945352e1c189ce878b10a421389d087830f141e043578e8e0eea109c3570425128e06c814a8583128c16049558946417a114c955045227dc11589e89a6f0a3433490a699ef1ad40ee8dfa999b10fc229412f99ee352c69b812f027633326a5ccf7027a04cc6664d379aaa04d47164cf799ee398c0958137199933de7208e33026235624c8c39107062642100c271007e080267ac4b109e530966128e5b1cba04f46ae4c25984a35b40998d66984b04d40988e76816b077c05a4c09894a07fa5f6c429084e2a2a5e2c429084e2f125ecc2731e4642141314b919e1a0a6a5b1c47708d618c259ecf8b03fd2bd6134909305b52bce276869295df4034134873492b33c0c3b34229846a08a452b495593d629ac1168a4690532264439876711791fbe7898a028f2f28041158a128ea70a043c08d9b142917be1c58af6897b10a421384251811123e0fe85f50727358c4aa43858f72115a1bac43f07a90d5e57a826f1591089624184790cf5084e5798aef0e462bd2108c3851a6d07c61418797164d06ae1418ab881f710cc30c86cc804f02fc01387ef01f60a3c0e9906a81f703ec0f881ab209903ee0f881ab044a03ec81c8a67147a0994845829a835707c410881ab0fde18ec32f8211004e1ad407d82771e4641ac0b0817f04c6078c0f2821301d63f6401280171e55084e0b0905b206e1aa2108c1f1156603ec6ce82130fde09dc01381d302c2084435a81b1042a1c42109d0bd16e608d45c44211804e1fbc732820f1c861d4c75a84e91569083e0968d7c83e3009c4f941ab956a39fc85e823516e505fe08b821c81f7009c0ea80fb209a27ca07dc0fb004e27cc0ea8a67156a08d473f40fb804e27cc01381d50fde197c07d8a67147a283c0aec22f17b103ee07d83570d51056e10981a881d7126425086a8804f02fc013404d868a3a3a013c02701d60134084cb6d1cfd041e00d837481d708140268129213e0b946b8906b032e) (ReplayFast.packedGroup 6 0x1ae420f84ab0bf6339c0208c43029233ac03a84b702521adc35982dd19e2047c0768187170e33b43408fac85bb12dc2458ffb09e633a42d6830b19d9047e6c982550d66097c34c83c7091d01d617b82f119ca339c2699098805b01446218cb90092328c16b814919d604a412a825f1f361d7410f802d00ea0b9417b8ce51b26031e741817a80eb200c645402d85ae05240288ceb197204a46518f9b1e161fd43ab8f41096e310c0e68187030a33b4630802d19ca01d417282f102f6339c1e3823919e233bc34182ec80eb122465c8ca31f363c2c3fa863d096e1f5c279823900db16b4677402d805a12247e640658652380a028c2d7029204a403a805100da33046558049098201bc3ae821f023e340c019806b05ca424c17a8d1d068607a400780651f060404696846b0b1e0f2c7bf400f801e324c16e80c686871acc35a872d0d0234c42f086fc823f04a40a48cc100de1d7410f86b70d6612ac0328d9303d21cb434086851a5a0f1c3184065829233040248129030a071c634802d00ca02940508c7e80db0b5c03a805104be096c10b868700da047c0858343193e330c10584890b5a140c5d682e505ee32ec1fb817a8687047c085868709660144094804900de1d74785821f0fea0bb439681e906860b8c6824343821604a46c9818518d6000417282f90746347a08fc6870966014409485ab039a047c27b84f105f20bdc1788489046e0d0c68085e11a190d0e2898d92846f32fc65d8cbd1fde330a08fc6870fea1fec3fe8f0b023e087c0378c9f008e082c11b82e303d2364c65d406d80ea0b5c028825f04b6085c0948343039a01b404fccc50b96332a036c06d0d0e12cc024806f104a3c2c17282f705e21fd42788487013e144e0f4872c813f1ae435b80d7013e364c36284cf1a0d0d0e036810b0a26122465683431985144e34384b309e21fd4785850300de144c66245038d0e140c304c0490e91140e64f820b175a0fe45cb406d8d0e12cc2d5810b00da330c64f8cc50912144c27a87f51c021fa4281451385e2140e11c8cbc80db16ac0858687096601240368f0b0fea0d0c6578cad1f5a0bc411c8ca682171ae4359810a868701240368f0b0fea1d7410f868709661cb40f483430e9201ac0008fad090e00ac0808187030a31aa1a1c6870e5a07a4024806d0eba087c17182e505e2027c11c8d0702f60f1c64b874b1a7d08e635c86b52001027e31e8419083a0f9467f817b076e0f1c30440518292312c61f8c3d096e1a1c04f8051067e313c2678c4707a608e2028c1291f363c2c3fa80510d0e12dc41284f105ca12342458c4518a20f1c0bd433f8d721acc2d585ad189a042e0c38e2a813f04a47cd8f0b0fea12dc35c86b70d6a035c84c8c45091a42442788c470b560aa424284a5189a16b42cf8c4e80eb0b5c0a4825f04b6085c09486b70d6a01d404f80c118a5027e35b86b5013e3324060c4d30215027e024819b09a634bc659809f0eba087c1718d0b01820b940bd83c70ca90b8e17b82e28337012415486b90d6e1ad406b9099090a121c254819b067e042c6598d450d123fe219fc6b70d6a0cfa0cdc6b70d6a066c19fc10b1a5d066e35b86b505ee342c085c3e10cfd01d616b814904be096c10b81290d6e1ad403a90990216242448390930cfe425c1e5823903330bc417b8cfe82170cfc35b86b5068606646258c3f18a631141038677091a1a0408541998686066c0cc43438d6e1ad46558cb3194e329484b867f0cee0f2c34082d51f5242420cdc20703361d0c04f8d1083371adc35a875b0eba3dec10f8f9d00d60f2c019867f1a15066635b86b5198232f46648cbb0cee12340198681103501d619f82d70292097c12d821702521ad42578075198230fc65e8cc905e2066438f821f1c021ff416a8df50796331c34c867883330bc4035802f190d01d619f82d7029204a403a84cd1a5e314c6598d1905e2027c3ae821f018301ac0178c9a80eb12bc19f82d70292097c12d821702521ad426c8199040e30f46558ca7195e0bc40608c730a0619e40cd87f50ffa3c2c700821f000e210c1ac85831952144c65280410002316c03a818506860242289c2f11e21140e65382f108d612bc35b86b30796198416a87a90f5e3d043fe8df5196218c41e383b7194a12347af4199895e052409487250eba1ebc0cc83cb0a06329c0638c8e8a0704a416a823905e232ac0638c92847304a461e80c71875066609484af0e4a3c2c3fa875b023e11ac0a486b90d661ad433c8681215e06640cb81c7039615b411c85131896313c62682ed891216b42784239895e04a411c8c4b1f5a313211cc46b095e208c11c823683331ad433c8681025212bc3928f0b0fea1d7410f875b023e3dec2358149033606642d581cd0a06144c625909105da13c46228c49091201041858c4c8a2704a41788237212607a46c94503825213dc625823700d608e60f4802b0201066e61e8cab05e237d465a86951961066635a867907f21ad433c86810d66144c0cc8c4f1a560bc47ce823917363c1c5ce41998d6a19e40ce819903361a7c2818b9c8d3f160436d8ba08a271ad433c8b550a071a7469882f118a90b5e12f825b042e04a420c841d02a61a7c28984af0a0613fc26284c907ca0b5c3f88d4885af0cfc12d825f042e334466a826104b606f435a82d7193e331410583d311fe))) (q (q (ReplayFast.packedGroup 6 0x66606382e50002095412f819d0a3a066482c8e83018e0004172819d0a3a06647828143083e104c1a685db11f50666000841f08260664726834f0ba20d520cec0c70002104c20e819d1c9e37620cec25504be42da0ccc261083e0954209856306a6177c0c940c78332050c172800104aa097c84980c71c9d06660a182e500020664727817b046e06660cc8c4705d231120a1c2210286067417282f9060e0b5c03a813d026a0b845028cba85c3035c255869f19710b5e103817b0002393c11bc25504be3a0a103c6810d6e1ad410386551a15081e3438ce48147081c02d80a280eb0aa416580010d72107c20c841301ae0b5c72684ab1c9e42642c5817b02d61a7c2fd81e9095e133c18f83b7046e01d46a083c71a7e17c4309881d1e163e6c6574075a13212bc06b84ab0d3e0b2c00082e109e20bb42d583411dce01d467642e18b160c7c0008e4d02d61fdc3fa873b1e160b8429085ad0a950b8600082e11a3e3b9c66b42e188320aa406b84130d72107c25585fb1fde000c7cd8cac846f08dc66285210b5a1fe417642d78002340416b8d0909c232ec385805b05c208143ec83cb07c2341c68584b108ca17c471844e1820612dc02482071a0e11943fa8f0b0e4a08140608ca5041a342a232c2ed072f341416e8cd285af0aa416580010d72107c20c825b0826097c06b84a90d3e17ec16b821919ca32ec1048ae70d463432183c19d05960b9435a8489060e340419fc3971a0a3da4686430782f60f1c2894221833a0c2c1728001189631147268e4f0b1605ec11084e50912122c27084e3189a31442b18627165d08860ce8c452132133c62784190552035c20986b9083e12ac2fd8c5305ca05ec1db858b063e000472781e91c9a05ac1858c4b0d8a11942338221189216c41e38c510d06184c40f88050a9619fa110c6c5033a311484c84cf189e106415480d708261ae420f84ab0bf6314c34f8c3f05ca12bc0008e4d0616312c13082550d6a3fbc18382210326200439d833f1e161fdc34a800b0e4a13c432388da8d8b035c0ce8c4509561a7c61f9099099e313c20c82a908261ae420f85fb18a60c2c62580d305ca05ec1db9099095e000472781e9078e314434185f10c26207478485210cff31347738c40844342642678c4f0b160c7c0008e4d02d612ac1858c4b04c209547f783070326313419f8348833b050c17b80d7033a1a7c1798c3f0d6e1ae41548485099e313c20c8413083e17ec6298c490002096c12f8c3d04420834620833f0cfe1a560998c428cff2b94260c5e118a906760a182f305ee0b94624810d89521294235848d053e096c12f82031e8e010c02d8c3d187e31346288c39096e081c6278521033a043462982170181043606985f1041a11a43af810c82870c2c0a18c4a8617035c24f830a866b178469842078d721ad426783350b9a167a0a1c2e5001f33ac00086b704b61acc35a825f1956010466082170262081c57580c11a5e130400781430d021a143228d2d15c212a41f58630828704c4359800115d22b9c39683f703d22b7c7ad86111a59030635b86b5018101063858fc705c10006000804105ca28143aa406d8b92346a020c06d0e9619fc34a80010286051409480d709ae1a7c25284a919b21b140204757808e0b8a020ccd119be32843448047008213da362ccdb0d721ad42d585ad0b3e337233fc67f00da00040a180d70d891d56036874b8002050c66a4743806637f2362c4ab0d891b6e2528cda8d8b335434fc6b90d6e0aa44aa46958002050c62041b98b3e172462a406d8002050c6208001028605140368cd882931ae435a84d10b52167c0dc8c7f06b634742e48d3080db00040a181290d721adc25a82f100da0a9c25590991c42135434a869f1bea1b1434381491a891b167d684f70b561b141a0c6b90d66336c1a08cd68d8b16c466e469f800201b484c84d505e2050c3fa8e0119c21fa465046958002050c668406d80da00040a1867f19be1234019804b02521adc35984a905c6206c39086811e8218c41db858e8cff00040a18cd280db00040a18cd302520bc4025804100d9198635b86b50cc101b624584b51ee220dc6fa86810b5601b2330c4d50ce9195626983e10ce9163e24682f71ebd144e244848b1a6a348c7f78d168a073cbc84643358d72098412d86b5099e0cd40dd85a88217170408544878c8a35221a1cb69171a2dbc1138bb486171ae435b82a920e50bfe01e81851ec10b762ec810a85af1ae420f84190826342c67f82a90bf5060e3ce8f5e829312ac35b86b3078e18c43518d48823f1a1c7cc806e80eb42642d5810b00ea32f46898049091216b468a84cd1a321d24172817b078e323c3aa8d1680eb426425582a70d72107c20c841301ae17ec26780751a8216b40014075a132133c03a8d33198a1224024874905ca05ec1e38c970eaa34fa03ac2af0b5a16c411b8d1f05fe05ec1e38c950eaa34d2036c7f119f1014635986b50d021bea016c6b517cd0006094825b04be085c16b814900a2310c65c8ceb009212dc0168cf300ea00046728041091a1adc35a883709ea16ac340810b102a01b467640418ffa087c1714001988605246758075009204a435c841f0832104c06b82a7095642642fd84cd19ce33bc02087f50ffa380410f884306b20004674818318c1010684c84cd19de106406b82a70826) (ReplayFast.packedGroup 6 0x3c2426690910c7e349216fc00919ad0b5608584930a62014c01c8009018e000435b86b30b560b5425a84f3029236a43fb8e4b076e0ee47a085ed1bfa348c351863085ab042c00482210596031c0008d1d06460c4c57b4149892612d427987f71e8237f40328c668217014c0048221018e1ae435b86b30216347c252856b0b560b5468e84b51b520edc1dc8d230c621a8c693410b80a6002411080c700020fcc16f810b095611941dc8afb11a213040a48d288983000435c86b70d66035c78284a518d2121427e856a8957095420990788217002411083f305be014c00084b509560c946d68b090b620ee466f8d3f021634d2255c05300120fcc16f84db0596031c000846507720c4c57d42df8d6e1acc25486310d021a8c3528d3105be34f40008f0518e10fce02980090442031c0008413083a0f2425484ab098613042708af707e62c42270c001018e130c26084e306e21382271caff07e62caa270cb1b07e62be2261c3e715ee2bfc1b88af88983000435a84c1098613845928371162d138635a8645165a0dc458e44c3962a191458544c189521ae435984c10ae6061c67086b50d2e3362260c6b51a521a5c00144ab876e1ae435986b5096a36a42d5856b1a7a1a8c37e448b896a16cc41b4465800234d47828c6e87b313f437d43538d721acc16a856a867f2c4c4668b09090a182c2808b10866b1acc57d8b050c162c0c3538d2680cb00d403242d58b9e349a168c5cf18e1052624f800101ff31ac7258cda80a7014c0048c9105a208840638001082610741e484a9029203fc64942d180020c8c1928c951e0a31620a4c6a50d6a2bdc5888b1507ce2c2c34b8645193503fe35c86b3096a03fc62c8dad0b5616cc2b58c9481ff00047258c8880a700241108c9100a61adc35980ff0c621a8c64e40ff8012324416580c700021ae435b82550d66097c06b8c9903fa0b9c07f8017007a121461d831318b21d642628c9680a7000412a84130d66097c20e84a50952358c64a8c9907920c8c5848b130c222b5a015c5850afe23543038b208013014c19a802b018e05240048c5519f2122c25a8df50fee1fd43fe8f411c020b42004c1490012205a168cd0d043e1aac3ab8c2f07b1052619a8053091600ac00480c700021aac16886810d3a30d4685814918a642443fb87f50ffa3d04700821f07b10b4624584b50d661ad437d85ab0bc22d6427987fd043e0b443448ce508ca310a168c4b509e61ff410f87f51c021fdc7a086ab0d661ad45958b37166a10a46cb824719a60f64620414999e604f4629405380560024697909d005600246978d03066a1adc12d86b504be0cfc23584a50cea19dc69483cb1956085c6258053018e00cc1a98b5900d61c7c70082d505a212ec0a48d2a86a70d4c69583978b9a0c1a1a9c03300a6125430180c70002097c25d82d50f523d04701832918d206143588634867f00ac0048d2f066a33ac681860300021ae435b82550826097c20e80d703fa0f2464980ff03de0ee400b8ad9090a312c26a813119810b862f082e0866b0cd40048d2d0952000412a841319b2392c06643358d6a0cd42468489067d0cd601580c70d560cd43fb87f50ffa3d04700821f072e33c46198d0906a631441ecc4b500663d7c3ab8fd31c3a380c1d38445062e10ac1ec43978056031c1cb84ab191a311425fc04b1005001e7008f0b0d721adc35a88c9160e121426a84cd1976341c6ab8589000d12ae25480c70d6e1acc2558631076e0aec2c78039187512ae35186991a910cd625a80c70d6e1acc19a84a9072e13cc27a85ab0d021fc431883b71a1a327401c82bb0f4a1c9c62a846580960b8a1cbc4a9096a00ac06386b70d660d546798ce519161a6401c8631076e0aec3cd8e01072e198465183cb00a60b521cbccb9026a310a1aac13d026630fc25486b70d66314c34c863107d6198219ac0c719e20cd41a9c13d18a10cd627984f50b561a043f88d4685cf2c1457d861115a900ae173800900560cd466c42e785ce00ac004835306aa04f42608b5886ab33e42f08cd086a716ac25f80c7106e1fd470087e91946031c2d5835506a631521aac0c70bc231042d5835380963c42173cd0d00561784669402b85ce00aa1a7c3f90fe10c266408d05009e123470b43078d721ad40d88ba8833b067462642ef891a12241cb402b85de00246988d431a1a338c1848d3d0d6a3ca406380010056392c63883291fea0c1c3cd402b800200ac01a80fd06830614638430985ba338a177c2ef05ce0c242d68ce305ba34f2184c00905de0b9c000830900a2205c59743098d020bbc17384bf018e343424684ef0fea0c1e70087e919690be6676813d18990bbe0048d3105cf1ad4359870085c31a8c3f840518c7a0144859423784be07f20cccd2905ba3362004c311001101be098806e80130b9c11b8001093e0b84063826104b61ad40cc8009037a2c345838b010b022b4a173c001093e0b8466e82378bbe08dc1d2419d85ba31020ccc5db19c5050e2808484818f0b9406381990b16050c173819d0f0d0b9e17382ef05d63402173cc4905ce31120a1c2e50332162c0a180c7188e33fc17a8d0f05db067468d42e1898a0c2211bc2210002107c20982dd09860d520ccc0c702860b940cc817b044223ec0cec6b30d6a0672110c001083e104c1a78f050699067635385db0df5)) (q (ReplayFast.packedGroup 6 0x88424f8353093e00b402980090442031c00086b90d6e035c68f804f1a4212ec2908067090a131c2658d25197e0204633906d014f061466b408181a6124c15086b5065201943cd8e011e1203442f886410c96348c3528c1680cf00b40048d1f009e348429080530926127c11080c700021ad400b8f2d02d6019c7258c670652019449289130f3e15fc4234067805a0b7a027c02d0012013c2e18d26809f1ae426286b50b3d00b635c86b500ce00b4262859f0b8e170c671402d80ce014c0168323064a013c00080811e0a16f463840818102014c016832319b502060338053005a0c8c003800904421ae435a810b05ce029c694404f8012088400086b5030e34a4635804f1e52392a016c06700a60024110802d010233640c38d290d6a03fc0da85a481ff0c1c6608493018e000435a8c7f1e5236c472587a918d23d040324081805a002411082cb018e0524033802d01020c1c0048221030e001c2d980a7998604d46264081805a019c027c0810d72098412d86b50b3e169426881ba805b019c0048221018e0004027802d1e0a042c63480a70102315a016c06701fe172c66c806701fe172c02980c7010231dc01687a91e823fd401c8c88810300040408cb70576001a07fc04f00ce001c0048221018e1ae435a85ed05ce34c405380ff05fe317409a8c3681ff31d409a8c38814f0b2c15b404f8b56019c02980070012029c02785ed1a621ad435c806705ce014c063883301fe1e6c70082d485cf06c426885a885ab1a0406386b70d6a332c06883cb0fa642ca027c5ab009e00042e58cd918ee020465b82bb826a3102053c0670b7a029a07fc4b5091a3f72053c0090442042c671404f809e0d6c05387c280cf019c07f8007057633742ee8d428577313c695813d19dd0ade1ad82b680cf03fc004805304420aec6958cdd093e061c6998493018e00047258c6d006a01943d2872700ce313a15dc05301fe002411081871a660c8c16580c709b616cc0a4c31317d103fe004822100a60b2c07f83590292031c15d81871a5216c41898bee830f1ae43598c2282930024110805301fe052402980011e0a0024110810b030e0b461928c5e830f0d6400482210596031c15b41498012088402982cb01fe0d6406380010bce05242358e4b05a20d64029800904420b2c063818682930d64029800904420b2c0638149030f0c8c15b414986b2014c00482210596031c6948149095234d40c382d198d60c9415bc31317c9061e2d583590976002411080c7007a06147b083090d1233b20a4c0010d721adc06b8e4b090a31ac192891281ff0d6435c86b701ae127c0a4848512260c8c19280ff030e34f42ee8cda81ff000435c86b30ad603fa0a4c49f06b2031c00086b90d6e1acc26581490ad60aec6618d570f52336c7a08e4b18d600d419282b717ca380c28083b7092a18c469a42bb864616bc5ff4149893e031c00086b90d6e035c2d5814906460c9407f818780023c1416840538012088435c86b300a6340c24f81871a0a15ac2e78d0c830f014c68180091a021ae435a81870b5616bc7ea8d06830f002468082bb1a0e0d640c342bb8a62014c681849f0012340411080010d72098435b825501ae1314242801701fa0aec6318193064e171c48f42bb8002014c681849f0575061e0298d03093e00246808221018e000435c86b701ae0b540a4cbff17ca244c27e848482870c9c053839882171ae435984a5030e15ca029c00719ca04f4622402d809e0d6c42140078012014c11086b90d66001c68284a50ae6061c66940078012014c6808221018e000435c86b70d661ad406b8531005a340c25a84890b6613cc3fa814311922c1457b8b010a8a0c9c5658c63030a179c0a480071c42342c0858cba8293031c00084130d66107425480f707920b9c6844143805a002416583128217380478582a101a63684068864f0ca23c2459c8535162900b60298009018e000406b849f005a340435c86b7119212142628d0706b22be2016c49f0012014c68080010d721adc06b81490216050c2d78d07098a00b4242410b81ae00040048053093e3404110810b05ab0c9c63182bb9c96334a0a4cd010d721adc27e8d0d090a170c6838359119d050e0a488d702862cba0a4c50d09fa2364242410b8d021ae435b86b30d6a233424283d91a19014e00482210542031c00086b90d6e1acc35a80d700a600e408584930292127c15d832315ee2c4c46688cb162a380c242879b095e140426284c709fa2c4458785af0a66350431f8f088577052424f810b0926014c01c80090442031c00080d705aa0cd41db82bb0f4a1c9c2c38c48866b1adc35986a50c610b5635c86b708261acc20e83c91a460cd41dc833f1646234429e848509fa2c820a4c10b00a600e40048221018e000420986b3083a052425483c905aa12d41f98d2307722c8c584853d1b510fce6fe8f2f09150b5668e8d2d06460ee458441498216124c02980390012088415080c700021ae435b86b30d6a035c16a81491a3a0c8c58988cd11962c547018b0f0a6612143cd85af095e3c2c6958f091c4213346608d2f0c9a36820a4c2d502160024110800102920c8c2d98b0e829312d4085849300a600e400482210542031c00086b90d6e1acc35a80d705be392c0a48c670b5a0ca40328d21162623344658b150f363d0429984850fee) (ReplayFast.packedGroup 6 0xfb4585402b8006003c2d98009018e1d0c7a087f71fbe00ac09e8cb88057031c004800f000616cc3a18f410fee3f7c191836f0442000458788370962027a007c00706160aa4004800306de088406386b90d6e035c01680351a0a34a4019832518d6003c69984cf090a12a469a802b198604d40248cdb05fe320405480690e423d0415c8c94805700d4003800f1a66000402d883119b5003e01a8d05000e0c2c694848d053e000c1b780c700021acc35a80d70aee16c4258804119861a7c2548d3500a2003c2f3883716022ccc59887f70efe2c641f3802a80a300d46828003000e0104661805b00021c2c26b8f85005a0c94635803d030a03e47a683e11e91010601a8003005a34141928c6b000e0c2c694800900660dbc11080c7026a1c2464082ff19b500d6016800306de08840008f0502160b44001836f04420102016c00306de088402880070616000c1b78221005a0024019800700060dbc11080c7091a37fc3d28f410e4e1fdc0338035030e01942d58cf4806b019c01a800880cf0024001836f0442003c09e810b19d9003e003830b0012035c66c8cdb026a129434f8cb6800f000c1b78221000e003c0338d12801f001c67f800f1a22000c1b7800906260884063800106462bdc09e8ce6801f00240038cff0066000c1b78221018e000406b849f001e344c24983231c061e7c402806f02d6020468a80750b5638343538d1a810316bc1a4406f800e33fc001800f1a260c8c0048033018e124c701879b1e16127c00086b90d6e035c7968017090a131c2658d19197a01bc67340758d721adc2628485123e170c68d400f800e0c2c001836f0442061c2e78d1a80130024003800e8013001c0048c4680db0d7463d406782163352004c00306de08840048c4d02163102032c2a900060dbc11086b90d6e035c252810b213e1212028cd050083042c669402d9a52042c66c4009801214c4154800306de088406380010d721adc06b8c4b189e31142d984cf064612142548c51005a01046fc87f71e820ae461d4041989612dc2598c3f18a6016c4188b59161e2c4434e85ec805b1a2462140098006031c00085af189631142588c41005a30dc6d688330f3e1f1c0048c390d2a30fc0d78f84801316bc004402d80063114191857706de0884063800104c2096c72582ff08d612a461c8c5106ba2f940168f4d00b630fc0e28b5e805b0f841f68c530d063002004c35d0285000e00380030012312c007c30b188d00260018009000e003c688800705d9003e001800906160c1400740038012001c016800319fe341c11c85c91a19000e01680090006001c62386b90d6a313c26781b8800700b4004800700823454001800719ce04f468a806d1a36031c000834f1601000e01980030912001c06386b90d6a16ac66a8397197a425c0248ce70e92346426680990b41013e09a80490f59010601680090006122418280a3060a136c063800104b6097c677813d009e010410b8caf198a2b74105819a809f135c2698cc50c123502016c0090006122426d80c70b5a12c40168cd318822d6427987fd043e1d5c650402d8012014425880030b5a122406380010d6600b40338f41060a013c09e8b051602178403a803300ca3fd42a28341159501d616b8074809f000c24480c70002095412f8ce500ca013c6304067896216b424480c70fee13cc7ef813d19720c14502402d800612240638c43005a1fdc27984ef0d121a1c1aa8c50805b31140018489018e00047a08065186e00b472540539fbe32da028c003000e33fc66a8c47096216b424480c70002095412f8ce7027a20dc3fb8f4100ca3194027c18500e618d2016c3050219000e00380031a260b7466a40038616066415486b90d6e1ad406b8003099e12142cf84a50b9234f2001c0c70002096c12f802d05ba0bbc6828d33053e013c18280511a6a014c00183e120c20302029c6b5160e231c2588ffd0be21fd47848d3d0af21784580405185ba0b8469e404f85ba0be2016c0d7005a013c36d869e809f32dc09a819c805b00b466940358eae32b2016c02d091a0aa406386b9083e106420980d719ba336c25884a509ea20dc2fd85ab00a23382016c0c700021fdc7a08cdb1e0a317c01a8ff5063e061c2ea8ce28013088400480a71a3d00260048d01000e343c1858d1d091a031c0278d23005a014c69080670ffd014e67480071a1e0c2c68e804f1a4600b40048d01091a031c35c86b5099e014c04085ab0b42335c0c281b118ce32fc28180648103001c687830b1a3a33a4029804f1a4600b468080c709ee1fdc7a082b91921019e3fb8f4100ca0202027c0071a1e0c2c68e82a91a021ae420f86b70832104c06b84a90d3e17ec24284af099e34842d68d25197e12346748133023e3122004cd01000e343c1858d1d091a088406380010d66035c0048c6701a2347c19480651e821fdc0278d230952019c34f8b13159a32fc29f8fdf1891013e680848d00ca3d043fb8329053e00b467487ff1a42133c0698053009d034e35980531625034635c86b31ba1013e35b86b51a4e013c69283e10d3a19d2027cffd0be212cc3fa804f159a231429a8f08809f14dc2a288cb1e1100b63448ce88013000401e80fd0c6a095412f8d62800f0024003802d009e019c68e40a78216335a040c0a718cd019e6748053827a3122027c009005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e26d850f05fa018c436414987ee228c027889905620a9c0a482e0809f013c1f888a70552007c012889f013a11341668c7b0471013e1fb88a307e2229c1d388ad084a230c447828308ae1f7c780804f0d5e0c84154889f089a0d841b282dd0f122264618823887830a0c6e342dd874e0aa415382b1059a33ec16e43b98c8a37ba1ccc3951cb50e5e1ca901286bb0a0c221835988520c021aac7dd1baa1c0a1a9c39508ad0d3e02482a91daa0d9477042e185520a9c18982e11125001e0248006869b04dc7b542258dde1ba414682248693230c6d2887a868f110c6d24341872a0cd614490848103110c040415b82b63d9a194c60b1de50c462148ef2825b10c4096813b1cd504e609e81391ab50c2e2a38e5286133d2c3cc42df85520a9c28883128287024c7d8406d80da21741c5891280eb0a242c480970e5501b61b8837f10b1016e1308334800f016c0038d2106ca31f202dc049055234540368d0e80930124456404f8db2111c4534049809e050c155804900b60fdc1f58347078201d400b844c8093013c16f80490aee245c184404f8092013c42c837110b9013e024838b009d0b7e03a80171185050e03a80170286230a12dc161066a1f420a1c04900ea17242df814306de15dc18441439f12096a02dc2a7055a050a024c04900ea0aac153805b1aba16f42e08e8e80b701d416f8049073601d42e485bf1f12173400b857705520a9c02d830b006a2442185c42906131cfc141888e80b70a9c486805b1d0d0ba66c082e91b0901d64568be7014622b45f3820d06160c2419486b50aee11c41558483054e3e2403a8439069a08e437283a306220fd4318834512c60d0419f4345868a0d2477586851d690d2634186891d7d0d1675e8ef50d0e3ba21a0c96311d214fc4b440759f1201d41d08ede86170c2c5f3430986522f9c35a847f08e215bc18486e304710c265f38329061211fc238856d0ade1ad42bb82a9054e08e413d88ad08961b9422b87e50e3203341a28de71d963b547128ee51d6202cc1e9841b0b6e2532174c2e91b150c2623f8471061215ba03ac07512ca23ac2a0892086530ca485583a086530d045f3830b115a083423f847908e20aa415385a30362071c734851706523b6c1898d89026a23221a0cbe706163a3a19fd04708ad0cd6000819086530aa41538ecb1daa0ba476d43279f423e7a192c2751c3d0c8622188c2861722b410686e3018e1c12184c4370ad90c1e1d282e0860b09a476e430184d2371a051c01701460df41ca885c85ff0c843e242f985f221941c8890a85f30e541c7885485df417c1c489bc85c30aa415382e11b0e0ba4176c2f11afd0b9e379900a841b0fe400b83a307e20aa44538049113e224c1668ed50d4e0b8200bc01707e2083445342e185520a9c76080691da50b7e15582a70b8a16ec6ae420d887e005c37b88530092227c1fb88a3084a0e9c22887df0f7a1f3c1fc8893059a0f5c1ba863d201221ec10680971e724092106c4790552007c443820b041a3d5473042dd85520a9c18b82b119fa1e2216bc45105ab1edc3f2401785aa1bd47c4856104f604fc00b42d585aa1ad411c844b116e223c012801f013a22f402488a71be2396c140827f046a21ec443886d0b323e5a16ac89904b60b5444f417b851e05ea16ac2d5116e223c45e844106e211543f08f03054e0ab480682db0c060f2445142d5916e10d444788bd08820dc422a87e11e06403445142d186660a5a161c28105310af622582a9055a3fca15dc22b05350ae61b88454856f157c7c4425b8852109c490423988723c6a11bc0011ca108867ca85d70da1087e2b08778840f157c3bc41b98c1e3c620dac2790ac21b2a0d7c2791021005e21d8017004a1afa086c10d058635e20cec78f2031066e1b98e4483330fe41d1418784620a6a0bdc599038105a62b0902882931a9c7654143886a0f2208fc1dd02d104366b982f105ee3a72085c2a7055a18b421983c881ff071c83340f98e06009a069c2691b19034613687351bd1031e359843b1e3503061448d3881570a0c6cb40a7928a1ad44a48479090624ec33a8486814721941bf8930813f1f847818de8813308bc14d40818716115203ac075123e151447340758a7a14fc470406f870a20f2034c2f716c1019e1388daa80cb1f8422b405b85520a9c01a85db1d160bac6b8405383923cc2028c7b70655013e1bf89128093214c1bf889e808311ac23a856e806b35ac6b4402d86960332015c62d1b3d003e137853f08521b0a004c0091656309c2758bf48013002459484e715fd002627484ed17e5001e1ad83591905000e1c58c12800300241fc80030012001c0008e4f083e095420c84130d66003c15e8d8e801f000c7f2800984aa000c0bd83c7000208dc727400780060fbc1f5817a8007001c001805b09ae0c0450240038056334c001800f018e0024003830b005633642d987431e821fdc029402b801e001c18580090006031c0158d03198200cc24983230092380c3d28727005a01a40988cea805b001c185800900060dbc11080a9015631fc17f8c688057003c004800306de088406380010d721ad42d98489005632ec25b813500923f7c02787f5032e3c2c392802d064e318c72582ff08d631e420585a91a0d00b6102800700060dbc11080c700021ad457b8b150182081c6858b110ca2) (ReplayFast.packedGroup 6 0x994281425f8d6e097a1dcc4430771125e09e875680d30bcc03442198cbe0862127c6f5049d0cf614784aa805709d401542c5886e3f2a01dc4970075098612c826084ab0cf4162405b84aa016a082c2850209143626a8f648a07088c3be450184e601ca272c28f1de10d86145836085830a0439e42018582080226bc2571bc90bf622285e884970a14125426184c20bf2251c44b02de122c23c448180f6121a23dc6f5027d116e21489f887fb0584821436b85020ff41ff836b08b61f0411e903c85a30b4422944738d66423a20bc28f04c505a62208dec81af09e40b440c98192105a065c4431055032606480cb04fa035c28188a9111622fc44a887d0886109c20fc38b08e5065621380dd84ca028a06bc0c904f21acc06d80dd04c6032c0ca8f890ac2107c06b8487083e143414790b1216a3a3a239c2651bd9035e06d80dd04c60a3428180d6832b032413c80db0d660374131828d0dea1bcc28188a901af144444590130a020a6a065c27901b6035c2b4808f0329032623d847301b2035c06584a3019221ac5f884d70dea1bcc28b40c989ca032c25180150046121c04880c9090211ec06c801d01ae027443581bf17e2167c2e1813e89cb1394472892d11de1dc44ae44e59116105c13e84e50e621ccc78087930a26366c47644e5890e105c13e807b09ca144c425871d1b36238c26688dc8a27226c079887689cb257449b88f1099b0dfc60f40cb802a008c24380910192032c0e8813f0bba35540e740cb802a008c243841704fa024406580c9051e14940ea888b01b2035c26684e5053205443c6879309b614644548f010e3214c445f8513125e14442dc4525802a008c24380910192036406b813f0bba072c097886a8a331b3c36886a10e05088613d843b0441133613a84cc8a031404481822311f1144e7f088ae8a230e541bf892e8a1b0e2c1ca891c8a1710a423a450381ba035c13881f88a0308c411588f289fb088c27bc26920921b0227ac60b1c1113ce79a8ccc89e31c746a8421981b20374146821885b710a416d44ef81b203747f444ed84fe220a275c42908a51396132826711bd138e1ca8df089c310a457a44d781b2035c5fb44cd81ba035c0fc44c5907620fc3b4871d1f56091414a44c385623b22260c223053512de14188be82d307240b444178d6609ec79144118e063d0a127c54f049e1bbc20684171e86094c297424f849e09647a184110a5d12d617c871088cb19b423244b386e620e2255c599024d127e24a89c306fa26fa24ac391071e0ddc4ea42dd821e1e0a0e0c0a7153506ee0e082dd0375124e1ca837f152912364be837112f5122e0b38554890f10ec7ac44858722115a241c43f04b511fe1c5845688f319b4333820c88eb09a484a44718886109438a8de8877f0e9c22887a7077d119622586e8883f009c430441d8d9a10343768f2305bd106e13c90a91e563d0c2ab820c883313347a185250449016602c87a288271494267820c84bf097c3598255000207e431c440b8cf633dc33a42c9807e0d2c16484a70da10b1629380790639001e00382c487e7001c6ce43d9800e2f6207dc00701f50d96003852886c3001c30b434f800e3f621a4c00720f90c86003907a860f001c70d42fd800e142a0fdc00703f50be6003904e85c3001c83a42df800e3f2216ec0071fa10af60039006855b001c6f942ab800e409a153c007205d0a760038fc48527001c7de424d800e154211dc0071f7508e60038618844b001c6d3420d800e1212014c0070051042e225865d0dd1031e126878e814f0dfc14e40a3872a37b2036c25d04a607e2027c0e102e901265df8c111702302c0f88c0e804b001c69b8fd8802f087436e869d0e05001e44780490fd61c74012827f110e0a0443d823b048a1f843b28007009e1ad400b840d053608c444081dd04e607e43e880cd01be3bb44394049915a001c0518456804b013c4478d9b10e609dc14c829b04ca08ac11a8881110e36e44364017804a22b40038017041a012406387050449013e4568007041a22da012c3ef000e0af44568017041a223c45b88931166221c1c78fec803f09941118292800f007c003804f111e230c14188ad116e224c1f588a3084a422c6cb87df0c7a0b84780889f06ee03cc43d8f492046220200fc007009e230c456888f116e229c0f89055110222f408583fa800f029c15382df07de113402788c3115a0c844478007126a24ac16e8ef90771001e012801f013a013c45682ab055a001c11c8d5900da0d3c6e542dd809e223c49a88cf055308d414d42a7814e22b4190836f07360be422a87df1e020fbc44788ad11860aa472f40a785ba0be44568425009e1c0c1fa83ef014e0a9a17cc8ad07ea245a170c04f118622dc32388868553013c15488c285bb013c44788c3050622b41f78d97055322dc32288a6854f113411c425b884a114a0a4c62303fd013e02783f91125018e1328dce809f0fc417288ad11860c84024847908e2013c17c84570fbe1fac780871d114e22cc37880630692221c43990a3215614641834063911e0a0c6cd404f915a013c1c8837710b9013e1fb83f1115a223c46184570fbe1f843f287eb1e021d1c78187b30e3a397c31e88a3114e214c21283a70de2221c027889905620eec301814900c61aa437c85e10baa22f44148de90f0209dc440825b10f5)) (q (ReplayFast.packedGroup 6 0xa2105c6dd06c1047e24d84990305002e00588ab023e0d74446411f911a22ac005811f0416229445d88a100ca0fa442888b510fe09942b58ff08417110c14f82a5084a096c055856f0fc222943a383bb0d0a0fc445a4065875610d41f3862d1836375c16983c880a30d2c0c1400b9156002c45a8065084a0144450420984620e62099c59508c901461f5805080cb22340288065118204cc1158b7d1109019603281338ade110444e4065846221fa028c11f114900b613f82d08017047c00588c1111a22ec428802d00a222942148269112e019437b88b106a61f843f58f030e3a42b40078781053214c4438887904fe09dc04787851e4206c4230888480cb070c085828f0aee21e411e889c80a3252c05f88f704160fa449f402d914a22ac1c6838b08ae1fac38e878111621974225833d10f1002e00586f31181002e016827b053e0a947c48f951fee180c005895f1246251c212855f0776259c3a387e112be0d4c434400b914a3e547c4827b1fee002c1f68fa4805b0b5c13d829f054600b4379895f12ce109c1c48065128e36cc298805106550196213829f054a0a8c028832b0a62060c30183bb0f4e115a028c7b500c900b616b827b08763e247ca8ff70a62180c016805100162292028c31f05f60a7c15282a312be251c4b383bb071201443e6400b8c2a12843408467053e002c23182a10cba070c085828f07b20af47e08ec51cce3b0c32988271d3a1d7c10481330e490b5e18f829f054a0a8c3bc851902ae08e437c853105f6180c1ba83bb0f9a1edc195835712960b5c4af437592720b5c4a3435787060dc449482d707da243a16bc5950215047e455811f112e047c1ba843f06ae0e2c213829f05460b5a1bac43f06ae0a7c1518857084e0dd416bc2d7090d0dd61b8885a86af22ec4558375111a10fc35682a505460d5a1bac429085e246217dc2fb127e10ac48c42fb884a109c48a411f823e22ec455843f111a09a421486ad054a0a8c17d435784d20bee3e282471b8d082e216852c823f22ac446843f04f6047c17d8375079e11ec1ab820b128d0f3e21f827b053e0a944a08967084a082c12d85730fc21bcc3a383df1f290dd621f83cf11620d5e13d829f054a0adc6a986f90c06250c21287b108a50bee1e583f70a26047c13d88c108f622c208fc11f07ee21441ca84570fca1ecc1fa88b505f6224208fc43f023e0a94151824704921f1421288a0823f112408f88a1041710fc14f82a5084a096c286856f0fc21a141ab411f887e0a7c152811f10d2219c42f86f3084a096c7ca87e10c060d5a08fc43f054a0a8415183950732115c3ef87eb0f9e1c741ba83d70532082c120823f04ca1e24212894311fa251c08f88f4889310fc15282a30d5e0f3c22482831266216c1fb8927084a028c11f87c48adf0a9415184530ade1f7c120823f0f1111261be844889e710a427987988ae725ac23d89608adf0a9415182d1048e09243e2456b86fe22722a8c599214514fe3808026865b09ec21d82c9090d0b5e03d82d70659143615282a106ea3cec24142fb853e0a8427382fa8893112415082a30a1914b614f82a51bd218443e545218c1a08c421780d28a2722d41e788a4871b09a4217838c879f0a0c1e743df8c060eea1e7c2a50542111c32283df164d0e3614f82a3071a14f41e78edc86e70dcc395450d9fc215fc3b9436b9452025c54a423d812e0a041bf844106d637b4053823d1cae1f7a0c0cdd704e62d3474b409183020242277c9d106e22762098ceb51b1604c473544ed82c209440f181910a2e00f401444b7896e3b341758ed6896f0bdc1788ec680eb11d41ff8074896b05840e4824d0ae240da251c5610dea3e22142c2851d9d1246145872e88f314b45c48c210c2230aa23ac28906fe162439f4431850237b220dc427010110661338e5c8827095c7924015802a128a1f9c01509690f6600a841286cb005423c4361802a10621a7c0150835009600a8024864f00541f940fb802a03ea17cc01506c90b7e00a850c855b00541b042ab802a0d3a0fdc01503f50a9e00a82f8853b005416f4293802a0ab2126c015055508ee00a82a68473005414e4225802a0a4a10cc0150499083e00a823a841b005411c4197802a0892096c015041900a600a802882570c5c17e40db84ca397206cc42908820ddc18440cf8bba174c7c440c98a7e0df42148e18813b3e7c1938edb05ee3622011c12b1cca083c721401d825a10c471a81351ca90056427888b113603241348015096e0a643ca87b90aa1005606d80d90ad600542cc828f038a0074011809c802b0054064c0c91171005644588a90ad6065c00a80db003a008c06786b5051e0f642b788af109e10a443e886f0a7e358429b851309da10fc118821909de253a067c4b7117e09a414c87950f721e34780842908ea2bd424880cf0886397436c8e5f0a4216bc25c85f110c621343ea854b0b1915be13b8f228adb0e2c6f8456b8192213c44588b910ee1e043ca87b90aa2226a2b1c60d15e91546454854b8852029a29bc39508bd14d621485339e9637a2297c27119ed0bce7518eb305e63aba064c0c9109d14a60778c1c8a4f10dc36841219a9e048437445258a1e072c0a945198c42055a28bc1c91e41060e13d8e2c806700cc0c1451384de2e44361451188961974379828f0dd9140e1998d9a8957) (ReplayFast.packedGroup 6 0x19c14d81dd0456296a040cac308ae08d47204065838242040408427085216fc0328a8a81030fac0e0808b2102297c1f880810fbe3c0413b8a6b08fa291c0ee8d9f1ac6097c3e88612879f0fbc7c6858a81170704840808b0af60f3c29684f1145a01d454c43cf8af602d40fd82b30a5a1fac38e8d5114b240544fc42b382c20aca045d0170fbe1fac780871d01163544560847d0536296411a81dd00ce27e2159c1c71e3a189c28385fa8117420480b80b50d761acc243807b010e022c014863108860a0c80b87df1e021b6472f87eb0e3a1f843da816b0c4212e41e784750566287a25cca9708fa293414d81dd046a019c4f742b3897211d43ed8fbf0b0a28ac43a82b30a9218fc28946318fa211c4313c1c701da3e02238c7eb0e3a26420e0c4710382109c2f6d0ab151907061f5847107e207045378a4504ca2a9c56187e10fd63c0c38e900d1f4e03a4562828114b61824517447187d611c41f88425085209dc2df8aa5011e402c2b487030a2e1882238c3eb08e114b620d80a714fd11c61f884712156189c31a80a70fbe1fac780871d0c6217b4304852d1482130452b452d85063e9c296401f9482007c52b46358506110c2298a97146e1fac38e8fa68c630dfc23a8a2b204628622f6c5ed1581189e27890168c43288c30cc075151d11c61f884708c2f0334170c08705c111c61f58a3314d6298c21284711f7229b452386090c27287403a8a608c1309dc0b0828b0ade18243818f951f12159c31b46098ac2035c0c184a90c6d181e2b085168bfb2de453045fb810e00a22f8c0ed01ad17b682a8a8b14860e2c81145e99f2a060c2b087028bab0f3c51b44f189e21faa2e9c2691cb917160b081c9031d17061bf838b177516fe212842715010e761f7839c8b672b1410f8abe8b63184454045af8446184427b458f83920584225828f0b320cf4333866d0b1d169e2cc87848ad70fbc177453b939e0e244f0452d88fa28c2185c371061603ca25ac06d0b4d12861539008808310ec02044658c1e1a4a231c231203106560ca8aa887db1be413c8561036a3cac30a84b4849f16641278b99081a402432d86570a76089483f43979e560a720cac3ed072e29940ca84491302118c1418207155a28346cd87950f72422c232449986fe115a232c55f141a2a7413383f5183629d451d83911fe1118e13d847b15610fb6855839794ca0e5c1f689811506109c1c5841914190fb65328397032a112410f8981093215ac22482790da626042328e5d0fbe1fac1328f010e3a397c14d8a3b155a0fb411a81dd03f203b44f8439794ca06541cb8449130214b45588499087609ec37a8b990b321b347c4843d049e12841f984630ad7109c541446388c637b41338a0c8a770a74808452d95062ac45068a250dea01fc2968f88872f11242518ab085c3022c014419595522aac4c0819505c229942b58a0d072e366a071c53b01c605d20cacaab1302112417085b1215629942d787031f1215ac74486b3032a1f44243867907da062c74d45af930215ac74484490af6065651d819515050d3e2748995210e1a32020c34f00810b865328449130216bc2d882e115550106147827b0d661b7c37982f91f2a3e2430a861f00820aac183863b03ce38cc24342e184f628342d68a8305f22ab41cc828f046208ac11a8a3b14a227c416e81dd05c10be613d86f31f2a420c17c86150b650b866b182e08b5f11242d890ab14ca2604555843b069e09ec3598a91155a2a0c2208427057216bc3f584630e3a1f4414d823114750d3e3798f2b069e42a42d9c2ab0cb640422d8ca6515562604512849b152116be21380a3203e09943f58a3b0e3a0a6c115823514a227c467b80ed00d916b61338395084e01fc2a085af203e100c19887bb0e3a1db42d645af84ce1f843f587650e3a16b62d482451b3516a603f854102ed16962c18f6c8a73159c2ab812c89bf137c29c85b88b43110404b84b38b0612ca2cfd0210b320a3c28786f7207e1bac32b82928b230444844458b873a179a10ac2150bfa3b62286cf35014d11265578aa908522604532826908923a242b58ded06fe2a42224ca65085214344c084490b32162c2319025155a2a4405387e11e060b6c3cc860312a628ea2c5c2690b15163e14980570a2d11264c0844914ca09a45558a9108823c348558a828b1b14242ad450d955229944c082690a1a162e14c87950f72152c54840538b320a3c0e4816100ae014a2c3c441179505360e6814c8af313a41198692889311242b9c441152104f609e8d6487db0fb4558456f8d6e20222b5c283156114b629882c08a272014289400b80161c32006c00b0019144e00587d488d3002c234450d85022892276c4e70d210ff60e483fc88cb029c232449b8b0608f20d0c1a10f7e03ca064c26f019112661bf838b17f5102e6df840a88cf09b4786446588aa110c60c407586fe01d2231c27f14a11126506853715550fb6556864714a10f9e14984ec8027004c1da43df85063bec6d2435f82c2428c1af8577012612ca1ecc7231e6a096a1ebc3710b1237ea1e7c37d0afe37ea1d5c37d08bd0e36134869b1df203a21bac6f5035d0d86219820d0d910d5e0f28fd68657180c6cf42fb8762180216bc591049d0b4e338833c854b1c1401342a3823e18da150c29f090d014613d8fa500a2121a14fc089011a))) (q (q (ReplayFast.packedGroup 6 0x1cdc1a843698502366a1a8c07f18510d3613a862b0d950d2621485d286871d947c485311f0d0cd64d7837113610406080803d090d0bae4ad82c883cb05840f2413b827638f20b1c42702c50b662c080c085a719ac85342c9823e1452148c4411071098e7a186cb08663eda0f2c11703ca098a0c9c119032508062de805683fb1b1c2ab83c283cb079408c83e683cf109c2128c0683a710347d741cd88960a420d9c37f07222be20d3cb03160e11f456e41938ce608720c7c075158904f607684b4826b2a8c3cc8aa4826304c409e8d7d026a39920b5c16b1451062e0c984a5031d062608b846082d72a5403a8abe829b14240a6416387120cd20a3c37f072a2f320a2ca61012e287209bc44b1731048e141827f14b504765478a99201a2a5a065c395019503de5be870281e710dc19340e78c162bd2062c441062e0dc41b4401585560052055c6711ef102a64bc837712f9023e22582d280e30dfc24a839517dd00de7478dc1015235c2018c2811f4d007e1f5801e804300841be8371139900864ea8389138d007e00f803107e200ec01084a3076613c2010c01f00422df41468afd0ce2112c14883f104ee1c1405280170b4605842b7812d0a7214a40c181a7206d005e268801680430fc400f8031004242046e28037094613c401dc44112f900de1f7801f0042420401b832d0ad60e8401883f1007618f4333866d07c214e40c186031f9e01a44d689c5134e08ac06a403b803e420421d8513090e15ac018844b007601c4062816e80e3115c3f1871721020e8413b80a112ea261c02e8071024e095c03381fd0a3a25b4301806920b6270a038cd4f09a22d447e781228077021c289844b0d6a0f6c1878a0505b22d2c18e816f024e11b412b851500ce074c612896c806f0fbc1f88705003e008484083a10062112c0b5849f007608040558f6f06923b2c07b8f3d1c4a3624002809d008e04dc0734021803e00c401084a3006d00861f783f10062007c01b80a5089610ec35a83a300a2023c010849f04ee0474210830f0762079c09080a100e20174079812380d225e2090c6b502c2105a08ec0e50639023e047856906a103960438486806f0ecc01b407184ee185a01dc01f21020bbc1d283f10e0a00ec758406b845613da01bc9770a922622018c3f107d601c400f84a300620294243808f087609dc16483a105da112c35a802105c2021c18e842107620fbc1ee83db006e0174079806900d60a440bf811d0b4501ae0f3834301ca01aa079c11f09963d5a072c28f1d4e35dc74f8dc305d60dac1cc8a5c80d7049c23984d102c2168a01bd005014205840bf81e708e500c600f908100e2128c1d0832d0ad6121c5be80f3024200dc072806b0876144c24383ef006101ae12b8067045100c603d804303d2128c22586b502d6049c5a583b107b6017426885390bd6060c0fb8189000a01a41748031026e1d3403540e5890e01ec21d8513008607a4251827702d6199c33686e10a72060c193862b02c607dc00282e9006204dc1f783e101ca14543a880691f1d048624381e902d6378474f8e0f016600e41e740f380f6050a062c59b069216742b38326814b155c041818280e30fac0384003872a000a038c01f04ee0294038858f2156031425e80f30fc21fac781871d073a0a043c08299158209941158a4316fa2962062c4bd01e61f8478180c5146629b43cc8a6a818b09dc5be8a6d14c629ac114860b0d7a03b40e6853100da0642038c0a50e0a42ac01bc2ed006d00ee0f48afd089605ac1e583ef074a08047128d891bce3b2c0598047005e02ec39c87ed036601c43908751018a125c01d8b411db600140a28120806f007c22586b507420fbc7128de7006e0a3c7b786ed07ba2d2c0c58fe71d1d00de1d08d89008e02840c581231d1e3b2c0e98185025200141a681eb006e02740a38e68814b029485584bd1c8203ca1ceca23145a403451540a5814a15d404090ab0b820e74757447581da073477f40a5a10212f407987eb0e3a0a6c05240f388ae029c1c58a7e814b09dc00f908101e6163c05081e902d617041ce8dc31bc20fbc1008e0f1aee3a7c05980a5005e36541e7c0bb1cea06cc0c2875100760012079c2ed01570e843828eb0810302045ba8bdf0c222f4a040cf7316ee182c5b84065872a0e2c5e0401f803e01944c5401f87d60fc403290ab1b8a161428390170fd61c74040801f0b16182423a8dc5202e1fac38e87df1e0203cc4d1909b13ad007e05582050c8e007a040c585050601948558dc51a7202ac283843b0a26020424385770c7a17a4855806504ee16bc2fd81dd03f208740c68185023a3e241e787028bf701944ba45af8c8e261a2c5c9ab213626722c2c06512ed141e1f885068a9325fc4ba85af12e514b64e4837113a5141e1f5806521560f14283451384ee02d430b45079cde13c622987e11e0612e64bf8977130e40344c444b7815625da23ac9992136266a1d9c429084a276a09ec13d02610bb61ca837f07162ffa100c2771f4a0802034cd8700d20bb4760418b874a0bbc0c542e988ae1cdc058425f9d4a35f41758eac838312dc174418b9b12372c0528d9881170e441bf838b17c9008601083b30785020603380ed16a2121c58f87031f12155c0c58c2d041e132c6d14065838242040328a8d071629bc1f88ac308ae02043f589fb0e3a) (ReplayFast.packedGroup 6 0x262c1c88a7c818303040ca42ef84ea11ea060c3eb0181063e54c818f1311030617780c1003e1d4c08ec78f0f2a3c0c3dc84b9093204721dec7e10fd63c0c38e900d06d22852177c0c114da007c50183eb04de29ac1778a62875309bc177c3c307b10306060855f183604cc177842512fe186455342ef803e030e14082ef08860a0469c8dc70b12030a177ca1704ce13446e340c18abe306c0998a6314de1094060813314de1624530402f805e065216cc42505b1076e22a901f0aad03de21484251549030e1338a08805f0fc401740bb878614da059c6050752190c0ed85f2809b0e2472d404386d21e5c14d402f8656065401780430e0a0bba021c48700f6008400f80430c7629a2021c01f0c720ef417780f707b500be1958273032a02d400f81d10872033414f8043009a1c146ef8e0b0166030c3a287ed017600bc6b8404d809a124e249898506fa25f2026c2730872033403d801f03a2013431c83bd0c6218ee1ee8a108c7325dc1ee896e809b1c0c02684168c6309cc21c80cd00f62df41de83db88ae0e643f583db0f2d0ef60a28fb0873b2a841ca897e8657024450c42b5856a00bc1de409181220e7450e83f1032a0cac311c3f714450cae21f82690852120c6e387e104fe3c0c1398a1b06560b6a1cec39d012215ec516439d81220fdc1ce8090874b0fc40ca439d943a28b44fe8a23084a188c0ab86df0c621064517409181222874515839d085209cc1d28ccd07d628921d2c2690fc21fac781871d05b603a43018d9f14350e765159055145e09a435d8a23073a0f6441f843f0e3a28940748b7d143507e60ee806681230e940fc80908c43092c3104091943a28ac5168a25087e18e431d84530c2e1fac517871d0c72128c048463b84ea109c2128a1f144611ec310463984fe11b41a68a1a83f30e9450e8a2d07d604cc5118a2f08da422c3f5871d003e02466cd89fc80ef077413a848719ee07e4818807701210e9650e8a2b145a09d4514897107320d4c11582350fc21fac50d89e50eca1c740ee806713fa099c6cd8245090e3bbc71c42ef803e07441f783a505de3a3a300c44b0c0118d622c8a208c6325c41ca8a288c5309d409f428592e20dfc510413d8fba09c4314813c84971bd43ee422d9e6a120a082c77b0ede08b4082824b050918a63168b6718350f3e3ef87e11e023c0c37883cf171d189e21284308c4309d431045138456144a312c2671a75188631687dd1aa61c0a30bc6451b2d0f761ee84568c270fac0ca460987161062192c43f1b8d076637c8437064905b60ec826b0f1e05b43bb90a482db1ab43c6878f0e823c0c0b645658aca283a12cc5670c52060a10bc25904ba085a1f9c2650c8e42943ba8dee86c307345be83eb1f6e020c2d141bf881e13540df42d78dea0b5c1f983608acb03844f9441784ea212420841738a6205ca17dc4370416122c153412786be18245c44015851e112c20b81270b3a166c079820f0aca0bec00a441784f610ec333866d04160054245856501e50de627383790b71040613d843b1c920402207c2d720122e642068196875b0c5c303436185ae1bd41b0820d0ab20eb411241338dea04cc207434d85ae1bd420b8f770cde0d32075c6f301d5182e23c8f7486bf42f41188b2a86af09e41af862316c903ae6c1865f0c761054206859d0b360d5c096861f01d61b221d6c2a70759182611a8ada81eb03d40144373862e15fc1b94607888a3df2164c4cb0591180637b8d82833b013c11787650339133e2678f7e818f0a0411181d9018e418a294c2790ace14a2267c059099e28140df459f84ee04822cac4292159105e37a82d7082e0fce23583f2869b19a4153822506990fce2ca83f28aaf0e544bd424f86fe2fe20dac2d7035e06d4795824f081a155a250c2d70dea12842ac8f428aaf185437485950259067e37b85990b3e40940cf441d881a0cf21afc2710d6a1bcc311900f1e56155c20e416582ca15aa0e3c1c706bd149603f85410b7230140ba43cd821e14921b3c6af062e15fc7938b7906ce0f3412387068bf7191474045eb888229fa2e9cafd011e1c12228c45101d117061bf8c028ae3072c2b845af9c8211622c8c5bd064d03c607881548b1f09a4786458b87161f9a2c2c1cb0b2e18922c0c38b091915ae1458e2283cb00040f241378dea04da2b4c719132915261c48541132903262c180c88a7715041c485150ed638a228ac4270f721e2c74945138e2611f2285c4430fe61b521a8c38b08820d421b8c38306e20e2c4df4507871613ba037c39500de003a278c26f07b10d8e213836289a311042218a9a898b2af43b38a108573110415c43358b820cd21ebc0030a750efe21383d68573109c15c4397887e0efa148c371052100861768020849f1bcc1cb4041849e010225ac1cb0b210eae22083aa830309740c044a584f2181a1f6cb3b07d9093e379824e893f007c0ca43578cb20d5a16ec28b05b91076379841c892f099c26243bf884a0efa24ac2790ac21b42239c281145511b61408283145d11861408a2888a33be423e440f8dea0b5c13a8417041e103c3658559044a0d94300441784ea083c366440388062f041b88bcc88070df41c48bba87cf0a041d943dd8fd60f6e38e8368879f2e4c3b38b3e82171bcc08543c3888229821b1c7e70ece1514201836287671514285435188a2)) (q (ReplayFast.packedGroup 6 0x285c1cc8133142103ce0538a08817b29b41e1808b94c6280c2788a6a810b114c27580f707ea29ea03cc30b202e2a32035c44101ee0cf45478ef707862a6431e84f480470fd453c401380d6008c009848708760754606850104ae09740f080790e06105c7ca834b0c5606ec02b90bf010a0af42f9408580ae41747069003062602f203cc05700e716742cd82ab041e3024193404b80963ed470e406b8026008c0ea870506e1008e0ee802304ea01cc243402383ba09cc7a480731bae123a009c27302b601ac0118487181a140412b825d03c2077c00982210c06033c04283ef00a201e43148f89073e027407e80f3011503f628985ef1aea2bb420c8b0680f3008c2438c0d00d609cc0ad850104ae09740f081df002602141f78051019e0884315824d03ee10ec35985e10bae01e405e812f199e017c045864301e5017e6ae81d300bd022e22b864b01163712079c7df0fd63c0438e80f3149211f480a8bb481e70f4c5ce40bd8366115c03487df1e02069a03cc70b061e071403c8fe2810b033c24383fb076a0884315824d017a18a47c4832d0bb2021205ec6b30bc21134042833b065902161898f930bc9004e01184870a02077c0f0825d04ae303421d827302b601ac00983ef00a202f43148f890ab20894782824d010a06f4265813b038235d456e8b031f722c1a05ec0570b2e164c2c8401388760ed4009862900320492009c44d00ae004c29580f30179008e139815b00d61bfc1c680fd1bae3a5c0c083eb07ea080c03d8e89089219e40988f3d20da146c26584c900460c1c114825e8263095c37f81ad02621c2c0e085e714f20d140fb8138835b1bfc22d830708a6070404e87df0e160dbc2e68f01038a050c2ab40fd871a09cc0ad806b035a3cf42e380fd02f206c41f7851b08ee2d8c2658393095a095c85f81c4836312f4744844908a61f843f58f030e3a26441e78be306520f1a0d6c06b04e6056c0d886ff035a0fbc17781310e16070411483a883633aa410941ad871a01ac37f827302b60fec1258817026206a438581b103c2077c1da86ff0496205c224844d035a0c4c2f18e4d067236ec0ff41ad86de0e6c22b87df0fc21fac78087b50e3a264432083cf17a226ec5f181ad16890f1e1e78be081fb39ec07e8b3c871b09cc035815b0dfe0dc61148e7e860f3aa456e8b0516062bb41c68b0685df3e944a8424b9d12084e22d84530fc21fac781871d0426048c6cd89e282b70a2c0ee8f491ece04646cf8e391ac617d4000830680d7056c0354203878e25420adc28f04ea04cc1a686f504960bbc1fd8b992012103c206903309a613542638f43065a121c18985010bb21622035c599051e1ad426b82730406180c0ad83d11d2e06041f583c707ea187431781f7082a01ac7f585dd202101ae2cc83e300d60dc409785d709c91056385805903890dc62b986b500d604bc10a833d03a61054114810d05361e3c3ca8f030f720b6c22b837117d510565e2833508a601a43f08bb7168625645d7406b8366116c034806a87c716642f08b992012139401183e308b6070403543d184060a3c26b82730b322d8c20a825d1f16194c79e84a70bc210741fd844b067a0f4432743a988162ec45db8bb507522d0a20ec3130c9a179220ac2730a02123c1e4c41d0199056e0ee815b1e91080e14784d704e6166435a8d9f03fe12b43588e4d1b7e080c0e284e50e1617742f083130c9e0fac21a83c9042a1052327c64f07f5102e08e829a840707fc72684ad051e135c1398d9f217e03f4796846b0ca6178410183eb086a0f242058415882a0cf2329c599051e21142059008840719341fd82030c9f112c19e863d0452043407b8a7914f6297427a8a728c9b0fbc3d5831289af166414782730c9a135c2808d631d2e03347a2841c89af097426b80571bae2d8a326c599051e367c0ff84ad02f641a485f8f3e80d72b745828b0300d62bb2321c0690c86022c6a5464b88a6115c220808b06e2271a321c10d00d208d419a43d3a02a2ee209cc1391d7e384c1e98eac8c832f1c3788b8e87731bc41dc89aa8c7f109424183a70f61144e5648ad1158e144c567401384ea1acc3a78421002639ea194cb4506522f5a31dc4410ae6023c5264639884a03dc23d8aa68c63110450446198246366a2b4c5690fc915ce21f85728c0b06c427241d983b22622060c9f50182278a2fdc11102a50ab670a82ac8bcf3bac76b83d31c4d04ee748813b1ae110de13a855f1aa610dc315861b049a122c2f384ff064d03ce2cc85970b7a03cc37f45f382623cb4011405d822201722c4c25d03c20aac0de4557931a1bc44cb41b38366264c4c74379a08a0de225ccaa1001e282a23fca55001e28021decac50bf62b021bbc4270c2d0c665318a6f14d610942fd42d994d2298c16c8a6e8617109c22b838b1cde114a096c319025907664c3896f12fe00ec27840c3957a26241a08ac48183003c4fc402f832a0fc4195802f018207641f5830b01862fb414087810f1e1e5478187b9097211fc54480e715010c2e0618a8b07d62b04552801f13120ef423f40c387d604cc00f85bf018507660608a5f005e0cac0ec8a6d003e1fbc4bb41d994be04cc1f58a6f1f46298c1858a60818300bc19580c10aae29940ec8aaf050210a41348a910ae637b41bb83f914e9155e017832b07e203021edd01708ae) (ReplayFast.packedGroup 6 0xb40178423000e13e4014c3f701ed001e0178425085200b40038091031e010c243814907ee01ec06f802914c5010e1fb8a0a805f010c0f4802d000e00bc21f809100ba1b7c0ac84530fc21fac3b28f030e3a0da4536826f1de61d9c3018a5f03fe10e4139905680bb07a40038043005e10fc048805d04e6114c3ef87e10fd63c04781871d06d229b45378ef30de2180c6cf8a4680bb010c016800701220fdc24381a5029201ec06f802905b1010e01681e9000e00bc21f809114060a040218a170dbe0c0450a4043800e0244501896f005a0d04508835d034a2852016c1e90086001c017843f005a333422b842913120e44042402d805a375c03d8007008602443f287eb0e661c743a9806d12ed010e0168007012218b460d802b0a6201bc2138dd700f6010c02e82c114be25dc22b83f50c4201c202ec02b1406281c310805c80df00b460d81e9005618b4003802f0122375c03d8ccd008714c43f087eb0eca1c740218db7140500b60f48007005e10fc048802d01ee114c3f5871d0ea6004a016c27503d2001c0178091005a01bc21285bf154625fc531828107ba366c1ca878d15423c0436b863880df00b40f48007005e10fc04884530fca1fac399871d06d225dc243807b00db1334530402d83d2001c0178091141625bc243848300f61f9439984cd141100a61b48fdb0c49004e0458a6c800f001c1fb8012803739046664013802640ec00d8029032a01b4003802d14ae261c560827f1be20e44011402d805a006c0148195087e01b4009800700e6072c6eb806f0852262452c83f5045629ec1c88e5a80df099c21f84530fc21fac0378f030e3a0a3c2cc80e900ae296474a84ac80e701ac275898906a62af2016c01b0052065421f806d00262854214826920761e5c0168a0080db004c00d80070c5a1f7460d802b203a07fc256853104ae0784036807901be124c6eb807b02ea0e143b5406d9bae01740e582008037001c0098029140601cc224843f0036072c5358a6d1bae40ec214826f148e114c7dc87e114de3c0c14785990d8201b402b40738026001c31687dd18364074256825703c201cc03cc1cb044a16f44ab4073800e306c298849307ea29ac5348a6114ba0de422b406d8c0612b2025c333199900a61f58006802b008422b4007802a059c07b8007005201b40258195087e114c133817b04e61f843f587651e061c7403781ad081a033403d8d9b048a09fc0b88a5901be069a037c1230a0501b6003801502ce03dc0bd8a15140209a413f83f1064a0652014c007002a059c07b817b0052012c0ca843f00d6120c1ce845480d71f843f58f030e3a366c13f847f14b100a650a896f140228441ca827f1be20fc45064007802a059c07b817b04e600a45018a63148e29b44bb826f000e012c532843f0906162c3ef87e114be3c0478181790de23bcc3618e7b14de180c29881e10dee40240ff812d07f21e8472681c114b9012e1f88014800f25dc13984b50a1e072c09c80f11f46162c52f8439019a022414f8007016a180c532822d062100a600a81670037280c5368977017629a200ac015009609cc009815b003600a45008a5914ae293c13383d920aa18ec52d402980960054009827302b6006c13f802904fe140c07b8453202e01ac5538ac501ce2b0a035c43d00d608ac77b4029942a282c509879715dd006e0098015009640ec02e801b14b22954037897480370054025805d023a204a00ac04b0d6610ec2438013002a00a403684250b7e25fc5518a4f003608ac1cc8aa080db1acc0098029002a065421f84870876012c13984530fbe1fac780871d00da072c00d813b00e6048c52d861714ad01ce3788619142d00a613981dd20ca05946fb8729005101b63f5871d0fc21d94009848700f610ec025805d04ce204c52a89750b5a18646cd839514960a3c1228fb11f5605c4049853101be060c789806d0c36083c039902a80bb25bc3cb839914210056009804b20760054059813700f2017450089751496182452d4079839602d42438273027e10dc14f85db0bf5017602e86190f2a1ee403c4015802640ec02584250b7e282c5518a4f002a099c2288aa68167004c81d804b017a00541f783db0fd61c740598619140102f624984570fd61c740598a0114aa25d42d68a4a816709fc6cd805d942625bc3cb8fb901f9012e05e82730876121c03d801312ee280c5358a63084a02cc81d8a471f7229bc0258a690396006c09d404b94c629941d3842514d633343ef87cf087e07a481d8a470c920f541658f170fc21d1c3da812900f60e547d882e901260fec172805d0096297c0bc8089000e180c1cb83bb1f22117425f404b884a150419782b5067e066c25d804a8167109409488892076291c7dc8a6f026e0054534806514be115c2a085151f620ba43f0833f103202cc02287b509be16e4197833109ba0b8c291872708d106b637b8b98834f1b9c779413984e61bdc09c893d1731006e0e5827308f6157c09f8d53086e186c2e48337089a122c6ac8327076a006c2c2413b890e04ec00c8f5c82f709cc0ee828b055a367a0b3c43b0dbe121c0db884904aa0fc4226874e82b7077424782dc8277166437a81bf202104e637b817b2012097412981671ac60a72099caa107562a3a098cabb07562a5a096c50509f612b4126812c824b048c14c40fd9406)))) (q (q (q (ReplayFast.packedGroup 6 0x43c16982a302a503ce4f580f181c208cc0a040eb8fbe3c0423e8a470fc61c5c0038a330c06191436b868f0d16287411984db0ab627aa063c14708ad010e05a800f1f46001c5198a6f14d20e5429b8a6d0202010c53587031f123e5429886031056287422b87df0fc21f9478087650eee1c6423e8e6d0b72291c060c9eb09b64282021cfa30a6e29b41ca8a6f07ee298c212845506821f7c50e8f01008606542fe827d050e291c332818904360a82021cfa307ee298c21284550fc21f7c780827b14de1abc21c83cb074e3a8414585fd048e1c1c18a8a63084a1acc5378a61089a010c82684210c7a14c410d85270c2a0ed205ac977001f030405a800f1426031c037c00700de27fa063c499141103061fb800f016a030406384390fd61c743f08f03000e27fc5058265098237a41618a01142a27f413d80410942284c1048a108183003c06080b5018f282c21280f2818302d400787eb0e3a1f84781800713fe282c50b80eb04ca10946f484430506028c50a8207142102d6007896e813f09ec23d408b813e120a038caa309e628e201dc08b090500a64c4898720aa262a011c425032a3a242418dc70fc20a0c7818de91589003e1338007001e00a401d8071016a030406383f500460dfc1c88a708047003c014803b00e2001c13380c1004610a406ccfff1581008e0038267001e00a401d80710182008c118829b0f1e1e5478187b90f32029c54c4023801e00a401d8071000e099c06080b5018e0fd45608a971dee008c2a58ded0fc21fac2398f030e3a1b0414d809907d607bc4fb819503960b342678dda818f03dc547850d0269030651b8a43148211041bf84290a9637b406387eb04fa0a0413f871d065628c4154859913ce043c0e59070816b0edc212808b014e28dc54b82310815022e3f087eb1e061c7414d80b51bd2022a05aca430e462902038c00712e625f44c481d9130e03641fa8978807700a4007800704f611ec01d80b500e2001c014800f04f611ec13380c701823ffc56140c9883211540378ac2818f030452240b589a2099c21280b506fe28dc54b8a9b04620a0c16840b5884a115c20c87eb1586291438e8186807713444b989871316426c3ca87b904b625fc1fa80f08053003c103803b015200a4038c37f07222a3c1fa8a708053001c0078207007601c40548267016a1bdc01481c304fa0fa407b8169151d00a610385730052099c22a8ded0fd60a0413f871d0132188c37b8e470b3240244f486570cb608642b840b5801e081c01d80a9040e099c05a8429158a03061419040816b1064055c3f7154d01c6521842900e102a6003842500e202a41bf8a990c2213f42708daf149a0a0454d8e47050902a6003842500e2099c20c80a901561bdc30085a7038609f46f68405080e110406340ab884a13442998ac4815310942b98ded050209fc29a8a2d14b2391c562407184ce28dc220837f083237b4522828104fe0cac7238a308077081c0038973131200ec1fb897e807710a401d86111bd213f441e883f0f721c7422a8369013202a44b8400f800e124c0078071025a3ffc0988ac0811708c45604071801e001c05a849304ce01c40458fff15762a8c54b8efd09362b0c5158399090e09ec162822314ae0ebc17d817f053d022e0038a3f146e022c520849b1cb6115c1958487046a08ac3f2828f13ce28c4399806a80e3003c00380b50926099c2128e5d0182032403884570fd61c7414d8123044608bc1188a57015627da038cabf153601c456140c9800e28fc51b808b148216bc24d823504560cac4f380ab146103062128007001e02d42498267087215cc06484551bda28fc51b808b14821f9413e828104fe16bc399832b146208d44f3806b090d02ce08f82fa80d74194087827b087201ec14f80af02fe024c10b820b0389003e00380b504ce003c03580b301820fac09940c187d62a92059c007016a003c2b980b30a6e0fdc55040b384ce01ac1fb8aa480d70fdc5508a8f1dfa126c55382f91445003e00380b50926099c1db8425016604b4060806b0c2237a400784fd107a20fc3dc871d08aa029c04c84d1149a27bc32e8f7880d7001c096849304ce397455e8a99158a16bc24d80a70cba08bc516806b1ef227e2060c007016604b42498267084a39742b984551bda1f843f5806b050214d4781871d145a2b1404c865f1ef20302096ca3f146e0eac52140b38926001c05a843901660fc4064c27b084a099c2b9819508aa37b43f087eb048a1d9438e829b01920e5c0f5902c8193180c0f68173030502ce51f8a370116126c05940b58926099c4c2803b12e625f477e845f1316262405a8fff130d02d61fb82f912fe189c4b8400f800e003c09680c9107a18443dc80b515e9032651f8a3701920caa096caa1151e0324511400f800e003c36084b90c2228fa054c97512da246c054412385360a641188472823b28fc5228347065503f61bf8df0817b09fc05e846081e302a481140eb942e426c50940c7941228840638a4c803708c400d40bd95762af40758a54817703ac52540b5850218d423040b385f20caa045ca3f146e27fc18d8a4481132e443604085844e192427640798716093a039c7a7037101c622c806f84623902017c60f005d01b6141850280bb1bc477c84c080870df42bf850a805f089c5d5402d8a820e242b4844e800f) (ReplayFast.packedGroup 6 0x102415883ef176d004e005800f001a00146e98029000e0f0c53583ef08a61f840098a63071601fc5198a5d0c1e0ac42044013933e26cc4d6860f07060ac4240840880170034014803f002600340028dd3001e00a4003843b04f60fec0058a6b007e114c3f18717032a28cc4bb8a63005e291c01684a1143a0d44530402d94c600bc523860f063229bc50e864512361a3c11989ea8017001c002800d0052003c1fd82e51ba601ac01f84530fca1ccc3f08765146622244bb8a6914c6012c135807f0716150401680b9016e01f400580b080d700fc22987e10f6a26dc5ee807f0a82066c5e7404f9da2364c72c404b884e00fc5198a6514d229ac531838900e6394a014c00d14060034002800f00520cd41b1807f12ed00a6014800d14d900fe21f85868077001c519897714de27ac20d8f37009d00a61d2800f001a00a428c87790a62109c4bb8a6300fe120c3f087b520962982014c3f70051002e0578045001500a60038101001e0034519897714c629a4135807f0716120c2a0853b0fbe1f843f28a1d1e021d9438c8041009e16e40608ea0801f00340028a5e801b00340078a13000a281c4b7838b00de115a007c00d0c6200340028a0712de0e2c00389ff04ca109c22a87eb0e3a13041618a0113fa036c50b80411c8e28547868a10801b00340078007009601ac01f80bd005220341c580d88053109c4c38989005208c41f3860d12e213dc047803a80d7012c0068427001e099c003806b017a02a41c5841920260a6c0918231026e2b0a054c0bd130e02a41b4909b12e204dc4c540bd817a16b41c58fff157502f64c3898504620132054c7950f720ae44be406b84f610ec213897300fe16b41c58419147e291405481370dea1e3c1a1832a807729644068974801b001c002800f00762a2c4bd83eb001a20f43dc854b14fd012e1f8800e8077003c0028007146a00ec544823105361e543dc83eb150217ac12d403b92f6012c01d83eb0b7d012e288810b143e15dc11e8a7e807725ec546806d0831003e0ca800f019200ec003803f009613cc406898680972b044c4838b1ffd00fe521880d12e5008e1408a2c801f003c0ca843f090e01ec13d80c9084e00ec21a83b700460014003804b017a038401f86f51f1214c4160806b071625c205ec6bb040a02d43f5871d017900fe1478487003238cc03d827b000e040407085ab0dea103c09d8f891f2a40247ae84af08ee161406786050a62180c16f84d304523ad400e81f5007e3a9412f8da881c3099c05a87e10fd61d9438e8d9b098209144ba85a914a9012e213804b01510326002800700762a2451a897b1ffe01b61bf8a7e80770fdc007c195000e0014011800f00da16fc133843f08a61f843f58f030e3a0034064803b15490326003843b04f602a426080bd830e0da44c38a2b14ae366c2d684a1017902a61b4826712e6290419585ad01d228fc2508a3080db28d45418a81151208c47208482801f00140118007001e065400285bf000e10fc03680a9071625cc063c97f01162622054c4550fce1f844c48aa51e0616b405484c481772af4550808b147d01b621f80050b7e1bcc7c4853100821604035c26708aa37b43f0824505021d940bb807f12e1003e51a8a831502003c24187eb0e3a0da426080bb143d008e00280071d1201ac0ca802307ee01b41418d9b0f1a1e5478087b9164e106c544406d951a291421380c6804701ac00280071d1216fc0368a8d148a008c063c38b019101b62df82670781008e2df81951d12099c5468a45154e01fc2d6838b0906008c55f8ded0fc21de4122811a80d73a240ca806d00d502d62138ccc80db00144bd898b084e0a0c30b898700da14641d9898880db2614036901e80d73a2413380051b8a0f044c5400f946a2a040458a8a801b1d9c16d85b1146900160078a03000a003c006806b013e031c1f580b51b6a029c53040c7800a01ac04f800d001e065406383f501c210fc27589b8818f0654241809f1b6a26cc0538bc880d7003c00680c712ed0036002800f000e1f84781800d013e01ac5198a6d1bd20fac531406b832a0014006809f001e001c5198a6d011613cc096400d801e02d400683c300d5003605a800d000a003c003814707e20fac13d87e50e3228cc5348a6314d6183c0798a47039a19c42bb85b70b6a13a429889eb0a4e3de41b040f38fc61c5c113869309ce0fbc52e400d801e065421f80b5001a01ae534853714d9003600380b5032a1f943998005001e28cc5348395001a121c03d80af028a0fdc535848700d602561fa8a5c80d70a3c3f187170fca1d8439980f3010a01ac523400d816a003c0ca800514c6109453483951112001c51981010fc61c5c3f287190e661f843a3831f14c204c4535860f037218fc05c80b701ee3ccc2438e0300f61e6c17480af008a0254006413185f21bcc0e880a1028a370207bc2e509ce0e8c85c8464800b003c501800f000e25dc002813101ee001c0078fa3000a04c46da845282631f847818a3314da37a478a812d94c6010e1fb8a6a800b010c00789771f4629bc002825b14c603de1fa80e1890a2972002c00f14c2003c13d8d53040e29ac07581950fbe3c0423e8a470fca1d840038a3302020dfc3b88a1d0516001408780f703260b4c10b82c5041a09342aa400593d603cc0708a5d0736001207bc28b0396)) (q (ReplayFast.packedGroup 6 0xfe13b82e11e4100ee0028015093e000c1958023007e000c140803a807f000c4b9403b948603f451b40158946003e00a803f0d6a003c01d8007051e3f0c032849f087e29540369081004211542138429182901b61598076802b00ec003803f0d6a003c1478fc300ca01b452a80772102005203bc7eb0e3a29a480a89f4807f020403b8095001e00ec01f86b5000e0a3c7e18065093e10fc0b08271210236fc01090770556028c22a8423097a0334480818500ad028e3f087eb1e061c74051827f202a37c44fc40a394960c1452c4077807e1ad4007803b00ee001a04ac03b001e001c35a828f1f860aca040c03b000e0d5c01f86b5001e01de1478fc300ca01da036c16104e20a3c6df806c80ef001c84082b3004211c422b406d84e203b4810853918390196138816503ba38e46fb80f4807f00ec003849f087e09c4840803f01c6100c22a87df0fc21ed453686ad14be298429e8f0d062e3efc11f860700f63d4a01fc03b000e003c35a87d1051e3f0c1599081093e09c41ab843b007e012e2138a5e807f100c66687e50fc61c6438b8a6b13d6291c1148649069d00ee0018a3f000a00ec0118003093e10fc8558a350b1e290a01dc071000628fc002800f008209ec0118003007609644b98a41072a396c073822b146100ee00780410036065421f8023000602f466687df0fd61ef438e8973146a29041cc82a9146e08ac4f381c71461008e0018a32801f000c0078005093e008c01d90810006003c1958005093e008c01f828105da37c455e849b153100fe21f8281131210a413484931bd9008e00180050046003c19586f305ce0d5c06c8a37093625ca011c0030656003c1408005093e008c01d803f00964204176404b800a127c6f88ac11cb608d411589f903f2296201fc43f05020d644c4403b86560a044b98a4309c628fa011c005004642040118003001e0cac01d82ed08ae1fac38e829b007e2aec115807714a900fe24d80770fd61c7414d8a970456293201dc023001e25ec4c289870712396c115807712e9008e001832b001e25cc51f849b146d003e03880030656006c01f840308ae1f7c3de8977028a29a453084b314bd0036246838b00d9000e00183f700360014006800f032a42ac001819f007610fc13284bd0046022c02584550fd61c741618a228047000c01d84bd033e099403580231bd9003e00281952156001421f800d04ca0194007808b0101003e01081e9017610fc25e84550fbe09944c48a9915162a940518317048e003a032c3a10042000c37990391d1d003600683f700050036001800d00360654536804d8116298a012c01b032a120c22a89b307162ef2006c00d05ce0012006c04101421bcc19a8977028a372c0328198800701c4001800d000a128c55d800d0006013453580050946096404a8025084e2a22012c00d07ae006c0ca843f04ca333421880a30fd628ac13f871d14ae0a6c117802513ed02560068986809b01c4026406589460012026c01b032a00340f38ccd0fbe1fac38e8a6b04ca079c14c824704922a2455183ad152d003e1248606801b01c4002800d0462000c21d8375001e0bb472d400f800610ec1ba800d046225ec0268984801b0014007800300e225dc00d8195087609ec1ba825900ca297c534842701de28740738a47001a0252077c43b06ea29a422b87df0f7a168453040e79ea201ec0908161051e0ebc2b782e10556045c0a18412801f0014038801b032a374c66687e30e2e000c21d827b03d21ad41ba80a514c629a4307802f0af2291c24389eb051a0324153811f01de05540a8800f02f9032610d811505c101c685580048037007c0024003800a007c0ca801b03d2022c03880c9000a006c136801f032a13cc07380f3215609dc2148f5101d61c1466680030fc21fac1d08f030e3a379c36081ef053503ae0b0828f01d50326002801b003e03240ca40f384ee0584147801f032a022c279843f17a642ac7a88bc308ce2f74075c5990392015a073c0e70036001400f819509e611cc85580c901d315b454440e78036001400f819509e629aa00dc005158229b400d90ab17d9006e00f801b0329038e8558bc480e710a40394025a146043c01240e1893e001206cc0a100420e846e5836b13090326279898681831f7c3de897714c2051409583f914b902f6213842516fd02e611d9034816f3e242a7827b039603ec08984ff029d029e2138fbf05aa029a058c0971b8502be0e4851e80d713bc03585c081533c0c2ca408f954a120c557408195023c34550407d8baa28fa03cc2790ac21bd4131804480e710fc184406f88da3e9a035c31f0a0d012e03c852c801f198400740458dea103a01dc6f9036900b61958b5280531acc0fe4013885a039a007c25d042900361c7843f105a0212005c23315e500160068a03000a184c0068005076e003c0098029000e28cc0058a6900fe0e2c1b18a6d08ae1f8c38b802d05ae1bd45238f95044e192415f402d801a00141db800f002600a40038a33001629a403f838b06c629b408084570fbe3c045378ea101d61b5c7ca8183143a14c42e790a10075002e1c584570fca1c643f087b50eca01fc2a08549065e3ec417480e30422002a014c00d12ed004e014800d14d5002e0228032800b00340028dd30052001c007800b002625dc040807f07160d8c22b8bd50fc2) (ReplayFast.packedGroup 6 0x1422383df1565001600080031572260c55980270de62ad401887910e2e00145298007810a00bc53b83f5153d0016000800315662ae44c180270de62ad401887930e321e343de876f0502081454984450b06025c1c085a5096616d40d18f1f0b6e057c1b6857d0912153402a88070e49000e53380018036001400390ab004603840018bed000200341c5835d151500361418e630ca20d7452c4001801a008c00780050006058413b800106ba290a006c02301c200140018bed00ba003400a8a4a801b0a0c007816104ee0a2c00f81c9001a1cfc2bb90a3015e008402b8117023200442e2818b046d007e17680da8007001400f80030056109c2df8dd5146900ae0028003043e00ac00f80230506038430b803307162a22001c02b003e008c141800500060bb401984270b7e28d41fb8354806700140708e630c2e194452b857b146100ae00f843b0d66008c141800f000a09dc3e88a35084e0e2c39f8577005601f200fc0230506038421f800f000a01740f8801f1496295c21383ed01ba295200fc1e90876001413b801f001e0a2c01981af01ae1254252802b007a3d6c3e480c88067008c13282ed01b6109c5438efd14fd008e038800f000a0384011803b02c209dc51980019c7200042b540238066008a01dc00314be3a842a3841a804707a40708a6d001a01cc021802280670014855800f000a012c21d82770066035c24a84a514be12a4043838b004a00ea019c2ed006500ee070843f000611543ef8f011d4100ce070843f000629a452f8a610616109c3ef87e11e021ef41b34007800a000c2f680e1087e003c00281610036000c213838b08aa1f843f58f030e3a29bc0038ac50b2a0c142988abf0392016c0198a450fa211d452d901513f500ce070800300e6022c0558ac2800f000c007800501c2109c21f801b0716115453787eb0e3a09dc21d800701ae125410f84a509522b0c04382a9004a27ec52d85f109822912003c003001e00140708427087e006c1c5845514de1fac38e87df0f7a2afc003829b148a08bc13289fb024a071c54d402582c20a2c2b7824d004307240b0828b0ade02bc08c81e50526064200dc01b001e00140708021006600944bb828312e6262484081fb085225d4328800d1cc500ce00280210af625ca010c02107ee031c0704021801e00141f6897707ee00148558dc5004a09940108e5c8037006c070802500e20f144c38645096d006e01986b30006001407090ab004a006c3ef803b06aa02d44d0403b9b8a405a00dc00f1e02006c3e8897280670384012898703e225da015c561092a05840e490a3206d0096001898a80370ee44bb400f8036003c5168971000628bc0388a1d004a287a007c0050036000c517832b001e127c10f8a2b03e22872012c38b0691008e0268a328037008c144801b001e001424f80250852185c015807107ee03a4535402b804a001424f90ab08861abc01584830fd61c743c084830fc23c0c3ef8f0101160e9c214800504ee000c7508a5f1466367c30186c11c0a18fc11f82fe80572a0420d87eb0e3a1e045314025800a127c1448003004a01c40158bed151629b41de838b1cc6036c3288a431e1e2962015c49f051214646ea802b146a0ddc520402b8056109c52f81f1151100ae14484430c2e2a2420f8a6a804b001485580050006063c144849f0b7e185c03a821f152d008e00d8003000a127c21f8071151a29bc213838b08da11546f887eb0e3a001400785ab00062b142d98ac314de0aa403789fb0066291200dc0710006262c4bb897b077e25f200ac38b01b5003e001801502d601c4007800300363a2400a8025151a28bc0118427203e1fac38e803b000a000c015813d14b627ec80a8a6e804b00941a0805317d900961958a1f084e009450e40538866000c065853104f636cc2084023800629145468427004a29ba007c00300363a2400a85bf03b61f7c3f58f010e3a008c0488341001e00ee061878114dd003e00180150b7e006c74481db0fbe3c043f5871d004602441a08007800e000c2bd800f14de2b0c15d8a5a8047000c08e85bf004a008c6d28a1c804b000c23680dc8047000c5178a6f04ca0b0a00ac003130a25c44c5816300e225ea007c00704e2000c21d8e39031a105a001c015000e09c400786b500060a3c2cc80530aba05840e480af0aa6015c19084d50791000e00a80072102008c01282690852000c1958281002a001c24f843f001a37b2012c02500060cac0118281002a001c24f843f003e003c01d8b3b07ee2a2c5f68aa5011e371c1d387df048208fc3c48317153100ee2518ac0804b000c195802305020054003849f087e0d6400a80070d02008c0078025001a396c115822914b200ce58f8066804b008c00a8007001e0d340ee806b1cb6019c11a89f8804700540039081002a001c24f843f007610a40118a6b07ee00940608a5e804700ec214802300060cac00a8007093e33343ef87e10fca1ef43da873312ee297c523838b20a219245318dd700f6051453080c5020a02b409580a70fb60b3c2a1803280770054003800f094629b2011c015000e127c21f800f069a0774071833508aa1f7c3de8977028a297c5368a61052215dc812806714d614bc828818114c50056011803b000a003c00a849f087e000c1fe827701d6145c7a88531097a114c3f080a91485))) (q (q (ReplayFast.packedGroup 6 0x20847598e111af63adc75d8eaf1d561224023830c80070004004800d0bba00140ca800707d616ac09485d70b96178400d815107de01445028003004a0434034802100460dec5c14025800229da00dc0010202364c2ba86ff08f207345b68eb31d46378c75b8ebb05e63abc258803906463732006c001001200140ca83ef07d6001c0068fb316da00940a58155140a04442ed85cf002200045b680090b5600140ca83ef07d6121c02881831eba180c73a8dbd00360d6c739402580020404008c57508f239f2006c001001200140ca83ef07d6001c012814b02aa281428485db0b9e170c00685750dfe11e40e68b6d1cf90036002819507d60fbc00486f500a2060c31b85f500be00440064025800204046c985750dfe11e473e8d6f1d0a2db400f82f5039a17247464023800208c455a4021800226944da823113b9007e0008bb316f608c45fa401b800239e471b8e751ce2359c17a83028013000400f8001000a06541f783eb000e19f438287030202014400d800903aa147400ec0011cee38ec6ee812703d62dca00dc0010896040413d801b03a20a3c1758151020606a40878a050bfe2db41f2810d0c7a2ecc5bd84ab1729006e0a582c902a9004e0008b2b165a191c5714007800a06541f880068017000404e801d15fd001e00281950016004c00d86ff001a001c0e483eb002d006e009800b04ee00140ca81210896174c0108007003500860e48599067a041c7a7401b800200844ef40138002002c8558005032a09dc001800d002603e42f480d7094a037c2548087004a2db41f580010c0610ec0528637063a17dc21e8ab500022ae451e83f314a5004e006843b0026002c8558005032a128c22583a10036029401181830ace0d940b782ab07620394014402380020cb413b8121094617e431b811f0a520fbc004800115662a7c5428a7717fa130a00dc0050c25002e855800a802f0004305400b8002002c001846f147a2adc55a85211509002e855800a80270004009400b801a004400080a100162db400684a30742289c5598a9317fa02c2005c00d001600460008a27150a2ae40d08a92801700140ca83eb0946073457e80a5002e168a003c0010549001600a8001147a001c001800b000a00048378a530446006a002c0010016001400180070022391c0d583cd13e608bc00dc0d120a50046000800b000a000c00386bb001a14fc6e4883f0e3a000432f80991ef227ca005c0010006001c002802300162db400d83fd20de009c015801104da0a5401880d280570004529401b8002001c0088001000e000c0058b6d003600bc000826d20de009c01580d3052a2e7c018c40102d900be000800b16da008c001800704da00141e5906f005e01244058296805f09dc136859f03ae03ac2e2851701be14c40f988411c0d006e00089dd139626a4306842f09f9002e0008007001600463068ab48017001401180110006001c35d800d003600041af83fd004e2ad4000826d13e615940058a7707ea2a7c0688de904863ae2013c001141d004600380110c1a000455a4011800200340118003000e1aec0028011004e006c1af802b00022a12015c54500fe125c3b3401b8396043c00d86ff1d32054c80d85f90a1218ca013c00104da2d3c5a48231085e0222008c001000a0a2c0118003000e09b413b8161002215bc0d5802706be36342178c0f03e23042013d0a3021e05341264023800e008600086bb0e0a007e0138982801703c40058763105d006e2cc828f0396043c2488d37037a19bc2c68260802300142cc827702c2167c2a881c9004203ac0f18d4d007e00444f685c4800f000455b8001000e000c00d805d14a5001e000801b0006001c00283cb003e008c5078ab300020c6c54940238516055c3bc82390c3e153c2cb811909f6198c05c841309b20fe402c401f8002001400d80030506001c1f690ab15262a145598b7906e6212c049871d01fe018c4f9401b8002001c55b8001000a010455c4013835e009a003c0070002000c0f88ab4800f000400680131572000400d8ab70002001413d8101000641bc5078007013e1bd40228a851f2a3e2423b846b00fe18dc29880b7033a27ca003c001156a294c8378ab3000e118a00dc001156e0004002843b04f604042508003156a2acc54983810002283c002827b0876128400d81d502ba27ca00dc001021e08c413d843b09422acc14d878f0f261d9438c8525150a121c832827b053e05fc05990a0802700040068387157200040098ab70002001403c8003156a294c55984c1000f1e4438b80068027000455b8001000a167c0f18277051e05842b780792156000c0098f5104b201ec17082ab022e428c0e2835f0126234c38d4013800201e401383cb04ee0a3c0b0856f0b3e078c1da80a50876167c0f18487010e0b8418e8f6302fd003e000828100262e22002c005001e005600080bf1305003e0008a3c800b003c1fb8003000a0004237906b153d003e0008003000a09b42378a2713062ad41188563106a03441ff878d153e1ef41fa8a771526025c17e40058002289c0008ab700020014001800d001e07c455a8207043e357a007c00105022ae4251809f0dea283c5428f8900fe14c47c3876b0eca1e2c3c78463156a146454f8a930856412a006c001130500160028001156d00160028001144d0016000800304ca) (ReplayFast.packedGroup 4 0x4400f8ed11b220bd477185df002d004600083eb08f238fa006c0010016000c0048005032a0fbc1f58007087609ec24380511f2a3e2415b80cf01063edc2dd85d1032e3e3400684910211003604d800d006e0082006c0011d4a3ac401b8d7d05ea2702005c001000600140ca83ef07d6001c005857508f200341578d9300223af45b690a1004d004600084790aea001c75e8deb009e07ac007c02d16e62e140078b8a801b3af400f8ed11dd20bdc6c8400b80060024002819507de0fac00386b304f6121c08080511f2a3e2415b8fb7044a00642fc800d0022004c2ec81a90015004e00d870f0069004601381cf003a359c6b6801a801b05542ec809d0049000e0008009000a06541f783eb0006009c009880f001a0042009c0010006009c0048005032a0fbc1f58007002615d437f84791d6635ec2258023067a18f41f08eab05e22ecc06a8bf48047073c73e40138006009c0048005032a0fbc1f580070dea040402880230442180c00940278002049c5ed8b7304662bc2009c001004a04341f08a05025e08745788b2b00260352011c001003600d45028c2513e5006e0008bb3168e2dec0ae8afe801b173c08f81831f6e146a001c001001216ac002819507d6001c094800d0396175c2ee85cb0bc2006c0a880030aea1bfc23c81cd16da)) (q (ReplayFast.packedGroup 1 0x140ca83eb07de0024001800b001a15d423c8011055e018424e8439058e023406682511d7a013c5b680271c5e406c007401180020fac23c857507de) (ReplayFast.packedGroup 0 0x15000a06541f88001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29585 : (runProg 6 (evenMask 217) (s29585,get4 s29585 0) p29585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h64 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1358 u74 74),(R (R Z5210 u15 15) u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2301 45),(R Z5793 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2942,(R Z7329 u75 75),Z2942,Z2942⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4204 u15 15) u79 79),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1555 29),(R (R Z5278 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3052,(R Z7643 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z934,(R Z4496 u112 112),Z934,Z934⟩,⟨(R u108 Z1846 108),Z5378,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2662,Z6540,Z2662,Z2662⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z1127,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1127,Z1127⟩,⟨Z2040,(R Z5620 u112 112),Z2040,Z2040⟩,⟨Z2796,(R (R Z6847 u64 64) u68 68),Z2796,Z2796⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1412 u75 75),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5844 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2984,(R Z7368 u75 75),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4227 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5294 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6248 u24 24) u75 75),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3089,(R Z7691 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z984,Z4616,Z984,Z984⟩,⟨Z1930,Z5399,Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6616,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3352⟩,⟨⟨(R Z1170 u24 24),(R Z4829 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5683 u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2835,(R Z7055 u75 75),Z2835,Z2835⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1472 29),(R (R Z5244 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),(R (R Z5984 u24 24) u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3002,(R Z7516 u92 92),Z3002,Z3002⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4251 u15 15) u79 79),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1759,(R (R Z5310 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3181 u64 64),Z7733,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z4659,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1962,(R Z5449 u112 112),Z1962,Z1962⟩,⟨Z2750,Z6696,Z2750,Z2750⟩,Z3420⟩,⟨⟨Z1198,(R (R Z4863 u72 72) u112 112),Z1198,Z1198⟩,⟨(R u108 Z2165 108),(R Z5721 u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2870,(R (R Z7117 u24 24) u64 64),Z2870,Z2870⟩,Z3688⟩⟩,⟨⟨⟨Z148,(R (R Z4030 u72 72) u112 112),Z148,Z148⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5260 u15 15) u79 79) u96 96) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R Z6060 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3033,(R Z7579 u92 92),Z3033,Z3033⟩⟩,⟨⟨Z894,Z4336,Z894,Z894⟩,⟨Z1815,Z5357,Z1815,Z1815⟩,⟨Z2640,(R Z6488 u24 24),Z2640,Z2640⟩,⟨Z3244,(R Z7814 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u93 Z1070 93),Z4711,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1993,(R Z5554 u112 112),Z1993,Z1993⟩,⟨Z2775,(R Z6809 u68 68),Z2775,Z2775⟩,Z3512⟩,⟨⟨(R u93 Z1287 93),(R Z4898 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2223 108),(R Z5751 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2886,(R (R Z7240 u74 74) u92 92),Z2886,Z2886⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1369,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z5800,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2953,(R (R Z7335 u24 24) u75 75),Z2953,Z2953⟩⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4209 u15 15) u79 79) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1568 29),(R (R Z5282 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R (R Z6188 u24 24) u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3067,(R Z7654 u24 24),Z3067,Z3067⟩⟩,⟨⟨Z959,Z4568,Z959,Z959⟩,⟨(R u108 Z1852 108),Z5383,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2667,Z6560,Z2667,Z2667⟩,Z3318⟩,⟨⟨Z1135,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1135,Z1135⟩,⟨Z2044,(R Z5644 u112 112),Z2044,Z2044⟩,⟨Z2807,(R (R Z6862 u64 64) u68 68),Z2807,Z2807⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1418,(R (R Z5231 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u45 Z2332 45),(R Z5865 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2989,(R Z7390 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z360,(R (R (R Z4234 u15 15) u79 79) u112 112),Z360,Z360⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6264 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3100 u92 92),(R Z7699 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z989,(R Z4627 u103 103),Z989,Z989⟩,⟨Z1943,(R Z5408 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3373⟩,⟨⟨Z1175,(R (R Z4844 u72 72) u112 112),Z1175,Z1175⟩,⟨(R u45 Z2089 45),(R Z5698 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2839 u103 103),(R Z7060 u75 75),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1476 29),(R (R Z5248 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2396 45),(R Z6000 u68 68),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3009,Z7540,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4276,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1763,(R Z5316 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3205,Z7742,Z3205,Z3205⟩⟩,⟨⟨Z1028,Z4672,Z1028,Z1028⟩,⟨Z1968,(R Z5476 u112 112),Z1968,Z1968⟩,⟨Z2756,(R Z6712 u64 64),Z2756,Z2756⟩,Z3428⟩,⟨⟨Z1231,(R Z4869 u72 72),Z1231,Z1231⟩,⟨(R Z2187 u74 74),(R (R Z5725 u96 96) u103 103),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2874,(R Z7144 u64 64),Z2874,Z2874⟩,Z3708⟩⟩,⟨⟨⟨Z164,(R Z4047 u72 72),Z164,Z164⟩,⟨(R u29 Z1504 29),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),Z6080,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3038,(R Z7611 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z907,Z4360,Z907,Z907⟩,⟨Z1821,Z5361,Z1821,Z1821⟩,⟨Z2646,(R Z6504 u92 92),Z2646,Z2646⟩,⟨Z3258,(R Z7841 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1091,Z4724,Z1091,Z1091⟩,⟨Z1999,Z5588,Z1999,Z1999⟩,⟨Z2780,(R (R Z6819 u24 24) u68 68),Z2780,Z2780⟩,Z3531⟩,⟨⟨Z1307,(R (R Z5196 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u108 Z2271 108),Z5757,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2890,(R Z7285 u74 74),Z2890,Z2890⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1383,(R (R Z5218 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z5810 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2965,(R (R Z7350 u75 75) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4215 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5286 u15 15) u79 79) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2527 49),(R Z6204 u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7677 u24 24) u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z968,Z4588,Z968,Z968⟩,⟨(R u108 Z1861 108),Z5387,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2673,Z6580,Z2673,Z2673⟩,Z3326⟩,⟨⟨Z1143,(R Z4790 u72 72),Z1143,Z1143⟩,⟨Z2048,(R (R Z5658 u96 96) u112 112),Z2048,Z2048⟩,⟨Z2815,(R (R Z6882 u64 64) u68 68),Z2815,Z2815⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1426,(R (R Z5235 u15 15) u79 79),Z1426,Z1426⟩,⟨(R u109 Z2360 109),Z5918,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2993,Z7493,Z2993,Z2993⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4239 u15 15) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1723,(R (R Z5302 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2576 49),(R Z6284 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7711 u64 64) u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z997,(R Z4636 u103 103),Z997,Z997⟩,⟨Z1948,Z5413,Z1948,Z1948⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩,Z3392⟩,⟨⟨Z1181,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z5710 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z7087,Z2846,Z2846⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6020 u68 68),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3018,Z7544,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4288,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1787,Z5326,Z1787,Z1787⟩,⟨(R u113 Z2614 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3209,(R Z7767 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4694 u112 112),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1973,(R Z5502 u112 112),Z1973,Z1973⟩,⟨Z2763,(R Z6793 u68 68),Z2763,Z2763⟩,Z3495⟩,⟨⟨(R (R Z1251 u72 72) u96 96),(R Z4874 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2208,(R (R Z5731 u96 96) u103 103),Z2208,Z2208⟩,⟨Z2878,(R Z7166 u64 64),Z2878,Z2878⟩,Z3719⟩⟩,⟨⟨⟨Z194,(R (R Z4195 u15 15) u79 79),Z194,Z194⟩,⟨(R u93 Z1531 93),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z6100 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3044,(R (R Z7633 u24 24) u92 92),Z3044,Z3044⟩⟩,⟨⟨Z923,Z4418,Z923,Z923⟩,⟨Z1828,(R (R Z5368 u96 96) u112 112),Z1828,Z1828⟩,⟨Z2650,(R Z6524 u92 92),Z2650,Z2650⟩,⟨Z3263,(R Z7848 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z4770 u15 15) u72 72) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2032,(R Z5601 u96 96),Z2032,Z2032⟩,⟨Z2784,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2784,Z2784⟩,Z3540⟩,⟨⟨Z1327,(R (R Z5202 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5774 u112 112),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u49 Z2895 49),(R (R Z7320 u24 24) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1408 u92 92),(R (R Z5222 u15 15) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5827 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2978,(R Z7364 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z323,(R (R Z4220 u15 15) u79 79),Z323,Z323⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5290 u15 15) u79 79) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6224 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u108 Z3081 108),(R (R Z7686 u24 24) u64 64),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z980,(R Z4603 u112 112),Z980,Z980⟩,⟨(R u109 Z1905 109),(R Z5393 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2677,Z6596,Z2677,Z2677⟩,Z3335⟩,⟨⟨Z1161,(R Z4813 u72 72),Z1161,Z1161⟩,⟨Z2053,Z5669,Z2053,Z2053⟩,⟨Z2822,(R Z7015 u64 64),Z2822,Z2822⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1438 u12 12),(R (R Z5240 u15 15) u79 79),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5960 u68 68),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2997,(R Z7504 u24 24),Z2997,Z2997⟩⟩,⟨⟨Z479,(R (R Z4246 u15 15) u79 79),Z479,Z479⟩,⟨Z1735,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6408 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7725 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1004,Z4651,Z1004,Z1004⟩,⟨Z1956,Z5417,Z1956,Z1956⟩,⟨Z2746,Z6683,Z2746,Z2746⟩,Z3412⟩,⟨⟨Z1193,(R (R Z4857 u72 72) u96 96),Z1193,Z1193⟩,⟨Z2156,(R Z5716 u96 96),Z2156,Z2156⟩,⟨(R (R Z2866 u24 24) u64 64),Z7099,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1490 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6036 u74 74),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3029,(R Z7565 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4304,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,Z5345,Z1811,Z1811⟩,⟨Z2626,(R Z6472 u24 24),Z2626,Z2626⟩,⟨(R Z3235 u64 64),Z7789,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4703 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,(R Z5527 u112 112),Z1983,Z1983⟩,⟨Z2771,(R Z6800 u68 68),Z2771,Z2771⟩,Z3501⟩,⟨⟨(R u29 Z1255 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R (R Z5743 u96 96) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2882,(R Z7207 u74 74),Z2882,Z2882⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4199 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1535 93),(R (R Z5274 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z6132,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3048,(R (R Z7638 u24 24) u92 92),Z3048,Z3048⟩⟩,⟨⟨Z930,Z4458,Z930,Z930⟩,⟨Z1837,(R Z5374 u103 103),Z1837,Z1837⟩,⟨Z2654,(R (R Z6532 u64 64) u92 92),Z2654,Z2654⟩,Z3301⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z4774 u15 15) u72 72) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2036,Z5611,Z2036,Z2036⟩,⟨Z2789,(R (R Z6833 u68 68) u92 92),Z2789,Z2789⟩,Z3566⟩,⟨⟨(R (R Z1354 u74 74) u92 92),(R (R Z5206 u15 15) u79 79),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5789 u103 103),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u113 Z2928 113),(R Z7324 u75 75),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R (R Z5211 u15 15) u79 79) u96 96),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2303 45),(R Z5794 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2946,(R Z7330 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z270,(R (R Z4206 u15 15) u79 79),Z270,Z270⟩,⟨(R u29 Z1557 29),(R (R Z5279 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6156,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3054,(R Z7646 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z936,Z4502,Z936,Z936⟩,⟨Z1847,Z5379,Z1847,Z1847⟩,⟨Z2663,Z6548,Z2663,Z2663⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z1132,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1132,Z1132⟩,⟨Z2041,(R (R Z5627 u103 103) u112 112),Z2041,Z2041⟩,⟨Z2797,(R Z6848 u68 68),Z2797,Z2797⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1414,(R (R Z5228 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2329,(R Z5845 u112 112),Z2329,Z2329⟩,⟨Z2985,(R (R Z7369 u64 64) u75 75),Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4228 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5295 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6252 u75 75) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u108 Z3090 108),(R Z7694 u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z985,Z4619,Z985,Z985⟩,⟨Z1936,Z5401,Z1936,Z1936⟩,⟨(R u49 Z2693 49),Z6620,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3355⟩,⟨⟨(R Z1171 u24 24),(R (R Z4830 u72 72) u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5694,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R Z2836 u103 103),(R (R Z7057 u75 75) u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u29 Z1473 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R (R Z5988 u68 68) u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3003,(R (R Z7521 u64 64) u92 92),Z3003,Z3003⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4252 u15 15) u79 79),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1760,(R (R Z5311 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3182 u64 64),Z7735,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1016,Z4663,Z1016,Z1016⟩,⟨Z1963,(R Z5454 u96 96),Z1963,Z1963⟩,⟨Z2751,(R Z6700 u64 64),Z2751,Z2751⟩,Z3422⟩,⟨⟨Z1199,(R Z4864 u72 72),Z1199,Z1199⟩,⟨(R u108 Z2173 108),(R Z5722 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2871,(R Z7120 u92 92),Z2871,Z2871⟩,Z3689⟩⟩,⟨⟨⟨Z160,(R Z4034 u72 72),Z160,Z160⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2497 49),Z6064,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3034,(R Z7582 u92 92),Z3034,Z3034⟩⟩,⟨⟨Z901,(R Z4338 u103 103),Z901,Z901⟩,⟨(R Z1817 u103 103),(R Z5358 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2642,(R (R Z6492 u24 24) u64 64),Z2642,Z2642⟩,⟨Z3245,(R Z7816 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u93 Z1077 93),Z4712,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1994,(R Z5577 u112 112),Z1994,Z1994⟩,⟨Z2776,(R Z6812 u68 68),Z2776,Z2776⟩,Z3515⟩,⟨⟨(R u93 Z1292 93),(R (R Z5193 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2232,(R Z5752 u96 96),Z2232,Z2232⟩,⟨Z2887,(R (R Z7245 u74 74) u92 92),Z2887,Z2887⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1370,(R (R Z5215 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z5802 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2958,(R (R (R Z7342 u24 24) u64 64) u75 75),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4210 u15 15) u79 79) u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1590 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7659 u24 24) u64 64),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z960,Z4576,Z960,Z960⟩,⟨(R u108 Z1855 108),Z5384,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2670,Z6564,Z2670,Z2670⟩,Z3319⟩,⟨⟨Z1137,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1137,Z1137⟩,⟨Z2045,(R Z5645 u112 112),Z2045,Z2045⟩,⟨Z2809,(R (R Z6873 u64 64) u68 68),Z2809,Z2809⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z1420,(R (R Z5232 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u45 Z2334 45),(R Z5866 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2990,(R Z7489 u24 24),Z2990,Z2990⟩⟩,⟨⟨Z366,(R (R (R Z4235 u15 15) u79 79) u112 112),Z366,Z366⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5299 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6272 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3105,(R Z7702 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z991,(R Z4628 u103 103),Z991,Z991⟩,⟨Z1945,(R Z5409 u112 112),Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3375⟩,⟨⟨Z1178,(R Z4846 u72 72),Z1178,Z1178⟩,⟨(R u109 Z2110 109),(R Z5699 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,(R Z7062 u75 75),Z2840,Z2840⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1477 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R Z6008 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3011,Z7541,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4277,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1765,Z5317,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z6448 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3206,(R Z7747 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4675 u112 112),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1969,(R Z5489 u112 112),Z1969,Z1969⟩,⟨Z2757,(R (R Z6747 u64 64) u68 68),Z2757,Z2757⟩,Z3430⟩,⟨⟨Z1234,(R (R Z4871 u72 72) u112 112),Z1234,Z1234⟩,⟨Z2189,(R (R Z5726 u96 96) u103 103),Z2189,Z2189⟩,⟨Z2875,(R Z7151 u64 64),Z2875,Z2875⟩,Z3710⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4190 u15 15) u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1505 29),(R (R (R Z5265 u15 15) u79 79) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3041,(R Z7622 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z908,Z4364,Z908,Z908⟩,⟨Z1822,Z5362,Z1822,Z1822⟩,⟨Z2647,(R Z6512 u92 92),Z2647,Z2647⟩,⟨Z3259,(R Z7842 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z1095,Z4727,Z1095,Z1095⟩,⟨Z2001,Z5592,Z2001,Z2001⟩,⟨Z2781,(R (R Z6820 u24 24) u68 68),Z2781,Z2781⟩,Z3533⟩,⟨⟨Z1321,(R (R (R Z5197 u15 15) u79 79) u96 96),Z1321,Z1321⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5759,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2891,(R (R Z7291 u64 64) u74 74),Z2891,Z2891⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1401,(R (R Z5219 u15 15) u79 79),Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z5811,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2970,(R (R (R Z7352 u64 64) u75 75) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z300,(R (R Z4216 u15 15) u79 79),Z300,Z300⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z5287 u15 15) u79 79) u103 103) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2528 49),(R Z6212 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7680 u24 24),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z969,(R Z4592 u103 103),Z969,Z969⟩,⟨(R Z1867 u68 68),Z5388,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2674,Z6584,Z2674,Z2674⟩,Z3328⟩,⟨⟨Z1145,(R (R Z4791 u72 72) u103 103),Z1145,Z1145⟩,⟨Z2049,(R Z5661 u96 96),Z2049,Z2049⟩,⟨Z2817,Z6951,Z2817,Z2817⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1428,(R (R (R Z5236 u15 15) u79 79) u96 96),Z1428,Z1428⟩,⟨(R u109 Z2361 109),Z5942,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2994,Z7495,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4240 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1729,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2577 49),(R Z6288 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7720 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z998,(R Z4639 u103 103),Z998,Z998⟩,⟨Z1950,Z5414,Z1950,Z1950⟩,⟨Z2736,Z6676,Z2736,Z2736⟩,Z3395⟩,⟨⟨Z1182,(R (R Z4852 u72 72) u96 96),Z1182,Z1182⟩,⟨(R u109 Z2122 109),(R (R Z5712 u96 96) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z7089,Z2852,Z2852⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6024 u68 68),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3020,(R Z7545 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4296 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,Z5330,Z1788,Z1788⟩,⟨(R u113 Z2615 113),(R Z6456 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3211,Z7770,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4696 u112 112),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1974,(R Z5516 u112 112),Z1974,Z1974⟩,⟨Z2764,(R (R Z6794 u24 24) u68 68),Z2764,Z2764⟩,Z3496⟩,⟨⟨(R (R Z1252 u72 72) u96 96),(R (R Z4876 u72 72) u103 103),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2209,(R Z5735 u96 96),Z2209,Z2209⟩,⟨Z2879,(R Z7169 u64 64),Z2879,Z2879⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4196 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5270 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2510 113),(R Z6108 u75 75),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3045,(R (R Z7634 u24 24) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z924,Z4422,Z924,Z924⟩,⟨Z1830,(R Z5370 u96 96),Z1830,Z1830⟩,⟨Z2651,(R Z6528 u92 92),Z2651,Z2651⟩,⟨Z3291,(R Z7850 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z4771 u15 15) u72 72) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2033,(R (R Z5603 u96 96) u112 112),Z2033,Z2033⟩,⟨Z2785,(R (R Z6829 u68 68) u92 92),Z2785,Z2785⟩,Z3543⟩,⟨⟨Z1329,(R (R (R Z5203 u15 15) u79 79) u112 112),Z1329,Z1329⟩,⟨(R u108 Z2282 108),(R Z5779 u112 112),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2916,(R (R Z7321 u75 75) u92 92),Z2916,Z2916⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z5223 u15 15) u79 79),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z5828 u103 103) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2979,(R Z7365 u75 75),Z2979,Z2979⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z4222 u15 15) u79 79) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5291 u15 15) u79 79) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6228 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3083,(R (R Z7687 u24 24) u64 64),Z3083,Z3083⟩⟩,⟨⟨Z981,(R Z4604 u112 112),Z981,Z981⟩,⟨(R u109 Z1906 109),(R Z5394 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2678,(R Z6600 u64 64),Z2678,Z2678⟩,Z3337⟩,⟨⟨Z1166,(R Z4823 u72 72),Z1166,Z1166⟩,⟨Z2068,Z5670,Z2068,Z2068⟩,⟨Z2828,Z7029,Z2828,Z2828⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1468 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z5964 u68 68) u74 74),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2998,(R Z7506 u24 24),Z2998,Z2998⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4247 u15 15) u79 79),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1736,(R (R Z5307 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3158,(R Z7727 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z1005,Z4652,Z1005,Z1005⟩,⟨Z1957,(R Z5426 u112 112),Z1957,Z1957⟩,⟨Z2747,Z6684,Z2747,Z2747⟩,Z3413⟩,⟨⟨Z1195,(R (R Z4858 u72 72) u96 96),Z1195,Z1195⟩,⟨(R Z2157 u44 44),(R (R Z5717 u96 96) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,(R Z7106 u64 64),Z2867,Z2867⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4019 u72 72) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1492 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z6040 u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3030,(R (R Z7567 u24 24) u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4311,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5347 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,(R Z6476 u24 24),Z2628,Z2628⟩,⟨Z3237,(R Z7807 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4704 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1984,Z5529,Z1984,Z1984⟩,⟨Z2772,(R (R Z6805 u64 64) u68 68),Z2772,Z2772⟩,Z3503⟩,⟨⟨(R u29 Z1267 29),(R Z4887 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2217 108),(R (R Z5744 u96 96) u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2883,(R (R Z7229 u24 24) u74 74),Z2883,Z2883⟩,Z3738⟩⟩,⟨⟨⟨Z247,(R (R Z4200 u15 15) u79 79),Z247,Z247⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5275 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2514 113),Z6136,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3049,(R (R Z7639 u24 24) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z931,Z4476,Z931,Z931⟩,⟨(R Z1839 u44 44),Z5375,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2659,Z6533,Z2659,Z2659⟩,(R Z3311 u112 112)⟩,⟨⟨Z1122,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1122,Z1122⟩,⟨Z2037,(R Z5612 u112 112),Z2037,Z2037⟩,⟨Z2791,(R (R Z6836 u68 68) u92 92),Z2791,Z2791⟩,Z3572⟩,⟨⟨(R Z1355 u92 92),(R (R Z5207 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u108 Z2289 108) u112 112),(R Z5790 u103 103),(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨(R u113 Z2933 113),(R Z7326 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1360,(R (R Z5212 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u45 Z2304 45),(R Z5797 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2949,(R (R Z7333 u24 24) u75 75),Z2949,Z2949⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4207 u15 15) u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1564 29),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3056,(R Z7649 u24 24),Z3056,Z3056⟩⟩,⟨⟨Z941,Z4504,Z941,Z941⟩,⟨(R u108 Z1849 108),Z5380,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2665,Z6552,Z2665,Z2665⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z1133,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1133,Z1133⟩,⟨Z2042,(R Z5633 u112 112),Z2042,Z2042⟩,⟨Z2801,(R (R Z6855 u64 64) u68 68),Z2801,Z2801⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3855,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1415,(R (R Z5229 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u45 Z2330 45),(R Z5855 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2987,(R (R Z7376 u64 64) u75 75),Z2987,Z2987⟩⟩,⟨⟨Z354,(R (R Z4231 u15 15) u79 79),Z354,Z354⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5296 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6256 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u108 Z3092 108),(R (R Z7696 u64 64) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z986,Z4620,Z986,Z986⟩,⟨Z1937,(R Z5403 u112 112),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6624,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3357⟩,⟨⟨(R Z1172 u24 24),(R (R Z4833 u72 72) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5696,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R Z2837 u103 103),(R Z7058 u75 75),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1474 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),(R Z5992 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3005,Z7523,Z3005,Z3005⟩⟩,⟨⟨(R Z536 u12 12),Z4253,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1761,(R (R Z5312 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3195,Z7739,Z3195,Z3195⟩⟩,⟨⟨Z1019,Z4664,Z1019,Z1019⟩,⟨Z1966,(R Z5463 u96 96),Z1966,Z1966⟩,⟨Z2754,Z6704,Z2754,Z2754⟩,Z3424⟩,⟨⟨Z1200,(R Z4865 u72 72),Z1200,Z1200⟩,⟨(R u108 Z2174 108),(R Z5723 u96 96),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2872,(R (R Z7127 u64 64) u92 92),Z2872,Z2872⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4036 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),Z6068,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3035,(R (R Z7587 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨Z904,(R Z4350 u112 112),Z904,Z904⟩,⟨Z1818,Z5359,Z1818,Z1818⟩,⟨Z2644,(R Z6496 u92 92),Z2644,Z2644⟩,⟨Z3254,(R Z7817 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1082 93),Z4716,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R Z5578 u112 112),Z1996,Z1996⟩,⟨Z2777,(R (R Z6817 u64 64) u68 68),Z2777,Z2777⟩,Z3528⟩,⟨⟨(R u93 Z1293 93),(R (R Z5194 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2241 u75 75),(R Z5753 u103 103),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2888,(R (R (R Z7247 u64 64) u74 74) u92 92),Z2888,Z2888⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1380,(R (R Z5216 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z5807 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2959,(R (R Z7344 u75 75) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4211 u15 15) u79 79) u96 96),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1592 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6196 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3074 u64 64),(R Z7664 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z962,Z4584,Z962,Z962⟩,⟨Z1856,(R Z5385 u112 112),Z1856,Z1856⟩,⟨Z2671,(R Z6568 u64 64),Z2671,Z2671⟩,Z3320⟩,⟨⟨Z1140,(R Z4787 u72 72),Z1140,Z1140⟩,⟨Z2046,(R Z5653 u96 96),Z2046,Z2046⟩,⟨Z2810,(R Z6876 u68 68),Z2810,Z2810⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1422,(R (R Z5233 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u45 Z2335 45),(R Z5868 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2991,(R Z7490 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4236 u15 15) u79 79) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5300 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,(R Z6276 u75 75),Z2574,Z2574⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7704 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,(R (R Z4630 u103 103) u112 112),Z992,Z992⟩,⟨Z1946,(R Z5411 u112 112),Z1946,Z1946⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3382⟩,⟨⟨Z1179,(R (R Z4849 u72 72) u96 96),Z1179,Z1179⟩,⟨(R u109 Z2115 109),Z5702,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,(R Z7064 u75 75),Z2841,Z2841⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3959,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1483 29),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z6012 u68 68),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3012,Z7542,Z3012,Z3012⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z4280,(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨Z1770,Z5318,Z1770,Z1770⟩,⟨(R u113 Z2612 113),(R (R Z6449 u24 24) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3207,(R Z7758 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z1037 u92 92),Z4680,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1971,(R Z5499 u112 112),Z1971,Z1971⟩,⟨Z2759,(R (R Z6766 u68 68) u75 75),Z2759,Z2759⟩,Z3489⟩,⟨⟨Z1240,(R Z4872 u72 72),Z1240,Z1240⟩,⟨Z2203,(R (R Z5728 u96 96) u103 103),Z2203,Z2203⟩,⟨Z2876,(R Z7162 u64 64),Z2876,Z2876⟩,Z3712⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4192 u15 15) u79 79),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1507 29),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6088,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3042,Z7625,Z3042,Z3042⟩⟩,⟨⟨Z920,Z4366,Z920,Z920⟩,⟨Z1824,(R Z5363 u96 96),Z1824,Z1824⟩,⟨Z2648,(R Z6516 u92 92),Z2648,Z2648⟩,⟨Z3260,Z7844,Z3260,Z3260⟩⟩,⟨⟨Z1102,(R (R (R Z4768 u15 15) u72 72) u79 79),Z1102,Z1102⟩,⟨Z2002,(R Z5593 u112 112),Z2002,Z2002⟩,⟨Z2782,(R (R Z6823 u24 24) u68 68),Z2782,Z2782⟩,Z3534⟩,⟨⟨Z1322,(R (R Z5198 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u108 Z2276 108),(R (R Z5763 u103 103) u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2892,(R Z7311 u75 75),Z2892,Z2892⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1404,(R (R Z5220 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5812,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2973,(R Z7353 u75 75),Z2973,Z2973⟩⟩,⟨⟨Z304,(R (R Z4218 u15 15) u79 79),Z304,Z304⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5288 u15 15) u79 79) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6216 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3079,(R (R Z7681 u24 24) u64 64),Z3079,Z3079⟩⟩,⟨⟨Z970,Z4595,Z970,Z970⟩,⟨Z1871,Z5389,Z1871,Z1871⟩,⟨Z2675,Z6588,Z2675,Z2675⟩,Z3331⟩,⟨⟨Z1146,(R (R Z4794 u72 72) u112 112),Z1146,Z1146⟩,⟨Z2050,(R Z5667 u112 112),Z2050,Z2050⟩,⟨Z2818,(R Z6984 u92 92),Z2818,Z2818⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1431,(R (R Z5238 u15 15) u79 79),Z1431,Z1431⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5946,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2995,(R Z7500 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u77 77),(R (R Z4243 u15 15) u79 79),(R (R (R Z455 u74 74) u75 75) u77 77),(R (R (R Z455 u74 74) u75 75) u77 77)⟩,⟨Z1730,(R (R (R Z5304 u15 15) u79 79) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2578 49),(R (R Z6292 u64 64) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7722 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z999,(R Z4640 u103 103),Z999,Z999⟩,⟨Z1951,Z5415,Z1951,Z1951⟩,⟨Z2742,Z6680,Z2742,Z2742⟩,Z3397⟩,⟨⟨Z1184,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1184,Z1184⟩,⟨Z2133,(R Z5714 u96 96),Z2133,Z2133⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7094 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1488 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6028 u64 64) u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3023,(R Z7556 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4297,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z5342,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6460 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3232 u64 64),(R Z7775 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4698 u112 112),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1975,Z5522,Z1975,Z1975⟩,⟨Z2768,(R (R Z6795 u68 68) u92 92),Z2768,Z2768⟩,Z3498⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R (R Z4879 u72 72) u103 103),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2210 u44 44),(R Z5736 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2880,(R Z7171 u64 64),Z2880,Z2880⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4197 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1533 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6120,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3046,(R (R Z7635 u24 24) u92 92),Z3046,Z3046⟩⟩,⟨⟨Z926,Z4443,Z926,Z926⟩,⟨Z1831,(R Z5371 u96 96),Z1831,Z1831⟩,⟨Z2652,(R (R Z6529 u64 64) u92 92),Z2652,Z2652⟩,⟨Z3292,(R Z7852 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2034,(R Z5605 u96 96),Z2034,Z2034⟩,⟨Z2786,(R (R Z6830 u68 68) u92 92),Z2786,Z2786⟩,Z3563⟩,⟨⟨Z1330,(R (R Z5204 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5780 u112 112),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u113 Z2921 113),(R Z7322 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R (R Z5224 u15 15) u79 79) u96 96),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),(R Z5838 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2982,(R Z7366 u75 75),Z2982,Z2982⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5292 u15 15) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u108 Z3084 108),(R Z7688 u92 92),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z982,Z4606,Z982,Z982⟩,⟨(R Z1920 u103 103),(R Z5396 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2679,Z6608,Z2679,Z2679⟩,Z3339⟩,⟨⟨Z1167,(R Z4826 u72 72),Z1167,Z1167⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5671,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2831,(R Z7030 u64 64),Z2831,Z2831⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1470 29),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,(R (R Z5968 u68 68) u75 75),Z2382,Z2382⟩,⟨Z2999,(R (R Z7511 u24 24) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4248 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1749,(R (R Z5308 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3179 u64 64),(R (R Z7731 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1009,(R Z4654 u112 112),Z1009,Z1009⟩,⟨Z1960,Z5441,Z1960,Z1960⟩,⟨Z2748,(R Z6688 u64 64),Z2748,Z2748⟩,Z3417⟩,⟨⟨Z1196,(R Z4859 u72 72),Z1196,Z1196⟩,⟨(R Z2158 u44 44),(R Z5718 u96 96),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2868,(R (R Z7107 u24 24) u92 92),Z2868,Z2868⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4020 u72 72) u103 103),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1493 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6052,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3031,(R Z7572 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z5353,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2633,(R Z6480 u24 24),Z2633,Z2633⟩,⟨Z3242,Z7810,Z3242,Z3242⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4706 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1987,Z5531,Z1987,Z1987⟩,⟨Z2773,(R (R Z6806 u24 24) u68 68),Z2773,Z2773⟩,Z3505⟩,⟨⟨(R u93 Z1281 93),(R (R Z4895 u72 72) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2218 108),(R Z5747 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2884,(R (R Z7232 u24 24) u74 74),Z2884,Z2884⟩,Z3756⟩⟩,⟨⟨⟨Z250,(R (R Z4202 u15 15) u79 79),Z250,Z250⟩,⟨Z1553,(R (R Z5276 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6140,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3050,(R (R Z7640 u24 24) u92 92),Z3050,Z3050⟩⟩,⟨⟨Z932,Z4487,Z932,Z932⟩,⟨(R Z1844 u44 44),Z5376,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2660,Z6535,Z2660,Z2660⟩,(R Z3312 u96 96)⟩,⟨⟨Z1124,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1124,Z1124⟩,⟨Z2038,Z5614,Z2038,Z2038⟩,⟨Z2794,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2794,Z2794⟩,Z3575⟩,⟨⟨(R (R Z1356 u74 74) u92 92),(R (R Z5208 u15 15) u79 79),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2297 45),(R (R Z5791 u103 103) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2934 113),(R Z7327 u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1368,(R (R Z5213 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u45 Z2305 45),Z5799,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2952,(R (R Z7334 u24 24) u75 75),Z2952,Z2952⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4208 u15 15) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1566 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z6184 u74 74),Z2522,Z2522⟩,⟨Z3061,(R (R Z7651 u24 24) u64 64),Z3061,Z3061⟩⟩,⟨⟨Z957,Z4512,Z957,Z957⟩,⟨Z1850,Z5381,Z1850,Z1850⟩,⟨Z2666,Z6556,Z2666,Z2666⟩,Z3317⟩,⟨⟨Z1134,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1134,Z1134⟩,⟨Z2043,(R Z5643 u112 112),Z2043,Z2043⟩,⟨Z2803,(R Z6857 u68 68),Z2803,Z2803⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1417,(R (R (R Z5230 u15 15) u79 79) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2331 45),(R Z5863 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2988,(R (R Z7387 u64 64) u75 75),Z2988,Z2988⟩⟩,⟨⟨Z357,(R (R Z4232 u15 15) u79 79),Z357,Z357⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5297 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6260 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u108 Z3095 108),(R Z7697 u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z988,(R Z4623 u103 103),Z988,Z988⟩,⟨Z1940,Z5405,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6628 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3359⟩,⟨⟨(R Z1173 u24 24),(R Z4839 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),(R Z7059 u75 75),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1475 29),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R Z5996 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3006,Z7531,Z3006,Z3006⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4273,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1762,Z5315,Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3198,(R Z7740 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z1022,Z4671,Z1022,Z1022⟩,⟨Z1967,(R Z5468 u112 112),Z1967,Z1967⟩,⟨Z2755,(R Z6708 u64 64),Z2755,Z2755⟩,Z3427⟩,⟨⟨Z1228,(R (R Z4868 u72 72) u103 103),Z1228,Z1228⟩,⟨(R u108 Z2176 108),(R Z5724 u96 96),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2873,Z7137,Z2873,Z2873⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4039 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),Z6072,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3037,Z7588,Z3037,Z3037⟩⟩,⟨⟨Z906,Z4356,Z906,Z906⟩,⟨Z1819,Z5360,Z1819,Z1819⟩,⟨Z2645,(R Z6500 u92 92),Z2645,Z2645⟩,⟨Z3255,Z7835,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z1083 93),Z4719,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1998,(R Z5580 u112 112),Z1998,Z1998⟩,⟨Z2778,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2778,Z2778⟩,Z3530⟩,⟨⟨Z1304,(R (R Z5195 u15 15) u79 79),Z1304,Z1304⟩,⟨(R u108 Z2270 108),(R Z5756 u112 112),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2889,(R (R Z7271 u64 64) u74 74),Z2889,Z2889⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1382,(R (R (R Z5217 u15 15) u79 79) u112 112),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z5808 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2962,(R (R Z7345 u75 75) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4212 u15 15) u79 79) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1594 93),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z6200 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7666 u24 24) u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z967,Z4587,Z967,Z967⟩,⟨(R u108 Z1858 108),Z5386,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2672,Z6572,Z2672,Z2672⟩,Z3322⟩,⟨⟨Z1142,(R Z4789 u72 72),Z1142,Z1142⟩,⟨Z2047,(R Z5654 u96 96),Z2047,Z2047⟩,⟨Z2813,(R (R Z6877 u64 64) u68 68),Z2813,Z2813⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1424,(R (R Z5234 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R Z5890 u75 75),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2992,Z7492,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4238 u15 15) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1712,(R (R Z5301 u15 15) u79 79),Z1712,Z1712⟩,⟨Z2575,(R Z6280 u75 75),Z2575,Z2575⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7709 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z993,(R Z4634 u103 103),Z993,Z993⟩,⟨Z1947,Z5412,Z1947,Z1947⟩,⟨Z2731,Z6668,Z2731,Z2731⟩,Z3385⟩,⟨⟨Z1180,(R (R Z4850 u72 72) u96 96),Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R Z5708 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R (R Z7067 u64 64) u75 75),Z2843,Z2843⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6016 u68 68),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3015,Z7543,Z3015,Z3015⟩⟩,⟨⟨Z830,(R Z4284 u103 103),Z830,Z830⟩,⟨Z1783,Z5324,Z1783,Z1783⟩,⟨(R u113 Z2613 113),(R (R Z6451 u24 24) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3208,Z7761,Z3208,Z3208⟩⟩,⟨⟨(R Z1038 u68 68),Z4682,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1972,(R Z5500 u112 112),Z1972,Z1972⟩,⟨Z2762,(R (R Z6770 u68 68) u75 75),Z2762,Z2762⟩,Z3493⟩,⟨⟨(R (R Z1248 u72 72) u96 96),(R Z4873 u72 72),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2205,(R (R Z5729 u96 96) u103 103),Z2205,Z2205⟩,⟨Z2877,Z7165,Z2877,Z2877⟩,Z3716⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4194 u15 15) u79 79),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1509 29),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6092,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3043,(R Z7631 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z922,(R Z4402 u112 112),Z922,Z922⟩,⟨Z1825,(R Z5366 u96 96),Z1825,Z1825⟩,⟨Z2649,(R Z6520 u92 92),Z2649,Z2649⟩,⟨Z3261,Z7846,Z3261,Z3261⟩⟩,⟨⟨Z1114,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1114,Z1114⟩,⟨Z2030,(R Z5598 u96 96),Z2030,Z2030⟩,⟨Z2783,(R (R Z6826 u24 24) u68 68),Z2783,Z2783⟩,Z3536⟩,⟨⟨Z1323,(R (R (R Z5200 u15 15) u79 79) u103 103),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5764 u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2893,(R Z7312 u75 75),Z2893,Z2893⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z5221 u15 15) u79 79),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2319 109),Z5815,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2976,(R Z7362 u75 75),Z2976,Z2976⟩⟩,⟨⟨Z310,(R (R Z4219 u15 15) u79 79),Z310,Z310⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5289 u15 15) u79 79) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6220 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3080,(R (R Z7684 u24 24) u64 64),Z3080,Z3080⟩⟩,⟨⟨Z979,Z4596,Z979,Z979⟩,⟨(R u45 Z1873 45),(R Z5391 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2676,Z6592,Z2676,Z2676⟩,Z3333⟩,⟨⟨Z1148,(R Z4798 u72 72),Z1148,Z1148⟩,⟨Z2051,Z5668,Z2051,Z2051⟩,⟨Z2820,(R (R Z6991 u64 64) u92 92),Z2820,Z2820⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1437 u12 12),(R (R (R Z5239 u15 15) u79 79) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2363 109),(R Z5956 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2996,(R (R Z7501 u24 24) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z469,(R (R Z4244 u15 15) u79 79),Z469,Z469⟩,⟨Z1734,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2579 49),(R Z6404 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7724 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1003,(R Z4646 u103 103),Z1003,Z1003⟩,⟨Z1954,Z5416,Z1954,Z1954⟩,⟨Z2743,Z6681,Z2743,Z2743⟩,Z3399⟩,⟨⟨Z1187,(R (R Z4856 u72 72) u96 96),Z1187,Z1187⟩,⟨Z2136,(R Z5715 u96 96),Z2136,Z2136⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7096 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4015 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1489 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6032,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3026,Z7559,Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4300,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,Z5343,Z1791,Z1791⟩,⟨(R u113 Z2617 113),(R Z6464 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3234 u64 64),(R Z7786 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1042,(R Z4700 u112 112),Z1042,Z1042⟩,⟨Z1976,Z5526,Z1976,Z1976⟩,⟨Z2769,(R Z6798 u68 68),Z2769,Z2769⟩,Z3500⟩,⟨⟨Z1254,(R (R Z4880 u72 72) u103 103),Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R Z5737 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2881,(R Z7172 u64 64),Z2881,Z2881⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4198 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2512 113),(R Z6124 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3047,(R (R Z7637 u24 24) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z927,(R Z4451 u112 112),Z927,Z927⟩,⟨Z1834,Z5373,Z1834,Z1834⟩,⟨Z2653,(R (R Z6531 u64 64) u92 92),Z2653,Z2653⟩,Z3295⟩,⟨⟨(R Z1119 u24 24),(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2035,(R Z5606 u96 96),Z2035,Z2035⟩,⟨Z2787,(R (R Z6831 u68 68) u92 92),Z2787,Z2787⟩,Z3564⟩,⟨⟨Z1342,(R (R Z5205 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5782 u112 112),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u113 Z2927 113),(R Z7323 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z5226 u15 15) u79 79),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),(R Z5843 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2983,(R Z7367 u75 75),Z2983,Z2983⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5293 u15 15) u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6244 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u108 Z3086 108),(R Z7689 u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z983,Z4608,Z983,Z983⟩,⟨Z1924,(R Z5398 u112 112),Z1924,Z1924⟩,⟨Z2680,Z6612,Z2680,Z2680⟩,Z3351⟩,⟨⟨(R Z1169 u24 24),(R (R Z4827 u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5675 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2834 u103 103),(R Z7054 u75 75),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1471 29),(R (R Z5243 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R Z5980 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3000,(R Z7514 u92 92),Z3000,Z3000⟩⟩,⟨⟨Z528,(R (R Z4250 u15 15) u79 79),Z528,Z528⟩,⟨Z1750,(R (R Z5309 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3180 u64 64),(R (R Z7732 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4655 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1961,(R Z5443 u96 96),Z1961,Z1961⟩,⟨Z2749,Z6692,Z2749,Z2749⟩,Z3418⟩,⟨⟨Z1197,(R (R Z4860 u72 72) u103 103),Z1197,Z1197⟩,⟨(R Z2159 u44 44),(R (R Z5720 u96 96) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2869,(R Z7114 u24 24),Z2869,Z2869⟩,Z3684⟩⟩,⟨⟨⟨Z147,(R Z4023 u72 72),Z147,Z147⟩,⟨(R u93 Z1495 93),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),(R Z6056 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3032,(R (R Z7577 u24 24) u64 64),Z3032,Z3032⟩⟩,⟨⟨Z883,Z4318,Z883,Z883⟩,⟨(R Z1814 u103 103),Z5356,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,(R Z6484 u24 24),Z2639,Z2639⟩,⟨Z3243,(R Z7811 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4707 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1989,(R Z5551 u103 103),Z1989,Z1989⟩,⟨Z2774,(R (R Z6807 u68 68) u92 92),Z2774,Z2774⟩,Z3506⟩,⟨⟨(R u93 Z1286 93),(R (R Z4896 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2220 108),(R Z5750 u96 96),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2885,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2885,Z2885⟩,Z3758⟩⟩,⟨⟨⟨Z263,(R (R Z4203 u15 15) u79 79),Z263,Z263⟩,⟨(R u29 Z1554 29),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3051,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3051,Z3051⟩⟩,⟨⟨Z933,Z4492,Z933,Z933⟩,⟨Z1845,(R Z5377 u112 112),Z1845,Z1845⟩,⟨Z2661,Z6536,Z2661,Z2661⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z1125,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1125,Z1125⟩,⟨Z2039,Z5618,Z2039,Z2039⟩,⟨Z2795,(R Z6840 u68 68),Z2795,Z2795⟩,Z3581⟩,⟨⟨(R (R Z1357 u74 74) u92 92),(R (R Z5209 u15 15) u79 79),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),(R Z5792 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2939 113),(R Z7328 u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29585 ok29585)
