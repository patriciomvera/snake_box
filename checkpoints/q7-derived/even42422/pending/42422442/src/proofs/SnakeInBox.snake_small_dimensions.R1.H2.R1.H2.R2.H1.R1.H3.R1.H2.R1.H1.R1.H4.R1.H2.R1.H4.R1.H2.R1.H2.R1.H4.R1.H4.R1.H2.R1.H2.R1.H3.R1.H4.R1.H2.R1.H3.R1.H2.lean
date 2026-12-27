import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s27957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 1135024762163740739) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 8265060178308352278580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130538759554515012) (lf 15638241477) (lf 15638241477))) (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 954858788715397166) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 1130485978969063432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 936826793187737614) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 92369916755996) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 7084369465202851627036) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1130531059349127182) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086116386258998) (lf 1062977062656868400) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7969822186296669536392) (lf 1008901980485607470) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150015983770) (lf 1135012670488936512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130511269750145062) (lf 14832803997) (lf 14832803997)) (lf 1040481))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 918820096091717660) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027382921) (lf 7822338327135587500096) (lf 14027382921) (lf 14027382921)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663))) (node (node (lf 1253513) (lf 3342711) (lf 1253513) (lf 1253513)) (node (lf 1071952929991475342) (lf 100065759313974) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223439) (lf 1130531058946473992) (lf 6510223439) (lf 6510223439)) (node (lf 909417) (lf 9076626827968315326484) (lf 909417) (lf 909417))) (node (node (lf 99516339626131) (lf 864777994370547742) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 774711505488019486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 1130511268542185492) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 8781713142954398154832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 100060793167926) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 101165472088112) (lf 17114587351) (lf 17114587351)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 963857191877132318) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874094915720) (lf 9298167925027583557696) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908967) (lf 1098997066737025112) (lf 1908967) (lf 1908967))) (node (node (lf 11610988683) (lf 86871619690526) (lf 11610988683) (lf 11610988683)) (node (lf 16308953267) (lf 1135019266484961356) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 747682759690207244) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 8707800033984021921814) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 105564391891008) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107875993) (lf 9298023791147809767454) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827037) (lf 85222217875478) (lf 1827037) (lf 1827037)) (lf 1108019664322756792)) (node (node (lf 1581215) (lf 1008911876090257472) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 134150821412912) (lf 942183) (lf 942183)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 783720903363379244) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 9371954913417183887446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 1108015258960576620) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863866925062) (lf 10201186371) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 1144052854018785404) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576181) (lf 9076734923155465437220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893333) (lf 878297596391964716) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558540946620442) (lf 819750800967778350) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130504672546062372) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703836)) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 891820488761327684) (lf 1990851) (lf 1990851)) (lf 3522847)))) (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1135030259721961539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 9371954894725486215220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676901) (lf 1044943975603830854) (lf 15906676901) (lf 15906676901))) (node (node (lf 145136138895364) (lf 3309923) (lf 145136138895364) (lf 145136138895364)) (node (lf 25841409253391) (lf 1144009973065302062) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 85221278351368) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773485231) (lf 6124994653782087483412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1107970730014720014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 7305793459875714990136) (lf 16577880279) (lf 16577880279))) (node (node (lf 221203) (lf 878307492533633076) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 1135019267558703180) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (lf 1024065))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1008892088639291420) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638077637) (lf 9371864829330008408128) (lf 15638077637) (lf 15638077637)) (node (lf 16577798375) (lf 1071971070926241872) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 3288719405) (lf 1144014371111813174) (lf 3288719405) (lf 3288719405)) (node (lf 1712333) (lf 1130534357481406472) (lf 1712333) (lf 1712333)) (node (lf 909361) (lf 8707800032884510294036) (lf 909361) (lf 909361))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 8264916051025648255006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 1130522263658627092) (lf 14564384921) (lf 14564384921)) (node (lf 16577896665) (lf 9076861061328427384936) (lf 16577896665) (lf 16577896665))) (node (node (lf 10551960982613777399830) (lf 1135007172595253302) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 7084369473998944649260) (lf 16980091037) (lf 16980091037)) (node (lf 6510288977) (lf 108862053597232) (lf 6510288977) (lf 6510288977)) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 94569275523116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302214667) (lf 8265096220299510841420) (lf 5302214667) (lf 5302214667)) (node (lf 1908905) (lf 1071984265065775208) (lf 1908905) (lf 1908905))) (node (node (lf 13758472325) (lf 94568939978796) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 123155503644750) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 828747552983023628) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9002758795676143108132) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 112163273637964) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 1008893184392675358) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 882790749182656534) (lf 1810587) (lf 1810587)) (lf 1024123)) (node (node (lf 12953297049) (lf 1135014321366990912) (lf 12953297049) (lf 12953297049)) (node (lf 17114325175) (lf 9371954890327439704108) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 882806692436803640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326231))) (node (node (node (lf 2617434119) (lf 3211609) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 918828892184739884) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 90170356359204) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1130538762373087342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 116561320018004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025317) (lf 819747501627588636) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 698139315632504846) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547861) (lf 8781587019075087368230) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393367) (lf 94568939372588) (lf 12416393367) (lf 12416393367)) (node (lf 1548443) (lf 954858789789138990) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130517866685792292) (lf 6241820749) (lf 6241820749)) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 117660831105102) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1008901980485697582) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130517868833275972) (lf 7315726437) (lf 7315726437)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1144052856904466556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 8265006136212335362102) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169894) (lf 98966247686196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 1130511267736879112) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 6125057704176870785044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9371810766343270563868) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130493676355878932) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 9076689904751377694788) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1135023665605214292) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 774706007527227422) (lf 92919941079177) (lf 92919941079177)) (node (lf 15637979273) (lf 1135012667535769664) (lf 15637979273) (lf 15637979273)) (node (lf 16040911047) (lf 1107999867945271376) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 963875883574804544) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130538755527983112) (lf 5839167571) (lf 5839167571)) (node (lf 7315726385) (lf 6125057705276382412822) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230220957885309074) (lf 107213927809068) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405158271937331252) (lf 8264952079822667284510) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564368537) (lf 1130533258775068692) (lf 14564368537) (lf 14564368537)) (lf 16577667257)) (node (node (lf 105014031999119) (lf 105558351306816) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 15101305049) (lf 118757658394672) (lf 15101305049) (lf 15101305049)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 3154468875) (lf 105564391800896) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 1008922871206674510) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1108013062084804712) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 100066498117686) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 1008922874964869204) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 936833944040112140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300565) (lf 7674674287159932289060) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145171) (lf 123156577935456) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288604825) (lf 9371954882630858309662) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971)) (lf 2072827)) (node (node (lf 1581209) (lf 112161125417036) (lf 1581209) (lf 1581209)) (node (lf 9371810785588483047582) (lf 819750794927980590) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 972878684984377400) (lf 1876131) (lf 1876131)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 1008900884732313644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 130852286586990) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 7674584201973245181964) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14026924169) (lf 123155503644739) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 1144006674798854172) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 85221681004558) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 1044942872669356080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876937) (lf 1135001675037114412) (lf 10268876937) (lf 10268876937)) (node (lf 1564827) (lf 1144009974139043886) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1071946881670430756) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678942)) (node (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918561476612) (lf 9371954891426951331886) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852630117) (lf 1130531062973005892) (lf 7852630117) (lf 7852630117)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 783712107270357020) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637995717) (lf 1008906378532208694) (lf 15637995717) (lf 15637995717)) (node (lf 7047274535) (lf 1107994370387132486) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122437) (lf 3211639) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 1135006072345428020) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1130517864806744072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976937) (lf 9076545763175022510100) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801187861) (lf 92369916772382) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1008892084881047580) (lf 100617327796375) (lf 100617327796375)) (node (lf 189121973370964) (lf 137998641790996) (lf 189121973370964) (lf 189121973370964)) (node (lf 140204310421719) (lf 9076861042636729712710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537312397) (lf 1144013269854871604) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 1144052855092527228) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1130534359494672422) (lf 8523603999) (lf 8523603999)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 864778000074801182) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638143113) (lf 9371900858127027437632) (lf 15638143113) (lf 15638143113)) (node (lf 15503777959) (lf 1062968269717995608) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 13086867491) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 112160387219532) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 860241) (lf 6789149499130388987926) (lf 860241) (lf 860241))) (node (node (lf 1237015) (lf 98967322124340) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 864777995108745246) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777817) (lf 1130538756333289492) (lf 1777817) (lf 1777817)) (lf 15638143161)) (node (node (lf 12953313437) (lf 963875879145463872) (lf 12953313437) (lf 12953313437)) (node (lf 8523341879) (lf 7822338316140471222316) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 129752774836272) (lf 843877) (lf 843877)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 117659019706454) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1144037459110920270) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1099008061853302892) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 107215269855296) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337380) (lf 1135024764043100246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1130531059214909452) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 8560226089090658467876) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026205551489900690) (lf 138551552704636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 94569274916908) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 747687708499165220) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 1008911880251736216) (lf 963882476215304259) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953575609) (lf 864786791201767470) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1098979474550980664) (lf 1892515) (lf 1892515)) (lf 3408159))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 819750799894036526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 1130481580922486792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 9076861010750892507148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1712269) (lf 138551552573564) (lf 1712269) (lf 1712269)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 891797947900542990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260727) (lf 1071971067906097200) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 119309428007061) (lf 918841538044854318) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 1135007172930797622) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 91269867372582) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 1135023667417153620) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609413) (lf 7896071253637961613364) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 1130534361507938372) (lf 7852564517) (lf 7852564517)) (lf 3375405))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 1144031961552699459) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 936857584546742342) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 963865987970154542) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 738675560167014408) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735087) (lf 8781587005880947834894) (lf 8523735087) (lf 8523735087))) (node (node (lf 82814444134824463330082835) (lf 107213659275292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 8264961085922410414108) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1062934733740933134) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 1071986461069115440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1144019869743693888) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 891803996086911014) (lf 16980353229) (lf 16980353229)) (lf 1040449))) (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 85772108152860) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143175) (lf 7896125303430559924288) (lf 15638143175) (lf 15638143175)) (node (lf 7986798631) (lf 1130531063778312272) (lf 7986798631) (lf 7986798631))) (node (node (lf 1384585) (lf 3449251) (lf 1384585) (lf 1384585)) (node (lf 1071961176664260750) (lf 954863186761908278) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223437) (lf 1062934733338279944) (lf 6510223437) (lf 6510223437)) (node (lf 7449944145) (lf 7674737328758622568468) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 878307491057238046) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 783718704742776862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 891797948303196180) (lf 15101272279) (lf 15101272279)) (node (lf 140204310192311) (lf 9076861048134287851600) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 954863187500105782) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 7084360466799689891884) (lf 16980091061) (lf 16980091061)) (node (lf 17114587295) (lf 101163324604464) (lf 17114587295) (lf 17114587295)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 1008893188150919198) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874766020744) (lf 9371954901322555981888) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257833) (lf 1108004265991782488) (lf 15638257833) (lf 15638257833))) (node (node (lf 13758472331) (lf 11275534371) (lf 13758472331) (lf 13758472331)) (node (lf 16308920467) (lf 1144026465739718732) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 8707908120375079010326) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777031044682629126) (lf 105564391104576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639145) (lf 9371810767442782191646) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 82471626866710) (lf 1810643) (lf 1810643)) (lf 135255501242552)) (node (node (lf 1843359) (lf 1008913531800387648) (lf 1843359) (lf 1843359)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 138005084799024) (lf 843843) (lf 843843)) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 810742501127651372) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9372081014206750490710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 1130538762238869612) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745222795) (lf 13087473742) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 7084261378811794538524) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 9076861023945032040484) (lf 16980549861) (lf 16980549861))) (node (node (lf 84122774184073) (lf 864785690951942188) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 864786797241565230) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 882795697320525860) (lf 6510321741) (lf 6510321741)) (lf 1139548161054703804)) (node (node (lf 1368227) (lf 116553870327875) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9371810776238875213870) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 891820486613844036) (lf 1990819) (lf 1990819)) (lf 3178789)))) (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1144037461594194016) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 9372080995515052818484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 1130531063107223622) (lf 16443547845) (lf 16443547845))) (node (node (lf 145136138895364) (lf 3178857) (lf 145136138895364) (lf 145136138895364)) (node (lf 34637770711055) (lf 819754098428919860) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 137997836484616) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 6789077440436839301140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 7896071240443822080028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 698140415546802196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880247) (lf 9076861034940148318264) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286299) (lf 98961281540148) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 1144026466813460556) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 972868789379727398) (lf 6510338135) (lf 6510338135)) (lf 8389402689))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1134992878205894684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027366537) (lf 954868679756595264) (lf 14027366537) (lf 14027366537)) (node (lf 15638257863) (lf 1130534362313244752) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 918839887301017664) (lf 4362477615) (lf 4362477615)) (node (lf 15101206733) (lf 1098963530357309448) (lf 15101206733) (lf 15101206733)) (node (lf 7449747505) (lf 8560262109091584475156) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 1044920335634071572) (lf 14564384921) (lf 14564384921)) (node (lf 16577896633) (lf 9076870070726705397868) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551960982613777399822) (lf 1144014371850010678) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 138001997414448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 95668787150894) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 8265105227498765598796) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227))) (node (node (lf 11611119757) (lf 95668451606574) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 138548666662990) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 1130504670935449612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 9076545771971115532324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 11275624526) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973658265) (lf 8265096195010743402526) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827027) (lf 891797948437413910) (lf 1827027) (lf 1827027)) (lf 1040507)) (node (node (lf 1581213) (lf 1144019869408149568) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 7084360467899201519662) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 891813891691561016) (lf 1892581) (lf 1892581)) (lf 3375389))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 94568201175084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 10402881584) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1130538762775740532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171597) (lf 117658684162134) (lf 1171597) (lf 1171597)) (node (lf 134702591025301) (lf 864783497901375516) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 698140415144149006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 9076861025044543668262) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 107213927071788) (lf 14563877015) (lf 14563877015)) (node (lf 2056381) (lf 963865989043896366) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 972867689868099620) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 10773132750418740527108) (lf 123151745400899) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 972885282054144068) (lf 7852597349) (lf 7852597349)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 711654513232298012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 9298023804341949300790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1130534361642156102) (lf 7449944167) (lf 7449944167))) (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 954862087250280500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 891797947497889800) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663150) (lf 7674584206371291693076) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004465171) (lf 918820090991370268) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 7822338307344378200092) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 747682760227078164) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 8707800059272789360708) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020865789331144716) (lf 1008905279020490804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 1135024765116842070) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1062940781927301158) (lf 6376054863) (lf 6376054863)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 783713206781984798) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638143185) (lf 1144019866924728384) (lf 15638143185) (lf 15638143185)) (node (lf 16040911015) (lf 1130538760359821392) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3408255) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 1008911879848591424) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 893009) (lf 7674584207470803320854) (lf 893009) (lf 893009))) (node (node (lf 7822230218758660702340) (lf 95668787241006) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 171527639580724) (lf 7084369466302363254814) (lf 171527639580724) (lf 171527639580724)) (node (lf 14564368537) (lf 1071941933398343700) (lf 14564368537) (lf 14564368537)) (lf 16443580633)) (node (node (lf 122606218043535) (lf 107215269249088) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 138003205521456) (lf 15101305041) (lf 15101305041)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 112161461567564) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1008923970718318670) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 1130538761970434152) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 100065759223862) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661720085) (lf 1135023664531472468) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771141) (lf 1130517865075179532) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 7674728330355460833316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145159) (lf 123156577386563) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526441) (lf 783720904437121068) (lf 12953526441) (lf 12953526441)) (node (lf 1728715) (lf 1062934734277804054) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 1843353) (lf 112155421147203) (lf 1843353) (lf 1843353)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1044936279022436408) (lf 1925351) (lf 1925351)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 1135001674298916908) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 138005084799003) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 936825693676109836) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1712271) (lf 123158389784672) (lf 1712271) (lf 1712271)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 137998239137806) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664330421) (lf 1071964470836232240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393365) (lf 1144008871808360492) (lf 12416393365) (lf 12416393365)) (node (lf 2056383) (lf 918833291304992820) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1098968479434702884) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 95119098552453) (lf 963886881576763476) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 7527136372163099492404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 1062957274601717828) (lf 7315693637) (lf 7315693637)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 810733705034629148) (lf 100616656707719) (lf 100616656707719)) (node (lf 13356277897) (lf 9298167919530025418806) (lf 13356277897) (lf 13356277897)) (node (lf 7986864231) (lf 1130538759688732742) (lf 7986864231) (lf 7986864231))) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 1144013271600185396) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 972862740790706184) (lf 1712209) (lf 1712209)) (node (lf 909421) (lf 828743699055116308) (lf 909421) (lf 909421))) (node (node (lf 10182981059645083369476) (lf 774708756708950046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968418967) (lf 8265105201110486532124) (lf 135801968418967) (lf 135801968418967)) (node (lf 189122443157590) (lf 828747553519894548) (lf 189122443157590) (lf 189122443157590)) (node (lf 140204310421687) (lf 8707836094666878156880) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 103914386137229) (lf 864791188510081078) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 6715398563727063498796) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 918821195603345438) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766020804) (lf 8265105220901695832128) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266164902) (lf 1130533263338471512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 89620667891740) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 954875281389813836) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 860209) (lf 828744798566744086) (lf 860209) (lf 860209))) (node (node (lf 30238650327059) (lf 107214464679988) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 7822284265248361283614) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 738675561106538518) (lf 1007709) (lf 1007709)) (lf 135256306680024)) (node (node (lf 15100797085) (lf 963877535526600768) (lf 15100797085) (lf 15100797085)) (node (lf 4228243487) (lf 8265060173910305767468) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 138004547862576) (lf 942181) (lf 942181)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 123156577845344) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 9298167936022699835476) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501035) (lf 1130537662727225452) (lf 8389501035) (lf 8389501035))) (node (node (lf 43433863536651) (lf 112160387203139) (lf 43433863536651) (lf 43433863536651)) (node (lf 93091568025198314593337364) (lf 1144031963297857622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 1062934733606715404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 8707800041680603316260) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 139649252352126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516139) (lf 963864889532268588) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1130494776941264932) (lf 1663131) (lf 1663131)) (lf 8389566573)) (node (node (lf 1335331) (lf 1008918473160097859) (lf 1335331) (lf 1335331)) (node (lf 12953559225) (lf 7822284274044454305838) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1130537659237564472) (lf 1990891) (lf 1990891)) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674252) (lf 864786796167823406) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707800064226900869260) (lf 698139315229851656) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 6789068429939049660430) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1712265) (lf 139648916717694) (lf 1712265) (lf 1712265)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 936833944174329870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 1044953867785797680) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416393353) (lf 95668451000366) (lf 12416393353) (lf 12416393353)) (node (lf 1400987) (lf 918839888374759488) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 137999849750566) (lf 15101304989) (lf 15101304989)) (lf 1040509)) (node (node (lf 125905424130181) (lf 1144030862041055299) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758931077) (lf 8265006135112823734324) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 1098986071620747332) (lf 6778560549) (lf 6778560549)) (lf 3391789))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1144031966183538774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 9371900851529957670964) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1130517868967493702) (lf 16443613413) (lf 16443613413))) (node (node (lf 145136138895364) (lf 3162467) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026184060967) (lf 1008901984243941422) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232238784583) (lf 747682759421771784) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 9076861011850404134926) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 774708756574732316) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 7527136358968959959068) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1071941932995690510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086115580952630) (lf 1099008059235991600) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 237595) (lf 1135014320159031342) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 954875282463555660) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 1130512369261789222) (lf 14832738461) (lf 14832738461)) (lf 8523620417))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 954848893110747164) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637995657) (lf 8265060184905422045248) (lf 15637995657) (lf 15637995657)) (node (lf 6912794663) (lf 1062963871671484496) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 1008906382290452534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076940) (lf 1130533257969762312) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7449944113) (lf 7969885233938512265236) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 86866653634590) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 936833944576983060) (lf 15101272279) (lf 15101272279)) (node (lf 9372058511608756486326) (lf 9076861052532334362712) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52228882882575) (lf 1008906383028650038) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 107762541953072) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 1134993977717522462) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874766004360) (lf 9372081002112122585152) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1908965) (lf 1062977065811017832) (lf 1908965) (lf 1908965))) (node (node (lf 112710479093899) (lf 11275624600) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 116558433779790) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 85221546786828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238822162438) (lf 112161460944931) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639129) (lf 8265060166213724373022) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 137998776008726) (lf 1810635) (lf 1810635)) (lf 134155989614776)) (node (node (lf 15101075615) (lf 1135012670153392192) (lf 15101075615) (lf 15101075615)) (node (lf 17114341567) (lf 9298122878036193493036) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 135250333057072) (lf 843811) (lf 843811)) (lf 3162391))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 819749700382408748) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 9372081019704308629600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1130537662861443182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 116559172534356) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1130537656284774412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549845) (lf 936839987327270950) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 918829992770109486) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (lf 1139548161054572732)) (node (node (lf 1400995) (lf 116561319460942) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 1144037459110920259) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 7527136373262611120182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 1062958374113345606) (lf 16443547813) (lf 16443547813))) (node (node (lf 17716813830) (lf 3211625) (lf 17716813830) (lf 17716813830)) (node (lf 61026049777679) (lf 864790094702706740) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 828747552714588168) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654017663206) (lf 9002686729286012026900) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1130485979774369812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674737355146901635140) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 954862087988478004) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 117659019165774) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 1130522264866586662) (lf 6510338127) (lf 6510338127)) (lf 794689))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1144000077460652060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143173) (lf 963875879145553984) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 1098992668690514000) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 105563317452864) (lf 4362477613) (lf 4362477613)) (node (lf 1843409) (lf 1130537656016338952) (lf 1843409) (lf 1843409)) (node (lf 893033) (lf 8707836061681529323540) (lf 893033) (lf 893033))) (node (node (lf 6641530511650192507012) (lf 1144001175226966046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 8264925058224903012382) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1130531059751780372) (lf 15101272277) (lf 15101272277)) (node (lf 16577798361) (lf 9076897092324469669996) (lf 16577798361) (lf 16577798361))) (node (node (lf 86441664369572064459407374) (lf 918839882200670272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 864785691690139692) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 114359611818032) (lf 15101321433) (lf 15101321433)) (lf 3227913))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 98967322034228) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 9298167931624653324364) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1099005862830047336) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 95667712712750) (lf 13758603405) (lf 13758603405)) (node (lf 31339638464533) (lf 139648178307150) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 882790748511567884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 936838887815643172) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 116561320149076) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 8265105202209998159902) (lf 12416622761) (lf 12416622761)) (node (lf 1827019) (lf 936833944711200790) (lf 1827019) (lf 1827019)) (lf 1007731)) (node (node (lf 1843357) (lf 1144019866924638272) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 936849887965347896) (lf 1925349) (lf 1925349)) (lf 3391773))) (node (node (node (lf 4765048839) (lf 3342681) (lf 4765048839) (lf 4765048839)) (node (lf 90673421184014633310388236) (lf 954857689203769388) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 107762542403652) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 7674584199774221926408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026924173) (lf 117657945423939) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 918826693429919772) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 738675560569667598) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443416757) (lf 1062950674377408560) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462601) (lf 963864884029186092) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 1008901985317683246) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1044925283906158628) (lf 6241820701) (lf 6241820701)) (lf 8523800687)) (node (node (lf 10773348923200854310916) (lf 138546787237955) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130522266879852612) (lf 7047258181) (lf 7047258181)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 92369446961180) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027382981) (lf 9371810780636921724982) (lf 14027382981) (lf 14027382981)) (node (lf 7986815079) (lf 1098987171132375110) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001325703) (lf 3195253) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384971431) (lf 963869286505037876) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 1130512367248523272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630382) (lf 6789149498030877360148) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190509587) (lf 1008892084880957468) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 8265060165114212745244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346977364) (lf 1130494775867523092) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 9076861041537218084932) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606868) (lf 1135006073083625524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 1135030262674980960) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130533259983028262) (lf 6376054815) (lf 6376054815)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 810734804546256926) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564335753) (lf 8265096213702441074752) (lf 14564335753) (lf 14564335753)) (node (lf 16577781959) (lf 1044953871208480856) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3506559) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691405331) (lf 1135012669415194688) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 1130481581190922252) (lf 16309199059) (lf 16309199059)) (node (lf 892977) (lf 9002749780780306956310) (lf 892977) (lf 892977))) (node (node (lf 7822230220957683957892) (lf 107214062026798) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171528109367350) (lf 8264961087021922041886) (lf 171528109367350) (lf 171528109367350)) (node (lf 1843417) (lf 1130534358286712852) (lf 1843417) (lf 1843417)) (lf 16443580601)) (node (node (lf 8191210140077751713934) (lf 954868679756505152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9298023798844391161900) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 127553751547952) (lf 15101272273) (lf 15101272273)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 11275534414) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 1135024762163740750) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1071986464089030764) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 105564056256576) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1144030863786229844) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 972862741059141644) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798484) (lf 7674737337554715590692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6715326495144419672198) (lf 123158389915744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 864785697729937452) (lf 12416524441) (lf 12416524441)) (node (lf 2056403) (lf 1071941933532561430) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 15101075609) (lf 954875276826345539) (lf 15101075609) (lf 15101075609)) (node (lf 4362543153) (lf 9297978763947629002798) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1062950677531951160) (lf 1990887) (lf 1990887)) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3473755) (lf 10134610055) (lf 10134610055)) (node (lf 846771849111306380) (lf 1144008873553674284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 698134917183275016) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1044912086343614476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155209) (lf 138549405089916) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 828747553117241358) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 1044949469739221040) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563877013) (lf 864786790463569966) (lf 14563877013) (lf 14563877013)) (node (lf 1466539) (lf 1144013272673927220) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (lf 1148555360443547838)) (node (node (lf 125905692598437) (lf 1008922871206674499) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 864790089736650804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 1130533261996294212) (lf 7315693605) (lf 7315693605)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 819740904289386524) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564335815) (lf 9371954895824997842998) (lf 14564335815) (lf 14564335815)) (node (lf 7449927751) (lf 972891879123910736) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520453) (lf 3277175) (lf 11342520453) (lf 11342520453)) (node (lf 855780147877691534) (lf 864791194214334518) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 1130522262853320712) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 1062930883168043028) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516071190675) (lf 878296495940796446) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 9298167905236374257692) (lf 105015642742935) (lf 105015642742935)) (node (lf 189122443157588) (lf 1130504671472320532) (lf 189122443157588) (lf 189122443157588)) (node (lf 135805995245751) (lf 8707908152260916215888) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121506572181645) (lf 878307492667850806) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123837) (lf 7084333445201925619756) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1107976778201088038) (lf 17114603743) (lf 17114603743)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 86871619780638) (lf 128105521160357) (lf 128105521160357)) (node (lf 972891882010476680) (lf 9298122889031309770816) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1908841) (lf 1071975468972752984) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 85772108062748) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 963882480644571212) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1130485979237498892) (lf 46734814781461) (lf 46734814781461)) (node (lf 7047094321) (lf 936831191234248726) (lf 7047094321) (lf 7047094321))) (node (node (lf 47830836371475) (lf 100066832859171) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719529) (lf 7896071241543333707806) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 747682760361295894) (lf 680011) (lf 680011)) (lf 135256306679992)) (node (node (lf 1302681) (lf 1008911876090232867) (lf 1302681) (lf 1302681)) (node (lf 8523341855) (lf 963864884029276204) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 130852286480432) (lf 827459) (lf 827459)) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 138549740634236) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9371954912317672259668) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 1108015258624950299) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863667727) (lf 112163273506892) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 1135030261601239136) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1130533258238197772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662517) (lf 8781587017975575740452) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026205551489900678) (lf 139651064332414) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1007679) (lf 1008900885806055468) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 90170355744804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852565098911132447113276)) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 7896071250339426730030) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1107986673805738040) (lf 1925315) (lf 1925315)) (lf 3473695))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 918829991696367662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 1130484879457419272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 7674584203072756809742) (lf 1957999) (lf 1957999))) (node (node (lf 114358739894408) (lf 139648178307139) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 972862741193359374) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390102) (lf 1062968266563715120) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14564139161) (lf 107214061289518) (lf 14564139161) (lf 14564139161)) (node (lf 2056363) (lf 954868685393788992) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 828753601303609382) (lf 14832804045) (lf 14832804045)) (lf 8523849825)) (node (node (lf 99517413499013) (lf 1144030866671910996) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130537660042870852) (lf 15906709733) (lf 15906709733)) (lf 3457325))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 1135030262339436640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834057990151) (lf 9298167918430513791028) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 972886381565771846) (lf 15906676933) (lf 15906676933))) (node (node (lf 145136138895364) (lf 3195235) (lf 145136138895364) (lf 145136138895364)) (node (lf 61026184060943) (lf 1135002773810544686) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 1130494775062216712) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 6051207677487115059220) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 878296495806578716) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 864776895597117468) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1130534357884059662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783987) (lf 1108015258624950320) (lf 17114783987) (lf 17114783987))) (node (node (lf 253979) (lf 819754099167117364) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1008918477992099916) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 936839992360697894) (lf 16980353181) (lf 16980353181)) (lf 1024097))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 963856092365504540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335813) (lf 9298077853035035983936) (lf 14564335813) (lf 14564335813)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 1135007171857055798) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206733) (lf 1071941932593037320) (lf 15101206733) (lf 15101206733)) (node (lf 909393) (lf 7969930269934786052116) (lf 909393) (lf 909393))) (node (node (lf 117110136316053) (lf 954849988058832926) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 7895981169550786134046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777879) (lf 1130517865612050452) (lf 1777879) (lf 1777879)) (node (lf 16577896681) (lf 8781713156148537688168) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551816850382935736334) (lf 1008906378532118582) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 8264952087519248678956) (lf 16980091053) (lf 16980091053)) (node (lf 6510321753) (lf 138001863180336) (lf 6510321753) (lf 6510321753)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1144001176972279838) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 1008918473160114252) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 1130533264412213352) (lf 15638241449) (lf 15638241449))) (node (node (lf 11610988677) (lf 13087604888) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 117657945423950) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 137998104920076) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 7674593222366639472676) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 112161461657676) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 963857187447881758) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 828747553654112278) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 1286297) (lf 1135012667535679552) (lf 1286297) (lf 1286297)) (node (lf 12819292335) (lf 9298167914032467279916) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 138005219033136) (lf 942147) (lf 942147)) (lf 3277079))) (node (node (node (lf 4764852231) (lf 3178841) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 864785696656195628) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 85221547401228) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 1108016360619688046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745353871) (lf 116558433779779) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 783718704608559132) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1107970729880502284) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7305793449980110340134) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 918841537910636588) (lf 10268893321) (lf 10268893321)) (node (lf 1548459) (lf 95668786544686) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130512369127571492) (lf 6510321693) (lf 6510321693)) (lf 1139548160517701820)) (node (node (lf 1466531) (lf 117653516173379) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 963865983540903982) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 936856485035114564) (lf 1876069) (lf 1876069)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 10847144912193109418018) (lf 1144052852273938499) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 864791189248278582) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845))) (node (node (lf 17716813828) (lf 3309929) (lf 17716813828) (lf 17716813828)) (node (lf 91276186993368266130636814) (lf 918833290231250996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 52232104501263) (lf 882790748243132424) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712696983726) (lf 9076473705580984451092) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9298023790048298139676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7969885260326791331908) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 963869282075697204) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 123156577386574) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1044926383417786406) (lf 8523620447) (lf 8523620447)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 92369581178910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 1008911876090347584) (lf 14564237449) (lf 14564237449)) (node (lf 16577847527) (lf 1130537660848177232) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381430828) (lf 954868684320047168) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 1107970729612066824) (lf 1728595) (lf 1728595)) (node (lf 7315726417) (lf 9076861015148939018260) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822122132367603810436) (lf 94569275613228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 7084360459103108497438) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777877) (lf 1062934734143586324) (lf 1777877) (lf 1777877)) (lf 16577798329)) (node (node (lf 10671546511) (lf 918841539252813888) (lf 10671546511) (lf 10671546511)) (node (lf 4362592303) (lf 7822284272944942678060) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 138002668585008) (lf 15101321425) (lf 15101321425)) (lf 3260681))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 100066833662006) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 9371954907919625748556) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 1130537662458789992) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 98966986489908) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 963886878691082324) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 891797947766325260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 1062939679261065252) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782161559) (lf 117660831776854) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9298167906335885885470) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 1044920335768289302) (lf 2056415) (lf 2056415)) (lf 1007723)) (node (node (lf 15101075613) (lf 1144021520621748288) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 7084369475098456277038) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1130517868027969592) (lf 1876163) (lf 1876163)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 963864888458526764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 129752774959212) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9076861008551869251592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171593) (lf 123156242301024) (lf 1171593) (lf 1171593)) (node (lf 134702859460773) (lf 1008898685977493532) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 747682759824424974) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461525) (lf 936856480001851440) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007063) (lf 1008900880973979692) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 1135002774884286510) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1062939682415673380) (lf 8389369933) (lf 8389369933)) (lf 115457101795695841518534718)) (node (node (lf 10773348927598900822020) (lf 138551552344142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1044942876092203076) (lf 7047258149) (lf 7047258149)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 774704908015599644) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564253893) (lf 8265060179407863906358) (lf 14564253893) (lf 14564253893)) (node (lf 7047274567) (lf 1130537660177088582) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520453) (lf 3277173) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746023) (lf 1008905282778824756) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 936833943771676680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 9002758786880050085908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801122323) (lf 1144000075715338268) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669463) (lf 9298077833243826683932) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977364) (lf 85222083657748) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577650871) (lf 8707800060372300988486) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606860) (lf 1144013272338382900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 1144037461929738336) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 1071947981182058534) (lf 6375989279) (lf 6375989279)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 819742003801014302) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638077577) (lf 9298113881832055013440) (lf 15638077577) (lf 15638077577)) (node (lf 16577781927) (lf 1130531064315183192) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 11275624515) (lf 42333143932933) (lf 42333143932933)) (node (lf 7717969971) (lf 1144019868669952064) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 698139315498287116) (lf 16309215443) (lf 16309215443)) (node (lf 7315529777) (lf 9076536757075279380502) (lf 7315529777) (lf 7315529777))) (node (node (lf 7822230220957885309060) (lf 98967321215011) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 171528109367348) (lf 7527136360068471586846) (lf 171528109367348) (lf 171528109367348)) (node (lf 15101272217) (lf 1130537656821645332) (lf 15101272217) (lf 15101272217)) (lf 16443449529)) (node (node (lf 1302685) (lf 954870336271843392) (lf 1302685) (lf 1302685)) (node (lf 4228309023) (lf 9371810775139363586092) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 138004279394352) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 116559508078676) (lf 15772000427) (lf 15772000427)) (node (lf 51132727140421) (lf 1135030259721961550) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023324234301610) (lf 1130534364192292972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 105563317362752) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1008923974476496982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 1044920335097200652) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724904574675183108148) (lf 7969930278730879074340) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7895918115861830975622) (lf 138549740724348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084382990303170461848) (lf 918828893258481708) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (lf 2056427)) (node (node (lf 1843393) (lf 954875284275494988) (lf 1843393) (lf 1843393)) (node (lf 11806208975238779568176) (lf 7527136368864564609070) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1071957876786708536) (lf 1892547) (lf 1892547)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 810743600639279150) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 698136016694919176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 1071933684510490636) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14026907785) (lf 138548666662979) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 882790748645785614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1062963868517138480) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 918829992434565166) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466523) (lf 918834390816620598) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 99517145063557) (lf 1135023662652096579) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867589) (lf 7822284277342989189172) (lf 14295867589) (lf 14295867589)) (node (lf 7852564549) (lf 1071964473856475204) (lf 7852564549) (lf 7852564549)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 864776900563173404) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638077639) (lf 918839882334961728) (lf 15638077639) (lf 15638077639)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342651529) (lf 3309943) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260774) (lf 918834389742878774) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465229) (lf 1044920334828765192) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 1098959680723877908) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108257235091) (lf 864777994168983582) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 9371954881531346681884) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 882790749048438804) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323415) (lf 8781695128555888640080) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 100066497511478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 783720898397323308) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130538757541249062) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 954849992622374942) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476048404616) (lf 9371909865326282195008) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 197919140266084) (lf 1130534362850115672) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10537246859) (lf 89620802109470) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 1008918476918358092) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 738675560435449868) (lf 64327135158293) (lf 64327135158293)) (node (lf 663601) (lf 1062931982679670806) (lf 663601) (lf 663601))) (node (node (lf 47832446984211) (lf 100066833752118) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1130494776001740822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 135256306548920)) (node (node (lf 12953313433) (lf 1008911880586788928) (lf 12953313433) (lf 12953313433)) (node (lf 12953575607) (lf 1008900880974069804) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 138004682096688) (lf 827427) (lf 827427)) (lf 3424531))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131661) (lf 139649252262014) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 9298167937122211463254) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 1108015261108060268) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448981879698046982) (lf 10939990094) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 1144037460855996512) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 1071941932861472780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576213) (lf 9002947946860493013028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 810743601713020974) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130538758749208632) (lf 1925283) (lf 1925283)) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 95667712802862) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 698140414741495816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 7674593210272011567118) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 139651064201342) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8264952078723155656732) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1044920335231418382) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386390070) (lf 1071975465952673840) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 119309428007049) (lf 954858784151855150) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056347) (lf 1008911880922333248) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 882796796832153638) (lf 16980353237) (lf 16980353237)) (lf 8523849793)) (node (node (lf 125906229502117) (lf 1008923970718318659) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1107993270875504708) (lf 16443580645) (lf 16443580645)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p27957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40d2047c6231fdd0236326867480030234000808ea0b70c54116505987aa0cda81bc3df00720fd2286d0391db23b541f08063206e3b1c0ef86251f263fcc314872f0e4e3b4476f90411d6602343d987b1104221ec41f87f5081a412410884e705fe09fc76b90570a1a3b7282bc64d0d213e4e03190430e5a1ce40448ee11da21ec4181887b0fea41220b2c1651f2541563138690a06f3b5476c81e30c5a415476887391f5208dc3978eb3045a3b8428584f5206d415631681e31daa018c04687b110f6205c81a90538c9208b2828c76b0eda3df476e504f87aa0aba826c08900721c127edc7cd0fb11c1620c8ed28e033f6c415419b833604d22e0c7050b821c02825c039204d41260ef86250425411e3168fa8a08b22ac43f85aaa08700e42168ed2a083077c1808fe19fc2023281fc283042140f613f80e89fe73b5476b80631dc23fcc817503b907a40b410850399db61ad47665037868a296281acecd05fe40ce1ea8334a06305840cc804d1f7940be1f0862109d21032816c87b0fe917a62f4863ea05718bc39285db0d2d002631f840b1f96222a003c07b1d8e01f476a862500ea39f40018001000e00241419013042206843fb8821107e103427384e902b20c5c7705029850a0842813c3df0bee1f0626083f48a1b187403187ab0f66229c41087c1107e102c2488e7d035e05640af816101fe3a4c262803505a2046a285c50b0a961432812c4b30a11408e361860b0bc905c60b88e92a043130c1fa4005828a001404547f386121fca80fc037006639c280ec62109ea103280dd00900c64066447808b065321ec3d84327864e0db41944fc183ba3f023f9c1df0fe5405e13f8692a02b1dd434b501383be0a0c10880df20231fc43dec89b0f79403e00b801302a940360098156a017077c1088f5f9fbe022a3f9c61900d2084a17ec1450fe622443e342f985fa0d9417c4e7780fe3d7a44cc5c90dfa221c45388989ceb39d43c58785173139d65ca877f172d05762a3854107921dd20acc15d003e0562739c7111f4119ee73a8e730d4639da33bc67b0b9a19da3bbc36b06c61dda3fec8930ff9402630b863ea00f093c14950058c1e0822801ca39146a0cbc51b5001878e0c827ffc10502ad3ff63038f4e83db077401e826903d93bde08280ab005d3bd677b8ef90d323bd27fdc637045d204645188109ff312d43654ff7906e229c44a4ff583ca09540174ff39fa602327f8c0631fad3fbe18182129fdb00842f24feb8c4a102e1f0840a9fd30f84036840c8fcf1f9c44bc891112d3f9e15c83809fcb0da41bd82749fc7078c31985e49fc3084c7efc6950f513f7604487e58fca3f6e45387aa9013226c4044fd98d2a222a7ebc3e108163f560448fd3906a22943d44fd19bb60b3469b485991462162363c5e50eaa1b1c2ae4a5594b6128452a4fcf87be0fca7e6c7e31f97229441a4fc98a92156c23c4fc783ba07b27e2c29d0d211b163aa86c49f870f7c2f683f28d8b1b142ae4fc1859a17bc02081ee9f7f17b431f481386661fb445288128de71bcc3b24fbd820a04ba7ddc5a3079e1dda7dcc57d07ee11e27dbc7530b421c8c3ba4fb5830e0eec06e81aa8ddf1d4c38387748dbf1bbc36f85e49f671d4c1e287769f6313ec7d7c7a10fb531966328c430ef63102632c7830f1231927d6cadd0f122aca3b3c5830ecd04de3a887650ece1b0c30285e4826304c400b813684770784024860d05d208ec103479580221e543c9441380fa104a281c7530e0e1dd42a586ca88270fa4281863508253eae1e687789f53078c189823704593e9e2f781ec9f4b292c3438a5e9f470d143a14fa187921dca7cfc52b0e853e76316822c9f0b00340008f849f370b041c04f998dda1d027cbc05502653e5628084128f331e6443585189f2704140ad47798ea61de240ac89110290bbe1f381e100ae00ba171c2e305de0e027c8c4bb0a3121a6005800110d13e3e45387c09f1b341c682855c9f173e24446483190f620c2434c11b10d214627c4c8a70fc93e1e1978a4c8fd71e0c53a479f8f3e1faa057c191015d3e162f6863f1ea20fd27c1c89110d53dde1e083dc8faf3ddc3eb4495892a3e063d187dc9eff1d4c3bb4f7d8c9a1a325a0c78716813dee31b822c9ef3078c1174f77916221f27bac11f024a00ba7b9c25305453dc62be84dc9edf1e1c5704f6d87d2104a7b5c3e90c72104a7b4c1e30c7208ba7b3c577094e11e27b2c82d0f73226c3dc484b9162212a3e1c8910f8521a643487c09ec71d443b34f61914e20aa7afc63904593d7643e885f9162217a427c7cd10fd1e8e3d1884e8ff722ac3fd47a18f42218a7adc83110f61fa27acc39b1e913d5e28c882b10d3229c4344f55901a228c3e747738ea61dca7a9c00d000217b41f9863f1ea320ac453888c9e9f19343394f4d84a60a7a456c5d50bb61a323d2c7a511593d2e0f281e707013d26129827a9e8f20943e6c8ab0f993d160f8839f04e93d0e412880b9156202a7a0c3eb07da157279fc66104dd3cf615c888584a60e7c1c04807830a15cc0ca4695914a1fb2349c6930ba61a523d3c7a7100d1e463c888850b91200e44988028fff22c43ff4f3b8966137a454c8ab11513ce64118f3791621f5a3efc8830fbd22be45888ae9e6b0d941914f33873e09da3d2c7a50fa53cc60c2856707120652797c44b08ed) (q (ReplayFast.packedGroup 6 0x1eee0f187ba913f21fc42bc8ab10ad22761ef85ed204122567a383d690cf0f844334005800a3b32448c4c907eb0f7c1fa487383be084a436c1df02860a3481d486b80f6078c18f8ffa902f20843d980008f631ec443d88172065219e275840c90c7077c81448398a7e20d643188a310e520ae30c82409033411442b47ed8bd640243e4c88f10f61ec400047c58bd640223ddc63720b5001635d80048f270fa431c8f948e07018c2f8c0350111176e01c90188b8301fc7b545bb8f52022228dcf51201114561818813011d0bf645287ba81ff018c08080fe845f009407440ff861213d417e9048800f22c440c8360800b3b6407f805b000e01fc03e80731d8e3acc736822f0e721cbc39a8ed71dc23b7c184862309da1b04381889d1142224441087af0f920012117c07d00e601fc736805b00f239f47638ed11d660c04766801f83be0a0c0008fdf0419001e07f805b1db23b5400f800700de01c47598ec70c4a1ce439787351dae3b8476f84eb205e1b041848d6881b3130c021811a800f3b6407f801f1daa39b41178ec70c4a036439c872f0e6a3b5c7708edf20c213a4360883d10f6227c38183091d66001c76644e58caa1a42003c0751cfa016c12087ed114a1ea40449043000e3b5a120c1df207d036600f8169045e3b1c00f805b1d6605f47368ed50c4a0f8476b84eb081a20d445287a9010e00d406c422f9cda007c76a807b1d6608bc76b84eb0e5e1cd47708edf20c21884360883d106a21ec452889f10ce1bf43c0851a845f1ce400f40d982e63a4a00fced507c2016c768801f00de01c47598ec70c4a10e476b84eb0be1007e7688ed500b639b42728ed7003e3b1c06c8eb300ea39f476a862503be39b402d80010f6221ec3fa9053042103662758240803f3b447368ed5045e139402d8013003e01ec03b8eb31cfa3b5476b84eb1cda192406c8035203e3a4c0cc812f0976145206cc4eb010e1ecc06c8821020221b474985191d9a12ec1ea812f0396294228ac51910d622447d444e589ca01ec7c98ec689cb3b441f0805b1d661cb43998ee11dbe188427a8305203a1b046b444e18bfa02320a1c61d0922102a06cc7a9114a1f143d98821107e1eac453879307c210340a184090b8a0364008422f9cda3b5402d822f00f601d47638e7d02c21894749803520a6402a19bc5db0d2109061f08838845f3b547598e6d1da214e476b818109d600043d987b1104221ec43688170a32146c25d878d0026007c19b82c7038e04d2116c301209103fe1178e6d1db2109407f417183c639da07fc22f1cda3b6476a80ff04821ce439787351dae3b8476f862109d21b040b88eb3208e3b1c036902f106e20f441a88a710f6229444a889f10ce1bf42188ed30bee130436a877d0a2905c631083e100d6407441e887b113e1c0c17f83091d8e078c7ce40ff9daa05c43248641087210c476b8ed3045a3b1c0b380f501fe39c21f9c4e10a86139207fc0ef1d9a03fc73e422d87c2078c11682ff063e3b8431084e901ea39c401f80ef1cfa019c8178837107a229c43d882b113e170438185bb07e6117c8288eda8f8301b43e041719da23b541f08eb300d610e476b84eb02e23b1c41cc6250be30c042f8417182e23b5475984391dae13ac320864903c608b441c8a589fc30e6c13a41719daa3acc21c8ed709d63b442188ed300d63f84763830102e13f8676a8eb308723b5c27584311da61904324806b03c608b417f817182e2040426181450a321f24410886c90731c5c28547bd81c21ef441c45cd8b9a1a427e9c5530a9a141207fc62500da077c1f08283014e084480987ef0fee068445388210f2620fc20684e71ffe055c74980ff007600422f8c5f108193b7645287c49ad320f482687028f8340bc2df808f83be023a382c5d70bb200ba37fc3e1061240742f8d0490b7f40b441e446988e611a42ae4311835e0562117ced9062216fc2dc905d1dc208bc76385f11da21ce439a8ff31dbe17dc38245f180c20c0c7f045bd8fda2294161c7a9000108be82e822f1da208dc3e0422f845e3fbc76a422fa0ba3b841178ed720c20a5e7e98000845f018c31681e320ba3b842f88edb0bce16f42dd85b91ad2410c39980891dbe1ecc2fb905110423b4c41f88a107ce103480e86ff09ce3acc17f822f1d9a1aa476e864d052e1a342f287750a060b0c82f505d8002179c2f88edb0e4e3b7c2fb8ed307ce419c76380610c524172833c62903c63b343548edd20cb193434690638e0e17922f8c5f10be63b7c76987330e4e3b5c77080010f66208441f906108323b52830c063205d417682e8ecca0bf168c0af505d8b7e16e43d8887b0fea084413f828520ae3b72198c3d506613ea63d780008f831cd476f87391dae3b840f1862d045a3ea417f8eb30f823b54382805f20691f0631087c0910f229c44385c8a09b21ec44f503983c608b281ac039204e1f1e38080868f83018c1f084eb081a20d441d88a511221ea43e380048a1b009406a43119db240e428684231dae40d476887351dbe0c447638061209a1eac453882b0f81414e1418ecc86231cbc770862b03c63ea411b8eb3045a13b4188834514b23edc8288a5ea06b108c76b80010f561ec4453887b10561fd47f78ec703be01843e08edf0e4e023c77047c188323b4c1ef80390f813fbe31581e320a600043d8887b102e) (ReplayFast.packedGroup 6 0xc6418e82c30c66398c72f819b07020a542724601a0f63c520cdc14705fe059c7378f07214a3ca47638f0b1d0a01740cd8f1500721ec4042419b86ce0b1c8528f291d8e3c2c03d81e31cc6397c1f3860121163b8c16782cd1e5a3abc02a84d9033600bc76c8400833701340cd41159ec2059c737803311221edc101820704ba015c05d8f1507be17b41fa8119022a24dc3ca48918bce183c30688911e2942b679190ab81f239e2854cfdd03dd0bc6029860d05e2081a853c6bd082a3c8a852c6bb1e0d428e2f79046a143183c02b8400a13f407c02780fca13b066406a509b9e4a42662138f14a12f00e4045509180663cae02e808885870b0c79490911e5542560b380011cdd424e0198088a1231a94783508f88a23f3a846c28d11494226173812ca0eb17b484350538bf640a2161cf2b20ea3c6478390891e2a0b0c775888908523c8a161d0891e2a3cac83a8f190c3a059c73782c31cc6397c03b908b1dc610a401b90531e45422e02b901ea1133cac83a8f190c3a059c73782c300723fc424380f31e45421e1fa8fcf0ad212c4842c465108e207a841cee3009e407a840c4191e29407e119901e90c7187c43142c385863a120a2c14509ce3db283fc1671cde00c401b80351dc63abc83ec23d0c0641e617382068587059c7378f2b20f200e478a82c31f96050c83dc4191e3141e60b38e6f1e56017483987a91f96050c83a8f18a0ef187c43850759e0e3cac20f86ab1e4541ce0b380891cdd41c62fd8fcea0bb187c019905c915717ec455506f8896195a836cf2d20d717dc26490698f8e0fd2833ca5d0ef6297a82fc61f00c24176146900aa0b71874829c4871fe122464488f2ca0a301ec80f504d883e3c8a824c03320593f5e30e80630066121c7eb502d80ba3f540a14167a05a059c78384390d7a3ca2823c03d04c63f1a822c043059a07ba034c069060221ca802c60d040d3e2e3998f28884b01140f78f8b2011059e0b38421084a4012821c5410a1140fe1cf8f48884b10940b34f658c0608120b3d02d1e323d94051809302ce3b8c0248f071cc6397c24d843b203e3bac44980ef1d093d9678384310856408479441679e0e3d9476281e901ea059c73c827904c6028c5244f6581ea3c1c73c826303d209e409c8f651e4a106c0518f190a1613ac5ad4f659e2a01142fd8f0701de03ec07a8e851e4639e4131845b014e3d9281dc0450bf640a416688330f3e07ba816c0fb1e4540a626183f4a04712ec0995005a00a3ca2810c6bd1e45407e3168603207208ac1038e7d040940763078206a027183c10250118f3220ea802cf230d7a3c1a240c0610be111ee23d854509012226312806d050a121c4444f9d80863e727fdc5ed0a36226a7fcc2990f853fce03588669fdf1b642f247bd80ce050c14387bc9fd718dc1154fbb84b617927dbc4d90801002630b85ed00113ed637684da9f5317cc053803f04ce3d9605e8f651f9d3e9e2d281d89f3b130c1f84f958c623db27c9c2eb09b5224e03288929ef706640984f698c9a21ba79fc5eb0c7d226e01f889a9e7b17dc1fa40e1850603825e8cbe702822f4279ac54b0b6d3b862dc8fce8a3b16a428e4edf8b4606d276dc59d0b6d3b6622680ae9acf35946b3855c9d6f0c041818eb691631e6c3fa48ab88b63f3a453c617081520ae032882a914b186410845bf9da216fc76a48a39e6a0f7244dc45b1f8522264448ed091273b5c31282831111038607090110421222641f87f704211f0e319822a80231f0c008487b80c2402a436c61d10d91456030851490f30e5479f487580ba20aa438c061048121be1f390228dff01b437f482787c24072116c06d045920860ee8fa68de71d443794195830a06520d3c187034d06ae0c381aa8ebb1d243ae41eb83ba07aa0f7c1dd03dd065e0c28196832706140c943f187be0fc20d6c187035906a60c381a8841b077c106440d87c21032108c1df0421083e0ef820e8edf1d2c3b7440987c210223f0c8270fc11f5641387d48f3b20843ce47b390421eca3cdc87b0f3520f643d883c908f224c42341039146040a406c8a31019206e455881a8f2f22ac3cb48439156210a40ec8b11039203e458880e90a7226c42947b7914e1eda3c7c8a50f1d172644485c88a7f21e429f481f90ea14fa40ec86f0a7d206e438853e86c3207c1b047bf903a0d823cbc81b06c1040e3df810280231e5c008478f8f1e00423cdc79b00211e763ce80109daf189403684890815050e03381429dab01b48244ed383c240122fac7551ff107b62fa81ec9da301b47f547778b3a1dda3b3c7510ecd3b362cb8fb4821f063c08746cb8eaa1b2a3b8c7530ee11dd63a987748457078c115422983c608a20cfc18b033d08260f08208840f0784103420383c2080a102c1e10409089e0f1822688030f9c20046578eae195a3b2c7510ec91d8e3a887628ec31d443b042c583ce0b12100c1e1040106d60c681b48ed31d443b44d6980f635a2763c07b208d3ace1e48fb69cdb1d4c7dd488380fe3da213ec37506de0c8a109c61903be39b4109427984f20d9c13e48778a7e0d8444188769d27010c44e4e7d878e3cf23e9c7d306c2220e441881e846b01c411a87ba8fef20843fb4e778c5e39c632685e4906b010c7df8f51113913ee29f883509f539b67ec863e9ad3078c18f8f7a862b078c18a86370451))) (q (q (ReplayFast.packedGroup 6 0x3bac030805320fa081c0cd82e105da041405687a9045a022a056c1050586007400f8eeb0c4a059c73780611cc6397c34a8fcb1daa084420682ff04fe139c0af81b103660e0432a9014801f059c73780ad001e3abc02982f105ce3cb410385eb0891003e05682c3003a007c775862507c2059c7378061006a022c3d587a91f963b44206800f05d23cb42f5901a801f164c0b38e6f006a3d8444882c3003a007c775806101ae19f472e8e61040e015c0278f151cf217b41fa889b022a12c40078334815b0b0c00e801f1dd6189404281671cde01847318e5f033609447578035011621ec3d587a9065209fc7b086951f96223c4488ed5081a0bfc2738f3f1e5a120c01280ad0362057a241c01d05c706bc07440ad802a02b4171820684a3021400e81671cde0bc40828f2d0bd6406c116c03900663c5473c80ab05dd021600e807500f23c640b38e6f010a3ca40cd82c3003e3bac3128ec500c208b4791848305ce3abc01a808b0f521a5410881011daa0ed40b38e6f00c20b9c757803501161ea47e58ed1090a1eac7c782e91e5a0b1c08d84bf04a1120e0b38e6f003a01e478c80851e52004c10385e70893183c78a8039203509460b38e6f0c4a0f8403081df003a035c161867d1cba398416382e705d23abc796803501161eac3d48f8f0f2a1a547e5811b04223b4435e84c704a2120c14987a70a7d08b60b38e6f003a01e478c80851e520b0c00f8eeb0c4a0f8403a8ec500c2035c33e8e5d1cc2126c11687f51daa00043d587a91f963b447f9840d1e4a13cc278813f21320cd67b0806103be00e42f6879507ea3f3c2248569092e1e8c40f422d82ce39bc194883d01163fcc01c909a83370b0c00e801f1dd6189476281671cde01848208f0a810b0b0c00e801f1dd601e478c80751d8a004c3018207058e0214785822d0602204a042c0130c06081c00e807500f21ce41a7819a803f01dc7fc401d810a007c0b981671cde3a1402e85191e2a00e404487a90d2a00747758335003e059c7378e8500ba146478a803901121eac7c48f61010a007477585b90c320fd479484bb063a3b8c0f782c702623c1c82381991cf1007e0b38e6f1d0a017428c8f15007202243d58f61010a0074775801f0f6216e4312861907ea3f3c78c8f29097640c473c845b20991ec60b38e6f1d0a017428c8f15007202243d48695003a0cd477546018c323efa00fcf0b02ce39bc742805d003a3bac7628301003e3c1a2eac03701120a2e2f780370c3201743d587a91f121a5441081ef10ea229443982b3071a0a2414580070ff209ba28cd095003a3bac0b38e6f1d0a1ea434a85191e5221d478345198f523f2c00e8eeb1d0a10a47918ed720f50cde2ea8336881312247f84085803a3bac0b38e6f1d0a01747578035010a1eac7b084090b72189430c8f191e52108c792908109cb00d481444099d0a059c737805d003a3bac7578035010a1ea434a833584823c1a0f5c2cd03d50c662808f6c81773d7c415401d82ce39bc742805d214a3ca405d8f0b20fe3b1c39a8ec51e5a00747578739010e3c943d587af098a3d847c18519204e13ac30042958bf20b54854401da14a3ca405d8f0b046e3b1c00e831d1dc60a5418c8f14863b014c83e4319885a10640cd4295a14a3ca405d8f0b20fe059c7378e8500ba3f748528f2901763c2c39a8f2d0bf241fc00e81671cde3a14783805d208e07bc73c82c7011206643d581311ec20c6205dc01d214a3ca40b38e6f1d0a3c1c02e80bb1dc600dc83987ab1ec23e2419a8ec509ca0a5478a82c7059a17ec7579047063a3dec73c433581763b8c74282c30c663c1c03d81671cde00dc02e90730f5e20543d6880907aa40cc17f8f7904fe0abc13186bf215902ee0b38e6f1e0e00748528f291d0a0b0c319805d1cc6397c11984091e2a0f7c01c90730f561ebc3db88150f6201ec8289039009e014c17f8e791d5e029c461833506661e54156811301751ec68528f290466059c783801d1cc6397c3d8819b00fe107c84f47b188661afc79144098466398c72f908b085a106403d819b9e4a3c642858ec509d6296200ed0a51e52059c7378e8500ba066c762801d1e2a10b420c842900023c9478c8f230f5213ac2448fcb081113960b38e6f00ba00dc83987a9085a3f2c792841908523c6479184eb0912102200ec1671cde3a1402e801d1e5a059c737803920e61eac7b090270a723c9200ec1671cde00e40cd90a51e523a14783805d010e1eac3d78f89102a1cd478587b104663b8c14a81671cde00e4742805d1e0e429479480870f563d840cd8f890f5e20543d882331dc617ec7e784510e6a3c2c8238e791f8e09741668eaf09ca013400e909c8f63059c39a8f0b07de14e40c082f120663b8c17f85fb02e2411c855843c8a1b08cc10344e5a14a3ca47318e5f09ca17ec84144e5858e059c73780391d0a01748528f29010e1eac7c48f611cc6397c1fa8fcf097611442728f2520523abc026901f1dc63f1c12e81990a1a04d2272d0a51f150c760b38e6f00720c6625d83f4833742947948e851e0e0b0c319807b1d8e3c2c0cd903904663b8c14a82cd02c23aba14ac1671cde00dc02e80850f5e205482c419b82ce39bc8528f291d8e3c2c03d8e8500ba398c72f82ff03360c64771901f00620a5218cc1671cde017401b8295810a1ebc40a83328337) (ReplayFast.packedGroup 6 0x3a413f900a920b08140f085cf005d19761b4837b04f640d422a865d0a92156c23f890512ca259e079896a92cb063c0c8896512ce00ba4b5c96b08ba1164666496b99a2117c6f3490586f6063c1b88191031a0a7480a891d005e25a448d890512c924760c6896b12ce2474482c0dd19ee117c659465d88aa0da41bd827b206a156c0c7854903220f9c177802f12d2213423e8965125e31bc051818b120a197424f8cd1192e001470180b720612136214842b048e24ba22ac36906f609ec81a818f0322336c22a802f03c235bc131892f109a37cc4b481e106d20dec13d855b0a9240f44b2847d085210ac123503d83c2028c1238429093e3892637c41b0832091a426c36906f609ec6c981e11ade336c131892f0ab615241f782ed08fe1f8c4b2869508b638944268e0d083e25860518246909b06440c6862500da213222ac36906f609ec81a8d9319b619f40c8818d07ce0fa46f98e0d007e189403684551ade098c2fd8fc712c21f8a22acd9307d23834036862507ce37cc01f85cf03220634102820908aa391411f8ca301121ea44b0c695109b090424bc211207a340a22acd9307d23834036862507ce37cc01f8c6f06f6060c0c583710bda41348288831107a0fd47e7889b081610342b484550962164c40d884d092e035c141829d121602e44b050518fea20ac35e8d0301e23892826c3e71be60fa4706863d1b2601b401f8ca304920b9c17480891a5e39643d58f61022940d60c7819103c600bc2e786b519b640d46b782050466411e35d8e44a06b0f9c6f9803f04c608e681a8e4507ce37cc2fd8263007e0fa47068931047240c4651503587d2383441089310fd2028c1948ca32067018c044503180c608ba810c5cf07ce4084133896708be358c10282330d6237ba810ccbf040a08cc3588cd6a03f337c3528cc4a02b063c0c8896112be00ba808c265197d1bce2bf83a30de53fe62749011205d3e2e17482029ef302e40cb4f57842a0d041244f3d893a158c05c8197097e3ca2796c1e503c60a72095c12b0dda0fca794c56308c93c9637086f10bc90d66222843d0c563db2138c5530a9a1422136c27106b209b2791c5810dca3c661d48764926f161c49b4f158c1a0822785c21704853c1e1e682a58e1e16843ba42a1854a0dbc1504eeb842a0c9a771c6f70ee93b6610a827d053d3b162ce8eaf879a3dfa742c39d1ec50a4e12780dd052539e63048204898f037414984c7092d06ce36481b29cdf1b9c17a4e639cba0a4a730c7110ee939763ef880494ab093c154826e926f0ea47b14465888e1192461c6e70ec92276302808c9123088480047018af20e9c2ce83c91ec61dd47bf86690e01219e06380c1005d21761d388518af21d923fcc44708c11efe09384de8f6320443ed47a780ee0a8a380c62f026d195611080e50539148e3ea885c8a33165c06e81ac8a2f111c24b44f380ee00ba278cf81092d131e3d38850897f211c3e84485908e1192241c0530401112610a829c866b180c101425180c2189412842ed8bf6411a0b1c1631ffd0b9626180431eae0fd2171c60305c3012410242dda08a0b0e3f28000833b013409a818b033a1572084c109005d0a6e312821084a33f54206422f9fba411a00ec4e7035d003e00e8649001d06ce08382c4835f06bc03a822f02bd00767838f29003a03cc810419b806e3f74851416780be0222007c00f1e0d02b614988030f7d003e0b38e6f0586007400f8eeb00c2003c771803701121eac7c4819b015a39e482390a30bf6420479441b1879e168c3ba419b9e32066c161801d003e3bac31281671cde003c771803700c2035c33e8e5d1cc202243d587a91f121a547e381ef1daa08441c682b3076a093c3cb880105520a4a0cdc00f1dc617bc79485fb1e2a10a42168f250586007400f8eeb0c4a059c737803700c202243d486951f963b54206886705fe139c762801d1e4a3c8c2d4819b001e3b8c00e80eb1e0e09e473c826316b9066e0e98310815b03ac00e40858b3a1dd2007c0851d5e0bc479681671cde0b0c00e801f1dd601840078f19015a3ca42f586190f9218fa056c1671cde10642118f15206a3c92042c085001e3c641618631003a3db427381671cde007c7758061006a02b478a819b1e52107c2118f231e4a022c26187af1f0616a428b419b82ce39bc161801d003e3bac030810d1e4a1074294852314aa3c8a086c0350be21c0444e40ad801e3c6420c8f29214e3c1a007c0850586007400f8eeb02ce39bc0078f290c0602b47578035033604340d882e905ca3cb40d9820504a2045478a83e705de3fd4055827a84a3059c7378035045b01843e341b382ce39bc01a806100ae41ac78a41b18336059c73780ad1d5e00d40078f290c060b0c00e801f1dd6018410380571e2a1cd4836410d8336059c73780ad1d5e00d40078f290c060b0c313801d003e3bac312808503c201847318e5f002e081c16e82e905ca3cb40868ec501161eac3d48f611f9604547f98f15085a3c92086c02d004a043436585e50caa0e0414d81b101d1066e0b38e6f015a3abc01a82c3003a007c7758625010a066c43d827f0366009417141b38586007400f8eeb0c4a059c7378061015a3abc01a808b0f523f2c20684e70d2a3b5417f819b010a06bc0af411589923cf2056c00f1e52180c1618627010a059c737801d003e)) (q (ReplayFast.packedGroup 6 0xfc0f6c1ed01151c166d883e91b520f9c6d285510a92155c39a872f1b82136c6e28505098213a44f94265801617f41bd83690a9207842ef827504ca36c433985bb8e661d9222fc4790ce9099666281e11aba00f41b4837b04ea177c0f1800b0bfa099433a845108be3f2463784311b52322403182c30b75117e0f08d5d0852107c6d28da90bf60b0c4148fce87e31b943b2426584ca322466281e106d20dec13a855b031615244978901017210c421b8479128d0b0e0f18d7900da18940c7818d0d2a3f2c7f9840d1a82139c0af82ff1da9099666281e11aba00f40f18d7906d20dec13a818b0106018449789010172251c25480fd1f9210645dc8da883ef063c0c8870483db1eac3d48f611f96412c8308dc10e4e371206cc29f01d1016606c800b0bfa156c1bd83690a9207dc32680591912012413a8675086e11e202cc1f70c4e002c2fe8019003619342f281ed1b6203646d28059083e36a400080630f561ea47b08fcb209640bc6e086c31b8901660418db11b4a33142a485571b5a3f2422d82650cea345c02c84dd03e608e62618b8483ef07b46d880d91b4a33140fb8c89047236b422d82651a2e205c7ce42658062014c6ae8817115508e60fb8c891b7a331420f8da901e6412467841f7886e03646d281ed1b62011c68b84c30aae152426e8cc51b5a3f2422d8097170907b606c800b198a0dec1b481ed008e014c644827503ee36f421184331b523f5c6d641f78bfa156c2a4864d0cea10cc23c41ed81b23694018800b0bfa33140c58d1703da19342118433087236a46d68fc919120164031845b0cea02240fe81f30f562dcc5768f6102320fc20f6c0d91b7a345c6d283690aa20dc42a483770aae1ccc39687391b82138c7bf8dc51b420bdc264876d05a2301206cc00b198a0dec1b4805704ea0362078c18f06e20ddc0c6815702be05bc19140d9809632242fe83fb085210646d68da91fae02346de400b81e2002c6dc8cc501b236940258c8900ae357416181ec81b3002c6628db901e217cc22f80d904d2357402480531912345c0fb8db1102e1392101c001191107de0248c8900623f3c41987b3010e018c030805f1b5235e43c98d4081b315242ad83ef08fe002c6628db908be03c41b4837b04f603640298203174a07dc5ab42039a2e0fbc13240d9801633146dc80f10062357422f85f303da08e43f4400b81e21ad400580991945002e35a836906f609ec07889051be600c466d8e551ade014c8238df31caa35bc3018d2f00021eac3d487af1ec23e3c34a8815022a396400580d91c1a125c6c982330c5a080c7c59039058e3754198c2ff0661125e0c8818d0c4a21c424b40d98e6634bc6f98e391f3a116c808400b8c06002c03180611c1a364c1198423040638e416380d89cab0bb43f483291caa391481890209cab0bb43f48329212202243528d0300c239543f182991b2540c617687e9106222ac808c41f1c4924160188057009601544828d6f194634bc8088000a04340cc706501199b61eac7c48fc7214607ac2fc8e451baa1cd472c500b814e02f27d4c6b7192d205e40b8832977318944b54af59fbe42424c2c2ef087d09960c58af50a92155c13247c78f8e3f3a4b4c191031a0a6407449678062022248ec45f1f51246e07782a292170c4c807490780c2218a332c0e91f19117622f8fce84cb04645dc8a690a66137211cc8311f9d03c61b4837b04f6063c0c880f10472078417784550cca00bc132845d04ce1a7c66f445d8a92156c23f837b03160dc466d8e5508ba0a7c6c9828512f202e4485445d84661a94722426586d20dec13d82390322063c2a4855b05de11fc33280f106e225941328cdb1caa37cc22d8e2508ba405407982a288bb0a1c0798d0284cb0da41bd827b0a92156c0c8818f04720bbc23f81e1005e19940f480f106e2408414f891c847303c41b4837b04f6063c1b8819108ba0994482896512360a8c14f81e3005e0f9c4b389050316241c66d8d6f016e08e248dc905031e064480a891b123a39546b78285007a364c0f18239005d247680a8191031a03a40c78191109a078c01783e71239246e80a8191031a337c14380e919652416482901119b5099622e80f106d20dec13d855b031e0dc42a4819108fe0f9c01781e3053e1f8c4269015120a099466d490584c6099c6b7484d909a0a1c1418d96909b156c2a885490aae33bc1428f8c8fc706440c680e888bb03c41b4837b04f6156c0c783710a9206440c68db9198a36f46ae845d04d211fc1f3802f03c60a7c6bc9015051a03a467840f186d20dec13d855b031e15240c8818d01e236e466286651aba09a422e847f07ce00bc0f1891b1af224bc63781ed1b521f8c312806d0d2a084413f80e912d20374678445d9aba09a40c7819112ca117422f8dad1b4a0f9c01781e3109919966628db906d20dec13d818f032207841778455005e36941f4845f0be600fc6d48fcf014620cc64487b3206519766bf828319ed09966608cb3197e0a0c132901488ab063c0c8890481e311541b4837b04f640d40c781910cba09941338cbf03c200bc07886b719a103c613383e9199e06440c78265197e0bbc66685490ab611fc660837b06e203c414e8cb3130a0a0c332897881e301b431280f118ea00e44b5498599820dec1b483710a920a7465982831ec626124b5c191031a) (ReplayFast.packedGroup 6 0x184157cf5f10c503fe0ed82af01fe39243548058855f03fc02c82af13071aa465342af88660164079837b01fe0dc41518191031e0da45ab827505de30142ad85510a92155c4c186110c5a18ac314884d1baa0abc3bc89f316e22d9c3408f8c93070164079837b01fe0dc41518191031e0da45ab827505de30140f0818b0a92155c20f82af045621344c1802f03fa014c26e8dd500c22b9c5af808916d21ea408c86951a6641dc6744dd59982365c6c1831319dd260e4268934855f03fc079805906f60dc41518191031e0da45ab827503c209740f98233000200bc42687ad101212b4157878d130531be14f87e2980b00cc01c8ccc96af12a400583690a9219dc3b280f316ad2e962fd822e96af0dec07f83710546002c2fe86750ba601641b486490456213439a8b5307ba0ab45b149f380ba11567af8870866b0da41bb862d04660cd422a90390dce014c19d82f681ff002c32680ff16ae27ca5bec037006632fa5abc5fd0ce6189c1b4855106e2152434687650e4e1dd24f9c00b01fe09940ed805919ae327c6f7803313e635b417685fb0fd20ca4117909100c233fc4b48d8e93e71824254808c928f1a544388cfe85873c943b240ff8016076c02c837b06d209d44a389f319ae0974326860901fe06440c782ef0066078416184410c5e0fa47b685e50e321a32161ce350c9a15441b88e510b6a382431882c28b6b018c7ea906081ff00cc20e8e0900c616d430881f70c5e18cc0298e511b1e34ac07f80891a9e1ea40788fcb09ce02722dac41d1c1216d403180330112415c3d6827f10120aba2dac18b031a0f4c1ea8dd30b6a05f40ec49f393e6002c2a886270c9a0dc416149f3801619341b4837b04ea18242a487270eca25862548670928f01640ed800b0c9a0da41bd82750c1206440c782ef03c20dc42a48557191e327c313841f192610cc64d8947005e179402981f318f613742618961190a01b44f9872f07ba32341ea8b7c93e7326c6498ff9195d258664d8c932072007c3858c77195e019c7fc4947883e06440c782ef0866326c64985510aae19244a38caf0a0a13a44a749479936323c2a485570e4e136c65584c1129922de3528e3c8f3f1a947084799999a09963038264882f09fc3f1431f94a602d450a431781e6325a189c0a709221ef2161c7750d190996235808c83b71aec02c417f82fe18cc3178d9c82ff399c31b8d96813b018c20640658c9a3f8a02cc00b198a01646da809d00ca36840bf8c89006600043d583291ec23e2444781db07ce0fa46d28da9046b185c7df41db83b636942f690270c023efc3c98dc11af218443098dc50c0a1b0c0f18e711b79076e0c7819105de0c7c6ae802f0bde078c31f86191af105fe02c8db5013a0194662837b06d2076c0f081e304ea35746bc8245007a17bc30c817f0c7e24bc446888b01723d841618fcf1b52106c6d241db80b202740328da103b614440c78191005e0f9c1f4820381f610ea0edc04b0092011c6d28d5d2076345a0bfc18b1201019602c8065013a05fc0b48d410a22063c0c8817b02e6322468b805f0202076c01783e707d211020edccc5191200cc1bd8369031607840ed81e304ea35e41238481120224bc45b87ab01661e520bfc065013a01646da87991af205fc6e289dd04061e4a0bfc031046a32243cf8da5082e05a46a04065813a01646da818f031a09940ab815505fe0c4c18b8d791b8a01944ee82130f2601844468c891ec205fa032c5570a22154428283e9031e064401781e11aba17bc109806100ca32240778cf084cb02740c7819104ca25841f38947005e078c6bc49618a22063c2a48557032236944b08d1709ba130c47488e5005d25860c7818b0a92155c0978f930259251e02c820b04ca063c0c883e705de00bc4b088c484cb027402c8db504ca35e43ccc61913ba18fc101c88d111e3d84194817f040509966a08db504ca012c023823502fe369468b8dc5105e130c276879884cb09946d486391b6a00c46a085110aa2155c64484171b4a1e7c2848f6c8f3f00043d58f61204e1cac6e0441780be2774018805700aa357468b85f10f560ca47c4888f03de0b546e087930e563712132c0311a8236d430b8ff300d620dc41f8f610f6605fc0438c8882ff012c0238da51d26345a0afc18f031a14040ab409d80b236d41328db1198a156c2a4815f0096012402380fb1b4a357468b8dad08f2226c22d88330f3e3f046d0817f013a294a0afc0591b6a09944ee80311b623314644815f0112105c4a38da093bb17b42f78da500ae35724a3c9470e6237124a3c329111e1e4e30a863e8b7707f413a44178652223c3d58f891ec20c7c6d285ed113636b431f86170b750c7e02b80551aba3f0468b415f831e0634031806100be36a46bc8d41082e1074280815f063e36946d68dc508b618547a945bb883a36a2132cdb104ca01640c8818f0f2616ec017490582ea04ba3c9c26500b233141bd836903c209d40f081e3031603ec123892f120202e425489468b7736d42138da50bda331401f83e91b5203ec80d8c8884cb36b402c86b91b690166662800b0ab6063c2a4819100b2099401783e71b4a1e4c6d6847908b624146d885dd0bfa0da42a485bb0ce124162888dad0aa215242db85a913b91e4e6628191031e0164132802f08660fa46d484371912018c1f38da51b62)))) (q (q (ReplayFast.packedGroup 6 0x247465140ff89d6094206cc18f031600d45be8cb702e6422204bc05901f6036202cc0d900b2078c0c78191012e07ac024802f0142231a04bc0d900b2078c4a5800b01fe19342ad854908f20dec0c78369032208c413a8097005e173c33a40ff8ab6036402c854903c6252c23c80ff06d20dec11882750016025c0a240ff81b201641bd837103d601240fb80fe83d7036402c855b0a92078c4a5847900160dec1b48275013205160c78191005e173c2ee867481ff246c115405983d60162074c55b0aa215242ab8ccf04c6359a02cc36906f608e413a80e901b201640058371053a24c407f884d08be2424131895f21461fa44188145113619720a2c04b014605124afccff0506363a484cd59050633b222fc64d20a903fe02c893106e20dec14e845f06d208e413a80d9031603fc4af890904c602e46b2897708363f224b2cd59105635b207fc0d901fe252e0c7819107ce012c01740ff81d2117c06c855b031e15240c8847901fe0264017493186e20dec14e845f01b201646678cc119660a0c1f4818f032202644bc802e88bf03a406c805906f6063c1b8819108be07ac14e8931198232cc244828316ce25ec04b802e92630dc41bd81eb053a156c22f8369047209d407480d900b215244a584791262116c04c818f032200bc4b2897d13a1252e0c78191009600bc051892f129625f6131848919d925e605189329263358c67b8d7f04c612241418b9e91570dec1b88c6e88bf17741b4837b047209d400585cf0ab615241f3845e847303a406c80590016156c1bd818f06e215240c881e105de012423c81f7005e03fc0f5829d047222ac82b884c915725e44be845b091233da11cccc119661224141897c83d703bc06c40ff87d2036402c8ccf1bc2116c07783e91b060dec1b8829d19f20a0c4bc40e981b2063c0c880e91c060fa407f81e1009200ba07fcd8719a2036402c837b06d20dc413a800504c603bc14e8cfb05062d4c04b901481d3361c06c80ff19a2036402c80e9001505160c78191125e24c401740e98c4a01b40c8818d01d233ec053824101c21fbc2488f891c521934348862703ee388402490a3000903fe1bd837101de0a7206cc37b06e206440c680ff1772051406c41db81d203f20a2c0ff1156325c0a28e0300c6261402c8cd103b608e41bd818f06d206440f18f9304ea00147ad82371b9a07ac01783e7174a379a0f5c06303d53d6e00282631c06078c0c785510aae0644498802f1eb63b1c3dd850f1a9a38c427a8b5a9eb7001470180631b9a07ae1318089045e1eac2fd8f891bce07ac7ad4f9380b203fc0ed8145047222ac64b8e03130a18b45dc8e290c3a018c119903901121ea47e5809d09ce3e4c7ce8d691a9a3fcc3968e1c9f3b063c1b88377031a38c419285b502ae05ac70e4f939d8e1eec6a688271c612ee6005864d00b2076c07f81450472189c34888ab192e380c031898506f60dc47c9829d1772361a7c9c00b0c9a01640ed80ff028a08e43138691053203f27c5c6251fe13b766f08063090e12246fb8cf70c9a189c3488299177235fa4c2c18f03222df41778c0481b3036407e48ab8d7e0162332c55b06f615441b885490aae06440c6829f0cc9105e6b88dd7063a34ca11cc18f0322335c11c8263082d08e666b8c9f1c4238240c781910472105e4c28d6c847308e40318033032206347eb8089045e39243d585b90f6e402c67f896b01d20a646c7423980c600cc0c7819108b637bc1778d6d045e16e424f8ff0828b03fc0ed8059082e388411c86ab1c91021e02f8101010e1ea476e81448473016407f81db082e388466b8191031e0fa411c81e3005e00c4005855b0a923e2c23c8def115635b47c9801f01f93e4e32686091fc60da42a481f31ea619e27c5c00b0c9a06440c783e90472078c017863906f60da42a4860705de3f8c13a83fb0cf204dc1bb85571f1d105e0c8818f07d208e40f1802f01fe002c1bd83690bfa105c3268f8b046609d433a83fb1f913e3e36c86ca9f1717f41f4864d1fc6156c2a483770aae05c420c870b08f21b2c36c867096d3078c671441780b203fc35f86a91c5108e607f8b69192e31d420b800b0bfa0fa42ad818f0a92155c0c88f8b0c9a3e3c0f082ef005e11e464780530cea116c63d842303e6326c26e82389f1f002c20b8f8b0c9a03fc2fe855b06f60da42a482750832117a7c5cb6901fe325c02c8f258d56329a671c5fd06ee155c32685e50e6a1cbc3654b6980b203fc20b862b001617f41f4855b06f60da42a48f25198201845b48479180a333404487ab0f523d8434a886319be193433a8671084609d466a81e1204e179436c8ce29eb701546924f2580b203fc20b862b001617f41f4855b06f60da42a48b6908f23c9432686750ce209d40f085e51ea71b643b24f2580660fa40c781911caa078401780531e4a018404487ab0f523d8434a88631c5237dc699845b1f3a108c71e4f259caa06440c783e903c200bc0298d871afe344c22d80010f563d847ce8e718846362a72ac0331caa361c6bf8d5911570bb47ad88aa9cab00cc03080890f561ea47c4869510c635c41768df696d3106420bc0ff03b601640c7819119ae327c7108d8f0066018420b8def05de35b407e822f0b7225aa20bc0610066116c04487ab0f523d8434a8fcf0b7221c4108841719fd2d7e01982ae96af) (q (ReplayFast.packedGroup 6 0x92411880d91b7a35e4678905d1989036606c8d050d4a33fa06cc0d90f521a5428d887520ee392228dcd8f08231a946cb426780f203f209dccfb1a9a33446c380d90066029c141813a81b3022484880d8847308e4662809700f233c403f8d7900b6417428d8dbc8473025c009800b0c120814103837100f20dec03f829d00fa020c2a88377031a146c4268b2301fa186c3828b6f0cd208e4208863516d60cac3bc8b6104ce2dc2382c78716da075c3c48b6284730084011800b06d2152411c461b8cde12ac5b7878716d9146e1b8809700f20dec03f829d0462002a287cdd51af113d61bd837100ee0a8c1144437809e10da18ac37b06e20c543d387ba892f0dc42a8851b1efe36f47638d4103ba18b40f185fd06ee155c6e288090e6a186c3b68da90a1e370436583e109ea1b042fc84968a3718b40f18ce30e721c1224bc899140a192c2f244558c0e0f9c6b581e30ab6063c2a885490aae064402a8831005e359c03d86171a7613ac7f9883b1f063e44200846b088510de304827304091096049805885df0da42a486770cea18143b241a5831e06442ee85df005d016607d80f500b106763498775008f18bc348404589d6130c567400b905a38940058ca30842383421b8e4505de37cc22a8d6f0bf6146c4168e250016328c2108e0d086e391421a8e3905de37cc22a8d6f0bf601140c7818b07ea40a425d8d2f008e04d4163842480170bbc6f984551ade17ec4168e25001638340ce8329111e069421990091c8906961778df3033a1eac7b087a91f96002c70680831c72110482590611cb21c9c72f419d8016383403182ef1be611546b780450111002e1778df308aa35bc022800b0112125c69784551ade0bbc6f985fb008a0dfc2ad818f031615442ab87ab1ec23e241fa81ef09760b1c09a819d0fe1068e0d181a510ed002e24b8d2f07d2016c0308d9310620134005449788aa35bc4168e25083a38e41778df30bf6011440b902888ab0bbc6f9882d1c4a24c472284370866107c6518e391c1a00e4031895f12ee0bc4119808b1b72364c3d484550d2a125a4bbc9311c8a20b471284331c72107c70684371946018c4af8d2f05de37cc26187271ff2003a4afc82d1c4a24c472284331c72107c706843719460bbc6f98e59209620cc3d9894b80c6425a498c6bb1b71246e031803901123fc43d587a9091e12347b08fcb210e0272177c82d1c4a0bbc07c8cda85df20b4712842b1946109c71c89311ade06440c782ef0066105470680630852391430b808b0f523f2c7f98d5300ea01ec681891b1b2524c64168e250856328c01984291c8a17bc20a901b1c19246e4168e2501f236e466d8af510e104ee09d87a888ab016c31280ff1aa601d422a8d02841b0a0c1808f2b1fbe083244dc0f9012d20c60c7819103c601fc017482d8d7e36e2409c5fb008a3f747e348099d8e18b42a8855700fe1eec7b684230a111fc6009800a8277077c17e86950422083406f85c302761e3a3f1c0e5012d1ee62cc81aa8f6b01e43f1472f9b5a38a44318d868cbb38446aa8d9701fe38f218bc3711efd0b0e6d684871b51099e0a086fb1aad094608d848b09123842112c5350b6d046e2ad85510a92155c67d8f8d090e33e201dc7370ec900460088c77191200ec0798fa9194500ee64489830076025c0088c770c4e193407286908077004401d40e18d7a325a01dcc771912327c35e83168023322404b837b06e2035c0708c9300fe0a741288c89012e0384649807f00fa0dc406b837b053a321414182c30076077c63f8c75014e016c009836904ce08942fe8b5304ea0044103403b98fe32141b88377191a0c841808b6080230b1c2a485570e720c741748c9b18f6137c65584c5020200ec4bf80110235099e1618c89012e0384649807f190a0a0c1b880d706f60a7463a836904f6328c1338b528587322416186b519450b0e32e82c301c2324c644809700fe3214141807d18fe0dc406b837b053a016c1b487b5191a08f4397834304ea32bc1848b9a8f6b0a0c63f8301041a1fc4404904e8cbb0b0c2fe80e11926322404b807f190a0a0c03e8c7f18ea016c009825d04c6320c11e8209191a0b1c180881304190b0e04b80e11926322403f837101ae0dec14e8251993e1ac465186a5194e08c63189056828b11ac13d40e19912038464d8145086608c2112c25d04a1051606b80fc81c3035c07e809701c2321403d8c7f09d614442a885570806141c63a8c8906f60da40c6814504fe0a1c65381eb04f6328c1338b2701ba2ef20f5c63320ad051604b80e1190a01ec63f85110aa2155c2018507028a085c0f584eb18ea32241bd836904f6328c1338b5a83d70dec06b83710546025c10b807b18ea322402d8013044a07ac128c2631cf2320a0f5c26518fe13ac288840303d61384220422586f6035c1b882a30c9a025c112821700f631fc2758c7500b60084009802306d2152412e82750c12081c0f58239858619c20f5c45108d6323c01f900b0f6a1ee47e5882d1dc210320a2c09700f631fc27585110aa2155c2018507028a329c2488be6828b32243198145193e415c3588ca2828b18cc63a81451911038606b809704160dc41bd829d1912189463a80a700b6090407087f50912124441e8c97194e40bc65781eb04631aec64f41eb8c5e05120b9c70f0a0905162148c8f20ae) (ReplayFast.packedGroup 6 0x1004213867108aa1b7c26f45ef8016062c0c88e0308de03b406a8cf904ba09cc02e8d6501121f9441045d58016193406380c9009e013402880b10baa1eac00045d580163e242ea8d1f1ac617bc0f7867505aa18146fd45d59ec217b42478d231aca0b7408a8e931b96385439b8e06891f17b41ef818300c6185c0448ff10f523f2c206848f0e9a1d3c63481dd0f210bf60058da900c6066c04487ab1ec23e2417e82ef0b7b114423a8fc31b490bf6005825d04e620846ae419b831606440cd426390423f34205408f8102023c17e879f0162002c0c1818b0322018c30b8ff101121eac3d48f611f123f2c20686a518e216f42478df704c611d4410825d01a9123e2c985ed0d7a123c7e745bd98e2164c058818300a2013c6fb8d710bda41c435e848f888e421a246c3130316064406c80d501da10461398004862711bc23a8de685fb002c0188039006e1a94131421f8ab6062c2a885490aae06446b3821f1bc1098e0c581911bee087c6b840d98316064467b821f19d9023e04780810016062c0c88da91b7a185c06c8613033700c413140d99b52078c03b80d903363fc206cc18f032200c401c802f07ce3692047c0810016062c0c8808f00c2186406c8da91b7a21b4678813d03363fc4131c039006e36946ae821f88ea067613980d4833703b4161413d80c2004c018896a81b3023c03080810162060c3528c7101b2004c018804f011235c4145866481b31a9463880610162002c0c1818b0322036423780d501da09cc68285d51ae103663528e110ab615442a485571c52224c0758f8c811f10446bc4081812e020403b808f01b2146c6bc40d9812e020403b808f01b204f40cd8033203d066e30c809700b602243d48695114a066c1428da90d0a3fc20cdc09700b6186403b80751c22355432e86ff2082399c3988dd6827b025c02d8db519ae363c5af8e48811f0204079800b0c9a025c040807500ee03643f1808f1c12363c6a786ff008e3942047c5bd01b202043f1800b0c9a025c03a8077008e023c6c18d4b0fe63862047c097010201d403b805b011e00cc04487a91f9603a435e8d871a9a1bfc71840e99a82209c6e2408f9976330437f8ce681030364040808f1c11037e1b48549017b04dc2a883710ee9023e35d8da88103037c06c809700b602f430b808100f6023c01980891fe21ea41948fcb111e04f467880e90d4a3412074c07b19d633c433e86bd01d104f604b807b0912124407486bb1a8103a630b805b0416002c304802100460da42a488271fe605fc11a819b027a38f46f58e430c9a11ac074419b841605fc0058de71c5238c4326886f0f8a38b209ec20b02fe008c00584271bee37fc326868d0e0e3f8a047c6170306319c6598cbb00021eac3d48f611f96102c2068ff3091a123c2448cd519a2109c60290751999020630b809700b6002c1bd8371053a02046028033198a32cc660887510da224c3fa8cdf19a220f43268427081a011c66a84e919cd02061b8837b053a020c04b80810c2e016c005855b0aa215242ab818d01121ea434a8fcb081a139c09e8cf119de218c76a8f8d05fe19340ac808f008e3422047c0890f521a542da808f19fa05bc67a413d8c2e025c02d80890f523f2c20684e70d2a0dc41bd829d01060204005818d028604f46de8d790c9a3b5417f804702b237142da808f1b6205bc6d0413d801615441b8882b1baa19340ce40bd812e016c6da8cd719fe00cc04487a90d2a02f46a7807b1b1e189443840bd9b6a33fc66b809701be036404181390102002c00983131c9218cc326805b0c12008401180bd04ba081410b8690817b002c32680a700660da42a480890f561ea43db8fcb017a209c2288e5101d304dc33840df81b2025c02d837b06e206347f28b7d01121eac3d48f891f9603a41f0821f04fe0a7411082a300f6085c06f8db51ada335c67f8d4f03ba08bc13180a70f2a16e4590813d0819037e1f0809700b62df404487a905fa3f2c7f28617081a066c6768cbf1a76029c06f813d028224f43c7419b812e016c04487a91f96185c20683e105fa1eac0ee819b19e233146a080a70f2a04f406f419b8bde185c005818303361af46338cb312361e6466840e99c1236a407488211ac9087e04b861b0106091c10f805b16fa036404487a91f961e9c3f887390c26066c3528cde8fe3415c00547a7812e020c123821f00f6016c5be800b01121ea47e587ab1f1200846da8d6d19ae33fc6a782ed045e0c4c4138def0bf2392472887359ed2393230dc0d916fa186c309855b0aa2020c07e8fe5012e016c0c585490aae02243d48fcb0e6a1fc43d387391acd1fc65738b53095a12a41c98b6d1e7a2d923d3c09700b62df404487ab1f12184c34282a91042392239ccced028635c239acb5905522d9a309cda919e236d46de86130e0b12447f8461b810603f45be8fe5012e016c005864d04ca186c6da8da5011217b43d58f611f9e1a4422885cb0119186e04180fd00163f94132818b0c362b9c5a98393055a2d8c0eb84a916da2d9479e8b668c37025c02d82a90d7635b44098dee81b3025c03f80d906e201e41bd829d00b6002c118861b1b1e35646bc819b1981186e04b805b0c3636f47248d710336337a30dcb7d012e016c7af82398c3e218c108828d19e103661b8809700f20dec03f829d00b6004c041800b0472))) (q (q (ReplayFast.packedGroup 6 0x2340098097001602042fe810d0026360c0188d97115618743828cee8347023400980810016082c03081a3115621344b387a90d2a218c10886251c21068e00980970bfa0436326862701a7034c3268019003602f61b48549017a1a32047c061041602243d486951f96218c3978ed71c21023600980970102023421180610c56013c026805100620064009801b001617f4047810d1a1e022440987ab0f5209747b0869520e2218c22884e11a650436030804f0062002c04487ab0f523d8434a8863021a13947e78d6b1c7a1144409825d09c10436027800b0b7217ec1088d7104fe006400d85fd06d21524326868f017a034e33880d30ce5023e030800b1a3e358c2f88b57052a1ea46fb8dfb0d2a19342f286c31bfe188c438896b19ed0236040841f0102004c04b804f011a108c0288031021a045c0d180010f561ebc7b08815011e37248298d5e811f004c04b8051009a013c04785570a9213740ee8d6309860da42a883710a920f742db83d50b5230d20eec2cd20b1068e6f58d6b1ba2057e2fd82dc827b17ec82241178aae004c315801b0016154411b8ec716d20c542848f6a821b004c04b804f009a343c0288d1f0bf634940188081001600043d58f611f1241c47e3845104ba13840098097009a1aac699408f9bce34940028dcd20763872046c0810026025c027804d00a200c46bf8d131ab217ec00087ab1ec240a47384081810202346da808f1bde00e408b8d8f02be3824086862500c2022409e89470f51043604681171b1e01840408db5011e37bc01c8083001604340448d6d0f56182421b827304123d8412482e705d234ac08a8e4c82bf023408b8d8f00c202046da808f1bde00e4005818b0322057c0098079021a33fc0448d6d0f561ea41398f610d2a0354120817f88a23b820afc3e9011a02040c7819102be35b40f0804f005d057e0408117011a363c6da8061011e37bc01c80890f563e247b08083031607a42fd810d048e0fd40f7804d1a5640a416e81191c6a374c0be8a14822f02340408db5011e37bc0c6815f07d220c4026804f1a5635b42fd82dd022e374c02f8d4f121605bc0008e350f563d842724117811a02046da808f1bde057c1f48831009e35b42fd804d022e34aa0afc08f1bde00e4005818b03223824031815f1ada09cc02780d508a211bc0448e210f563d847e780eb0b72102467f415f80c6023c6f7810d009a34ac2fd8063022f00e404482dd0f56374c7b081152052393439b8e34821b023c6f780bb8bf600e40c581910153022440987ab04ba3d8484780d4811f002c0c7818b03220f9c303805108ea100406a825d04e635b401b808f1b1e078c418802f1c12016c03b807b011233fc6a787ab0f523e247e58fc70286209c2fc8e491ca205fc39a408f806e020c03080890f561ea47c486951f8e16e42fc88710422393467f827f09a603b43da8442811b0204041800b0316064404783e9015202340188039006e00d44188313043e035420a8410811b02a404780810016043405d815f022e02ec005831307d220c44b48051009a013c67b8d1f1ac6017404487ab052a3e240468dfa82bf0204047810d07d2057c41880511b4a1a946fb415f8102023c054810d02be105471486a51b59057e6d28d7f03ba01840448da5109a0b2205dc00b062602c40c1818b0322004c02d807f00f2035405d8273082a358c0448c6d1afe0a2c67b410d8152023c040800b06f6062c1b8819102be0434009805b00f20a7405d846f0462035412e82730112204c6ae8909059102ee6d680bb1b0d04360af80a9011e0204005810d022f068c6c38061022d068e1bd8371046203b414e41178c32045a05dc0bb19f5045e005837b06e208c44b5829c821b057c054808f07d2020408b8d791b5a0184169804d1a2e04340d142d3801611bc0c7818b032200bc06a81e104ba204c6ae411783ba213408b805d01120b263d48695114a146a0eec0d7022f1a9408b415f8102023c1f48831009e013403f80a90016057c68b8d0f1a4a1a942378d330c9a25a4674805d10260974177415f811e0fa44188081009e02a400580010f563d847c4861b022a3a4c0af864d03ba001471688210c0a097433a41dd801610746b58e41011b2084302825d0119057e0af8dad034710746d8415f8d4a22dc20e8e28822f156c2a885490aae3e340768e2881531af4040808f05fa11540098051009e01340c1818b031a31ac6ae8da513ba345c0ee83df05ba36840758cf100ba022408687ab1b623d847c4817d1f860fd40f7815f08a6115c25e82d30592046408b8d4114261e5405481a288ab020417e8455011e0fa4418848d00161eac7b086bd0b79115604783e910620bf4040818b0322035412e845510421fa4194848d8112018402e80eb19dd115600581910316035413986bd1ab90bf6040800b0d7a066a10fcd631a3e182421b827304120b9c124408f8102002c047864d05fa123c0188039006e00d410f86bd0106002c0c581910626123406a8273000a358c68786070802109c26c84551ae625947ec87c4891f1af42ea80b10016062c0c885ef00c602243d58f611f12186c06a861304ba09cc410848f0919186e2288fc30625184e03180890f521a543d58f891ec2002c32680b10106062c2a485570322035412e82731042123c00289651ac6078c31983e70c0e) (ReplayFast.packedGroup 6 0x25c011802100b602243d587a91ec21a5402e80771b06218c708864d0c4e1a3434880df04fe19c40bf821080bb154400085490ab6155c0058081011a000c2148de1000a333c069808f012e016c04487ab1f120bb46b387af102a1ea434a85fd014e384411c8d830c5a08cc28684f5058e0bfc19d83331b950016005818b032211bc07680d519f209cc02e80bb1ac9000e069800100061afc7014003800603ac1f4808d10620014030805d19dd00161b883e9011a20c41bd829d01a606440c78069005e07840d28003010210643158691000901a60018081001610641f4808d1062034c1bd837100b601f403c829d006e001421b823d00d200e404487a90d2a1afc39740699a9235fc6fb8dc90c3e410201bc62b20ad001600286ab1bce1cbc01c8f5e800b062c0c88d711bee00dc0544003811a034c00080970006016c0118e0319a220c403e80790066361c6a6813b19f608346e64003812e020c13380970002034c040800b01d21aac708400181a60234040818f031601a4019803500062df465b831d199200043d78815000a04d41639058800b02040018069006630142168cd500021ebc7c1800b011a023c66884bb0a39000e0058081011a01a404780370072000c06985fd017a00146b183e708ea03ac06c889309121ef46ac8d7103c618b4326868d01be19c205ec00b01020234034803901a6062c0c882730202035423a83131afe224c0758cf6811f00dc01c818b032210a46028d6308de0672034c063011a0204005818b032201a405e808f085211bc07680d504ba09cc04487a91f961ce44098cf7028637da047c0bd00d2018c20180d3011a0204005808f020203ac04487a91f961ce4086811b04a2050c714410d80c602243d58f610016062c0c88ff10482187412e80d508a211d48388df6820308cc21b408f81d604f42018ff1023609440478d86817b01a400580810bfa193405e8671019e19ca05ec0810c4e002c326806900c6034c04685fd06f6062c1b88191017a03c404487ab1ec21a44075829d1fc6040406a833508a211bc08690711f9e33b400285b9081104361f386bf1bcd0406005806904ba09cc07c83e701a6020408086bf0009040603180890f563e24201800b1f8e204c2dc8de71dba3fc2078c0231fd902f6313864d0bc2178c05e40df8c9a037a034c097001602040468069014e01d403b80210bfa189c011864d0bca018c04487a91f961a54348868d04fe0a6c69e88270e0e3672053c6270c9a0dec1b88fc5012e00842fe8627004619342f283770aae029c36586dd0db214347f28672814f00842fe862700464192034c06301121ebc40a87a91f961a543d5809707c2034c046800b010217f42ad837b0aa20dc42a4855700d20a8c086862d00f603c42dc85c50c3a337c7c68d55045e029c39c8795046614340808229058e0cc420b40f180c602243d48fcb0ab615442a485571fe210340788f8d1aaa12242758e29086638f2078c487092233ec675843309d633f2034c06301121ea47e58695012e01dc03a80f1027a1034034848710c6361c69e843309d6362a034c06301121ea47e5809700ee04f420680750d2a1eac20183e10ab6062c2a48d970cba337c6aa81df1daa01a42168433027e375c23c8e550f2a05f411e831e827b18743128d96821b100c287884d053503c67c58ff10c3a365a074c021004617f432686270bca1a342a883710ddd034e0868dad011a034c6d48081027a10b46d2803901e218a407481f681e3020409e872d010204f42168da5007204340698da91b8a18840788dbd05863fc2078c0d31b52018c005813d021a36b4040842d1b4a00e407480f11b8a18843268ff109121a4414c8cf081e33714310818f031a35e437f8d4101e2139c294840d02aa20fc17f87f71da903a66e2862100c602247f887a909123f2c678807501d104f60868dad0016034c6d48063010217f404183690a9236c421e83e7027a025c662802100663f5c04485b51b7a1eb46e2864d0c4e214c09b85a90ce2114425284890d220394678413d801602340698da900c602040c58191033611d406a825d04e6357404485b50f5637147c48fc70bf21c9c6e0410d81a602042148da5086636c401c8da900c607b2069c0d300f233c41b883e9011a20c41bd829d1af20184040862b001604f4662905d021904f6069837107d20234418837b00f20a746bc8061010218ac005819b01161ea434a8239021b415c6de40d387d202344188d7900c20204005818f0316064404b802f033610640f08da51aba02a62fd80a8811b004c04b804d011a345c0278d5d00a23694040800b021a36a4069815f1b4240ec2118db081a702340868da90026025c0188081001635e40698dbd20be03ac67840d38c56004c0698096821b004c04b804d011a345c0278d5d00a23694018800b010217f4031813d1b42057c0868d791b7a22ac4368cf082bf08dc3dd8496811b004c04b804f009a0144018808106f60dc404681a30c5a077411882a3045608dc0af806305160a54164808b027a1ea47e58738859337dc8168cf6852b004c04b804d006234cc8168ce88517375c8168cf4827b3f7409e415f9bc2348c6b2815f1b9509063d587a91f123f2c20585b90c3a3f1c6b842318026087e075809683bb02040d1862d0026025c00580d38bfa193406941a38346)) (q (ReplayFast.packedGroup 6 0x228e3c48bee913309d432688958c1219c239ac38f0e6a1e3a448c6690cda098a22ac3cf0ea606347a584551ec520b6387882c910f1e2458e4877865e0f5a22ac66908a91f4e15987d290eb0f1440347218e421d8a438c2c1064500de324852f006d0b66159832f05b121be3e6878e90db0cbc60d40d9874e0362429cf470f1d21360f081e3048920ee19f83dc87e315fc1f848318d9a1d8a39ac1190e6920b629090248f7f0f843df48278a660602410c7f1017920563c18c4e8fe3160c3f847ad848a1eb412448138b2a31823a7c6e50e9d20261e0880786a60f723fec39d0ec91fc633586e30ec1125e1e484968fd3160c3b387650cce19ac7f747e78c5617923f2c36506491ec637287b08fc71b943b044178f0630220afca55082e057a3dfc06d116207b23dec64904911ede3db811a8f770efc38888a28f733b345df47b786ea04f23dac2bf02791ec629987448f5f1e0c58f47ad80923c523d3c22105391e7e15f83808f33180c10346e98dd21b6c13347958dd21d123c7c38f0ada04640ca425d876e09723a7c5330e7d1d3602b901c8e7305042ca830d0f6206a216cc3d71e860b6239acf5505b51cbe37485e48e4309ec13b804f20091c561f683e709b50136027804d05e5099e34482668e0b18cc3464315862a1d8a378c599077a06a2377c3bd0f711b7e656875b19491b3e1fb8f708d8707940f1829e8d1f182433946658cca01ec14e466f87323dda332c2a3053a197631990388c470e8c46146219e96161c0c5893708aa1934736461b8b061d9c33384548c2712e42ae45fb879239822f8c2f30c1a0bda2f7c24f0b99178e2b7865f0eb90d863ef8360862b0bd4304831484df105c13745e184160c8a2ebc5211e7517562be84768b9b1a1416e45c58aaa151c26e426d8fa21ff413645bd8b463d0209ac595026916e60a5889088ab1d440d88e6d0b4618bc22a455b8802428402882748aaf175c2ee868c8a3b006c016812e8a370e7c378866d0ec5143e1cb8806863f12dc38486dd063d14363408c2e89eb14ac2854347868e0f72279c2b9064113961ba827489ab01bc0ad44d38f620c3a171c3cd05c512f638881b084470ae420f8e7d0eaa088a252c7e70dad125e3918778891f04e40d4448d87120e1c57b4223857239f41e38757044511c6376812705f109e60f8827888a714e422942e38d161a24171446f8e2205743b244578dce068a0fcc6eb03f20be222acf41026d114e32487448893079c177442582720c92211c75704ae0e0220fc39f03fe1bac17a441983fe1bac17c42bb831e0aec44244178ffa1f42208c0d7017510260908129005d0dde326827686a3172c2e6433586ea0d9c1bd82d286672b5c0a08a4286630dd41b382f4863f0af4365431585ea0bdc029820486270af436e850285fb15bc2b98b1485df0aec01742ed8dd61cf2171c39f110a3d2c15e85e484a315f41fb825109b50b7676683bb1cc5098e390826285930a7c16482a285a73d2c7dd838085870ebc16142c980ee40e2161c3ad17a50a6e0a081a6852b0e047a582570bc90a2e79c83d6844f01442004073888a10ec0398f6c80e301c411340478362011c73642738b460f3c3bc42678d161792131c71b0bc909760a08595035109462a984768483049c1f9423f83f2092a111c5e5046e088c19142398d9e221a11bc70b0e2a1792118c25304ed08be1c98f3c81170184045422b8bd61e4a114c0630815084e24e8f28841b01848464189808640a2081c189020507de1c9815e821b14cc086410187460402070c39701c107b6036829a822b010c08a416380de058a0f5c06b104d02a630480a880d3182c03441dd87d220c20d2c0572025068e2c38f18833b08fc171419b80ae3b4a0bfc3c51f6639dc3ba417d879a1a2c10c8f4c82bf15c47bc413f8ae222547bc413d842a400209dc59d07921dd209acfb10351046e1e38448822f111c2b4853e821b15042a586ed0f7d0406373876281d30a7c15180ab09e503862b9819681bf1c3c39f40d98cde1d9a069c5970eea1dc41d5867d09e206aa05ec70d20c502ee1e78ede8153013c1398208814f119c238855c811f1814032408d807217b480d408180c22292034c0551f6d0106318868c806f0fdc22240118602084a005c46b0ce100060008425011a324c047800b06e201a41bd8011053a32240408c97006e3c92008c0410002109464d808f0022002c0468c930832323c1f48831020201346418c7b2076045c646408d884a00040408c9700d231dc0208c9b19120044005818f0aa2155c0c8818d080612244498c8503c6029c64783e700a200bc03d8c7f0a0e13ac5a38b8d0436085c0468bd0814f100c1f7843c811f00042128081192e327c35e8c8881031094040408d84fe0a1c1418ca703d63212034c001084a01a202dc3510485010602d804100e6016202ec0cf0ce1016e00080410846327c644841d01c10106212805d000200446448c930102325c020805b1909020600080f90021016e44980eb18ed010664f8c930c2e078c005818f0316064421f8c9707ce181c0288475005e100406a805b00ee135412e827318ee31ec64184890082098a034c0eb002101760008439191210e421986bf192d001607a82428007063c0c88933126a00ba000c0810006107c0058081011a000c04784290002034c2fe8de1000a) (ReplayFast.packedGroup 6 0x369a26cc5ed206d03fe24d8b9f01fe05be35d816e8923124435e8c6e892336bc702863109031a9471540ff8bd638bc20a8e168103015c04086bb01fd08365de8b9e81ff18640308da70bda176c31f40ab8bda1d543a882e90c1a1bd425d83f51ea22e7a040c057191208f463580ff010218c4045c6a11b7d02060558c6b010209fc6d587c51b861cac045416f8c1e1d543a882e90dea13642408d18815731ac30c806110e60bfc4458fcb041a36fc318862f1b56371c45387f320c235146d9816f015633cc24484271b5d0836106816599e6223c1948061011200cc0758cc681ff018402b886301fe059435e8e2a855f183c3ab875105d207c472d8ce508ea19e20b2c16500ad03fe02b882b00c2218c07f888f0652424c0768165810209fc3a9869281db341c0768ce081ff01844318c6b0c1e0f9c02b8c89047a1d5c2ac837f0a9e151c0f080ff0c5e1b1c70987c50e56399207fcc6b02ca18c407f416598d6105431d40ff98d6020413f808b8ea61a4c31d40759b2201846db8e4b10c61fd4194909319b2013c41e861f03c20f9c21384151c6e382c76884911fe634046a882af00ea00cc01a8cd91dee34b202bcc89047a364402b8d51047a028c65080611b6e1d5c3aa81e1011637c401c80890f561ea47b0869510c6392c07f8e0b07d218c42f285e70c12183481b8fcf1c8e393c26084591c6e107471140ff8dfe03fc72987311c6d022e6db8c6b191a382c37f88931ca5015e6448343069a0d5411e8d91014632846db80571be200e40b2808b07d2028c65080610eae1d540f087ab0f523d8434a88631c9618c42f28c6d0bce07ec6969037020a408a0b2cca11be200e46c88db71c161894157816513e634020b2c625007201843a9807501161eac3d48f610d2a3f2c1088b8d04fe139c81581651ca634b483081151c6e1cdc72742af9b2201846db82af1c95015e6db8c6b00ae224e31786a91c95015e6c88c8d1c1631ac0308db71ca618ec02b8cd9006616d471b84271c46424c44987a91a0202ae7e58b8d09ce0c4202bcc8d1c1631ac308805707ce078407c80611b6e1d4c71188931a0201d4055802f020a34b401a80890f521a5480b8210991b31ac3188e4b1b6e10543558e229913028c3de47e78eae1d541f487e6990b406411a4c838952110a63fc7530aad31ee3ab8c778ea60102638c7570ea631c263acd8900da3812638c6310d2d31be3518dab0c6236fa636c7570eaa078463585e51be2183408a8e4e98d71d5c3aa81e107ce183c2f24c6787d21d5c3aa81e118ce179430886311f7e1a946fc4c698d4a395a633c6090c1a301430c8c4f8d623652602c6b11e7e396a5f3cbd10d4a341a5e8cfcb0d2a20ac6cc81431b092ef62f685eb1bf9212642487d503ed2ee61a48f76974b189c3198246973f186431f41a787620e1415983d7034e208a2f7c0dd0bdd0b8e3a982e291870e8c2bc88c297370f143ba4423873e22142118690907320e427e4b8d8c4a3fa25bec27f03d9214e42983d68aa7154c2a284da96e315f426d4b6f8f022e62427c84f0b552d7e1cc8b5f07b9143e2878fdb035120861d981b10cce20825a9c3cd0ee525de320843a8e2b199c83745cd81ba1732361c38f0329114e1aa845286f70e245a94369874e25da14dc3b70535051e1a0814685fb159417e413f86f6000432c836904f5021e01a808681d31b0c074412b872604fa084c6ed0e2a04ac7da810907e52d4e1c98b5288e30d3c2384b6b83ee2ea25b4c60b08012d9e31c85e496c730dc2898c3c844f11d41134b5f86da0d8c17a4b2783c22c9a5adc5870ed12d6629c844296af0dd415c82c896a70e5c5da4b478712065a593c1e504ed2c8e2b1856118412c8632c8000962f2abc2898ab09627159c2b18561162510261d0844905ee0bd40f0840894ab078452a4af5819200ba170c60905c12b9e2b285670ac62c5a14ac39f05292b3e609825d187929560f182428ef30f243bc42278c0e089a38dc3c90e3621c24eec7d7035113ce1ba836705f501de03a807709e5260e5ee825d179d0bbe7a582ef070113de2c584f6926b0d1404f8643130522763c787e39fb609720d3c3bb030e069a397c6db0e5d186e1e7861a876715fc3f1426d8172198c13681f6858b0ecc1d88b5082bf02e4331815e836b063416281b48d07068c44e89368513181433a41a79e6e203c00381a705120c2a1dcc6830b32061c15983b90e960aa448d824f11661f64400876f126a0a424e8c2b31235052e0a58221064d26162fe86050e79260e10e824886670ccc552497f8bfa3d3a13ec343042a09f408d497d8c1a1bd24bdc789178d0b16162838092f31e245a7486d90da301a0fcc34d03f118861e7818b0ea60ea4310431b879e12f4152815a858b0c6c16249778cda1b8c3b146c9859e0b3474f461b831a1d4c7a5861a858b042c36482c492d70acc39cc3b70e7125a60c2818715c91ed62bf84da828f051c3da49678d9a1cd20abc71702ad25961ce883b877e20ea4afc2b30e69251e1ce83f08bc31784193493d865e306249ac309035124ce5e6832f17a524c638484b70a091b1e31a86c69237093c1c6879692170e443ae45e182d61d0a165c7fb0f2e0b2c135428f8fb21f743cb88030562178414749098f1e316a45bc3a71ea50a2e197828a91630e9c1c048ab8f122dfa452c3430645))))) (q (q (q (ReplayFast.packedGroup 6 0x393c3948e52806b03dc02f85ed006a2ef202fc0f70e8e4024446888b111e3d847e58329040208ac6398dfd01e2185c01c903700be02741148fcf0962164c223856909f508ae07b801d05e208ac69084350e063242115c729129610d4658420f81ee00a41078e530d76371a107c731005238dc100c6bb1b6507b65c18b7f0efa2e0207bc02901ee38dc0cec01d0ea21d4c29c906681ef03dc0ce86bb1b7d06763ab87530d261a3413f8633033a222c35d90090bda369a0cec69503da1aec6bd40f78d4203da0c4c05320f1042611d874281ef00a407b85cb0eae1d4434d89611c8d03de00e87570eaa1d4c0f080f70bca1db44ae40f78c121a6c01486a11c8d03c621a8cac80531d5c3a9860301ee10cc25482010c821a340148e3b0d3638fa014c1e10eaa1d5c30185e5005203c42a3801d00361e6408487530d1a018c0c4820f045618741f08751033a1a0433f840b13de279445c88370da208e2115c7511bf2395c26089d70cbe27e2107c20f1cd21c9c732420f841e1c9c34d8e5a841f1a6c00741898806153c3a985550dee13a42828189140a1a044f44189803a37e471f8e571cd200e42f99061106e3d848138189041b39941788d34833b00743a8875313c228444fe865f1bea38ec26184c11a620bc472d40f78c0603dc08ac4a9040103de07b8115194903de0ce837d06d603da08acc910be608346568c910c061d5c3aa85470ea215540f08115196218a439685e509b6327436f84c113f104566568c910d82045463e831d041d084632085e4841f1bdc219873e822b32b408a84c9105e225c36f86d4841b324400e82f10e6631f464e8727196213a417242018eae1d4433841df803a15642a38479086e11da07bc0f704f506be0ef87be82df00741be836b0402081c304827a8103323402bc1e10c061f9a00ec057010200746d582331c161d5c3a986a50e0a384a02fc05f212d02060f0801d020a182431c8233010236dc6dd808d8eae1d4c34c868d1b7d020600e8233010202340f081050c1218340b78639035e388c3588e2683d73d4408a41af8eae1d4c20e81af0d621a943468e56835f00e47278e37102e409a0b7c16f00ae007411981e11bca37c46d381050c121ac46fa416f80ae007411987570eaa07841f3860f1fc604147098e0b0d4a36aa046c057003a08cc0f0808d0c1a041407fc1671c150236040801d0466028c0f080ff011a18e40828c6b0bce05bc3578df11aa200e422c805f0f8d05be03f86390632126c222408d81fe1964046808100ae00741198e0b035e36aa07fc0ff011a02040b786091b7606be3e48c0482df03fc02b801d03c204140b3c6bd1b5504163ab875507d22d9a07fc057003a08cc3ab875503c2382c72383e90c7218242f2408d803a08cc04680570eae15641bf854f0a8e078407f86bd0c2a36ac6e38dbb07d2182436340ff80ae007411987551b6e382c72386ab07d218240328e4a811b1adc3578db68103015c00e823301461d5c3aa81e11942322c64a83e90c7202042f24057803a08cc051805719421aec64540818c121ac46524057852e015c00e8233010231ac31b8e530eae1d541f3860f1fc6392c10e82190c2202740a181eb09ce34040d78d5081030074119805700c637c401c80890f523f2c0408e4b0c3a050c2058d01090e03cc71140818eae1d4c3824057803a1d5c3aa861700ae0f9c3078fe30f92002e3ab87510bd2018404086a51c56002c72b40818eae1d446dd800b1b5d018635e86a31b7d015e04687ed1bfa183400e8da70eaa1d4c3588df50d4a37e42ab8064806b37b43948e00803b007402b80a3190e00d46c08c891af601840468d8480c302046c687371b361cc46cf822b111a223c7b0832909b212ec030408187d21d5c2ac837f0a9e151c0f080811b3e1b1c3048c4e810317b401c87550ea218543c98835111a34547b082e709b2409c25d897d1b35018601c904b022a363468a805305ce05e4099810502ce34fa01ac01d1af6015c01a8d8518d618c40404035814600746448d7b00ae08f420180610886007402b8d7b0146321c0308d8d080631ac07f8033006a330c68a846d00d2366c3e2888b1f9641846cf862f01e62f9a07fc01d00ae35ec0518c8700c2363463585b51b3e18bc040c6a51b31018635e84271b11007603080a300ae02044458695191605bc64a806d10c632a40f6827f041a18bc65887f3190218644158c7901fe0bfc7e5801d171908363ab87530d2d05be03080a300ae020444586950c321d5c3aa81e107d205bc64e820d0c6231c463585e504fe324430682111f0a1304656420d80c2028c6548c8b0d4a015a0b7c0610146322464580570102222c34a882b18f20d5430c80ff05fe1cc465887f31902140418840ff841e3b5413f8285192a31c465440a98eae1d4435e86b11932002c652408180c2028c0408c910c1e322c02b86190eae1d442f48ca50d7a19c42358c988103180402b406180ae322404087ef1ec201842ed805700c22ef402b80810d2a222c80480fe80c3015c07f80810d2a222c3fa8329191205bc03087c51b850186644805701021fd41948695111603fc0b7806121261ac43e28ce5055e02a472d40ff81021a5444587f506521fbc7b08057191203fc106849118d5187e35e8dc281ff03fc106c20d0bb71d543a882e90c1a1bd425d84d90d76) (q (ReplayFast.packedGroup 6 0x336408285e51b6e116c6c886311c960a7c1428b64803f007c0148df101de340407a8db7123a3362014c6af0035007e00d86af1941006e00d801f001200a47058641001200d43ab87531b561a7c3468e128053015c00d8c7b1c96007c01a869f1b6d006e004803f0036379463d8df8803700fc00f801b001200a43ab875301f60104654402981f6325200dc63d003e00d4004801d0106010c00d80291c2e11043a887530eb62e6425687310a4e03c470d8b93067e1bec5bc401b810618f400d84408087007c20e803f003e00d402186110d620232021c03500863d8444685e8808700d435883e90eae1d540f08dbf1b6618c482585e50c1a370a01fc01f0d3200d2014c01d0eaa1d4430682f1005100d600480351c1e182408a4035803a1d5c3aa81e107d2015c01a8df11c8e10dc3048cd9020a17946db803f1b2218443188e4b050a21ec2108ca0806b1d5c3a98041006a37e43528da6806b078401a808b18d218240828c66806b015c1f4801d0eae15641bf854f0a8e078401a8dbb086e182466381050d8e00fc6bd841d0e7602ac3a14035911a3d8400e86a51cae10dc670803f083a38fc74990270419007e3ab875103be007c0048e0500ae00d471140298e6e03da008c75706fa0dcc3a9868d0d2618cc14e4009805200240ef87570ea2004444a8df4802300240088df100521abc6f440118c0600a40048de90eae1d540f0869d1bf2189c63f85e4801300a40ef801d0eae1d540f08011009e180c004845902ed00260278603002217cc0048043022200a40ef801d03c201ac04e84bb0b8a0fd441987b3206610e464c409d8eaa1d4437a87330e4e0b1c70f8e3309860272035c1110eae1d542a387510aaa138c71784c902ee197c5c8404f80220024088802903be00742a387510aaa013c30684e300d61abc71784c91722197c5c2406b9c46393c22c84c91709013e00885f30012010c01481df07c200743ab87550ea21d4c0f0804f1c4611645c48949128a2e2c7e7865b0bca20a434e86110d2a392c3c88fe30c5e364472986f91da9013e00886af002200a401ac6b11b5d004601481df0eae1d44008801f912a389a008c009022200a40ef8403003a1d5c3aa81e10022171400f860d006a130c4a68200806b1d5c3a886711c75007e00481110022171401481df080610f421d817900d50046004802903be14bc01a80bf009e007c2fb84c902f2391c035801082f31d5c3a88894809f044400e836b0a8e02c422d819f170a2bb426481191c9e2dcc529834f009d02fe00480351ff608d40f5801e806b1cdc00dc01d06d60dcc3a887530069002600e801b05e215542a380090a5e136a00fc01d1cb610dc6724011803a004421b8ca500c600e48344009803600a400480bf1932018c01c801f190a388a00fc31d003a007a0bbc949042102fe004801b005236bc01480bf003a0bc4029837d06d605dc7118f6501ea09ea0bbce271c5e17dc30b8c05111a3d840bb80f519a505de01f845c817f00743048189003d00d61ee853501e1007e1b5854f06e6151c3a8875307ba08940784009803a006c178802903be1d5c3a8803508b2116c0048603003e19c4035c603003a1d5c3aa81e11cb636ec03585e50c5a189c6ca88891cad01ae4a68439098238ea00fc053003a3d9430182f10eae1d540f08011086e396c6528063007202243d58f61209638ec82d8e570c4e179401680cb1209004630187570ea219c466e400988b2116c0bc801d05e2014c0148403087610fc0bb8207017e3ef407a8ccb19ca336465e85f700d6004435180091986007c670400999b232d42448008817f116c00e82f100a602fc2e78205039a032c4aa80ef19b232d424e80670011081e029801d040e182407a8cdc82f30074014840303120b9c304848319ba10ec0bc80cb026100d601a802903be1d4c00e8b8b0ea22e2429a877d170d02fe1be85590126102405f80ef015d013e6ed801d12921d5c3aa837306f2078430185e50c5a18a41918d9b1cd60c0c5bb4035803a00a40ef894908061d5c3aa81e10876180c108401b8052077c201801d1a4e013c01a801b170a083c694843d098208ec69b420f803a1d445c487530e6e34dc3698b730a6a0d2407840358052349c0ef85470aaa138c2e2860d0e6600d4696404f803a116422d8d31086e32e201ac7570ea21abc3388d30803700a40ef8d27041e00d4694801b0e661ae4696401b8052349c201801d0eae1d541b5837903c20bdc103801b0092013c2f28c7d087e32e47eb86271a69083e00e836b0a8e1d441bc85550c1218342f88d311a6e138c22c8b8517121b4c5b940358052100c00e81e10a2200d4301843a806b144420187570eaa153c2aa80350a0a34e4274894f040325dc2f24035840213ac01a8d0d0c4a35a468a42018a22171420187570eaa153c2aa82010a0e35a468a820f171a34b441e888f0c01083e3ab87550c5217944a68727098234da100c94f0bca18a421d40358eaa1d4c27384eb1a1a35a468a806d006a102c2df883d05fe223c39286010c5234b201acd270eae1d4c2438d350c5e1a32014c0350a2200a420181ed81f6110207bc2e90b8a1bd204ec4e910d23fe201ac029041e00d404e86cd0e89027629a820f013903c673a81ec813b00741b583730ea21d4c73a83dd03d9017e7ae85aa806b03dc01480351c6e) (ReplayFast.packedGroup 6 0xce58b8ab2805b007c30480648047005c806401f803e00cc0168022809f05b43a1402380c6007c0278032803f007c29b802280832164422401f817e07ac02080230b6216b418b801e808301040f5c1eb0f0623fa0f5c06311b1077e065827480c7075c019802d03ae00cc0e88062833b0e744034179878a1dca0bbc3490dce2d7a0b8c133033d02fe2ab80410a6a02fa0b7c5910b55057e1c9815e828b198c11740bf804600cc0168556808300cc016c02d00821e3446c405786863baa021c45703b101061e2804107ba0e74016878711f101060a2802d83a200b201ac84f0f1d00b629c802d00ae00d43c689b6806b00d40b78539005a071c3c68911008202fc31189231312227408c899d0e220d142fd873f0d9a010a016c539005a1e340e889c882df1e344dd40358a5600d205fc18d017d059e33e849282cb0f3c152414586a6231a0a1c7a3110216aa093cecd0fae16aa08bc3c9067e1c443f2883a822b0e641e280fe82130e6407fc34907b903ee766844701ba127427840f79a860d82078c4d7033d03b63768533048102fe3a985bc81571e3c29184ce8153093c06e82dc814b127c232409d83523f6c3c7408d878a0a92045c585019a067a044c649088100ce01988f2810f161c07c80838752067a040c5830c4500ce29c803280eb1b9c035c3a305ed00ce0198954808b0d340f882f88087008c4e185610b12010c28984b11366133c2508818805b008c3c481d1005901062af85410046270c02089c90b0626bc2518045009e010c2fd858b133a16ac43e8f3704ba248c0de88d8808b008c4e18041139215fc4db851300850106011802d8f0e270a011c08100460fac1f383ed005a1d442bc804500ae230c035801f0aba16242cd804103ae07340e9864906b203d47b388ff11c6020c03a87831375020e3c1892280eb1d2c48188e9127612c40c3878f0faa045c46e4041804600b42bc804100d7154444d85b6808b15e43a883eb07da01aa020c751008100b604387530046020c0e981d7010e16742db85770aea0fa401683e7087a028c2fd803509aa256404380890a3a17742e7867100ea01143c489b2808b0fa41f3865f093e3c5c78d8f131d5201147604089831615ec00f4087810e28443c481d7139d021e3bd878303ae2722041c89b008102061f483e70406110203ac789135d01b62bc8eda80d706342cf855c80c71e0447f404f8f1a013a02bc6e500ad01861cd8f7680af0f9c1f687b4809f1e044e7404393761e044e780358b4200d2020c3eb07da16cc2d7855c807f0e6c43a403987322ee201ac3e907da05ca019c3e907ce192405284408053211c230401f8ea616747a0401d8c9a1944151401b8b96174c33a4011844e01a40cf400b8af21ff2004c1e10eaa1d5c00e800907ce183c3a68c6b058e00440ce800b1c3e007c6e78daf0036388c0148fe3090100a61f387570ab20dfc2a785471b1200a420d86c71932145471940299b1238143e086a51c6618bc715401f833a00440058e1f003a00243a682c718d6183c17481891c5e349c2628daf0036388c2f584810c6218cc3178e0518ea007c719401b80121904635400b803a00240d2837d06d6002c850846d0289002e00e80090e9a1bb40ce801d0012183c2a385550016062426f801a80170024005801b89524282005c00918d6006c31b862f085210ac00580751941002e004842b18d6006c31b862f082a00743a6836b06f20bdc09386110c1e00a4005888b0d2a00cc6c28e13120e36aa019c88b1f960df41b9829f006636fc6bd814302c900ce0048c6b0c22222c7e580630816223c194801d17a200cc84980ec80671d4c7d2402999161a94654401b801210a400e874d033a3e62008c0110012183c1f387570eaa006c7f18060803700440308009003610bc00880290d7a36ca014c0090c1e006c2178c6b0c5e004431e801d005200d401982f103121d02014c0090036106c2178c6b0c5e004431e801d0e9a0b1c0848028806b002400d842f002218f426281090c3d00ce35e8d188053187c2f586bd1b5635ec6e3806d003f1b048178ff70dad004600d80090862007c0778010803f00a46db401b80360024635801f0102382c6d586270d56384a00fc01b02ce0024635863100c1006e3ab800907ce1d54307801f1fc631ac316801b00c200a63558e4a803f0024635860f003e322c05486ab1942189c654401f803e0024635801d006a1af435580391c96395c6cc8629086e00a473480330b6a10b471f4039801231ac308801d0ea6189c7238d91086e3364019901710f500d6031801f001231ac00e87531b7635ec21b8cc7006600d46db806101121ea434a8b7d0d2500d631386a71b7d00a6663888919c1007e0048c6b0d5e1adc34e8db70c4e36fa00dcdbf0d4636da004c009007200740b882ff00fe18e402b801f0106006c24d837306f200a47b684450a0213fc294851f1aa20c940438d2d00a60b9c7bd816e805300a401a4039806a002402b801f00361abc6f88d91007217cc22c822d1f9d00d6020800900ae391c00d86bd1b7500260048034803f002400f8057006b36ac00d849b03be1adc0bc8e0e803f007c00d800901fd007e00f8035007e01043ab8c771cad010600d849b03be05e201fc6a3003500d600f83e90036126c0ef801d0eae0df43aa837303c2391c6f884370c12))) (q (q (ReplayFast.packedGroup 6 0xe940ef405d8bbe17440f281e104ea017459342a7859e000a146c3b105160972143c6f706f10896197812a83ab1e343c089ca83070d6c095412f918604b207fc3890ae2065204bc789012d035625880aa812f074c47a40838b3a089202dc2a707ad009e14682871dc90066184800306aa2354184834d025a0d543c688ee80131e0c50540078b0e020a001c1d1000e0d2400c800306c60efc00440198006001c1df83c513560b1c1b1834907d226a43be89a503aa073c0974007800e000c1e2812d0ef61e1c505400780060f0c0038919003222fa003c003078a001c013801912b5009e00183c5077e26ac1b183d90013072c00440078006001c0e883c11195006604f805a800f009c3e6874b030e000c1df83ab012e00640e88006803325c44e88994800f251c0e5874b030e000c1d58019000e27444c64007800e233a04bc9a9130e251c4d1878f03962432013c003077e1f64766899f00060eac0e888cf11ea23244a388e50396001e1598187071a1d2c12780070f961e3c0e888ba8033074446440038006009c1a98019025a1d443a9895700b3256c3be8950804f000c1b583dc8033000c1b580fe800700640f2802103ce009c001839d07ce0e0400080970cb21d9c06a40038306000c0f2802103ce0f6c02c838083070c24180400380060f6c52a8300800700640f2802103ce0e041ee8097065202c40c1818b031a00640108353067e0d2448c890112ae24bc001893f12720e4c3a480e1049e0eec3e943098c922132180c1d11189016e0f181e100b50b3e0f281e707362c9c5908380834f027c52a41998df61ce20abc6cf03323ee2096c1d303ae04b447a878911a904b629a81cd02ae006401581d3025a0b3c0d3830111ca0c242bc8021023217640eb878f11aa1f2c1d88f37115e12b42db806d0b12166c47d81a9035623ac7b688df09d613b4751848b0edd0c2608c85790bb200840eb878f11aa1f2c1d88f37095a16dc75385890b3606ac46f8f6d09123a92180c1d31175069e2bc81a6859f074c16741a78dca137c0d38f34859f070c45f4281894e16da0e2c1390de1069e2bc85df0ba21d8442e84ab0ce905b637285d682af074c4674009825e233c0ab816d11aa00247a587530ea223ec3bf88f4801305b446a83ad11760e3c0c282b3001200ac00c812f025a078c01081c511f60f3c1e68155117e232c16788e507e223d43a482d511d6050412e81a70fb21e5c1408eb885ab168441642cf83c6046444e8e951d1623ac184870f1d4107160b688d511760acc00481c511960f2c3bf88f507e2239439a86cd10a207620e2c76b02da09fc1e8816d11aa1e140e188ee82db22ec004802b003204bc09681e307ba0f041e288cb11f605b447a894711ca046474a88c514aa3a6c07782831cf505b63be81d711dd00260158019025e04b40ab8021059e055416a83c31e960c040e2800906e2231418183ed02d907163a88753038a0b52180c7510ea60b540158019025a0c040e2c997132a07143be89908603078c68a83031a7200241f688c485ab233c19788d4859f04bc16a88cf0056006409681e303c223141808e891d0e0c0c1678e8f07da3a32180c8c503c6078418083051d223a6416783ed1d2d0dc60f181e503ce078419782cd11aa356c1e1838085ab04bc0f181e105aa0c0418288cf05a20b344628ec907da3b2a16ac12f03c6078416a8eb1059a233a16ac1e105aa0b4416688c51d6a0fb475b42d5825e233a0abc0190056062c097812d118a0dc4467802b004206340ab815503c607841f58d7d1abe351c68d830905aa37746ec83ed8e4e21321f5c1e303c20fac1668d3b060235621f5cd130602342a1b8c8d102af0dc40c681e3004200ac0f38156825f006401581e703c20bd417986ed025d0fa60f381e11cde261a1f3c18b0ea20ea47a543218b2216642cb8c5882af0c840ab832286f30cbc4b5437384223e821acc32f12bd0cd624f85168137026c0f982428653063c0c8802f043e3cb218ec4a109462ae218cc2a300ca0a7218bc201052e189c21d43158e9215ac40d42e785ce1f2a12dc25b0e290c46386868b16a504de09b8774826b1bdc09a42ff8e3e1c6410042f18596242a177c513096216ac44f84ce805b094c01642e984a63dcc016c29d1e9200b413a42898b0e24dc0d182af05110b9e79b8ecc85cb16742bc8775026e3dfa055c56d023202aa171c7650a8215243ba8f4b01790b86170878d0f0e2e02170c8ab17290b76373831485a70694170847a855f0e9c45b83691ec619a410041378c5e3d8c326813682771c4409d42978c9a18c410042958e223e8a133c59113ba16aa028c051044e10043058768803f007c4104263803e0a52120c01f089108f600f82ee8477007c3974239803e224211bc01f0fd108d600f82668467007c374422d803e0b8a115c01f05a508a600f83348447007c1114211803e098a074c01f01d102f600f80bc80cb007c032408f803e023a107c01f046d05fe00f817e841b007c7ba4207803e219a102c01f0e01080e00f8ff4826f007c09b4201803e1792017c01f005d07ae2d0870f0ee105b60b68dde801300240f58d611aea0b4468841eb9fa20b3c16a8d1c82db00246bb82cd1a7101de48d8824809b007c1e38253057239f415d8191027e013401780770f4d02fe1ba836705e5018e00f80c315e9) (ReplayFast.packedGroup 6 0x21c2d0851100de015449881a3126e0a940f586e3079a1934100845f03d9021e2d08511097205ca037c5870b420ea428886230e1e18840d385fb0a1619040628155201e01bc0998087088503160a680c502c2001a062c0c501a2001218aca0f13ee144c18a42ff851a3c8c17f43158f1a029a181c3f70952154c23c42ff838e23da174c8fd11ce0234172c51311d90a360e3828c854f0f3c15289e68393072409b416f838e23b20a1c9290a26249a09bc9b90a2626d2006c2e50396003201dc3df07ca1584266400d826e003401d878511ad04de0e382e480770034172815703961e0c4e040298cfa0a5c4d8400d85ca050c0ab800d005200ec053878713fe02344e040a7940202344e3403b8f12055c3c68a088053050c0ab8a0d05ca003450781cb0f162732006c00d002300440e589cc8023055c3c68a0c801b055c008800d0f1a27fa006c1a30db224dc30283a907e2161c3118751031600342d0870f03d601541138207014e149c003850b097205847cb401187520fc4008815705d200a42b082a713fe04dc4e0402987520fc417481a30d9a055c1ef83e509962154425802903d6023401d867d1382163414b402983461b341f283df07520fc417484cb10ae21fc310815713fe05bc01442e993aa27c44da81378b4204da0b7c4a10076072c4dc403b811a26c2014c16f125100461d4858702ae0f7c1f283e308a224dc0d183f10cb21b3400882a7007600344ff802913e100ee22882a702ae0f7c1f283e3141a27ec014c4cb094600a442d400d8db218142e383df001a170c1f0870f03d6081c0478f111e1e3b9c37e803b11423c243fb830310e50b960ab8915055f0abc3c6890e855f074445e429787c20f8c250849282870a5c157890f03a2050a157c157052e1e3448a42a782ae0a9c4fa856913b50a9e2b0856313a90a5e0e3814285130c1416d41b98f1a26d20a1c8bd02ae23c40a1856111ce159479188f68287055c478858b07ca0f841f181430dee13dc430828911ee1d2440d818711821e2c0dc88d685130ea40ab88f107c20f940a186f709ee218442b83df03461b3426583f111cd050e14b88f702ae23c40a188fd04731e14144414382ae23c42c583e507c218844608143079208e4469414382ae23c43b9867d11c2050c0ab84a111e1050e1f083e30286124a14bc15711e20a363c582898396235a034c4a1136101561d4858700a2001c02a80690802181c1e1406b867601aa020c3df07ca0f8c2b4846300821332140c3bb048900ae015800507fe1372122c0dd0489078e1e681e282af070c0ab81d3118109062bc85b6837f06fc47e415782ae14d412084ad00d909161f083e30b2e12540d542418482074c47e424183a6075c3c188d6846b061c1f283e30a7e1f840d44037814600da0abc1d3048a0a24146829711ce15d43a48535030e09042ce81570fb208d42b7828111b5055e14683b102ae06a2120c24105110a5e1d8818707ca0f8c12283150fb206a40ab877f11f9055e09d815711a60504476428d83ae074c46b428983a623da13bc577050109162cb88e0848323f40eb824082af14d415283cd119a055c47042418efe235a11dc3e507c208e60a084f910ca1f8412e41578472165c0c383e507c61d2440d85730ade055c25389130f12073c4d6415787c6061c11c859707ca1d2440d856f0ae6157c18a80dd07c216dc2a5854d0b3a3b343ee87a309321a1c4ef891702ae27ea11cc7d91d9908de1d186e708dd01ae15c806a846b0f8c1f2881a84670f1c76c42318afa1b942a984db0baa12d43338008826f0f141ce8583026d07be25281ee8447181432780088007000c120422180060882108c00305d104de0018136841f000c194420d80060dca103c003052d081600182fe8403000c18b41e780060aba0f2c0030511078e00182e4809b000c02640638006018a00fc003003d0786001823a83bf000c11c41a7800608da0bfc003046904be0018232825b000c11140bd8006084204bc00301790176001820e805f000c0bf402b80060832010c003040d006600182048013000c1004005805e000e001800506aa00140d38002800b00ac001801903ca0784002800904ea0e9c1184009800a017401580eb0042002202ec003003207940f081de805704bc01540598b363db2015c12d000600641cf805c800b000c0f181e1048a0d4c002400380061d440158941054e0f140eb895b0f022542015c02b0f1a2542001c0031282255c04b878b12a1000e4ab81e503c2000c1cd82770cb200040f381d700b109160f281e11fc2000a015c12f012d0086010802b048a07620eac385051900260ea8009137d08c611889bf0f12281a122c31b017508c63c3878d138907d60fa823084830e7411b41fd83fa0902024c249009209121edc70b05820c921ecc6450f290f462b784470a7d0f0e1d48b5a871b17fc2fe8760802f005c009815a85d3063c103813e84430f1c129829d04421d441d382e9040e063c3cf42e9874e1d441e38253027e3e6c174437d869e01d216cc38505b10dc615485ee82db15fc0b6422986de08a2082c1e302090b2e1c682ca85b30eb416c436b86da2d5a111c33b04450d6e1d38454869b0cfc3dd422986fa08a2194c5a105fe1dd2184c2c10d9504de09b8fb283cf07940f38753078a0e02180c75111610b3e1e6838083bf)) (q (ReplayFast.packedGroup 6 0x34e22380dd01a50c5e3c687810f0e3112102c5a10cd219b411682051f550c560dc8100860319f432b42ff96762cbc3c78ae285f7159c2b08b0885f330e45ff878f1621013e295804f09e9063e0c7861285e7095c13d42cf8ea6094c167416982d21d0a0a9c22d01d105460a9815100090ba62a1904285cb0bec39582f284c7107c13141718a8612e40b842c18c82191400442af8e1206e2153c4b303c202f41fe8b70812b0d2c0f880951e150a4e0a68292852f0afc180429382920012146c7811edd0a2e10a834110e10a061d9874f0cce0172122c3a707e100be017829c847701a459e423982be2ec211ac369012d089e04b8b5283930da473681c903610896324829483db0ea40d187f1034e1b640f6420d86d2079c45b81ed82fe1c345a941c98e0e05fa0dfc685200d06e63368669001106263c68781187d05ee342833482e70f6404b415b84a60e6c7ac82750c1206243a683f282ab0a2c76641078d9a1342062c0c5020d04de435874282671d547cd400d801a1e72083c00d0b910316006879a814f0e6c41d40838ad61b4c48540798aee129c0414069808230b202fc78118c501562cb8c528083165c34280dd1d9a3e0419a403b869e1062017c10b00f6056a014c62f20ae0402008c63500f10036006805500221df447b81d100510046008802903a223f2006c0290022003402a8567073a251c01787cf0f9a1f5442c887f008227ec01d89df0b06188c3b289990d9a04ca01dc94700aa128c01d81d105d1010600680550ace06141f283e30e96163c29f402f8052251c01781d111cd00be0148011001a01542b383df07c61e3c017899902020d2431186e70cb2160c4ef81f712e60da433484a308c2210c43f803b0a22144c39f80bd140500ee00680550ace16ac2c881bf125900be3c08054805300440aa80550f022732008c15500220234152817b07560f340348975048a26c2008c0550f0e05540068029078a00ec053894713e20044083862302020d2437383130a82160c017860913b20da417c84a312da044405c80408023055402a8787005200ec00880a68077055402a8787005200ec02f8011928e0744008405f83a223da01dc02900aa017c25184a113da251c4e989e30b0600ec311898a80bf00a40dc8173001a01542b383e507c2017c2d586f710fa05e45cd884b10be19f42a58541052e13e406289ed027226840ab8e850ffa0cfc047c08f064d00a60dc8173001a01542b389b91242271c0348137047616ac4cd887d1ce6212c014413780aa04dc46b86e508a6250a0dcc173001a01542b383df07c606c437b81c11372271c034805f026e15fc1d9801f06b619644d6896310921182034c06900a9017e00680550ace0f941f0805f09ed05ce0b9805482f702340b2892082e7162c2c8858d054e24840468928818b01544d889e7124a27b411d8947018901e67b6841300f202ea0b7c5110e85055e1608f8e82ab1e3402a41438e261cfa083c9f1131e00ee02a800d0f1e04643e78859007502f63898709001101560ab80bd138201543c18a0c817b055c0834057867219ba02ac15700aa041c4e0405582ae05bc49583b102aa27fc2ca80bd13ea050c504800d00aa269c11b899313d61e3c3e58f3700ae06a202ac05502ae050c504815513fe05bc4958595017a27d4006889d0476264c28886e70e7e0d3c478405582ae05544ff816f125616541f283e10dee1c4402a89a682df055c0b7412b8036415a05ec157028628244a389c107e20e9c4b782ad06c61b941b285030afe188c4c983b302aa27fc006817312560ec40ea89a70e2239cc4f58371130202f40bf89db130a0cb4095417382ae050c504894713820fc41d3896f055a15fc3118993001a007c25e89db134e0eb411240bd8afe1d943b083650cd6199c05e820d0bea05fa0b7c1bd11e1055638785a102ae1dd41b183cd130205540ab81b11256050c50487650b06276c0ab89eb093e0a020aac15702aa27d4006870f0b421dd41e289c11d66269c0a18a090d9a0d64373899282ab055c38785a10eea0d8c0a183f11411050e0ab89eb02aa0f3c2d187751efe1bdc387867d028627fa0aac157125627ac0ab815513820ec400685730e9206141f283e30b2e206c11a87d900af3b344c083cd0272055c15289ff0282269c388805712a5055600685730eb21d240c2815707ca0f841f1808d13fe05544958595103a207c40d87cb0f461f644f580e104ba3b3405889a7130217ec388833f1ce60574030854d0cfa25bc24981f70936276c23c8ffd08f9058634283bb052505560ab808d13fe39b40d8867d0dee27ac0a1c00d0ae61d240c283e507c20f8c2c9881f02861e8c09c84110931050e00685730e9206141f283e107c620e2099c00d07be0f9408c84d0820f074447840d1874a032c0cf400d801a055c48a81c711e1003600682ae80ab050412e8faf09f9004617288e6801b00340e38238801b0044006828d05fe0c5402a808701a2071c47340d18a2605ba062c9e70a26278a043c937081e01be1d481eb034e19340f240558752161c288806f0c46188449b8143010e01542358227034e1904003870d0e86110c0bd81631f2e0ba408380a306ae0f2473986330655021e2c8818703461b341ef83e507c20f8c6f185a70b522074786885501f2001c08884d10f1a06e40e482e880df) (ReplayFast.packedGroup 6 0x298453182ab075e0e140288a170fd604ec532832f07ae20943e680ff0f1e044420e83f10dca0ecc29683f30eee099403640518376014200cc027039a0ab400c815f049e288c2e681c3142500663318a7f143200641fa4051946201045354027804e2aac5338663039a287c2b881f701721f4442380a51559009e01388c3151e070c51d8783158604ec78383cd010a2a7c1438abc804f073446181c30f06009c1568a3114c629d409d8f07079a299453782870109009e3c181c31186009c5188a6314ea04ec7838a6503aa29ba013c1c31186198c1c38051004e284c09d826f2006060a028c3870f06230c2bc83b100a20f5c19680f302763b1478383cd0d12021404b86e3071a1d14296813102aa1f643e681f714360cbc50e4155870e0ec41eb845908ba1b2413640f38cc61e0c516857103ee02e43e88847014a2b32028c823104a3cdc3e681f7145a04ec22c404b8ae22d1a00cc7d10ae202e4223849f0909004e028802d1186217437280130d9a2aec5558a7d151e0aac0798a21009606ec51d88c3151e0e141d78019153e055455c40f386b22a7c09d804a80a300b41d381e300262aac025c7831585009e51c8783148d005612983c7052d004e01681790af20e9c1f88f630eca18140e182a1004e012c0288401095a005400981da804f0a842bc88b703ce0e9c1f88f630cd21d9430284ad0a6a0b041ad8201075a03bc07a80a30c7203cc1cd867b02fa116c01343d1943e2abc08c8a8c854315e445b81e7074e0fc47b186690eca1814129855b095a181429a82c106b608041d680ef0c720a821cdca7b0f062a221adc4450c5610f2079c0f3149505f677786a70d723bcc3138ef082f300b40e683a70af21d94366835b03c6006446183f102f205f41cd80411472284c51f8359146d0e6e5568a2315420d64562417d946a0104548417994f6286453c8a7706b22a02079c2ab14a100b60798add157e15bc32f802d0ef62b7c0bc8a7102fa068605c81f70fa2211c0528ac882f3023456b83c50736070405381cb02120f745218aa512d22a5c196859504ba0acc56487dd0fc21ce4223849f07a21e8c37b84ef02ce05e20bec1cb145103e60208ac881e7075c016c4391f5a00b43c484490f122aac20581cd143e0e5c0c3813b153a197c2b787491e0e2ab45588447093e165c12e87d9108622a440d87f90bc612bc25883ef0d9a2abc2ba852d09b500b67d68455156a10e47d68ac1005a19dc539841f055a04ec56581a1154e01045438f0715b205640a08ebe805b2ad421c8fad02762a9c2ce8753005a0aac35a83d500022a1c52e83cd1e0e3b140be877515b21bdc1bc873915320ac4211402d958211840d0813b154e16741e68f071d8a1dd45658ad902b21c1c24f814103aa3af454c80f301f20e7c0164461950e0104565445d9516097454a4459943a09747838a268817102c53d445583862912224c1c3147110e621a8ab7086f1e2457044358ef61e0c55a442f8f1a2c12203c78d184510163c6842e818b101420380c480b70e1c1d7805a88671e1c58744318f0e30f220ac415160d049e24e8126845f08bc616402f879e00bc05d437f84ba2ea219dc787176907ee0fd817e85c70e7c3a986e702020da433482e2825b096419d406b8dce01aa026c12d06fe0132217c787184d0f963c683e4885b059420d442b8b1a163c6194087810e3c1c0438781051a1e3455b83c1033a297a214c4b71f1d109e3c0878d176d0cee1e38fe6841f1e0460a4205874a032c7a48671074a094c065832a83ff038c072800483eb0d0c10a8c8882a71e343c08b42809b0cec02640e9879a16847578689041e1dd438c868b0ea2094c1d380e9037207d439040e9874e0f3412982bb02a61524000813f0cb2031c799876901d207fc370817e82a70f341298205207e3ccc06381ff02a5084e331821288430084195440d8552093c1dd84470d0a131a043c087011a10343c08a88881b021c046840d0f022b0a206c087011a1e04043840d0382291a206c78100822b32137c1f7017209ba07dc59101f505de0f8817686bb20fc206428595ce251c589428390963cdc0c384470926100c282850b095e04e440e835d0351009e14180271d020a1473f441f8cbe198c53942839df23ba41418e82883b28940af8a6c854f148415343038afa0c0a1e8c74907a10bbe2c582ee86731adc19c428b878e0a2a20dc31718c9055e38581568833094c08d42ef8ac20bba100c64d040101361cf804c882b07dc5d6441389422c1a1f3c4a10946307a043c3e708261e2c54384130f0a0f9c0438a88882729ec1f3c78d07ce1042043c3e70b423acc38782a506c63e9c49b808708ae01bc00d80cb02e3149c0b84411955628e4205c041155910262c6859116710ff65b58b0087cf1e341f343f594c207dc50c43ed8f022f8a1f5c78116210fa63c08c3887cf05941f2c781156d0f8e0108f4487c31e04614437b86f6065a1bbc69104ae0dda0b8c50b0a0a403c259817085e7415c17943df8b42125a05fc1f1017e3d12179c2f30d210c2625b830887b309ec195867086131c7418443c3817a1cfa157c763055e1cfa1d6c43b0886012e0258b6886e71e1c5b7434b9dea0ce478e86a51e410ce634f86b11e3d0cc60f883311e890cd605e8742865709ec304827486531e1c522431b8f02297a173c2e70f1d)))) (q (q (q (ReplayFast.packedGroup 6 0xf24388846f07b639cc0478f6282fb0dc43c18c5882971e0c5f8414797a60dc460c4143979a0dc4601413387a600540e38019038e06dc5218a7103da048e5428371159104761e984510029044e3c18bc881ff1e0c5a840b786ea0af418c40b5837a2b9204dc78f0f96011679b87b8802b00540128c250f123132012c015002600940de8b44804b00546128815002a004c01281c9038e2c545f2824502ea312460082e7188d009600a8c2517760ab41c38013038e2c540128be5079a055c7838c171896075412e8c010fb2188c18987cd0a82157c757819502fe04440fc8b86804b2eec1b88c46802b00543b5841b002a004c0de81c701fe2cfc05a8b7f161a02dc04d8c1106aa00945fd850d0089025645988b50f9a1f7c0e28094816f2c345d98051185d02d600980ff037a2cfc5ef8041185d01161228c350b320ef4159878f023222741c787cb0f9e30ec79b88af101a0114378876f0d9a0a2204ac78f0d8630d40888826808b0e9c05b40258dce025405a8045004a00ea07fc7830029026e10a814708320d0404d40e9868a1c440a5809f04fa08540a38243051608cc07181fb000902de29580b681370394071809b000902de0a182ae816b094c0d040898a160ba41038f62809b03740bd403b823a048c0024015802606f40e38969002a00ec6208b3f18862c34617874905fa197c1cb84470082127c2cb8bdf009a30441db8f07187609740a087d90a1e210c454881b02221fe42f184b107de1b3461a80758a660fca026cc410cbe00040288bb30ea639f45fd8199186a012e7398711068a14cc097873e8077005400981c7110e02240de8979038e221c03a80411146106c129849f0082111c3a983cd009a1e241528c1b18be09743ec87cd009603fc05880b7016a044409f80e9180e3d1481f803b110a08b433885d306d503a612e87db10221f743d181410b2e0ec419782b303aa044c18586a9035e124a026c04d01d21e2460340e98b2e0d14388814b07621e24739868b0d1203a409c816b03521cfc3ec81e10f9a2422074c711079a094c1ed832502fe0d9415f8420811301d4028897a80eb1e2462b40158026071c0de8015167e310c5868c2f008201445ef8bb302660e9c60883f102ea3c1c61a8bfb113a30ea00ac013037a03a403a8b51058a0c8462c804100a22fc45e48015183a022460486e7069e0da4122810118ba19a40be8c610a560f0a044c3a706d2091462e817d0f1e0d6463087cb0d9a14ac79b87650ec606a42a185410cd204e405e8508802b0e9c129822101d60394071821f04ea005400281f3172d01d60448389002606f403a8245169605d4598878f0f9a20940e4817516622cb40dc83af055621dc59a4175874e040417186e7069e19a41b682f7046a05d439f40758112004c03a81c9879a08342a08eaf0eea1a2411a4075848a0ec42b881b900ea07ac2d082a50e1e14ac33e836d0392010424f859717d60a0c3e580ff0f1e04441be8bcc83930e245f48c1918a20aac0e487cd104a0f5c196832f0e7e1b9c60141c981fe1e3c088837d180501d612281c900822fb45e98beb04ba22743ec8075179907261228c531832314412e889d0fb2300c03ac7cd05c60d3c07f836d022201d20dcc369074e17ec3888e73068a150419b81e71ec6019431385e0834302541f140f986821eda044c013037a03e40dc8f07011103e65948051169102262b881b9079a055c07c80510b2e2f0c5d5825d0fb21f743e688430f4603fc088808903aa2e9c311831316ba15040d041bb82fe3aba044c49f088e1aa435a8b5d09261fe404f840307de14e404440f9977e314c07c8c18837306e40af805117d106e65df80411741068675781f902fd03a60e381bd15ca2c7c58c804115f60f340d080e9163604cc58182e3041a2bfc2a08ee306f104ce12983a7079a088407580e5043e0cac7a4813302fe077c7d041a1838e06f4572804115f62bdc15681a11e0e2c6a0d0c1c702ae2c0c1e681bd15ca075457f862302020d3c18985411d5e2bbc270817f013e08fa0abc5fb0e2239cc1a2854b0a821a2c344815700121b8c4c2876083330e5c369878f0f4a178a0c6c52b063e1b9c1a781430629060e270873a82fb097444e87d918121f3437380ff022201145cb41798a8619a40dc875f046a1b2a0aac38903aa0cbc4298b4a81f31f8c0fb40f39426050450e408585560aa45334077893e165c206405d878e08541a1805d10e101be7c38a4e80db0acc0cc405b9d9a2ab2016c39d00dd009e1d7832f056601dc02d4013805a004c55f8027073a01b4542806f9012296a036c1c101f2290a028c5710cc602e40fb84bf0149009e0098ab3157e00b40138051036e28a400c83a707e2168c0d88e6d0bf600a40e48ad10e1a2a9454b905710620d62028cab3148607642c38ac900822a141068018805339b40d8818d0a3608b4014402780262afc5388663004e06dc51485710341009e0168013157e2acc53882ad148607642c389370c46006c54b81e50c9a2b240208783150a2b7c7838e7315ae075455240198f062b7a009c1d7005a004c013801914ce2aac53d815f039a287a00cc027003229a453e88c3151e1e0c561813b153e0cbc02d8823104a3cdc3e6805114421e3c55d83f1076604ac3bb405182762a7c0dd89371476006c037825d1579006601388c30032) (ReplayFast.packedGroup 6 0x2340d5c081051905e61b88aca80d304ac014878d02f210c459e808100d2101a0bcc7870f1a05e404381ab036a10140208c30836b021c1a787810f1a1b9c0c680df03462edc1f0815f162106ae1a78b4102a61b9c06f41798f0e1e3409980810e1e0a940f58b4106c62ad41a7852b0e86189c6188371176a033c179413589422ce2095c12b026a1e340e88bca826b04d40e8812a826b1e1c095813503560d3c0bc878d07d905e6373862305c604041b4854106da19a40bc80970e7a189c3b84135825600a40da813503561e341d186e70eca160c1a78b9d15f22f5c3c081f717c61f2c11b80df1e6e260a06fc52b01bd06d60e3812a83571e345f041358f1a2caa095ca77005206ac51987870f022a1c5448623128e023411b8541150204ac5418a79173612c41db8141026906ae3c68a7a83431e1c5f0419b855206fa014c1bd038200a43c68a8c82971e045ff41238a4e0cd2014c1bd005100460088f9504e500a60a5878d0382048c014819282470704091819283331e1c60941938f0e2ad20bec7871861052e0de814a82df14e46414133862e160c09941558a2628920a5c1c107c9050e2898ad48267188c18b412b9502144c541412387461b9c3b18e6d0c3604aa08ec513109d044e28985aa82173a7416682d11d9e3c547824049842a0f1c1a187110e3609f47758233114a05fc07180e50216191c024800481c3061c1db874904ba1f643e6879704be0382064c4bd083502d61dd8518815708a414f402b8afa00aa04ad0570b963d3a047c80107221d2445482f080c70dc462b405d802a106a029c33706a21bd2012c3a70ea20f3c2d181b1046a19a412b81b501d609ea00ac01501b2004c0e88024805b063c0314019876e051a00ac015037a00540e080b4802b0064016801503a22eca00ac053005a0744040801480a700b400c8113005a023c0e8801916fe006400a81c7161a06bc6218bfb06aa027c02e8c1101560d8c1b380c903361fc404a8209186a014c29986e507e503261b383630566027c1aa81af18860ef40e38b0d0496090c321820b012a30d43a783b30dee199c1538c3b0282134c12e4095856616641de878f0ada22743e5809518763cdc29581a90dde035c151867d0ede1bdc18289670e7d02ae00a83550b06069c3b282190155017604f83550b0608547ab89350486191c0cd82090192017412d864d0ca611fa02ec05d0011044e0e88b3e81ff12a42988250811f00b40e8808e805b00b4538409b86920efc15c80fe805b00b45214045814612a407e402d813602d40168113008a2a5c55283b9150903fe1ce819d05b9011602280fe8227259405a40ff97e20dc462c408f8032023a05ac019156502ae32187ac811f023c5ef409b8102004a047c371185d011653880130032011452183c5035e06740dc4045967e30bc1b881af17bd006600c81130032011408e81af1775011600c8a71037a00640478bab17420aac099811d177612345948081174e0ebc197804507ad023e00c811d177604cc0898a71046e023a022c0451045023e0de8b291742023c07c8bc0811f2e9c04d8af6803f117c39e4019803e023c07f81bd0031007e1e98015035e0f4c00a85830c46023c099801f015606f457280b50586061404782ad026612345988b3505660cbc1eb88250f9a064c3c7811102da2d2a05aceb3003d02ae0b28a42803f0f4c00a85830c46023c1e98015055a04cc05a801f01560b0c07c81bd169a2cc40aa8b3481f31fc41f885330dca0ecc1b283630a06199c04b80090ee6189c39d40ab803e04cc04780b507a600542c182ad079206f45968b4d16620ebc12787111ce60d14091867d16961e3c25887cb0ffe0a44105832306ca11bc7b186cd08be05bc055401f8266123404780b507a600541568a85152e290c1d784bd154a0cbc1eb88250f9a1e3c00f8ad0816b02d4514408f87a600542c18623011e0c843c1814b0286023c1d883d3002a04cc2468b1f15be30240be8c1d01f2035c0d587d90f9a1e3c0cc417d8762061c15682b3065e0f5c41287cd03261e3c088816d18b903e6604813301f22c7a0a5c08f07a600542c1817d0c46052a0bec5991025052e0a58143011e0ec41e98015055a105c00c81a101ae06ac3ec87cd0f1e1e0c0cc817c83431e0c20b82ad02fa03e607c81998246317207cc3b10f1e1f2c5cb8f37091e03e20becc611812075460e414b811e04cc3d74143811e05f40a54123868a1fc414041078b06199c797876107de041a047c1231e0e048c1d883d3002a160c1568133091a023c0e6862302860a940cc836307ae0fc4412886f0341064e40587cd032a064c16b82db0a7609a413082ca828f0374342829b1cba401a091c3d3002a160c099848d011e188c1e98015024606bc0cc4123855a0ec41e9801507ae208c0d78146811f08dc1e98015035e023a02ac59500a9023e1d883d3002a04cc0e2832d011e04e438885fb0246050c3a78589034206a43ec87cd0f1e073657d83711631023e19683c90b061c4404741c587920ec41e980150b060ab4099848d07ae208c79b87110bf6048c2c48345035204e4047c7e5011d06e65b68371171d06be1e687f1035e069c1b281b902fe096c00441b98db2140a0d7c5d30d16089a0ccc93306e224f40a141479e6e066412e814683432fac1b88c5083332fb41b88c52811f)) (q (ReplayFast.packedGroup 6 0x39402390570b0600cc09883d10ec21ca43938ead0d5a3aaa00dc78d0f02006c0648be3037a054c068cc3300820dc41f080d9084d007e58885670b160fa408e82f880370324003858b003606f473983450bf61c4411b85410e9e007c17d81350d9a03e408880d902ea03442d584a117ea035461540d190fe03443e681db17e904461a287110e9e03e417d85fb0a8208dc73983e70222079c3198627064e05ac14a41118b1605d4427807c81f30bec2c58b0708262c2406881128037032400381810ace139c0de81cd0afe03e412286e507660fc4299815f00360d8c1c190571efe152c26f8111032a1f2c3e88f37108e09740a181b706e2303a0e6c56709ce04d4075851303f605d45ed804101b204b2075c5670b1603ac04081b5094203442d541b5981e30ac44e8bf481d70f9c075417589ce144c03581fb06e22f6a09ac58b026a2cec28985ab10fe1f3417f808102ea057a0c0c00715f2032458381bd15c601041b8842f01b22bca00fc01f0ec104de1588425016901de5718077160d049e583804d1f0202d2064c1930f1a1e1c2d28137019203cc09380070366159c2c584e717c205f476684a100823cdc202887d0b5608345b14137800e06cc2d281bd01e6066412e87d90f9a06d428881cd1e62044405082e106aa19240c081370f7907363c381b5037a03cc09384e716c62f841068405008205f20dac1bd01e606640a083b7000e06cc2b382670f1a12840be4127824e169420d82e10a720892093c1b5000e06f407981b30ace066412e87d90f9a0dec0fb80b1080a049c00381bd01e606cc2b3819902820edc13387870f1a06d45f082a90d661a9c35c85391dfa3bfc4bf8efa824f144c0e6878d024d07363c5820103c506d63c6833a83331e340cc41b38f1a10ca036c89d00da2b52071c4e71476038c51e849d0187162c06185aa8347227452b40e78146092a061c87d10fe3cdc3e680e70185034643e887f1e6e1f3476680d081d7162c2d5887d1e6e09746068bcf01d6303a0c8c87d10fe3cdc3e6825d039903460ef8af8800f072c003408b8f022dd2003c1c707ca07840688007038e1e3479183a90116044406c862103461b340c88a7b155a3b343ee8803010a05845334191967604d417740d18f1a071c1f38aad03c218840e381a30d9a161c003858b09ce16947918b23006616ac43e8f37036a39cc34180d102220bbc59d8c2100822f6a093c191176903ae2b18126800f08640f081af126e068c30283a9079a1d4c0c584570622072436c81e504561a0c5a98e730366001c075801c83c3072c0e381928137026c1fb852f089607842a9421f8f0e2ff210cc1cb038e0f92099c133029500de254803681cf09740734213944212745114029808600a451a420d819e080629980a109520fdc181809b08f60d6c36d822283f730b42898c2a824b06f45a1402b8a661d4c2d084b305aa05240a681250055013e320804e83f3064c7d641f3863a004a034c0c700d101562c8805483df1c2421441ed82562f32021c2c700850046163801080bf0b1c02f41238bf207ba001c39d00061fc43b386670c82048a04ec5910139013e389852b081e013c22041e38f0e30da0efc12b0f1e2f6a0c8cc3106e22f82092c1910249057e5718b25166e057c595407d80fa2ebc3c78ba280fb07dc03e8c2102322fca0edc78f185507361fe8c0c8217042c77641c5882a307a092c57d0aba11340154075824a0ffc03a40479cda011c32683b2836f2f5c5ec80b9042503fe3728533014203fc1fb84a906b619ac11841ab8452195a0d2cc3d0282304a035cbaf0a262ec201dc34f07461d4401d806a828b1284619414386fe2ec209fc647047d04b66118513184100ee15c85b90076064409640118086004401c83e5032604561e682e2805f1d4c1e682bb073e033c017813f059d00be1cf8253019e02dc034827b065600bc00240e7953e28740fb8a6481c728fc2898a408023038c0c981cb058e010c00880391f4d038e16380430dce038c04081a301cb1e345558a67143e051455640e387462ee2061ca3b142607dc51840b784b2038c22680c3015d026e2548fb8805f039405b40179e5e1a32008c2c70086004401c83cb07ca0b8c0c9401183820044379819280230b1c02180110382039c0db80870796064c1f283a3020212f405d8e6d03620c4c0bf802f0c12005c7de82e480230b1c02181b70102070407383cb0b4a0324099842d017639b4189811502fe005c3228fbd03f2039c05d81b7002e3ef400883cb0cca026c27941158dd605fc736409b8952069421f80f505a501f61c98567032900be1ba82b9005d01a6129839f0b75004603e80108087017c095802900860454146809b051a251c0348781028501a614681c5035601a418d41778f022aa2034c457050a0eec0bb8069063a099a0e2c781148d045608a80428137029c04d41bf8c92092a0daca3904ba2a72021c04303271e340c940f38f1a2d02021c0290b4a010a034c14101e62a7c0af8a6480bf04ac0148069036a06fc0e8805e83731e1c56c405f8372045402f41b9837207140208ac6838b036455e41bf825601a40da81bf03a229bc0af81cb144d06fe03481d1037d017e3c3805e837f00a40958069036a06e40df8787178a0dc43c38c54837f020455e41b983a229020dac1b503a201a20dac069010e) (ReplayFast.packedGroup 6 0x7c010824507d20da41d381c707d60f84012852b094610ac01481bd04a6054c2ad878f0f963cdc425804f03ce150c2a085450f0230cc223802b05d2141c05e84030cd20c04249402b8272053c0d483b7041d00a6006842b003e008412283e9038e0fac1f081bd02a61e3c3e5884b0f020fb40268c32804300340e3802880370f8421381f70fa2211c05c85630f02198c0528c32801b0b1c012801f1e0e07ac75981650b421c3c152836307e2003404381a70c62006c17d8a1f07a21b0c3e58f371472016c53d401b819a05c2006c025054a0d8c387801f03d614ac01a800d034e189c0b4400d804a007c2958035029a052409c82a506c60fc41d581651e0e0b1c00381c7003600841f3802b00620034610809d166d00c6595809d17b50036295803502720a941b183f107560dbc38785a102ca003404e80d31855003620481390a5607ac33e870f0b423acc163891f16720bfc5998b3b088e1f2c3e782b30232212c0bd849301ae019c06d84031fa6141405784af0a860a4c08181e700620034308835c80571024217802b15f1006e295803502720a941b183f107560594783840902be00cc00d81a8806b0a941b681ef06c61c3c0f5808905d21b8c3b24033885e2be403b8af28057049c57140258f1a00940038189003e2fe402f84570202020408a8b0b0cb2101c1178bb0804b0b1c3c680070312007c01281af01b22f746168bb10d0a093c154802b0066011c0548b3c806730b40d78bdd0c42173459e402b835e2f741548c2d0d0a02a40de8b3c804b001c0c4801f080e2ac40e38b0b004a2f740e48c2d00a22ec2012cb0b0472009411d401f800e169420d801f1e0e00ac02f878d043d00ae3c681930066169420d8007003e3c1c0d0842d01e600ac0f181c703661e3c3e58f371d9a05f2019c5a50836001c00f8f07034210b407981eb0cfa101407d817c803f1e34218401b9fb601f200cc49d01f60a0c57c87cb03bd001e00d8019003e0f040e881090f022a6c00c801f038207441e0801b000e00cc3c08a2d051a0e744b283dd065a05dc0368a468067251c146401f80360064003858b062e1e343c08b110ace007c0998bff07ca0f84379803b09460fa410785130b5621f479b825d0249007e00d83e500360c5c00f824501fe001c00d878d00531e042138b1107c20144619401f800e006c3c68781058e051400f401b805200641e6810903a2006c0038085035e072450d8a8f14c6014454840298032001c01980350f1a006c00c80070052087c5fa8afd035e07245f98051174500d600c80070066001c3c682fb003600642c584e7037a010c0d781c902ae0f9c0258035032216ac03581fb00a204b2025c2fb0b162b8c58481910225010e3c682fb0f0e0f342c584e701e6087c0be8b6306260d3c25085ab10fa3cdc5678e730e221a240bf82c105d900a61e680ed08e20c4c086860f0375006e00c80070036159c01480430382012c4a381af0392259407180d5113a2b1455d805114d9012e00c802900960124064404b8032010c0e0801b00521e1c188804b0652030c553838f0ace09743ec87cd032e02c404d40c3954e2274569404b8f0e0e3c2b38311058e0f340f98aa706522b04565889d076e050412e805115a6099c3ec8a730a221f341298061007e065c16480b1025e056a021c0290032001c019c193035e0724072402983a200640de801b0ace0b1c003858b0f1a00a40d7815703920f9c01a81910b56144428980430dca0ecc01986f70096303c60680511751012e159825d0e721f6419687cd0f6207143248b5500a22dea021c1b5184201445d74035966e2ce40288b2480531e1c3c680190036159c2c584e702fa1284014804b186e2d8c01a40298f1a00640be84a1003606f40798787071e159c2c584e70b4a066456781a5113a0edc3ec87dd0fb6099c0f187cd0f4620440cb80b101420804202844700861bdc274802880870acc186830f065a082c3de82e0806707240d7818316a500a60b38b5280370064003878d0f0e006c50f81c11456251c0d781c912ca2c4c10981550185006e0e88019037a1e3400381b308262b8c0d78157160a2c042b183b70282099c2898b090dca114c57540198052006c02180190f022a6a00cc019006625940038019003600a40198781145a251c0bb8ad50382227452340a78f0e1e0460540338052006c1464029805200644b280290032006c25e80a70f0e0ca45398179150d00a600d804300662a2c01980190036010c00380eb128e286c2b3812b076a010c0148a930282144c13384a1152103ae019801b008602163c38a98806700641e2801b000e00cc04280eb0f0e2f540ce8b6081d703ac4a38a191466227454040eb8f0e2a1a042c03300320f1400d8007010a251c0ce80eb15d203562b3858b1546144c3c780d50f9a1b3443f87fd0b56160c2518a9e81d728540d18a2e810b139c00d803302b2006400380c9007e21d40428383076a0acc3c38a2b030a2914539814104ba0aa412780f681931e1c52e40858f0e2a9a019c1c10031006e0e8801980361e343c08ab7000e032400d878d143e03e400c8e730cfa29ec01980d9082100ce5338085155a02a451c401989ce169453d8019048a00cc0758a3880332a745338085155a006451c40f9800e032400d804309ce0094023c1b10e1a39b43c680430b4a))) (q (q (ReplayFast.packedGroup 6 0x39cc0248711009e19f406a804b0776093c06e80ad051e04da00fc02301d900560a3804e801b008c07680030046106c00c8789001a012c08080a11e0e01540548035010a012406182b30282027404f80150d1200463248539002206fa00ac3b704a60f347a682a316a6082c06b86f709a606b2006c02300321e240808003083609fc00680cb014203b401080c3002a02141d283bb009e165c06e802503d602a414d801f0fb21f7412688a90f4609ec02686590116020c01b80b8804b0e94179862f0c861d0c39e80530b0203c2010c3a51d6639cc388815d05e6067c10e8643064e058c12440158006106c07680cb03161d4c0f880bf1e8a0cc413c80fb002a0484094836f0ca2080c3758263012e02445d28772801b008c08081d904fe00643c480030046106c0108029001a19240124021804603b404f81f1037d0066001802308360064013802f011e008402f4027804e01ac0808003007200ea013c00300d6016c01980c900a20334011800308363c1c00c83cd0626009c18880ed013e04fc03085c10c9205ba019c1c7004f000c01181f88043000c06881010076016c02085cd019e09347a240198006008c0fc80030102040401d81870046106c01981c700323c1c75981eb054a037c00680d1011e02f4010862706c61b346d1802705b201ac0f483768047000c0368069078a018c0118399068d008e080806900c60744001808d06a600fc02380571ce60d3408b80950436008c7ff80db0202010c33080d30215010e053804301120dc40f6404783a2021c080806900c60744046815901d221d41c1803f06a6072c03a804701c601f406d80790ae6165c33083b70566097428780e10fb23aec45482d11215018e0e8806280d3000c0e880f68073016c1b880d080630d2c07586b90d663c02017c035005e00c201ac0690ea60f3415d81ff04a60a7408a802f073e02bc063807b0176040c10b8f73006a02c43448205041619f401c80c100be02943c480a0814b039417e80a50f12022a052c7490b2e197c24f8447000202948428789059e210478380c30562212c40780a9076e124c0a084ef061d031e10880c681570e2c1ca806680db07440364061879a05fc055405783ae0744031833d042a041c02b83c107ba01840e8836506ce070409e811b01de0924121860304121c5c0114107867e0f1c0e883dd03ae0d94191821500c5040e1e386548203070400181bd03f103fe2cd8525048103ee1cf82bd0dba0bd207cc65308f90106001804100750306027878900b5010602d80cd00820342057c255018202bc22783d881e709dc00940d581e6019c15580d481ef01b43bd807681a7034c15480da811f023c15580d081e70aa4156804a80d7000c03540179efa005a076c00305c1031e1cf8381047a07f4063801481d70ce41a586ab0d7a3c9a00ac36509c9000e001801481d3000c19940e5800625a2071c0031485036e0018a7081ab000c5d040d380062a12068c00317dd03360018c4c8193000c58e40c38006304205ec003183502e60018c348153000c61d40a780062cc2050c003167d02760018ab28137000c4de408f80063102045c003184902260018ba6810f000c54b408580062fea040c003180d01f60018ad680f3000c552407780062b7a03ac003145101b60018adc80d7000c5e3406780062eca031c00314b5017e0018b9480bb000c586405b8006315a027c003185d012e0018bde808f000c56440438006300a01dc003169d00d612988991e91006e391801a8067000c62081d3156900c60e980138006004a015c00300f2074c0094029800600640de8b3f17f62c345ef8029000630bc0018bb3049e0eec00a8c410ae6061406e82a90cc2023c0cd402980062f7c59f8bfb185e000c0208ecd184a1f643e6878f041a30d200cc00303a6005401481bd0f12301c62f8b1d169e00ac0108c1b12d622740ea86f718b60aac2998bef172a2d4c1aa80188057000c00a802b0062000c00a8c0718ae000c00a80411d9a31343ec80cf0f9a1e3c1008c5a8057000c00a802b00632fbc0748b948057000c00a8063178d00a600181d300b900960018b7e8043000c436401f830e0e443a482b306c20a6a00dc1510a110066344812f02e61cfa008c7430e8a183404b400d8e1e3e7a003c3110356089a001c00d00220744003808706a6000c00681d100360a32008c0070036003400f8019010e00840088003014d0086006801f00360d24045401f800e003400f8019010e000c006801f073a20ec0038019010e160c3b286cd0396251c00d832d004205dc15987350f022b52010c78115e1007e00d8372800f006c00380190f022b6a00dc00d000e02341e2801900360064006808d000e06e200dc19d14b100660e8800d8f1a006400f800d0296115c1f5802502660f940c6801a80330034012801f000e3c1c02f8bf5054a0d8c1f88bf70ac20594597859103d619f4783812b0e1e1684546852b038e00641b88bf301b22e8a006c00d07ca003400f8021038e0fac2b38583004a10ac0de8153005200cc1f481190f1e1e043e587cf18663cdc4258859094200ac05084a90062096c33381070cfa1d8429e8493080613d43938b5880671fc437283b307e205b403a836506c60d9c08f81ff03de0c62018c7f1017a13d420781a700120d940f740298f0203441f64021801a) (ReplayFast.packedGroup 5 0x1cec1ab82eb05be043a004c0010012003c04980a3001a002c7f5859d0ef1003600080130956007c0048031001e03bc05183c71ee6007400b843b001a09da00bc01307f2000c33940098002003c04980a30132007c00984ab0aee18cc3e1865d016e00140048017003201ca004c001001e004c25583f9004203d400440218002004c25585770041008e079800080130004319857700ca03e4004402180023b6c456400f8002007c00984ab0aee111422183fb07f2003431c85c100fe0774082802300420cdc25b800f053211a4022865c804300042558577040e0024329802108f9008e00085c1001a007c00984ab0aee00c423a846701fa063c0ff800b07be220a008c4350021007e000801b002609dc000864903ae167400f80030869006e29a80008017000400f81d70386002c00d80130f0628e41b8843501b2299a005c00103ae002a010c47300590046008801f803e291c0e18076803f007c55b802114ea004c06c84368043007c55b8437002601dc25580211512007c55b82ad002a000c07f8a9b15b607540fa8aa880430dc4566401f83ae01da00dc7831559002e3c18a7a8007000c00f832d002a293400d8947001625940e78a570d9a293c4af8a1480370054528801b06ad007e009801501b2292425581d7038603fc52882ad00362964517806f149e05640a08eba803704ec3c18a5e803312e42d0801a802b230c001401180560002007c3090e3a1b14138844d02a1003631c807f00b1001e00181d301b2004a000c02301da0004001802306aa07e2000c0030046106c08080190f12028400680670cc2007c01080c3001e3c1c054814100021a2401280070d76005475f8159013e004200ac0151e9d0096324801e800f028c0df80110d1e0564761400180321e240118003003e0034033866100021aec35f86a90c92001c33b8f26800f19242548f1e8003000c011841b001e2d4c38386f7020200643c480a10042030c78380a9028200340338661003e000402a804f06220f341db80ab01361d4c0038015045219cc18c80610c96035c105829b0fb21f6c3fd88a910221e84187835f05620acc15a82b704d621e41c08085007a0e8402e857301661d7409185f90962031427e40158c8e1824073400796a61c1c757854d1e06001c35086471e01003e011810100321e24050802101860edc00680670006106c06a804b001e07ac00a80a8801f19f401180190f120034033804b049e035408080a10042030c1db86610156061c3a480030836013c04a80dd02c2051c056880501521f7c38780b5060e003a010c01f0046006400680ab0f12019c08080a1030e1d24001841b0792)) (q (ReplayFast.packedGroup 1 0xfe41fd8005048e075c0088007002a0822002c0010a6a000400f80130386003c04c80a30126075c0048071207202dc31b80050046152c2cd81590e86) (ReplayFast.packedGroup 0 0x181d30001000e00081d70022000c00080130036007c25580a3088a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27957 : (runProg 6 (evenMask 217) (s27957,get4 s27957 0) p27957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z4687,Z930,Z930⟩,⟨Z1763,Z5620,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6564,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z139,Z3761,Z139,Z139⟩,⟨Z1149,(R Z4972 u12 12),Z1149,Z1149⟩,⟨Z1976,Z5968,Z1976,Z1976⟩,⟨(R u56 Z2795 56),(R Z7110 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5127,Z1368,Z1368⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨(R Z3022 u60 60),(R Z7673 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z615,Z4403,Z615,Z615⟩,⟨(R u93 Z1499 93),(R Z5371 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6412,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R Z4912 u12 12),Z979,Z979⟩,⟨(R u100 Z1851 100),Z5718,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3857,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1197 u88 88),(R (R Z4994 u12 12) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2038 56),Z6008,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7246,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z491,Z4211,Z491,Z491⟩,⟨Z1407,(R Z5193 u20 20),Z1407,Z1407⟩,⟨(R u124 Z2271 124),Z6196,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3043,Z7808,Z3043,Z3043⟩⟩,⟨⟨Z724,(R Z4483 u103 103),Z724,Z724⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R Z6450 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,(R Z4931 u12 12),Z1035,Z1035⟩,⟨(R u100 Z1868 100),Z5745,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6642,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4055 u12 12),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1293 93),(R Z5027 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6050,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7372,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R Z4270 u20 20),Z531,Z531⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u109 Z2313 109),(R Z6246 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4535,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1581 93),Z5489,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R Z6482 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z4952 u12 12),Z1101,Z1101⟩,⟨Z1945,Z5856,Z1945,Z1945⟩,⟨(R u56 Z2749 56),Z6683,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4091 u12 12) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1341,(R Z5056 u12 12),Z1341,Z1341⟩,⟨Z2186,Z6088,Z2186,Z2186⟩,⟨Z2979,Z7544,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z592 80),Z4316,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u29 Z1483 29),(R Z5328 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5540,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6534,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z4703,Z934,Z934⟩,⟨(R Z1787 u36 36),Z5646,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2555 113),Z6578,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3773,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1160,(R Z4978 u12 12),Z1160,Z1160⟩,⟨Z1984,(R Z5982 u88 88),Z1984,Z1984⟩,⟨Z2828,Z7175,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨(R u124 Z3028 124),Z7688,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4428,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5388 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6420,Z2382,Z2382⟩,(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z4916 u12 12),Z984,Z984⟩,⟨(R u100 Z1856 100),Z5724,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2603 113),Z6614,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1205 56),(R Z5001 u12 12),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z6016,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7267,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z502,Z4231,Z502,Z502⟩,⟨Z1411,Z5217,Z1411,Z1411⟩,⟨(R u100 Z2277 100),Z6208,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3081 124),Z7835,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4506,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),Z5443,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u64 Z2452 64),(R Z6458 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R (R Z4937 u12 12) u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1886 45),Z5797,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u124 (R u100 Z2674 100) 124),Z6658,(R u124 (R u100 Z2674 100) 124),(R u124 (R u100 Z2674 100) 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4062 u12 12),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1315,(R (R Z5031 u12 12) u103 103),Z1315,Z1315⟩,⟨Z2156,Z6058,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7498,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R Z4280 u20 20),Z542,Z542⟩,⟨(R u124 Z1452 124),(R Z5287 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2317 109),Z6254,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z815 80),Z4548,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u93 Z1592 93),Z5502,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6494,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3726,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R Z4957 u12 12),Z1114,Z1114⟩,⟨Z1957,Z5899,Z1957,Z1957⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),(R Z4096 u12 12),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1348,(R Z5076 u20 20),Z1348,Z1348⟩,⟨Z2197,Z6102,Z2197,Z2197⟩,⟨(R u124 Z2986 124),Z7608,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4338 u103 103),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u93 Z1487 93),(R Z5333 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6372,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3209⟩,⟨⟨Z883,(R Z4628 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6540,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),Z4732,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1811,Z5658,Z1811,Z1811⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z173 72),Z3823,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1170,(R (R Z4983 u12 12) u103 103),Z1170,Z1170⟩,⟨Z1996,Z5992,Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),Z7202,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨Z1391,Z5147,Z1391,Z1391⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨(R u124 Z3032 124),Z7739,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5401 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z1018,(R Z4922 u12 12),Z1018,Z1018⟩,⟨(R u100 Z1860 100),(R Z5730 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2613 113),Z6622,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1254,(R Z5006 u12 12),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6024,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2853 56),Z7307,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z508,(R Z4256 u20 20),Z508,Z508⟩,⟨(R (R Z1434 u12 12) u20 20),Z5242,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u100 Z2283 100),Z6216,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u124 Z3088 124)⟩,⟨⟨Z767,(R Z4523 u103 103),Z767,Z767⟩,⟨(R u29 Z1556 29),Z5458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2474 80),(R Z6466 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1056 29),(R (R Z4941 u12 12) u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,(R Z5818 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6666,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R Z4074 u12 12),Z291,Z291⟩,⟨Z1323,(R Z5037 u12 12),Z1323,Z1323⟩,⟨Z2161,Z6070,Z2161,Z2161⟩,⟨Z2963,Z7514,Z2963,Z2963⟩⟩,⟨⟨Z554,(R Z4294 u20 20),Z554,Z554⟩,⟨Z1456,Z5306,Z1456,Z1456⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4590 u103 103),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1604,(R Z5524 u103 103),Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z6506,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,(R Z4961 u12 12),Z1121,Z1121⟩,⟨Z1967,Z5939,Z1967,Z1967⟩,⟨(R Z2781 u120 120),Z6951,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4103 u12 12),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,(R Z5087 u20 20),Z1353,Z1353⟩,⟨Z2204,(R Z6122 u88 88),Z2204,Z2204⟩,⟨Z2990,(R Z7646 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z602 80),Z4362,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u93 Z1491 93),(R Z5339 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6386,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z920,Z4651,Z920,Z920⟩,⟨(R Z1734 u36 36),Z5580,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z4907 u12 12),Z969,Z969⟩,⟨(R u100 Z1847 100),(R Z5682 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2579 49),Z6594,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3852,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1193,(R Z4989 u12 12),Z1193,Z1193⟩,⟨Z2003,Z6000,Z2003,Z2003⟩,⟨(R u56 Z2841 56),Z7225,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z478,(R Z4190 u20 20),Z478,Z478⟩,⟨Z1400,(R Z5167 u103 103),Z1400,Z1400⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z6188 u88 88),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3037,Z7789,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z708 80),Z4467,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1527 93),(R Z5417 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6436,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R Z4926 u12 12),Z1025,Z1025⟩,⟨(R u100 Z1864 100),Z5737,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2617 113),Z6634,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,(R Z3942 u103 103),Z267,Z267⟩,⟨(R u93 Z1281 93),(R (R Z5021 u12 12) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7321,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z512,(R Z4262 u20 20),Z512,Z512⟩,⟨Z1440,(R Z5260 u103 103),Z1440,Z1440⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6228,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u80 Z806 80),Z4531,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1566 29),Z5474,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z6474 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u93 Z1082 93),(R (R Z4946 u12 12) u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R Z5831 u103 103),Z1936,Z1936⟩,⟨Z2734,Z6678,Z2734,Z2734⟩⟩,⟨⟨Z315,(R Z4080 u12 12),Z315,Z315⟩,⟨Z1329,(R Z5045 u12 12),Z1329,Z1329⟩,⟨Z2182,Z6080,Z2182,Z2182⟩,⟨(R u124 Z2973 124),Z7540,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z561,(R Z4308 u20 20),Z561,Z561⟩,⟨(R u29 Z1470 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨(R u80 Z826 80),Z4599,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1638 80),(R Z5534 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),Z6522,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R Z4967 u12 12),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨Z2785,Z7029,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4116 u12 12),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2211,Z6134,Z2211,Z2211⟩,⟨Z3012,(R Z7663 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z607,Z4388,Z607,Z607⟩,⟨(R u93 Z1495 93),(R Z5361 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R Z6402 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨Z924,Z4668,Z924,Z924⟩,⟨(R u100 Z1750 100),Z5602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2531 49),Z6556,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,Z4691,Z931,Z931⟩,⟨Z1765,(R Z5627 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6570,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1154,(R Z4973 u12 12),Z1154,Z1154⟩,⟨Z1978,Z5974,Z1978,Z1978⟩,⟨(R u56 Z2796 56),Z7148,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z429,(R Z4128 u20 20),Z429,Z429⟩,⟨Z1369,Z5133,Z1369,Z1369⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R Z3023 u60 60),(R Z7678 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨Z1500,(R Z5372 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6414,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z4913 u12 12) u103 103),Z980,Z980⟩,⟨(R u100 Z1852 100),Z5719,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2590 49),Z6608,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3861,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R Z1198 u88 88),(R Z4995 u12 12),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2044 56),Z6010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2846 56),Z7257,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,Z4212,Z499,Z499⟩,⟨Z1408,(R Z5194 u20 20),Z1408,Z1408⟩,⟨(R u100 Z2273 100),Z6198,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3044,Z7810,Z3044,Z3044⟩⟩,⟨⟨Z741,Z4486,Z741,Z741⟩,⟨(R u93 Z1533 93),Z5432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2424 109),(R Z6451 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R Z4932 u12 12),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1869 100),Z5746,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u124 Z2663 124),Z6646,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4057 u12 12) u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1299 93),(R Z5028 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7383,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4271 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u124 Z1448 124),Z5267,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2314 109),(R Z6247 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4536,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z6484 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R Z4953 u12 12),Z1107,Z1107⟩,⟨Z1946,Z5862,Z1946,Z1946⟩,⟨(R u56 Z2750 56),Z6684,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4092 u12 12) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1342,Z5062,Z1342,Z1342⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨(R u124 Z2983 124),Z7559,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z593,Z4327,Z593,Z593⟩,⟨(R u93 Z1484 93),(R Z5329 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6362,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4623 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5541,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6535,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4706,Z936,Z936⟩,⟨(R Z1788 u36 36),Z5652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2556 113),Z6580,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3793,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1165,(R Z4979 u12 12),Z1165,Z1165⟩,⟨Z1987,(R Z5984 u88 88),Z1987,Z1987⟩,⟨Z2831,Z7177,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5142,Z1381,Z1381⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨(R u124 Z3029 124),Z7725,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4439 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5389 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z6422,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R Z4919 u12 12),Z985,Z985⟩,⟨(R u100 Z1857 100),(R Z5725 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2604 113),Z6616,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R Z5003 u12 12),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u72 Z2071 72),Z6018,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2850 56),Z7272,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z505,Z4235,Z505,Z505⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u124 Z2278 124),Z6210,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3082 124),Z7844,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4510,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R Z2457 u16 16),(R Z6460 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R (R Z4938 u12 12) u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z5802,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z287 72),(R Z4066 u12 12),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,(R (R Z5034 u12 12) u103 103),Z1316,Z1316⟩,⟨Z2157,Z6060,Z2157,Z2157⟩,⟨Z2942,Z7499,Z2942,Z2942⟩⟩,⟨⟨Z546,(R (R Z4282 u20 20) u103 103),Z546,Z546⟩,⟨Z1453,Z5293,Z1453,Z1453⟩,⟨(R u109 Z2318 109),Z6258,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4550,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1593 93),Z5510,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6498,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R (R Z4958 u12 12) u103 103),Z1117,Z1117⟩,⟨Z1962,(R Z5907 u88 88),Z1962,Z1962⟩,⟨Z2777,Z6704,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4098 u12 12),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1349,(R Z5077 u20 20),Z1349,Z1349⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u124 Z2987 124),Z7625,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z598 80),(R Z4340 u103 103),(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u93 Z1488 93),(R Z5334 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6374,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨(R Z904 u20 20),(R Z4631 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6542,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z4904 u12 12),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z5661,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3830,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1172,(R Z4984 u12 12),Z1172,Z1172⟩,⟨Z1998,Z5994,Z1998,Z1998⟩,⟨(R (R Z2837 u103 103) u120 120),Z7207,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,⟨Z1394,Z5158,Z1394,Z1394⟩,⟨Z2243,Z6182,Z2243,Z2243⟩,⟨(R u124 Z3033 124),Z7743,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4451,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5406 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),Z6430,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R Z4923 u12 12),Z1019,Z1019⟩,⟨(R u100 Z1861 100),(R Z5731 u103 103),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2614 113),Z6624,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3882,Z255,Z255⟩,⟨(R u29 Z1255 29),(R Z5007 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7312,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z509,(R Z4258 u20 20),Z509,Z509⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5247,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u124 Z2284 124),Z6218,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 Z3092 124)⟩,⟨⟨Z768,(R Z4524 u103 103),Z768,Z768⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2476 80),(R Z6468 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R (R Z4943 u12 12) u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,(R Z5823 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6668,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R Z4075 u12 12),Z292,Z292⟩,⟨Z1324,(R Z5040 u12 12),Z1324,Z1324⟩,⟨Z2176,Z6072,Z2176,Z2176⟩,⟨Z2965,Z7523,Z2965,Z2965⟩⟩,⟨⟨Z558,(R Z4295 u20 20),Z558,Z558⟩,⟨(R u124 Z1457 124),(R Z5313 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2322 109),Z6274,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4591 u103 103),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6510,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z4964 u12 12),Z1140,Z1140⟩,⟨Z1968,Z5942,Z1968,Z1968⟩,⟨(R Z2782 u120 120),(R Z6974 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4104 u12 12),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨Z2207,(R Z6124 u88 88),Z2207,Z2207⟩,⟨Z2991,(R Z7648 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z603 80),Z4367,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u93 Z1492 93),(R Z5343 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6390,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3259 u128 128)⟩,⟨⟨Z921,Z4652,Z921,Z921⟩,⟨(R Z1735 u36 36),Z5599,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2528 49),Z6550,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z4908 u12 12),Z970,Z970⟩,⟨(R u100 Z1848 100),Z5700,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2586 49),Z6596,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z181,Z3854,Z181,Z181⟩,⟨Z1194,(R Z4990 u12 12),Z1194,Z1194⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7227 u88 88),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4194,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),Z6190,(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨Z3038,Z7798,Z3038,Z3038⟩⟩,⟨⟨Z714,Z4471,Z714,Z714⟩,⟨(R u93 Z1528 93),Z5419,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,(R Z4928 u12 12),Z1029,Z1029⟩,⟨(R u100 Z1865 100),Z5738,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2626,Z6636,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u8 8),(R Z4050 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5022 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7332 u88 88),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z524,(R Z4264 u20 20),Z524,Z524⟩,⟨(R u124 Z1443 124),Z5261,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),Z6238,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u80 Z807 80),Z4532,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1567 29),Z5476,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),(R Z6476 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u93 Z1083 93),(R (R Z4947 u12 12) u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z5845,Z1937,Z1937⟩,⟨(R u56 Z2736 56),Z6680,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z316,(R Z4087 u12 12),Z316,Z316⟩,⟨Z1330,(R Z5046 u12 12),Z1330,Z1330⟩,⟨Z2183,Z6082,Z2183,Z2183⟩,⟨(R u124 Z2975 124),Z7541,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,(R Z4310 u20 20),Z562,Z562⟩,⟨(R u29 Z1474 29),(R Z5321 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6352,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z830,Z4603,Z830,Z830⟩,⟨(R u80 Z1644 80),Z5535,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),Z6524,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R Z4968 u12 12),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R Z2786 u120 120),Z7042,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4118 u12 12),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2212,Z6138,Z2212,Z2212⟩,⟨Z3018,(R Z7667 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z608 80),(R Z4390 u103 103),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u93 Z1496 93),(R Z5364 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R Z6404 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z925,Z4671,Z925,Z925⟩,⟨(R u100 Z1751 100),Z5603,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2532 49),Z6558,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4692,Z932,Z932⟩,⟨Z1782,Z5637,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z6572,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3765,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1155,(R Z4974 u12 12),Z1155,Z1155⟩,⟨Z1982,Z5978,Z1982,Z1982⟩,⟨(R u56 Z2797 56),Z7165,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5139,Z1370,Z1370⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨(R Z3024 u60 60),(R Z7679 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4416,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5383 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z6416,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R Z4914 u12 12),Z981,Z981⟩,⟨(R u100 Z1854 100),Z5720,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2591 49),Z6610,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3866,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1199 u88 88),(R Z4997 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6012,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u56 Z2847 56),Z7258,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,(R Z4223 u103 103),Z500,Z500⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨(R u124 Z2274 124),Z6202,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3051,Z7825,Z3051,Z3051⟩⟩,⟨⟨Z742,Z4494,Z742,Z742⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R Z6454 u88 88),Z2435,Z2435⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R Z4935 u12 12),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1870 100),Z5752,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6654,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z282,(R (R Z4058 u12 12) u20 20),Z282,Z282⟩,⟨Z1304,(R (R Z5029 u12 12) u103 103),Z1304,Z1304⟩,⟨Z2152,(R Z6054 u88 88),Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4277 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1449 124),Z5280,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),(R Z6248 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u80 Z813 80),Z4546,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),Z5497,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),(R Z6486 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R Z4954 u12 12),Z1108,Z1108⟩,⟨Z1948,Z5868,Z1948,Z1948⟩,⟨Z2754,Z6692,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z332 72),(R Z4094 u12 12),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1344,Z5068,Z1344,Z1344⟩,⟨Z2188,Z6092,Z2188,Z2188⟩,⟨(R u124 Z2984 124),(R Z7570 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z594,Z4334,Z594,Z594⟩,⟨(R u93 Z1485 93),(R Z5331 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4624 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z957 u20 20),Z4707,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1789 u36 36),Z5654,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2557 113),Z6582,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3794,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1167,(R Z4980 u12 12),Z1167,Z1167⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,⟨(R (R Z2834 u103 103) u120 120),Z7185,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨(R u124 Z3030 124),Z7733,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5391 u20 20) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),Z6424,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z4920 u12 12),Z986,Z986⟩,⟨(R u100 Z1858 100),(R Z5726 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),Z6618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),(R (R Z5004 u12 12) u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u100 (R u72 Z2074 72) 100),Z6020,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7273,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z506,Z4251,Z506,Z506⟩,⟨Z1413,Z5230,Z1413,Z1413⟩,⟨(R u124 Z2280 124),Z6212,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3086 124),Z7846,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z750,Z4519,Z750,Z750⟩,⟨(R u29 Z1554 29),(R Z5456 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2468 80),(R Z6462 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R (R Z4939 u12 12) u20 20),Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z5809,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6662,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4067 u12 12),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1321,(R (R Z5035 u12 12) u103 103),Z1321,Z1321⟩,⟨Z2158,Z6062,Z2158,Z2158⟩,⟨Z2946,(R Z7504 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z547,(R Z4288 u20 20),Z547,Z547⟩,⟨(R u124 Z1454 124),Z5298,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2319 109),Z6262,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4551,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3732,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1118,(R Z4959 u12 12),Z1118,Z1118⟩,⟨Z1963,Z5915,Z1963,Z1963⟩,⟨Z2778,Z6798,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z383 72),(R Z4099 u12 12),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,(R Z5079 u20 20),Z1350,Z1350⟩,⟨Z2199,Z6114,Z2199,Z2199⟩,⟨(R u124 Z2988 124),(R Z7638 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z599,Z4347,Z599,Z599⟩,⟨(R u93 Z1489 93),(R Z5335 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6378,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z906 u20 20),(R Z4643 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6544,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z4905 u12 12) u20 20),Z967,Z967⟩,⟨(R u100 Z1845 100),Z5662,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2577 49),Z6590,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z175,Z3843,Z175,Z175⟩,⟨Z1187,(R Z4985 u12 12),Z1187,Z1187⟩,⟨Z1999,Z5996,Z1999,Z1999⟩,⟨(R (R Z2838 u103 103) u120 120),Z7216,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z4171,Z466,Z466⟩,⟨Z1395,Z5160,Z1395,Z1395⟩,⟨(R (R Z2263 u36 36) u60 60),Z6184,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3034 124),Z7761,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4462,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5410 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6432,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z4924 u12 12),Z1023,Z1023⟩,⟨(R u100 Z1862 100),Z5733,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2615 113),Z6630,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3885,Z256,Z256⟩,⟨(R u29 Z1266 29),(R Z5010 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z6032,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7317,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z510,(R Z4260 u20 20),Z510,Z510⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5253,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6220,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,(R u124 Z3093 124)⟩,⟨⟨Z776,Z4527,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5462,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2479 80),(R Z6470 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4944 u12 12) u20 20) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R Z5826 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6674,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,(R Z4078 u12 12),Z298,Z298⟩,⟨Z1327,(R Z5041 u12 12),Z1327,Z1327⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨(R Z2967 u60 60),Z7531,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z559,(R Z4296 u20 20),Z559,Z559⟩,⟨(R u124 Z1459 124),(R Z5316 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2323 109),Z6278,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z822 80),Z4595,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u64 Z1624 64),Z5530,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R Z4965 u12 12),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R Z6976 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4114 u12 12),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨Z2997,(R Z7661 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z604 80),Z4379,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u93 Z1493 93),(R Z5351 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z922,Z4655,Z922,Z922⟩,⟨(R Z1736 u36 36),(R Z5600 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2529 49),Z6552,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z4909 u12 12),Z971,Z971⟩,⟨(R u100 Z1849 100),Z5701,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2587 49),Z6602,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3855,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1195 u88 88),(R Z4991 u12 12),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,Z6004,Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R Z7233 u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z488,Z4196,Z488,Z488⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6192,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨Z3041,Z7803,Z3041,Z3041⟩⟩,⟨⟨Z715,Z4472,Z715,Z715⟩,⟨(R u93 Z1530 93),Z5420,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6442,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z4929 u12 12) u103 103),Z1030,Z1030⟩,⟨(R u100 Z1866 100),Z5741,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2628,Z6638,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),(R Z4051 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5023 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z6040,Z2145,Z2145⟩,⟨(R u56 Z2859 56),(R Z7335 u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z525,(R Z4265 u20 20),Z525,Z525⟩,⟨Z1444,Z5262,Z1444,Z1444⟩,⟨(R u45 Z2306 45),Z6242,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4533,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u29 Z1569 29),(R Z5482 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),(R Z6478 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z4950 u12 12) u20 20),Z1095,Z1095⟩,⟨Z1940,Z5846,Z1940,Z1940⟩,⟨(R u56 Z2746 56),Z6681,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z320,(R Z4088 u12 12),Z320,Z320⟩,⟨Z1335,(R Z5049 u12 12),Z1335,Z1335⟩,⟨Z2184,Z6084,Z2184,Z2184⟩,⟨(R u124 Z2976 124),Z7542,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z563,(R Z4312 u20 20),Z563,Z563⟩,⟨(R u29 Z1476 29),(R Z5322 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),(R Z6354 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3183⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5536,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2516 113),Z6526,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),(R Z4970 u12 12),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5964,Z1974,Z1974⟩,⟨Z2787,Z7087,Z2787,Z2787⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4119 u12 12),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨Z2215,Z6142,Z2215,Z2215⟩,⟨(R Z3020 u60 60),(R Z7668 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4392 u103 103),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u93 Z1497 93),(R Z5366 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z926,Z4672,Z926,Z926⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6560,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4702,Z933,Z933⟩,⟨Z1783,Z5645,Z1783,Z1783⟩,⟨(R u113 Z2554 113),Z6574,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3767,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1158,(R Z4977 u12 12),Z1158,Z1158⟩,⟨Z1983,Z5980,Z1983,Z1983⟩,⟨Z2807,Z7174,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5140 u103 103),Z1376,Z1376⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨(R u124 Z3026 124),(R Z7680 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5385 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z6418,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z4915 u12 12),Z983,Z983⟩,⟨(R u100 Z1855 100),Z5723,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R Z5000 u12 12),Z1203,Z1203⟩,⟨(R u100 Z2067 100),Z6014,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7265,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z501,Z4227,Z501,Z501⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6204,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3080 124),Z7833,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4495,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5438,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2447 64),(R Z6456 u88 88),(R u64 Z2447 64),(R u64 Z2447 64)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R Z4936 u12 12),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5791 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 Z2669 124),Z6656,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4060 u12 12) u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R (R Z5030 u12 12) u103 103),Z1307,Z1307⟩,⟨Z2155,(R Z6056 u88 88),Z2155,Z2155⟩,⟨(R u113 Z2933 113),Z7493,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R Z4278 u20 20),Z541,Z541⟩,⟨Z1450,(R Z5286 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2316 109),Z6250,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4547,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u93 Z1590 93),Z5501,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),(R Z6488 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3725,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R Z4955 u12 12),Z1111,Z1111⟩,⟨Z1956,Z5879,Z1956,Z1956⟩,⟨Z2768,Z6694,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z334 72),(R Z4095 u12 12),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1347,(R Z5074 u20 20),Z1347,Z1347⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u124 Z2985 124),Z7588,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z596 80),Z4336,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u93 Z1486 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6368,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6538,Z2522,Z2522⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z958 u20 20),Z4731,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1799 100),(R Z5655 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3799,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1169,(R Z4982 u12 12),Z1169,Z1169⟩,⟨Z1995,Z5990,Z1995,Z1995⟩,⟨(R Z2835 u120 120),Z7186,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,⟨Z1386,Z5146,Z1386,Z1386⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨(R u124 Z3031 124),Z7734,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4447,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6426,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R Z4921 u12 12) u20 20),Z988,Z988⟩,⟨(R u100 Z1859 100),(R Z5727 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5005 u12 12),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨(R u56 Z2852 56),Z7285,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z507,(R Z4254 u20 20),Z507,Z507⟩,⟨Z1414,Z5236,Z1414,Z1414⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6214,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u80 Z755 80),Z4520,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5457,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2470 80),(R Z6464 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z4940 u12 12) u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5810,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z6664,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4070 u12 12),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1322,(R Z5036 u12 12),Z1322,Z1322⟩,⟨Z2159,Z6066,Z2159,Z2159⟩,⟨Z2952,(R Z7507 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z548,(R Z4292 u20 20),Z548,Z548⟩,⟨(R u124 Z1455 124),Z5305,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2320 109),Z6270,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 Z819 80),Z4552,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1595 93),Z5521,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6504,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,(R Z4960 u12 12),Z1119,Z1119⟩,⟨Z1966,Z5935,Z1966,Z1966⟩,⟨Z2780,Z6876,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4102 u12 12),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1351,(R Z5083 u20 20),Z1351,Z1351⟩,⟨Z2203,Z6118,Z2203,Z2203⟩,⟨Z2989,(R Z7644 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z601,Z4351,Z601,Z601⟩,⟨(R u93 Z1490 93),(R Z5338 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6382,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3237⟩,⟨⟨(R Z907 u20 20),(R Z4644 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6546,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,(R Z4906 u12 12),Z968,Z968⟩,⟨(R u100 Z1846 100),Z5675,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2578 49),Z6592,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3847,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1192,(R Z4986 u12 12),Z1192,Z1192⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨(R Z2839 u103 103),Z7224,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z469,Z4187,Z469,Z469⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6186 u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u124 Z3035 124),Z7771,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4466,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5411 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2397 45),Z6434,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,(R Z4925 u12 12),Z1024,Z1024⟩,⟨(R u100 Z1863 100),Z5736,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2616 113),Z6632,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z265,(R Z3911 u20 20),Z265,Z265⟩,⟨(R u29 Z1267 29),(R Z5011 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z6034,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2856 56),Z7318,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z511,(R Z4261 u20 20),Z511,Z511⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5259,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u124 Z2287 124),Z6224,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4528,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1565 29),Z5463,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u128 128),(R Z6472 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z4945 u12 12) u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1935,(R Z5830 u103 103),Z1935,Z1935⟩,⟨Z2731,Z6676,Z2731,Z2731⟩⟩,⟨⟨Z300,(R Z4079 u12 12),Z300,Z300⟩,⟨Z1328,(R Z5042 u12 12),Z1328,Z1328⟩,⟨Z2178,Z6078,Z2178,Z2178⟩,⟨(R Z2970 u60 60),Z7539,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z560,(R Z4306 u20 20),Z560,Z560⟩,⟨Z1460,(R Z5318 u20 20),Z1460,Z1460⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4596,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1627 u16 16),Z5533,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6518,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R Z4966 u12 12),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨(R Z2784 u120 120),(R Z6978 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4115 u12 12),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨Z2999,(R Z7662 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z606,Z4386,Z606,Z606⟩,⟨(R u93 Z1494 93),(R Z5354 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z923,Z4667,Z923,Z923⟩,⟨(R u100 Z1749 100),Z5601,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z4910 u12 12),Z972,Z972⟩,⟨(R u100 Z1850 100),(R Z5717 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3856,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1196 u88 88),(R Z4993 u12 12),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2033 56),Z6006,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2844 56),(R Z7235 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z489,Z4209,Z489,Z489⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨(R u100 Z2270 100),Z6194,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3042,Z7804,Z3042,Z3042⟩⟩,⟨⟨Z722,(R Z4482 u103 103),Z722,Z722⟩,⟨(R u93 Z1531 93),(R Z5423 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6444,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z4930 u12 12),Z1031,Z1031⟩,⟨(R u100 Z1867 100),Z5742,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6640,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4054 u12 12),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1292 93),(R Z5024 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,Z6046,Z2146,Z2146⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7338 u88 88),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z528,(R Z4266 u20 20),Z528,Z528⟩,⟨(R u124 Z1446 124),Z5263,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2312 45),Z6244,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u80 Z809 80),Z4534,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u93 Z1580 93),(R Z5483 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R Z6480 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1098,(R (R Z4951 u12 12) u20 20),Z1098,Z1098⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u56 Z2748 56),Z6682,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4090 u12 12) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1337,(R Z5050 u12 12),Z1337,Z1337⟩,⟨Z2185,Z6086,Z2185,Z2185⟩,⟨Z2978,Z7543,Z2978,Z2978⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨(R u29 Z1477 29),(R Z5327 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5537,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6528,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z4971 u12 12) u103 103),Z1148,Z1148⟩,⟨Z1975,Z5966,Z1975,Z1975⟩,⟨(R u56 Z2789 56),Z7099,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z406,(R Z4120 u12 12),Z406,Z406⟩,⟨Z1360,Z5122,Z1360,Z1360⟩,⟨Z2223,Z6146,Z2223,Z2223⟩,⟨(R Z3021 u60 60),(R Z7669 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z611,Z4395,Z611,Z611⟩,⟨(R u93 Z1498 93),(R Z5368 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6410,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3268 64)⟩,⟨⟨Z927,Z4675,Z927,Z927⟩,⟨Z1756,Z5607,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6562,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27957 ok27957)
