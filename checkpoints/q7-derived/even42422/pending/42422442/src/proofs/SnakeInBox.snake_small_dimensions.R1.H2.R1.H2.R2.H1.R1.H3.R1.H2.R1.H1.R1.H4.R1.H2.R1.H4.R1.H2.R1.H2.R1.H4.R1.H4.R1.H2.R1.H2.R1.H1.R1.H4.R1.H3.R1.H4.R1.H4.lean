import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s39113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529086) (lf 8560262102494514708488) (lf 57349)) (node (lf 119309428007063) (lf 85766202220572) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717040857240) (lf 783709902341521432) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610110881991) (lf 963882476215304256) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1677860873) (lf 3375413) (lf 1062930883168043028) (lf 1677860873)) (node (lf 3691372583) (lf 98966986031156) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943860034904130) (lf 6715398554930970476572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8389369933) (lf 1130481581190922252) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154255887) (lf 3440987) (lf 8781532974780047196196) (lf 3154255887)) (node (lf 1062952877763674276) (lf 116561319559252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 7822230229749414133804) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 91262686642203) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626131) (lf 783705504496336912) (lf 1044942872669356080) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 7527082309176361648144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 963865986091106350) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1130533263338471512) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1062926485121531916) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 89620667662364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 810731504266543128) (lf 1548459) (lf 1548459)) (node (lf 53332287348761) (lf 7896161336625625464904) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 900803498022609030) (lf 3350935) (lf 738672805482364950) (lf 900803498022609030)) (node (lf 3825606695) (lf 100066497888310) (lf 3825606695) (lf 3825606695)) (node (lf 5839069255) (lf 810733703289798684) (lf 5839069255) (lf 5839069255)) (node (lf 12986944728738600517712) (lf 738668412469018638) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5435957263) (lf 3342691) (lf 8781623046772594769956) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 10939777148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 7527172396562072010796) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 138002668585008) (lf 1908967) (lf 1908967))) (node (node (lf 7822230218758660702340) (lf 963859940119330832) (lf 8560172056890246201400) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 954842291477413904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 7527172400960118521908) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 6124985639985762959368) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 6789140487533087719438) (lf 4630683653)) (node (lf 4362313753) (lf 954857684640227372) (lf 4362313753) (lf 4362313753)) (node (lf 8389107765) (lf 7527172385566955733016) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 963886876812034132) (lf 14564384921) (lf 14564384921))) (node (node (lf 42333143965709) (lf 3293511) (lf 9002893895968383074326) (lf 42333143965709)) (node (lf 10920724719606016802824) (lf 10939531328) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259987013) (lf 7527172387765978988572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 137998641790996) (lf 1892547) (lf 1892547))) (node (node (lf 114908697043081) (lf 3277175) (lf 7305739406784581795878) (lf 114908697043081)) (node (lf 3288719405) (lf 6420169578360718196752) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 6715425586424339398702) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 1062950674377408539) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118207768879239) (lf 774702703288090648) (lf 7674737355146901635140) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 954842294296150032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 98964503003188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896665) (lf 7969741112153366380552) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 9076861011850404134926) (lf 1543626759)) (node (lf 417827) (lf 963877534318641198) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 963853891597418520) (lf 1564855) (lf 1564855)) (node (lf 2056413) (lf 74775045472264) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 3424597) (lf 936838887815643172) (lf 95117487743109)) (node (lf 59926672416781) (lf 109959484866627) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 963856090486456348) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1130531059885998102) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509587) (lf 3441023) (lf 8781695105466144456742) (lf 46731190509587)) (node (lf 12148170899) (lf 7822194185559232315408) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 918829986595995694) (lf 5436399631) (lf 5436399631)) (node (lf 16040943791) (lf 972886377069330459) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346057) (lf 963877532842246168) (lf 8560262142076933308496) (lf 48929945346057)) (node (lf 1515577) (lf 702645111196188696) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 7896161326730020814902) (lf 1761367) (lf 1761367)) (node (lf 1777849) (lf 7969822176946659196936) (lf 1777849) (lf 1777849))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 6051171644292049518604) (lf 548869)) (node (lf 119309428007049) (lf 900809546141335580) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007677) (lf 7895990173451506008088) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 963886874261880896) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 8560117993903508357140) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 100066497396790) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 7822203199355556839452) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731956871) (lf 3318163) (lf 7969885242734605287460) (lf 9731956871)) (node (lf 1062952877763625100) (lf 117658683703382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 810742499382820908) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 819744752043212816) (lf 1044943972181000240) (lf 99516339658901)) (node (lf 101716973740197) (lf 810727106085814288) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 95665968349230) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415253) (lf 1130534363923857512) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1335435) (lf 3293449) (lf 7969876222341210996748) (lf 1335435)) (node (lf 103364630315148) (lf 107212853723164) (lf 103364630315148) (lf 103364630315148)) (node (lf 2056383) (lf 7822239225953552613400) (lf 2056383) (lf 2056383)) (node (lf 48933972287513) (lf 109959619280968) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 2885787659) (lf 3522881) (lf 8560027923010472411158) (lf 2885787659)) (node (lf 7046897703) (lf 109955995164736) (lf 7046897703) (lf 7046897703)) (node (lf 127008023060679) (lf 7822239228152575868956) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 1130504671069667342) (lf 876647) (lf 876647))) (node (node (lf 44531361882121) (lf 3260777) (lf 9076870031144286797860) (lf 44531361882121)) (node (lf 91277957943849737030778894) (lf 6420151563962208682000) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388921869) (lf 7822338316140471222316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908937) (lf 129749620228123) (lf 1908937) (lf 1908937))) (node (node (lf 47832447000599) (lf 79171280199696) (lf 7969885253729721565240) (lf 47832447000599)) (node (lf 1499191) (lf 79173293441040) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 900818889976905780) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 7969669054559328321544) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074084997) (lf 3211543) (lf 7969732108252646506510) (lf 11074084997)) (node (lf 6510092317) (lf 94568939520044) (lf 6510092317) (lf 6510092317)) (node (lf 12685058221) (lf 900803496814116888) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 116556689277012) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217805837) (lf 3440973) (lf 747687701318516772) (lf 42334217805837)) (node (lf 7181033515) (lf 8322048064) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 900805695703154716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 1130517865612050452) (lf 1925283) (lf 1925283))) (node (node (lf 114358941237388) (lf 3187075) (lf 8707691956389057855526) (lf 114358941237388)) (node (lf 3288719377) (lf 7379400270195359711248) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 7896017207143898185774) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 891820483057057819) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282159239) (lf 810731500307120152) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 101717107859607) (lf 79173159485456) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 954863182198341686) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023609) (lf 828737101985349640) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 7231862348601457147924) (lf 4765048839)) (node (lf 1466531) (lf 107214061436974) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 6420241642551826022428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1728715) (lf 1130511267736879112) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 3408215) (lf 1098968476816900132) (lf 112711552868493)) (node (lf 90673421184014633310388236) (lf 963882476215304259) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125765) (lf 85770363699228) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 107212852977692) (lf 882806686598234160) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 774698309201002512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449698319) (lf 95665833639982) (lf 7449698319) (lf 7449698319)) (node (lf 1958125) (lf 1130534361642156102) (lf 1958125) (lf 1958125))) (node (node (lf 5972893717) (lf 107212585041944) (lf 9003056061838852423768) (lf 5972893717)) (node (lf 4362543159) (lf 6641602569237720039448) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 963870382258569270) (lf 65426915254295) (lf 65426915254295)) (node (lf 1024123) (lf 7305793433487435923464) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 548875) (lf 3227907) (lf 738667307924226060) (lf 548875)) (node (lf 7969822186296669536392) (lf 954870333855924252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 6715425574329711493144) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 117654187327552) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 84122371432581) (lf 3506487) (lf 8560172037099036901396) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 900827140072210486) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 783712105525526556) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338135) (lf 1130511268005314572) (lf 6510338135) (lf 6510338135))) (node (node (lf 11745222791) (lf 3473761) (lf 9002902910864219226148) (lf 11745222791)) (node (lf 26941189316623) (lf 117656066375747) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 819749696624312364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 107212047908880) (lf 1062968266563715120) (lf 117110136316053)) (node (lf 103916265447573) (lf 7527091316375616405520) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 819754096549871668) (lf 14027432081) (lf 14027432081)) (node (lf 68727329300533) (lf 1130537662727225452) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 9076734909961325903884) (lf 7158066364012550996100)) (node (lf 990895282651824268) (lf 810742495423397932) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1126004373065187498) (lf 819738703521300504) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 12691760790363645214744) (lf 954875279644983372) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624254603) (lf 3227973) (lf 828744798566744086) (lf 13624254603)) (node (lf 7046832165) (lf 112163272884288) (lf 7046832165) (lf 7046832165)) (node (lf 1035945575462789314) (lf 819740902544556060) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106994141370981130044981282) (lf 1130531059349127182) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473609) (lf 3244397) (lf 936839987327270950) (lf 3288473609)) (node (lf 131404458746023) (lf 7379382255796850196496) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 7896161321232462676012) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 138005084799024) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044238889312262) (lf 107212048400400) (lf 7969930289725995352120) (lf 10256777044238889312262)) (node (lf 65424767508519) (lf 7822338300747308433424) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 918833288486420532) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 7305649318299359805448) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 9076536752677232869390) (lf 13221601413)) (node (lf 6510092305) (lf 819750800632234030) (lf 6510092305) (lf 6510092305)) (node (lf 1564735) (lf 918817895189413912) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 8456732768) (lf 761883) (lf 761883))) (node (node (lf 81000834017453136398098436) (lf 3359055) (lf 7674593222366639472676) (lf 81000834017453136398098436)) (node (lf 15772000427) (lf 13087260736) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 918820092333621276) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 1098959680723705876) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3416479) (lf 8781532975879558823974) (lf 1543675923)) (node (lf 35737416605713) (lf 702640713149677584) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 819750793988456494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 972885277557686299) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 83567380529176) (lf 8560262135479863541828) (lf 1253401)) (node (lf 105015642742935) (lf 6420169582758764707864) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 100064014368822) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007273) (lf 972852292208689160) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13355786375) (lf 3440941) (lf 8781388850795878055956) (lf 13355786375)) (node (lf 125906229502117) (lf 98966985769012) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 7379472334386467536924) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 1130517864806744072) (lf 1810525) (lf 1810525))) (node (node (lf 112711552966797) (lf 3178841) (lf 7674674287159932289060) (lf 112711552966797)) (node (lf 95119232770189) (lf 112163273048140) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 7527055302971760164908) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 891802890870751259) (lf 15369543845) (lf 15369543845))) (node (node (lf 83417800140907063963435012) (lf 684626312694005776) (lf 1044936275599491120) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 7527055287578597376016) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407054862) (lf 900815589428756526) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1958097) (lf 1044949469739221019) (lf 1958097) (lf 1958097))) (node (node (lf 3825410057) (lf 107212585287704) (lf 9076897092324469669996) (lf 3825410057)) (node (lf 35737953542169) (lf 7527046284777389129752) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232641372183) (lf 100064014630966) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329366077) (lf 8707745983091911983112) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8560027917512914272268) (lf 1204357)) (node (lf 1286173) (lf 85768349704220) (lf 1286173) (lf 1286173)) (node (lf 1007659) (lf 7822230218754297856024) (lf 1007659) (lf 1007659)) (node (lf 53332287348821) (lf 8456503360) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 684626317392527492) (lf 3391803) (lf 8560262109091584475156) (lf 684626317392527492)) (node (lf 3288653861) (lf 954870335600754742) (lf 3288653861) (lf 3288653861)) (node (lf 8412634141899923931268) (lf 7527082315773431414812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 1130533258238197772) (lf 8523604055) (lf 8523604055))) (node (node (lf 26939175854093) (lf 3162467) (lf 8781587017975575740452) (lf 26939175854093)) (node (lf 61026049810447) (lf 13087244384) (lf 61026049810447) (lf 61026049810447)) (node (lf 630859) (lf 963864884029161516) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 101158828245019) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136283269) (lf 918841536031588368) (lf 1108015258624950320) (lf 117110136283269)) (node (lf 103915996881045) (lf 819734305340571664) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 963869282075672628) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 9076428662987640897544) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 6051198666989325418510) (lf 4630585349)) (node (lf 14899724438) (lf 900814494413422636) (lf 14899724438) (lf 14899724438)) (node (lf 4362575901) (lf 963853888912883736) (lf 4362575901) (lf 4362575901)) (node (lf 14564384981) (lf 112158508318796) (lf 14564384981) (lf 14564384981))) (node (node (lf 1155085) (lf 3162439) (lf 7674674279463350894614) (lf 1155085)) (node (lf 3825606665) (lf 117658683621440) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 963856087936139292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163))) (node (node (lf 82209907429028706310520840) (lf 3195253) (lf 1071947978161651750) (lf 82209907429028706310520840)) (node (lf 1071952929991475342) (lf 684626314640162832) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344237589254090412032012) (lf 963864886713696300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130517868027969592) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 734172511369134104) (lf 9002983986652628320312) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 918813497277120528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 963869282746941492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 747672308155727880) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 8560172033800502018062) (lf 7231862348606289805445)) (node (lf 1335331) (lf 900815593925050414) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 954846692208443416) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 1130485978969063432) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293049483) (lf 3244369) (lf 9002758795676143108132) (lf 95118293049483)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 954848889352650780) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 1130504671606538262) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3539325) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 3691421747) (lf 6641602564839673528336) (lf 3691421747) (lf 3691421747)) (node (lf 5436432455) (lf 819750796135940142) (lf 5436432455) (lf 5436432455)) (node (lf 69826438324271) (lf 1130534361507938372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346069) (lf 918817891968114712) (lf 7969930297422576746566) (lf 48929945346069)) (node (lf 9076653869361651925142) (lf 7379400274593406222360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 7896125297933001785398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580601) (lf 1107960283043069960) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 7674593213570546450452) (lf 11208417415)) (node (lf 1026915284114751620) (lf 918833290969448500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 774704904257503260) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 1130533257969762312) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980976582794) (lf 3293529) (lf 7305793448880598712356) (lf 7527046286980976582794)) (node (lf 130304812884133) (lf 112163273293900) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 783720901618548780) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 1130531060825522212) (lf 7986815079) (lf 7986815079))) (node (node (lf 83418980840616371656237060) (lf 878287698908119056) (lf 1107986671322202160) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 783705508321542160) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 7896161322331974303790) (lf 5436448841) (lf 5436448841)) (node (lf 1908945) (lf 1130537660848177232) (lf 1908945) (lf 1908945))) (node (node (lf 101715094462613) (lf 810737553593761820) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 774702707113295896) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151126) (lf 963880277192015936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852565098911132447113276) (lf 8781541966586139164680) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 8707836055084459556872) (lf 90117)) (node (lf 101715094446217) (lf 89620667170844) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 7379481339386699038744) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 112156629106752) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 40133852274697) (lf 3391797) (lf 7231952420594004721684) (lf 40133852274697)) (node (lf 3154436103) (lf 98962489499700) (lf 3154436103) (lf 3154436103)) (node (lf 97926090784102505085681668) (lf 783712101364776988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 9002893903664964468772) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 116556554731587) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 7896017206044386557996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 137999849750566) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525670547) (lf 810737552788455440) (lf 1062957271447273520) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 7822230214356251344912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 963865986225324078) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 1130537661385048152) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1107962482066325516) (lf 1335431)) (node (lf 103914386137229) (lf 85770229014556) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056381) (lf 819738699360550936) (lf 2056381) (lf 2056381)) (node (lf 48934106505241) (lf 954873078608461896) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 900803498022609028) (lf 3375425) (lf 7231862349700968775702) (lf 900803498022609028)) (node (lf 3288653833) (lf 100063880175670) (lf 3288653833) (lf 3288653833)) (node (lf 6912925767) (lf 819740898383806492) (lf 6912925767) (lf 6912925767)) (node (lf 942181) (lf 1130493675953225742) (lf 942181) (lf 942181))) (node (node (lf 44533509398543) (lf 3178857) (lf 8781695104366632828964) (lf 44533509398543)) (node (lf 91277957880799342247591950) (lf 8456732739) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 7822320301741961707564) (lf 15772246155) (lf 15772246155)) (node (lf 15638257865) (lf 118753161773083) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957683957892) (lf 963849490866397200) (lf 8707746009480191049784) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 963849490866372624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 7822320306140008218676) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 6789068426640514777096) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 7231862345302922264590) (lf 4630814725)) (node (lf 6509797401) (lf 954870334929666092) (lf 6509797401) (lf 6509797401)) (node (lf 4094009373) (lf 7822320290746845429784) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 963886876946251860) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217707533) (lf 3424585) (lf 8560181045397803286550) (lf 42334217707533)) (node (lf 10920940896786848202760) (lf 6442999872) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 40136939708425) (lf 7822320292945868685340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 1130504671472320532) (lf 1892515) (lf 1892515))) (node (node (lf 79724123619464) (lf 3309943) (lf 7674674288259443916838) (lf 79724123619464)) (node (lf 35737416622125) (lf 6641530507245635469328) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 810743594733699118) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782161559) (lf 878296495538143256) (lf 7969885260326791331908) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 963849491537641488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 98964503232564) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896633) (lf 8560036922513145774088) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 6789077440436839301140) (lf 2617368583)) (node (lf 1351843) (lf 95663954444323) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 83571205996568) (lf 1564847) (lf 1564847)) (node (lf 1827027) (lf 137997836484616) (lf 1827027) (lf 1827027))) (node (node (lf 112709673787525) (lf 3473749) (lf 972867685371478052) (lf 112709673787525)) (node (lf 59926403915789) (lf 109964250038344) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 963856090620674076) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1130534358420930582) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801122323) (lf 3473791) (lf 9003056034351061729318) (lf 46732801122323)) (node (lf 16308936883) (lf 7895981161854204739600) (lf 16308936883) (lf 16308936883)) (node (lf 6376005647) (lf 954858784151830574) (lf 6376005647) (lf 6376005647)) (node (lf 16040911023) (lf 1130522267014070342) (lf 16040911023) (lf 16040911023))) (node (node (lf 48932092846103) (lf 83569326448664) (lf 8707908152260916215888) (lf 48932092846103)) (node (lf 35737953558581) (lf 702645113075236888) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106587207) (lf 954863183003811894) (lf 48934106587207) (lf 48934106587207)) (node (lf 15638143161) (lf 8560117987306438590472) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 666609713886167052) (lf 155655)) (node (lf 828746454143238280) (lf 900805692213452828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 783709904489005080) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 116554675683392) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 84122371432583) (lf 3359031) (lf 8707691946493453205524) (lf 84122371432583)) (node (lf 100617059360903) (lf 100060054945846) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 7895990175650529263644) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 137998104920076) (lf 14832738461) (lf 14832738461))) (node (node (lf 96216999387271) (lf 3375457) (lf 8560181053094384680996) (lf 96216999387271)) (node (lf 1433647) (lf 117654187327555) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 819749694476828716) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 1130517866820010022) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 878301992559493136) (lf 972891874627551280) (lf 117108525703317)) (node (lf 101716973740181) (lf 810727106220032016) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632368042000) (lf 819754092523339828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329415221) (lf 1130537662458789992) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597579) (lf 3326217) (lf 8560172032700990390284) (lf 1597579)) (node (lf 120956816359564) (lf 783720904101576748) (lf 120956816359564) (lf 120956816359564)) (node (lf 1466539) (lf 7896026202248525037592) (lf 1466539) (lf 1466539)) (node (lf 53332287234073) (lf 7896161338824648720460) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 2885804043) (lf 3547567) (lf 8781388851895389683734) (lf 2885804043)) (node (lf 7046750217) (lf 109964249595968) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 7896026204447548293148) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1130511268139532302) (lf 942183) (lf 942183))) (node (node (lf 3288473613) (lf 3309929) (lf 828753594659766310) (lf 3288473613)) (node (lf 96218744414351) (lf 6641512492847125954576) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 918828888426643500) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 138004547862576) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632912558071889926) (lf 107212048171024) (lf 8560181064089500958776) (lf 10256632912558071889926)) (node (lf 31339772796967) (lf 7527172381168909221904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 7822338320538517733428) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9076473698983914684424) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 3277079) (lf 8560027918612425900046) (lf 13221568645)) (node (lf 4362280977) (lf 94564442988588) (lf 4362280977) (lf 4362280977)) (node (lf 12685058205) (lf 7822338305145354944536) (lf 12685058205) (lf 12685058205)) (node (lf 977398781112287384) (lf 117656066457686) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 6789149506826970382372) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 13087244352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 900805695837372444) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 1130522263658627092) (lf 1990851) (lf 1990851))) (node (node (lf 114358941237384) (lf 3219847) (lf 7305793449980110340134) (lf 114358941237384)) (node (lf 35737416622097) (lf 7526974222785304559632) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 810743596881182766) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 891820486613844036) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429642887) (lf 819744752580083736) (lf 9076689904751377694788) (lf 14429642887)) (node (lf 135802102669479) (lf 79173293703184) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 963870381587300406) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 882780298319101960) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 7305649324896429572116) (lf 9597689991)) (node (lf 1351717) (lf 95665833664558) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 6641602571436743295004) (lf 1597507) (lf 1597507)) (node (lf 2056403) (lf 891787497707888648) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 3424599) (lf 1107975676205858852) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 963882483530252364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 6641611587432091074604) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 137999715532836) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 94568939282476) (lf 891813885987192880) (lf 46731190509573)) (node (lf 1482805) (lf 6641611572038928285712) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 95665967857710) (lf 7449665551) (lf 7449665551)) (node (lf 16040960209) (lf 1130537660177088582) (lf 16040960209) (lf 16040960209))) (node (node (lf 31337759285257) (lf 83571205759000) (lf 9076861052532334362712) (lf 31337759285257)) (node (lf 35737953558553) (lf 6715389545532692463640) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 963870384137617462) (lf 65426781003847) (lf 65426781003847)) (node (lf 1040507) (lf 7674728314962298044424) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 963859940924637212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417819) (lf 810731500105793560) (lf 417819) (lf 417819)) (node (lf 9076798002144061472918) (lf 117656066375744) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 110510650499205) (lf 3178809) (lf 9002893894868871446548) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 918834384642531382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 6715425576528734748700) (lf 117111747289221) (lf 117111747289221)) (node (lf 794719) (lf 1130512367516958732) (lf 794719) (lf 794719))) (node (node (lf 783705509597364358) (lf 3490145) (lf 9076689887159191650340) (lf 783705509597364358)) (node (lf 61026184060967) (lf 117656200593475) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 819749698503360556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 900799095143686160) (lf 1071975465952673840) (lf 99516339626117)) (node (lf 101716973625493) (lf 7822239221555506102288) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 819754096684089396) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1130538762238869612) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1089541) (lf 3260685) (lf 8560262104693537964044) (lf 1089541)) (node (lf 12819030159) (lf 94568939257900) (lf 12819030159) (lf 12819030159)) (node (lf 1548349) (lf 900803493190172696) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438467608) (lf 963882476886474828) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 11476787339) (lf 3260741) (lf 1107967979624464406) (lf 11476787339)) (node (lf 3825508361) (lf 116559171977280) (lf 3825508361) (lf 3825508361)) (node (lf 963880284776317062) (lf 900805692213428252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892581) (lf 1130533258372415502) (lf 1892581) (lf 1892581))) (node (node (lf 5435957257) (lf 3285391) (lf 972868784883105830) (lf 5435957257)) (node (lf 131403384938639) (lf 7526956208386795044880) (lf 131403384938639) (lf 131403384938639)) (node (lf 59929625468997) (lf 954857685445673004) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 138005219033136) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 89619862372368) (lf 8560226100085774745656) (lf 10268893331)) (node (lf 65424767508503) (lf 7896125277042280857616) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 954862083492184116) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 7674584199774221926408) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 6789149494732342476814) (lf 11074183301)) (node (lf 1297071878934036496) (lf 95668450885678) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4362592311) (lf 918817895323631640) (lf 4362592311) (lf 4362592311)) (node (lf 778267) (lf 138002668584987) (lf 778267) (lf 778267))) (node (node (lf 86321394720907) (lf 3408207) (lf 7969741127546529169444) (lf 86321394720907)) (node (lf 11745452171) (lf 918844286085726280) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 918820094212669468) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422724115) (lf 3441021) (lf 7969885243834116915238) (lf 3422724115)) (node (lf 4362477585) (lf 702640715028725776) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132620) (lf 7527091332868290822190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1130522266879852612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 107212584779800) (lf 8707908145663846449220) (lf 1677910037)) (node (lf 135801968320663) (lf 6641530511643681980440) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 7896107283534492270646) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007257) (lf 1044909887320358920) (lf 2007257) (lf 2007257)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 747678905225494548) (lf 10134610055)) (node (lf 125905692565637) (lf 98960543318068) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 7527046286976412385308) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 972852292208517128) (lf 6510321749) (lf 6510321749))) (node (node (lf 6346382602072256233604) (lf 3211609) (lf 7969822192339821985828) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 112158508154947) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 891802894427799588) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980732527781374738436) (lf 878285499884830736) (lf 1062950674377408560) (lf 83418980732527781374738436)) (node (lf 64324987412517) (lf 7822203192758487072784) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407022094) (lf 7822338317239982850094) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1941737) (lf 1130531063778312272) (lf 1941737) (lf 1941737))) (node (node (lf 5972893705) (lf 783715955829489692) (lf 5972893705) (lf 5972893705)) (node (lf 3825639449) (lf 7822194189957278826520) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 100064014860342) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 7674737322161552801800) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 891789696731316236) (lf 1335429)) (node (lf 1946329101) (lf 89620667432988) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558540946620442) (lf 7896017195049270280216) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 8456732736) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7379382255801213173892) (lf 3473723) (lf 9003056024455457079316) (lf 7379382255801213173892)) (node (lf 3825524773) (lf 100066497658934) (lf 3825524773) (lf 3825524773)) (node (lf 8412670170696942895236) (lf 7822230220953321111580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1040479) (lf 1130534357749841932) (lf 1040479) (lf 1040479))) (node (node (lf 1140973577) (lf 3195235) (lf 9002947946860493013028) (lf 1140973577)) (node (lf 34637770711055) (lf 10939777120) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 94564442964012) (lf 5167996939) (lf 5167996939)) (node (lf 15503777959) (lf 138001057775664) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 954842291477438480) (lf 7305793459875714990136) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 819734305474789392) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 98962489475124) (lf 7718232147) (lf 7718232147)) (node (lf 16443662549) (lf 6124958618387998687240) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 6051207674188580175886) (lf 1409392645)) (node (lf 14899724430) (lf 918828892922937388) (lf 14899724430) (lf 14899724430)) (node (lf 8389140541) (lf 83569326686232) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764505) (lf 112158642536524) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 24740957888523) (lf 3211591) (lf 7969822184643240591382) (lf 24740957888523)) (node (lf 7046897713) (lf 117653516083264) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 85768349941788) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131))) (node (node (lf 79724190736521) (lf 3309941) (lf 1098969576328527910) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 684626316519211024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827885064449117683724) (lf 94566322274348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478797) (lf 972878680487821339) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282175639) (lf 702645109250031640) (lf 9076770962947600744504) (lf 12282175639)) (node (lf 93696104730989123407855654) (lf 7896161305839299887120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 963869284625989684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 6789149491433807593480) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1105927) (lf 3178785) (lf 8560181040999756775438) (lf 1105927)) (node (lf 303139) (lf 918829986596020270) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 954846692342661144) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 1130493675550572552) (lf 1827037) (lf 1827037))) (node (node (lf 112710479093899) (lf 3293523) (lf 828752495148138532) (lf 112710479093899)) (node (lf 59926403964965) (lf 963880284506996808) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 954848891231698972) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1130511268676403222) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3359103) (lf 9076734924254977064998) (lf 12013723795)) (node (lf 3691405331) (lf 6715389541134645952528) (lf 3691405331) (lf 3691405331)) (node (lf 7449747531) (lf 819750798014988334) (lf 7449747531) (lf 7449747531)) (node (lf 8523735143) (lf 1130537660042870852) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910025) (lf 918841536568459288) (lf 8560226107782356140102) (lf 1677910025)) (node (lf 9076626847213796245654) (lf 7526974227183351070744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 918834385984782390) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443449529) (lf 7231952413996934955016) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 7969741118750436147220) (lf 13355901063)) (node (lf 1026919682161262724) (lf 918833285130903604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 774704906136551452) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 1130534357481406472) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046286980775231620) (lf 3342681) (lf 7674728330355460833316) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013061) (lf 810742495222071340) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274567) (lf 1130533259848810532) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321931657363) (lf 774708755769425936) (lf 891820483057057840) (lf 86321931657363)) (node (lf 64325255864341) (lf 783705508455759888) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 954858784957300782) (lf 6510223437) (lf 6510223437)) (node (lf 130857723298000) (lf 1130538760359821392) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 119307280507029) (lf 819744752848519196) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 774702707247513624) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 109957605818432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975227999) (lf 9076689871766028861448) (lf 69826975227999) (lf 69826975227999)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544365527102) (lf 9003074032256896827400) (lf 155653)) (node (lf 119307280490633) (lf 85766403784732) (lf 119307280490633) (lf 119307280490633)) (node (lf 499755) (lf 7527055291976643887128) (lf 499755) (lf 499755)) (node (lf 119311441649815) (lf 112158508154944) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 4899086345) (lf 3424565) (lf 7305739396888977145876) (lf 4899086345)) (node (lf 30239724199943) (lf 107214464090164) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 7379481341585722294300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369885) (lf 675616911731638284) (lf 8389369885) (lf 8389369885))) (node (node (lf 9731956875) (lf 3490139) (lf 9076680879959936892964) (lf 9731956875)) (node (lf 1062952877763674252) (lf 116556688949315) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 810742497369554988) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1130504672680280102) (lf 7986798631) (lf 7986798631))) (node (node (lf 117110136283283) (lf 810727102260609040) (lf 936857579513495600) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 7896017190651223769104) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750395977) (lf 95665833902126) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 1130538760896692312) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597575) (lf 3178761) (lf 7305793435686459179020) (lf 1597575)) (node (lf 121506572181645) (lf 89620667678748) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 7379517368183718068248) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 963880277863219272) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1138699) (lf 3408193) (lf 7305649325995941199894) (lf 1138699)) (node (lf 7046832167) (lf 100064014393398) (lf 7046832167) (lf 7046832167)) (node (lf 5839052807) (lf 7379517370382741323804) (lf 5839052807) (lf 5839052807)) (node (lf 827459) (lf 1130494775464869902) (lf 827459) (lf 827459))) (node (node (lf 1140957193) (lf 3211625) (lf 9003056033251550101540) (lf 1140957193)) (node (lf 91277957943850287122169870) (lf 5756068777307456864272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 7896107278036934131756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908965) (lf 138003205521456) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957885309060) (lf 963877532305375248) (lf 9002893914660080746552) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 79171280175120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 7896107282434980642868) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 7969660047360073564168) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 7305649321597894688782) (lf 9463472261)) (node (lf 4362313745) (lf 963864884029186092) (lf 4362313745) (lf 4362313745)) (node (lf 8389107757) (lf 7896107267041817853976) (lf 8389107757) (lf 8389107757)) (node (lf 119311307448473) (lf 116556554829908) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 24740957888517) (lf 3375437) (lf 8560262110191096102934) (lf 24740957888517)) (node (lf 1400875) (lf 13087014976) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 7896107269240841109532) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 1130511268542185492) (lf 1990891) (lf 1990891))) (node (node (lf 936828446616682632) (lf 3342711) (lf 7969822193439333613606) (lf 936828446616682632)) (node (lf 26941189365777) (lf 6715317483540607893520) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510062301381) (lf 7527082325669036064814) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944845590604) (lf 1130534360702631992) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282159251) (lf 783709902542848024) (lf 8560181070686570725444) (lf 12282159251)) (node (lf 101717107957927) (lf 963849493416689680) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 900819985864589366) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023657) (lf 8781397851398063046664) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 738671705970737172) (lf 4764852231)) (node (lf 1368227) (lf 95668451147822) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 83571340214296) (lf 4362592313) (lf 4362592313)) (node (lf 1827019) (lf 1130504670667014152) (lf 1827019) (lf 1827019))) (node (node (lf 95118293082253) (lf 3539285) (lf 1044925280483147812) (lf 95118293082253)) (node (lf 90671650296583557193433100) (lf 954875276826345539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135164195684672269221896) (lf 85770229252124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1130537656955863062) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3506559) (lf 9076861025044543668262) (lf 29139004497941)) (node (lf 12282388627) (lf 774698307187736592) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 963865983540789294) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 1130531063107223622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677893641) (lf 89620398997528) (lf 9076861048134287851600) (lf 1677893641)) (node (lf 3825655861) (lf 702645113209454616) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 954863184882860086) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019664322756792) (lf 8707691939896383438856) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 675616913140924428) (lf 548871)) (node (lf 972861642219094152) (lf 900827138327379996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516139) (lf 783709906368053272) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 116556554731584) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110510650499207) (lf 3408183) (lf 9002839851673342902292) (lf 110510650499207)) (node (lf 127005875364007) (lf 107214598045750) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 783712103512260636) (lf 125908377215173) (lf 125908377215173)) (node (lf 121510263619740) (lf 828739301008433164) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 11745239183) (lf 3408225) (lf 8707755005684329529380) (lf 11745239183)) (node (lf 26941189349391) (lf 117660831187030) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769540) (lf 7822239236948668891180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 972868784883023899) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 89619861864464) (lf 1044949469739221040) (lf 99516071190661)) (node (lf 99517816152213) (lf 819734301314039824) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 7527091336166825705524) (lf 14027432137) (lf 14027432137)) (node (lf 64329148440629) (lf 1130538761970434152) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1335443) (lf 3178765) (lf 8560181039900245147660) (lf 1335443)) (node (lf 120958896808084) (lf 783720897659125804) (lf 120958896808084) (lf 120958896808084)) (node (lf 2056371) (lf 819738701508034584) (lf 2056371) (lf 2056371)) (node (lf 12691792317210438565960) (lf 954875277631717452) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 9597722763) (lf 3178821) (lf 747680004737122326) (lf 9597722763)) (node (lf 3825606693) (lf 112161125400640) (lf 3825606693) (lf 3825606693)) (node (lf 127007083520135) (lf 819740900531290140) (lf 127007083520135) (lf 127007083520135)) (node (lf 843843) (lf 1130512367651176462) (lf 843843) (lf 843843))) (node (node (lf 5435957261) (lf 3178861) (lf 882796790993518630) (lf 5435957261)) (node (lf 131403384971431) (lf 6715299469142098378768) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 918828890305691692) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 138004682096688) (lf 7315742795) (lf 7315742795))) (node (node (lf 10256777027746147745798) (lf 89619862355984) (lf 9002902921859335503928) (lf 10256777027746147745798)) (node (lf 65424767508531) (lf 7896107262643771342864) (lf 65424767508531) (lf 65424767508531)) (node (lf 48933972369477) (lf 918833286473154612) (lf 48933972369477) (lf 48933972369477)) (node (lf 13798732086116386390070) (lf 738665108900970504) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10000375941) (lf 3326231) (lf 8781388847497343172622) (lf 10000375941)) (node (lf 6509764625) (lf 107213927219244) (lf 6509764625) (lf 6509764625)) (node (lf 12684992669) (lf 7896125281440327368728) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 117656200675414) (lf 778333) (lf 778333))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 7231871364596804927524) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 10939777088) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 7822338307344378200092) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 114358941221000) (lf 3375485) (lf 7969876236634862157862) (lf 114358941221000)) (node (lf 4362477613) (lf 7822122127965194256400) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 810743598760230958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1130512371275055172) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429905047) (lf 819738699561877528) (lf 7969930296323065118788) (lf 14429905047)) (node (lf 135802102669463) (lf 79173293932560) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771093) (lf 100062001102902) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577798329) (lf 891787497708060680) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 7674584206371291693076) (lf 10134560903)) (node (lf 3557138469) (lf 95665967882286) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 6715389547731715719196) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 1130512367248523272) (lf 2056395) (lf 2056395))) (node (node (lf 112710479093893) (lf 3473751) (lf 7231952429390097743908) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 112161125564492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 6715398563727063498796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1130504672546062372) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 684626310546522128) (lf 936849882931986480) (lf 46732801187861)) (node (lf 31339638579237) (lf 6715398548333900709904) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054918) (lf 7527172397661583638574) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1958121) (lf 1130538759688732742) (lf 1958121) (lf 1958121))) (node (node (lf 48929945329673) (lf 107212585271320) (lf 9076861061328427384936) (lf 48929945329673)) (node (lf 3825655833) (lf 774702703086764056) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 963870384271835190) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056435) (lf 7969876220142187741192) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7674584201973245181964) (lf 1106053)) (node (lf 972878684850651272) (lf 963856087936163868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007667) (lf 7379508360984463310872) (lf 1007667) (lf 1007667)) (node (lf 9076798001593970114710) (lf 117656200593472) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110511187370117) (lf 3277113) (lf 8560181044298291658772) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 918841538581725238) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 810733699129049116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523620447) (lf 1130517865075179532) (lf 8523620447) (lf 8523620447))) (node (node (lf 1187857) (lf 3514795) (lf 7969930278730879074340) (lf 1187857)) (node (lf 25841409253391) (lf 117660831432790) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 918828887084367916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 900827137522073616) (lf 1099005860212703280) (lf 117108525670533)) (node (lf 134702591025317) (lf 7896026197850478526480) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912656949392) (lf 918833285130879028) (lf 114912656949392) (lf 114912656949392)) (node (lf 64328208916533) (lf 6124949611188743929864) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8707836057283482812428) (lf 872488965)) (node (lf 12751913102) (lf 94562496806956) (lf 12751913102) (lf 12751913102)) (node (lf 4362575925) (lf 918817891968090136) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210304249880) (lf 963882478765523020) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13624270987) (lf 3293509) (lf 7231952421693516349462) (lf 13624270987)) (node (lf 7046897701) (lf 116553870237760) (lf 7046897701) (lf 7046897701)) (node (lf 1035937878814244998) (lf 918820090991345692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3482023) (lf 1044926379994775590) (lf 44533509398537)) (node (lf 855780147877691534) (lf 7822104113566684741648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551661581) (lf 954857687458938924) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130511270958104632) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834835) (lf 79173293465616) (lf 8560262128882793775160) (lf 100615582834835)) (node (lf 65424633258007) (lf 918813495263854608) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610133) (lf 954862085371232308) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 972855590743572494) (lf 13221666949)) (node (lf 1297089471120080912) (lf 95662008434734) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 4362592303) (lf 7896161310237346398232) (lf 4362592303) (lf 4362592303)) (node (lf 680011) (lf 1130481580922486792) (lf 680011) (lf 680011))) (node (node (lf 95117487743115) (lf 3457359) (lf 8560036937906308562980) (lf 95117487743115)) (node (lf 15772016811) (lf 918844288233209928) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 918820094346887196) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 1130494776001740822) (lf 7852597349) (lf 7852597349))) (node (node (lf 5570207763) (lf 3473789) (lf 9076689888258703278118) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 702640715162943504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854107422429315212) (lf 7822239238048180518958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130531062973005892) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 900803493190197272) (lf 9076861041537218084932) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 6715317487938654404632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 900819987475267638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007225) (lf 1062924286098276360) (lf 2007225) (lf 2007225)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 6789149498030877360148) (lf 11208351879)) (node (lf 810742502000967812) (lf 107214463828020) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 7822194192156302082076) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 1130522262853320712) (lf 6510321741) (lf 6510321741))) (node (node (lf 7526974222789667537028) (lf 3227993) (lf 8560118002699601379364) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 112163273277516) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 7895990184446622285868) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237074) (lf 734172510832263184) (lf 1071957873766367280) (lf 83418980840616371656237074)) (node (lf 64324987412501) (lf 7895990169053459496976) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322920488879004368910) (lf 7896125293534955274286) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906709713) (lf 1130533262801600592) (lf 15906709713) (lf 15906709713))) (node (node (lf 5973155865) (lf 783712101566103580) (lf 5973155865) (lf 5973155865)) (node (lf 4362543129) (lf 7895981166252251250712) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151174) (lf 918844280247222336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675216444) (lf 7969885227341442498568) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 936825693676109836) (lf 1597573)) (node (lf 33537050976269) (lf 85768349966364) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564861) (lf 810731502253277208) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 7822338331533634011208) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 900799099506311300) (lf 3506491) (lf 9003074038853966594068) (lf 900799099506311300)) (node (lf 2617548809) (lf 100062001127478) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 7896017197248293535772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 1130485979371716622) (lf 1827031) (lf 1827031))) (node (node (lf 44531361898505) (lf 3228003) (lf 9076734923155465437220) (lf 44531361898505)) (node (lf 61026049777679) (lf 8456503363) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 94566322012204) (lf 614411) (lf 614411)) (node (lf 1908841) (lf 138001863180336) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 954870333050617872) (lf 7674728341350577111096) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 900799095143661584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 98964368523316) (lf 5839151123) (lf 5839151123)) (node (lf 16443662517) (lf 7305550239107557474312) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 6125057700878335901710) (lf 2483134469)) (node (lf 122058542596238) (lf 918828887084392492) (lf 122058542596238) (lf 122058542596238)) (node (lf 4094074925) (lf 83571205734424) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 112158642765900) (lf 14564384969) (lf 14564384969))) (node (node (lf 42333143932939) (lf 3227975) (lf 7305793441184017317910) (lf 42333143932939)) (node (lf 7046832137) (lf 117660831105088) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 85770228989980) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 81367081902100) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3162487) (lf 1107976775717486630) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 684626316653428752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 94566456492076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478765) (lf 1130522266074546232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429659287) (lf 878287699444989976) (lf 9076861034940148318264) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 954842292282884112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 963869284760207412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1543577607) (lf 3244321) (lf 8707754993589701623822) (lf 1543577607)) (node (lf 319523) (lf 954858784151855150) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 963853889584152600) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835723) (lf 3375445) (lf 882795691481890852) (lf 112711552835723)) (node (lf 26941055082509) (lf 109957605818435) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333810761) (lf 954848891365916700) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 1130517865746268182) (lf 7852564549) (lf 7852564549))) (node (node (lf 945853788350218387) (lf 3383707) (lf 8560262118987189125158) (lf 945853788350218387)) (node (lf 7717969971) (lf 774698305040252944) (lf 7717969971) (lf 7717969971)) (node (lf 5436432399) (lf 819750798149206062) (lf 5436432399) (lf 5436432399)) (node (lf 69826438291503) (lf 1130538759554515012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825410071) (lf 954846689523949592) (lf 8560262136579375169606) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 7822122132363240767512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 918834387863830582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1908953) (lf 7305739390291907379208) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 828743699055116308) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 774704906270769180) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1130537656016338952) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046286980976582788) (lf 3359067) (lf 7969876235535350530084) (lf 7527046286980976582788)) (node (lf 130304812884109) (lf 963886881576763476) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035269) (lf 7379508371979579588652) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 1130537657895387172) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 774698305241579536) (lf 936856480001851440) (lf 99516071190675)) (node (lf 64324987297813) (lf 6715425569931664982032) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448785) (lf 954858786970566702) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 1044953867785797659) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462601) (lf 819740898585133084) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 6641611576436974796824) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038389123694614) (lf 109959619084352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975227967) (lf 7969930263337716285448) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 286725) (lf 115457101795695841518534718) (lf 9076861008551869251592) (lf 286725)) (node (lf 119309428007061) (lf 107212853215260) (lf 119309428007061) (lf 119309428007061)) (node (lf 499739) (lf 7822203197156533583896) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 112158642372672) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 4899151881) (lf 3506485) (lf 7969822183543728963604) (lf 4899151881)) (node (lf 56628540203047) (lf 98964502765620) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 7527055294175667142684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1130493675819008012) (lf 14832804045) (lf 14832804045))) (node (node (lf 96216999387275) (lf 3539291) (lf 7674737337554715590692) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 116561319805012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 810742499248603180) (lf 119311039013001) (lf 119311039013001)) (node (lf 6912794663) (lf 1130511269750145062) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 878300893047848976) (lf 972886377069330480) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 810727104206766096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 95665968119854) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204363) (lf 3211529) (lf 7674728317161321299980) (lf 1204363)) (node (lf 121508719730829) (lf 85770363232284) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564843) (lf 7527091320773662916632) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 109959485063240) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1006739467) (lf 3506497) (lf 7674584207470803320854) (lf 1006739467)) (node (lf 3825524745) (lf 109962102112320) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821732469624815622) (lf 7527091322972686172188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827427) (lf 137998239137806) (lf 827427) (lf 827427))) (node (node (lf 26939175837705) (lf 3228009) (lf 9076861023945032040484) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 6346364587667236257808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 900814489917128748) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 138004279394352) (lf 15638241481) (lf 15638241481))) (node (node (lf 1237015) (lf 89619862126608) (lf 7674737348549831868472) (lf 1237015)) (node (lf 9002857885867424645268) (lf 79173159223312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 900818887963639860) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 6789077433839769534472) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3162391) (lf 7674584203072756809742) (lf 10000343173)) (node (lf 6509797393) (lf 963877534184423468) (lf 6509797393) (lf 6509797393)) (node (lf 8389107741) (lf 900803494800850968) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 116556689047636) (lf 14564368537) (lf 14564368537))) (node (node (lf 42333143932933) (lf 3391821) (lf 9076861016248450646038) (lf 42333143932933)) (node (lf 3154485291) (lf 10939760704) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 900805693824106524) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 1130512368053829652) (lf 1925315) (lf 1925315))) (node (node (lf 936828446616682632) (lf 3449251) (lf 8560118003799113007142) (lf 936828446616682632)) (node (lf 4362477615) (lf 702640711002193936) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 7822230230848925761582) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590572) (lf 1130537659237564472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 8707755023276515573828) (lf 14429642899)) (node (lf 105015777091735) (lf 963849493550907408) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 918834384642506806) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023641) (lf 9002758780282980319240) (lf 2023641) (lf 2023641)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 6789140490831622602772) (lf 4764917767)) (node (lf 1400995) (lf 95663954616366) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 83571340443672) (lf 4362543153) (lf 4362543153)) (node (lf 2056415) (lf 882780298318929928) (lf 2056415) (lf 2056415))) (node (node (lf 112710479126669) (lf 3359063) (lf 1071946878650023972) (lf 112710479126669)) (node (lf 90673421238059478307651620) (lf 954875284275494988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 85770363469852) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 1130538756467507222) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3539327) (lf 9076870032243798425638) (lf 46731190542357)) (node (lf 16308953267) (lf 774698309066784784) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 95663954591790) (lf 7449698375) (lf 7449698375)) (node (lf 16040960233) (lf 1130533262130511942) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825410069) (lf 83569326710808) (lf 8707908156658962727000) (lf 3825410069)) (node (lf 31339772813337) (lf 6420241640352802766872) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 954863185017077814) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 9002839845076273135624) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 6789077436038792790028) (lf 155659)) (node (lf 972878684850667668) (lf 954852741669879836) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 783709906502271000) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 116556688949312) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 110511187370119) (lf 3424567) (lf 7305793440084505690132) (lf 110511187370119)) (node (lf 819750800901554310) (lf 900819991971561526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853765) (lf 783712105391308828) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 828739305504964620) (lf 1826911) (lf 1826911))) (node (node (lf 11745222795) (lf 3440993) (lf 8781541981979301953572) (lf 11745222795)) (node (lf 61026184060971) (lf 117658683932758) (lf 61026184060971) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 7896026213243641315372) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1130522264866586662) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 79169334018064) (lf 1044953867785797680) (lf 117108257235077)) (node (lf 103916265447589) (lf 7379517363785671557136) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724066449) (lf 819754094670823476) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329300565) (lf 1130534364192292972) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1597587) (lf 3195149) (lf 9076689873965052117004) (lf 1597587)) (node (lf 120958896808076) (lf 810742501865848876) (lf 120958896808076) (lf 120958896808076)) (node (lf 2056363) (lf 819738703387082776) (lf 2056363) (lf 2056363)) (node (lf 12691792317210438565912) (lf 954875279510765644) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 11476770955) (lf 3195205) (lf 6789149499130388987926) (lf 11476770955)) (node (lf 3288637449) (lf 112155286855744) (lf 3288637449) (lf 3288637449)) (node (lf 127008023044231) (lf 819740902410338332) (lf 127008023044231) (lf 127008023044231)) (node (lf 942187) (lf 1130517865209397262) (lf 942187) (lf 942187))) (node (node (lf 44533509398541) (lf 3195245) (lf 891803990382477350) (lf 44533509398541)) (node (lf 131403384971407) (lf 684626312492679184) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 918828890439909420) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 134148203610139) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517546404981246148614) (lf 79173159247888) (lf 9076689898154307928120) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 900799096754339856) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 918833288352202804) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798700558169410289718) (lf 6789140484234552836104) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 9002749776382260445198) (lf 11074117765)) (node (lf 6510092313) (lf 94566456254508) (lf 6510092313) (lf 6510092313)) (node (lf 103915929829532) (lf 918817893310365720) (lf 103915929829532) (lf 103915929829532)) (node (lf 761931) (lf 117656200904790) (lf 761931) (lf 761931))) (node (node (lf 81000834017446539126980612) (lf 3539277) (lf 7305658340891777351716) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 8456265792) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 7896125283639350624284) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 1130534358286712852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1204243) (lf 3391869) (lf 8560172046994641551398) (lf 1204243)) (node (lf 3288702993) (lf 7895909104260166680592) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 810743598894448686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 1130517868833275972) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026202252887867526) (lf 89620398735384) (lf 8560226106682844512324) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 6346382606463792283672) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 100063880151094) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577667257) (lf 936823494652854280) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 8560027921910960783380) (lf 11208302727)) (node (lf 99517413499013) (lf 819754099167117364) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 774704902110019612) (lf 581699) (lf 581699)) (node (lf 1126021967398977738) (lf 936823494652682248) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 112711552835717) (lf 3490135) (lf 7305739405685070168100) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 112156629106755) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013063) (lf 783720897457799212) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547813) (lf 1130511269615927332) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801122309) (lf 734170311808974864) (lf 972878680487821360) (lf 46732801122309)) (node (lf 31339638579221) (lf 783705504295010320) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322848423588385046542) (lf 7822320302841473335342) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040927441) (lf 1130522267685158992) (lf 16040927441) (lf 16040927441))) (node (node (lf 48932092846101) (lf 83571339976728) (lf 9076870070726705397868) (lf 48932092846101)) (node (lf 4362543157) (lf 7379472332187444281368) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003799) (lf 100063880413238) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056427) (lf 8560172030501967134728) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 7969732107153134878732) (lf 1138821)) (node (lf 237595) (lf 963877533110681628) (lf 237595) (lf 237595)) (node (lf 352283) (lf 7527082313574408159256) (lf 352283) (lf 352283)) (node (lf 1777753) (lf 8322285632) (lf 1777753) (lf 1777753))) (node (node (lf 110511187435657) (lf 3359035) (lf 9002902902068126203924) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 954863182198366262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7822338331541218279556) (lf 7379508363183486566428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778327) (lf 1130531059214909452) (lf 778327) (lf 778327))) (node (node (lf 1140973581) (lf 3539297) (lf 8560226089090658467876) (lf 1140973581)) (node (lf 61026049810471) (lf 8322285635) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 954857684640202796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 918813493921603600) (lf 1108013059601662000) (lf 117110136348821)) (node (lf 134702591025301) (lf 819734303461523472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 954862082686713908) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 7305541231908302716936) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 9076861010750892507148) (lf 1409359877)) (node (lf 14899396750) (lf 107213926957100) (lf 14899396750) (lf 14899396750)) (node (lf 4362575917) (lf 954846689523925016) (lf 4362575917) (lf 4362575917)) (node (lf 119311441764553) (lf 963882478899740748) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 909820592747806859) (lf 3342661) (lf 7305739397988488773654) (lf 909820592747806859)) (node (lf 7046733833) (lf 116561319460928) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 954848888547180572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 1130538755930636302) (lf 1990885) (lf 1990885))) (node (node (lf 5436219409) (lf 3178869) (lf 1062940778772693030) (lf 5436219409)) (node (lf 1071961176664260774) (lf 7895891089861657165840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 963864884700430380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879251) (lf 107212048416784) (lf 8781623057767711047736) (lf 118207768879251)) (node (lf 65424633159703) (lf 918813497142902800) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 954862085505450036) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9002749773083725561864) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 7305793436785970806798) (lf 13221798021)) (node (lf 10625756967207180632080) (lf 107214061174830) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 8523358271) (lf 954846690329395224) (lf 8523358271) (lf 8523358271)) (node (lf 614427) (lf 1130484879457419272) (lf 614427) (lf 614427))) (node (node (lf 112709673787531) (lf 3539279) (lf 8781397866791225835556) (lf 112709673787531)) (node (lf 8633859947400709554314) (lf 954873077803057219) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 7896161312436369653788) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 137998776008726) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3506557) (lf 7969930279830390702118) (lf 10134659219)) (node (lf 1466419) (lf 6420241635954756255760) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 7896026214343152943150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735147) (lf 1130533261996294212) (lf 8523735147) (lf 8523735147))) (node (node (lf 31337759301653) (lf 900827138058944536) (lf 9076897070334237114436) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 702645109048705048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 7822338321638029361206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580633) (lf 1098953083654111240) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 7305658332095684329492) (lf 13355835527)) (node (lf 1026919682631049378) (lf 900818892459933748) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 7895981168451274506268) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 1130531058946473992) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 8707691955289546227748) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 112158642372675) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 783720899605282860) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 1130522264732368932) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840614172431630340) (lf 702640711203520528) (lf 1098979471933243440) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 783705506442493968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 918829987938271278) (lf 1712209) (lf 1712209)) (node (lf 1941713) (lf 1130534362313244752) (lf 1941713) (lf 1941713))) (node (node (lf 84122774184073) (lf 878297595318222876) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511056563710617616408) (lf 774702705234247704) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 103366625961301253300994070) (lf 954873077803057216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050138345532) (lf 8560181037701221892104) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 972854491231944716) (lf 1138823)) (node (lf 51129237020685) (lf 107212853477404) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548467) (lf 810731504132325400) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 918844281589432392) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 900803497552822404) (lf 3522875) (lf 9076861015148939018260) (lf 900803497552822404)) (node (lf 7046750245) (lf 107214598307894) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 810733701276532764) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 738668406630473742) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288473615) (lf 3309923) (lf 8560262117887677497380) (lf 3288473615)) (node (lf 91276186993368266130636814) (lf 13087260768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15772262603) (lf 94566456229932) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 138001997414448) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957885309074) (lf 963849490866135056) (lf 7969876246530466807864) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 918813493921579024) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 98964502741044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 5534689829625983565832) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 738668407435853838) (lf 4630618117)) (node (lf 1946361873) (lf 918841537910636588) (lf 1946361873) (lf 1946361873)) (node (lf 4094074909) (lf 83571339952152) (lf 4094074909) (lf 4094074909)) (node (lf 119311441666201) (lf 963886874932985940) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 24740957921293) (lf 3260743) (lf 8560172038198548529174) (lf 24740957921293)) (node (lf 7046897673) (lf 6442975267) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 85770363207708) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 81372115238932) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059465) (lf 3252619) (lf 7231952430489609371686) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 6346382602065745772560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 94566456721452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 1130531062167699512) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615582834823) (lf 774708756306296856) (lf 9076897063737167347768) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 954842294161932304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 98964368785460) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 7674593206973476683784) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 8560262105793049591822) (lf 4764803079)) (node (lf 352291) (lf 963865983540813870) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 963853891463200792) (lf 12819292335) (lf 12819292335)) (node (lf 1810635) (lf 74770012135432) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720901) (lf 3391829) (lf 891802890870849572) (lf 86321394720901)) (node (lf 59926672416805) (lf 109964249792584) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852041) (lf 963856088607408156) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 1130522263792844822) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3408255) (lf 9076770953051996094502) (lf 1220629)) (node (lf 12282405043) (lf 7379472327789397770256) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 900815587818078254) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 1130517868967493702) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 963853888912908312) (lf 9076861042636729712710) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 7895909108658213191704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 918834387998048310) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1908921) (lf 7674674271766769500168) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1122313) (lf 3244337) (lf 1044916484390125588) (lf 1122313)) (node (lf 1368103) (lf 963869282075697204) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 6641611578635998052380) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1130538755527983112) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3391835) (lf 8560172045895129923620) (lf 1171471)) (node (lf 846771849111306380) (lf 116554675683395) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 7527082324569524437036) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 1130538757407031332) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235091) (lf 783715955024183312) (lf 972885277557686320) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 810727102059282448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 963865984212058158) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 1130531064315183192) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280507017) (lf 878301993364799516) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 6715398552731947221016) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 954875276826345536) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529118) (lf 8560226073697495678984) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p39113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182a99dc0410b66054424381af115a211e4a48846a53f4cec94f533788ea014499e532f91824cdc3d745cd8b96173499790fa87170e441c58430a68322bc2d9894b11e618d28fdc72b0e910e5e39591fa833f0e5c0cf533f82a206ba99ec54b09314cee09890e0a65f1b7488d532580be4c6294fd11726764cbc878929f21a20a8c870529f8fb2446c3f19115223a099438782950b9e0ea4853932b220e11dc99281e100ba4a7a995c1e10e064caa99dc7cd26614ce645089449237252c48d86b0a66f24244a1533584ca0a5240cc81911694cce4a4893ca53f00e4983929f01114cc6878932f85724382995c05f08de179c25388b9117e2524499882510964caa996c0af00614cae0448005035d4ca61e58294a64f11b401c8486a4df07e4937531b88ea4c6a16ac2d508614c9687d84eb09694a7e94f88aea647088c0d1532180724c1a98fc56b208d4c6e02a931aa63b1c3c2e7531b8a02126a98cc46f0e061794253531792561c7a98ad24111754c4e97b931191824c2e985871ea61f19942a6530d8e221eec3628764a61724244955309a516248a983c46d0dba16c424352938b62446a309c47709da4a4a308c6110cc6184a982c07d24b94c0e31d93018b42183a97fc5b3090d4bf637685c92529482623a9208a5f711bc25381ad25d622fa97cc5e718894bde38185f3094d20a64848828a5eb07fc979c06d013d0f7638b8071096d0f6e1ed842507b94bc6022813b25894bbe03081aca5db24fc41b44b188ee12c2975c93310950e9e03b84b487470e9c20f83a2a47f01f491f52e9837a1a7430752e783161a242ec52e59a0e36742228cfa9a0f10ec21a84371a0d1eb637c86d50efa1c7c4918949127a1eb2971c263009e09d2970c15703354b7e01380db24254b763f486810186193c3a192db85d64b664aa8873926a21ca43bc8ab10ed4b5e163832484fb1bc413e52d582ba00c22e3c5c70cdd4b4e05680f2a5a31d4c964429788c2118c14b52cf88be0f52903c3250fd6481a966c15703414b2e35986b525931d943bd52c7815a044a962c0ad01ed4a4620d929112994ade0c192b6a587113418052c1849a273a95fc967113f106c455889ea57b0ef495dc961111f251c44752b988ea1bb424e86890ba608b295bc689045906960d28251049a091c5eb52b5815a03d22d1c5a30f094ace45d8939929624e2958c267059e00c2957c31116dd4ab601186cea5570d7c21852a980aa0672953c2650e2a1b3a952c14901454a8e38a806f05254a8604f80a300d6052294fc94b104d21fe49f887ea53b13842638e6ca5373d1c1bb8ed2a53316ec94bc95311c3251c470529588ea140c949c04b09351e0e36787ed0f0619ba948c95d112d4a3e22a8468a51b10ec3f9448588da1212945c94911711fce3f487f2a0c707940ed81f120c51e063f68780a51311b436b84d309094a1e10d8bdc8f031e04337528582ae067207ec5190cea14e207cc0f9002e03f2905c46124154a0e34384890a9d193e22287430fed15064898915114d14ee29d864f0a8108fe33986250d4106960d28be1048a30ea0d2c23f049632ea0cfc19f00320692940c00f000a14bc066527f84c60124377839504f5028e05180150141499e03680a0901f015424b480d8026203c40644b980f612e2304c95b12150006006800124cd12e623b86090e2e12e293ec6e30929173e13283c9052917162e285cf0cdd49ee3878294a4f30d9c21852778d0e154a93ac7a30fc949ce23b84f10e1a12da938c35f07ad23de02a81a0902b205447b8630a4df055c0e7489592662252259c477096524ee23a826300ae00c2444c4eb24d1002e0058001111121064a588409033206449d526d8de2015c24c488982ee222431844b38c0a13bc259526b89e249a63869260908b16cc621481b91f605cc40d8844a4cf18c491b8486a4cb24cc47b526388ee12ca930c4770969497e389871b066d497623b925ca40b1d5419d48d5a40a235292ec71b0969496e38c8294a4b3099414b5257889a47ca92ac521016d494e0ca8183006149460bf818f0061493e166833aa3e71a248f9524d8d0e175a925c4770971492623b871b0971491e132871b052d491639c82e6a48722c4418c93f106123464ae88d0a46b22cc421c933108524c649f8930911348d4420482390462222920c94b115d48fe38d829491cf2574473481f903e2352437c95110dd48f64a7890c91df239c4ae894c91d72454477481d903a23aa91dc8ef122a224291cc631246f22bc91ac94b11e547de34591f6a3f71ac48fd88aca46722144a38952a4630b3419b522f90ae255a916c95b129948ae0878157022200c2914c0ed045d489e1338269086148961668304a41f1fa4907521188a64842428c95110a120f690c84689043208441e5223822208ea441c9511105488623c847b0cdd487e2cc85f8a43b0d7c90dc2cd089210c290cc94f1149485e2259215831208b2909c22f0456112c0d0521186b20ef2907c6850fe948360c88214a41706ec11c52098dda126a48cc96708d222a641188a890fb208c43e480b901624643585207a4022012902c93512c5480e192920192c621ee49a887a90f3257443c51ff82ae00c28fec5a10bb1253e4a8894e92b725744ad51fb929224628fcc95b12ba228a8fbc0f123eb113411748579042215a8f9c18b0459) (ReplayFast.packedGroup 6 0x11bc037935d096a4db488e9313214d173624d80a10da21b5c2e648b991724dce868936ba1c24c2e15280a0909b1df42f983b71099405605086fb08de1f3c3ed911d22361df42f9901525ed22d698588b491734d7483680a1220e126c03784b5223a4dac88a84cb0bca4c6445c894911e218c42da93718faa446a9b5c49b26ba01bc88380a104124dac9b7c4bb0982027c02590faa6d74d74883849b00de12d488e80a10df611bc9b690a726d64bda9b6c49b041201bc13280a10df611bc1e4828f052a1c5488c931f0bc2129c9b5c8c1121224ac3ed911b26731b5438f531f8936073c00c8099021a4c7a426c1af0f5e4ce44265369855243429b2c06f013d4d8e04c80170225496e13283d324b54d7687880a126b30aec870429784ca0a5c11a535184ca0f2c38c8290a5bf1a2c96f44b584ca12d246fc95111bd4bfe23686d725fd3ece2378fb2a68f01f492445d182b219ba2e3c5d10b8d121e23684868937126c870532b84ca4caa7d9c5e7094d126e24d8fb2a66309941e5923ea6570f2491f5329816219ba88bc077249512d638c932889370af4050c0a121c107ae0a881d9035d028624d911703d61c3423b80a109760a8c25a8fb2a637080c9ac52f990ce1ac445089208937445c0f5870d08ee028425d849b21a14a7e34385d8926f1c34432c477096b01c425a449b80fa12d20f5d117220e24dc02d81eb1f6601b4037806b214e4344823825d0e0e126c87887e30f9a1f6488a911d2236179c1db877d0f5e2504499886505120c44870449b926e07ac7d9806f26aa43420f5c937002a009488380a10976445c26684c3222a43ec3f187cb0fae1b8c44b849b21e2447488d906d0746191c31c81eb06f60a9c60d90d10be601e4853492f929624ba49bd1170fbe441c49b911721e2438497c870f253d4be687080a1222a12fc87d9117097613347d990f125264a7e15090d0a52711d4371804b0936126434382650526027c04e93510fa217643b986690b4a154c06b8030926f43c488393311f66438488b82a121a21c3c88b87cb223a1f5c88d877d014212ec132829524f60ea4836837b126e24f487d804b0dc64a54323809e927b1b742dc8798926f445c3eb911b01421f2c88e877d0e0624dc4a4893d09421eba41ac949106949ee1029358912f1b8c44b4945801e06aa44bc5cb2635177e4ae88970835028688b80a100b6177c03e807b00e243448538fb324f61f8c3e687d9222a447488d81e1076e1c142f4877d0f5e2514450884d036149ee038807d21a23ecc15390f0a02b0edc9974da583be4d1a601c6a31805310e0a881d90b6601040bb45cd8b9a4a5487d45dfa22e02843ef85de8d47118c11a45dfa20e11bc02d90f10bbe01b403790a721a20ebc3838c431b4a44540f186a29b4b434487890a7075e142c3e592f8988701bc868870721e201b485383af08de016c0e8808f1b4a4454351c5e7094e22fc499884b0361177e8788fb3188643c47d991070d4601e403a90a7208e046c88391151f66177c9b146a3a1e21a8c03c8c43854e4342351d0f108de016c85387cb0fae447488d87030be60ecc97b877d265d177e1d9932a8143445c94f8fb326ce4a7c7d9911718861f7c883811521e2405493d90a7014202642858505008e445487d906d03de1a8c2ef90d0a4f7045403380a1013249ec2858505008e445487d906d03c6179c9ad5015a1e2441c0e890150a16141488a90fb252607dc83693650d4711bc132870f052a0ea41e9911d0e0617943515293a20e405428290fb0a1644540e890f1214e019c2f3927b25261c0c9b1529388de129c45c935d1292447447887bf252618c293dc3a9075e49ea80ac115013a011480a812b21c1310e94f8fb3222e310c9b3c4770e1a13e425a536184ca48fa9afc7b907b54d5e0fb809ea5f30f6c0ee8c2498874a7c7d991170fbe310a93dd0d104ca49ea621c729188522be02380988bbf43ec88a90f120da16cc457911d0f7e446c1d1837b1832176e2ed865d0bbd22be383846f0bca0ec4351c5b3008218c447988f9129624244578943090e1a8c3d74c43a20e4be49af90f126ce445462190d1013e011c83681ef26ae1efc9b0911c9887445488382650e1e0a5404f83d30096011c88e90fb20da17942d981ef188631142d085d70cb6182a9b3c46f0f961f5c88e911b0efa027c019804b008e43ec83686dd06f616e424388190f314d7e87881ff222a4d7c9b2d0d126c24d8e3e2911ca6c31c1c03485e507624d7498c535f83fe445423782650e1e0a5414983a907a606d40e1911d0e0617949ae84a700ca411c3948bad15b602440838030a6bb230448489430f5e1df43e8911aa5f31ca497c535b82a216cc0d78631109a228447d52f9a14e43c497c81d103ae41b49acc047013d4be697c90d121e24d5615090e0a5f3429c88382650e1e0a549aa809f008e4d5c3eb911526a64be29abd06d21e2446c1d1837b18294d563878265052a429c8838da526a6429c6d291150bce43c487084671bf14d4e3dc8610a6a311d43718499093605fc018934f85a6035c08392549b4b43c43e587d70c82081488e911b074641b42f9837b1b494d360f49114a697077c88a4837906e22f29a4c03f02a216cc10d8172a68f019423785e7094e4bec45e800f106f24fc41b8102a68b11d424d53438d1208aa99ec6690cca)) (q (ReplayFast.packedGroup 6 0x11b498f825d00c622b44588809106a20c40aa81532502040c10f821d062a0c6c19852f7a5ee43ba9b9d10b219e0a9486f5371a6de0284949804b008a4db492dc1ff0122496a9b6c06d26d94dbe0369262a6db498c98ed31d2216134c87c536b89ba134487f529380da498c94980a1013e07f4820856121dd4da638984b6a6bb43d426390eea6b7412c2639044a6b3437c26390e4a69308b407d533ba096134c8215325a0921374825531f8a5e4a2298ec4c7097a43fa989c5270a5e14c487c910d25ff1ba424c529380da028493192f52526498c97f8561207e412434f8e250542179481e90d120a14bfe86f910908ce1a7c6fd52fba07e0aec82552f7a1be0aec885495d87c20e8c835901312ba4442949c0a112922544951870f25254a8e95192dd898a438c15090d2a547437c15090cea4fb034c018526da1be499e2338b9ca4bb217c419525ba48e49742b0925b20914976884925b8d3e2eba914d04d2451491e090812d201141362b0855f209948fe2638561209548a68228565221d25264a49109098e447a911d21121ca0a8486a521185520aec864520f8e2a0a4a4aec21b06f6325a4a8c951221212f487e495189a2131487c494b9086004a4a4c4dd098a442a4a3c71b096d04de0908137207d250638684b6927f076499d493583b24d6a499c079263d248603392fa923f07a49a4491d888a4b7248ac7ef0cdd0a5623a8294922711bc97b464f8fd2193a07ec57b01f9242634592288ff31fa43fc4221842e0882240c46d0901120e2368482920f0f8c908428984ba0a22253c46f094d2416231922290031fac40048078fd6201a401c7eb10051ffe3f587fe8feb1fa43fa47f78fd21fda402c7eb100922ae26b925c90b322ac42c4899922a2262466c9151225228648a88cc90572284415459f9212167a40bc909102d23e648488f89183242446048cb926a232a41dc9351075230e4a388c2910b251c4424869928e21a2435c95110d5204e4a88812918f2544463489b92ba226a445c95d1115240e499894090bf24cc42f42cb927e0b2a46cc93f11b1217649f885c905f252c417480992922022358c9210d61240648f86b091ff24743584659920e196247ec9010cb1236e4818658913723f432c4899920a1962435c8ff0cb1167e46d859e8837226c20d48139132106a165c86b0595004e40980129023204400948099012004a40bc81700250f7623b83dca22b133499243a788ee0e9a13ec26304f9441e13292a28b471fb42d1480f88ea203a259c07b096543c623a927c8f0b1fb43c242d784ce0b5a149c26505250a4613282908a4b11e4292427b84c609ea13bc26304ed09e61318278851f0994147449788ea125a24ec47509391cde3f78736896f11dc25b436984d20da213ac26304e94386223920e893311d424c449588ea1252868c07924b541b603c931ca08f01f4923449b88ea49b214ac549093106c6215842707ad0286050849b036201b48369107052a0194034904721a2099488a90e1057643c288ad2ff20da126c0d8806d222a028438e92670132012c91f52ffa0da441c14a806921a20194823849b036201b4050931325fe4c7a989d06d220e0a5403490d1093606c403691150142026400c81cf25ff0f2497f50f1a1e20f24989534d80621b04149531f84ca4c4e086828ea47f18f4286511d883a08a288ac49b036202840fe92fea1f706cc01850a7820a00c2836d36b21a206c4995935c86131b5c45a925c836306c49ae430386061084184484b8f721f921e2c15f041d06c6425849b036244549b9806f214e019c1e291069097126c0d8911526e601bc14a83c58e3613dc93041b1a14e077c05090a703624dcc24d806f00ce441c38d9355223a17a493084bb09da43ec36b80010b624dc20d8d0a703be429c24d937326aa44742f48265052a48fc1d4906d01424c4c25d86f90362212c4998929078941b69b9849b04ca0a5491f83a900de1c6c9aa911d214e17a4050820320da4c7c87d934b89da498299bc07124950cc632c841b06622412989c2952626126c03880a12636027c836804b21f64c7e23686d709ae4cea989c477093617842f483dd22394c2e17e8430a5ff4d64878525d80824bfa90ec71324c14466038925ca02b13dc23b860307b922763749336852b0a5487046d188be487214ad30b0da20744050910709364344037936f05291736025809e8663245444e4295a1a21b4488c906d26ba0a5419843c5a6260282198c49b00de4c6c050871d0a1a11d40e8804701324d2c80a90a6852b0a5446089091256028488386fb0b9a1c7a196c06f04ca4a8c38a832d06620f1288dc2d90195446686886d10142441c37d9369052a2304484892b269a028488d871e852b126c9aa911d00de099436881d10142441c37d846f094e4bdc2f090a707920a541478715263e44629b4c6d103ce43c288dc49b01421b5436b911b25fa43ea9aac06f0969219e45088668da34dac24d90d100de028488386d1222a132c37d935d096a447498c88c1121224ac989c71f01421b549b8501584ca0f240ab926f051e00c434e81051173118c11d46d19172441c36887e121e11b4605086d109764da424d8205008e4d921e2c295078a10c2368c49b040a011c36890d126aa43c480a90a700da055c97a863d0c8649bc1fd81a08da3173424d80a10df6) (q (ReplayFast.packedGroup 6 0x13b403881530141374e9a088aa988b1c4c925484d8a0643e2399c56524961c4c86b45f18aca492c389912282a715949258713220102a60a9806f01521cca1b7c18502b9055601f931e82a7055405481530be2158c1b790452076213474f8dd318893a7e2f987cd20a1374e0ef87e320910dbe1b78c038ac202824aec6dd090d0dbe054815302aa17c42b190cf214a0c541b781df0fc644222f8c5f1207a412c152903e92931c7c82889232516244a1b7cc03046a0a042308c24843b438c2f490ea82ab0dbc0aa80a9014225243f1836f014202a40aa8153207625242b1821d112e40e497e904f208a41041d181d706f6128460d4949a6b64cec2e6c0710b990dbe054836f00de1cce04f804525490dbe2f881550fc60dba2f6c04b0dc612621b7cef30e65055605480a102aa2574025936482ab05540508ef306dd05560508ef31de102a60a98155041217b4054808b12822136820903f054240f2054c155041217b482080a9014240fc09b92668bdb05541048ef302a6028442685610bda0c52426c209014215844264941846a1184231828e909b442c87782a9219e01bc14b8715245105567798155208a054c81d90490bce02a4050869f1c4905560aa81530bda054c0548ef302aa028439985610f9a2132399c0a10ac20c520aacef3015207440a980a102aa40ec8259209209105563998ef30152054c050815526aa1584426d0a5221242a49408e2482ab055405047339de602a40e88153014217c481d904b207a412482286fd00d2179c88746a7917e499431945f19de602842b0937286370d840ae40a983a2054c05080a912ba08141048ef3263a087485180610be20c6c037870f266a1f5c1d4856121f241ac888815100820dec2dc81ab02ee2104424431b92ba08241028ef3263a07443eb931d0f96428c10e8061063517c687784bd21d90c6e18a84bd20d24414866910302a21c0c42640a981520114050831b0be24d6c82286e3098a1ccc9a245f180e225044a39325209640f410482a920811196037809c863702847798465040a080c18d80a102a6252495185ed80de1c3c14b446588ca054c0508ef3046a118c32392950d661ad43b2906e8b6f0d940ae44659de6054c050820f06df1f7c4a4421fa44643d486582a521b502a60e881530142087c6e982050412491c86a8ef30d4e3a8474f9009208640ec81c9041208a02a482587d7209e0e8c1bd85b90c8e368a0b8c68b045502a6033821b02a214bc01f92dd263e17b42f888b1116620c442e8843019a03440b981710ab202a421e85b706de196444f846504a51a9e0508ef30d4e158480946a78142054c10f8dd3040a074486a92471de64974236926d00c2029c01f852f0ac241ac91f8151019a20b4418880911621a9c2424e1d8b72387292ec56121f1435692390d52676158c10e50d59de6158487c9013247e00fc29780a7019a20cc42f857f04a9428e85284bd2145374e10f81530142257486a9009208640ec8248dd3208a019c2f392dd209602844ae925ca5bb00fc37d931f262a129a91ac5d70cd2153a86ac0a1248e48d42b1821f12ba052486a52359de6028410f895d248e48d4023856121f2442c80990a9262600fc98f88b111b2162a91ac0a102a6087c779926d246a158488452358ac243e4885901320d600fc98f9235123d4a4e03090f9202641ac867846d007e029c0a8891f04ba252a940c5e70bd2444a936c5612149496e46c88b092bb2544038894126d643f4269911e843f012c10f895d2012496c102820925fa40e4820904f0746086c1bd8c97268608ac3458496a4b7054c4ae821f0142412492d904b24bb41240a9903b0ac641142f380a1248e05245d6525ba07607446e99209a08a019c2f386fb221f129c45f92650d3e18ca6e9d03b00e20f744a39051207a0edc2f48dd31b430ff41ed495d843e012c0508ef3221e081410492fd0ac20e8c80990ef20d64444989895d06f608ac3458da0a21f3bcc8878203241148fe809821b20d54826050821f0096158480990a924124c4c115868b1c3d482680990a920d6086c663510f8142491c779821f029202842b0926d21dd43565d7856121531a7c884506f8aca158488750198ba64822779c07124c51cce32390488ac701c44a0421f8096087c37193450c8e158c03780710046012c10f86e3268a1264343847501423bcc38487670aa619a439986cf0f3617641018ef09de748a405045638096158a778c31b25ba0c5218dd0ef098a43ca10fc15301420c6c038806f043e4d6a2b1c1490139087e4a4820926ba08140e8821f08de131c03290a92032435483783af02a2029c01d825d03564bac009431b814248fc02580a10636498c822431b83a2491c931894920264d641028209014e4c4c835935d0076086c23380cd24ba094a10fd10b26ba0aa4867415382a6028c94980450291054e10f806d02a62504949804524b6028210fc06d02a62504949804700960064050895103fe073c230821f04750c5686790ef0542437a10fc6630cb6192c3eb85dc843b411425e904282a74a4c025801900da02849b6936f26e2073c051846102a60f240aa904b20820aec81f41558ac24bda0a9c115008e011402580330142054c8049043207214bc11d865b0cca086c115854f1981054e2b0855d0ac6442c7788ef3202643e483590cf014e) (ReplayFast.packedGroup 6 0x218c8f6896d16bf0a948b2496d80de2502431d0610a123a8a41bc013206e011486391eb233201ac04e80990976074441b916510c6477c2f38707054246f4101909f02a22482431d19909f20a948f6483780d6004c81b8045013a0e4441b91df09f213cc3bd483780d60e448f78013206e011404e84bb015a431c8f58f9300ce179c37f84a711762304920892b102247b428290450e1e475489382930dbe010c242832b0a4e03dc96192b4878b179c26284a6802747ac0099061078a01ac05c9199013a012c02491d5224e0c0c16e883702562d7a41bc4d109ae12fc8f2886323d90f16009906100d646641e291df09f213cc8f6877b054a0e448b243c5a3d6431c1e284bb093e019c2f38611106e47b437d88112612129a41bc0b90a0a14248ea91e50aa214bc5d94811a3320aec15891bd224e49fc99c91f0878b04ac8cc4013a18e47ac8cc80a702320f1425d8013102206ae02381ab01312046030919900e201bc8ef91650bce1c1c1888837094d06ae07f9199011e080c4a08235237a119c8b28463255d004e8cc8119014e431c84f815103b200ec826806112da25c4009881125d64bb40d581ad02060ea42f3830b0622477c8239164a09b427c8cc811901fe02e40478941046a086c8b2841d08c60c441148b40a09747b48b290458e1e1b94821d335052609ec3688278a0831bc413d43c5878a028a4cfc343164d0f168cc811901fe47ac1e2909f040646f4233899ea07b109c182499f846e1a745ce8ba50c3e2e8a1e2c1d12332046405390c700c202e40a8803b078a086c4cf91270606096c16e897d019620c4408499fa18e05448f5804924fe02748f880710b6a477c308817308de179c4cf894aa077012c27f809ca0731bc413c50138152179c40ac815117d3ece03681fd01313bd602482749de348748f74c43808211b40a8894b18853a8e2b091e49d4301c4601c4f9013925260389366926b15848ef4929a4924592431d26b23bd21860258505013921760c4844b109b1a2c116480d854a46622abc03f014e14bc0aa9243019d15462a8865f0aad1cce02090aa8e631d443bd46a386661c5492c45f182ae429a1c8c333241d0c5623083d883d705440eb81aa8007000c09b80a082a71b5c77840a980ce3eca001c00302a602a425d80a10d4641142f887312076019c39990490bce0c549aa9051122622fc975904d1d4601bc38a832d266a0ea40f59039008e0e4404c814903be088c0d7814f03350c5600180a9208240fc15d83148e6702a40a980030d464114398903b00ce12ec28585032096410c37d86d70e6641049aa89488e67000c054850b25f51cc62f880030d4641140a9806f0152028439990490a16412c398800301421a8c82690448e674344828869f0bca1ccc825906d208207d462e473380de4134398c715266a40fc1e482bb208117c605480030be2192482445f1800617c481d80a9012e1a8c82280a10d3e179c5e145f1800602a404b86a3208a054c05081ff21a24124828869f0bca2f0a2e9c30b220d0bd617a87310e650bf638c8292852f1c7c3d789031251000e601800284af192404c400f8ba61272001c0a904ae213440685f1052e3bd405086d70246054c03784bb10ba4d5488986f90e3e24944919241106a211c0aa9013008a218438a9107065a4cd418583a9079242940308103014a000c00792890356149c29681d3221a41ac17e822301f5218683780a090bb1c7497b481b8e6a1cce05782d6852f02840a9806f0e6602a212bc15310361a8c885829704ae43ba14bc70f00de41b414b42578be2028434f846703ea30ec0a9881b0be20284054869f0d46442c387806f266a0a4c22f850521f2048c12b84670fbe43ba12bc09700de12ec050829703a23bd40fb83cf20d616cc0208635219a23d4293852f0a5a2174809910d04ae086407c82f52615206e0a980a10e3a1a8c03792f720de1c5499a83c9052d2036406910b0a164422406c4f709f2447a399c4f71d4117c60a9806f0be11a8e0a9806f249117c692490de82a702a40a9903d207e0a9418ac7292095054e60180a102a6433c038873282a702a40a985f10a1613e486f8311221202848548315214a077c3518c0a862b02a40a985f10a1613e418a90df0622141487c91090142018c09084bb00da41bc40681e920d649bc1d483cd22261c14144886110c64904976810300064c1c851480d80da02a427c850521f2142c88480a1215212ec406906b008e055c937809913d2302c4f2846102924cb419a480d8b660104866852d0ece44322f8c0a126e601c42b285f124960a9438990e682a702842b080a9014220340a9850b09ee082497b480d811e1ccc86741538152025404b81d10976028412e8063220207f4101815309f214148549109214a41ac87c929302a216cc020846d1036433431a82190a4e23cc07a80a51019054e8829373126a054a882d0e322070a9488f5101843e13e418a50f582a24bba876c52d2511213687684f7109943b688484ed21f943562d981d90c61433631a9237090542ae2d98482a1471f648885071a4ca22fa353d3190bca1a9a834c6d32621413e210822ea0131b4c38f4ef1916a0552750c56524961c4c8904e9f924a1c7a49ac0a900e212ec05081fd0406018c2b2924b0e2e1c4c83890ab22520edc2f489349037206c31a41538152)))) (q (q (ReplayFast.packedGroup 6 0x47aa416c7e323d5155e0098557200d203638d82928aaf0af48cc41738026401c0b9825ba24e0abc8cc41738026401c0b99165054646620b9d1ef0026401c7c99199057a47b4822807d00ea477c2b590608027004c2ab84f723be096c0228173237a08248cc850b23da0a948b2806f013204ec83085071d45155e12d8045002605cc8de82092332155c04f425b802605cc8de919904b6155e0379165054a1f8c8f6425b84b647940098173237a082428380a3027e418408a8557218e40dc8cc931b013e427c02481d3007a449a12dc577002605cc8de820904b6012c28192a084b7466481b812f0aae431c8ea846d007e14bc406883520c2029c030825b00e224d212dc557218e40dc0098173237a08248cc931b013e427c0248151224e096c16e8809105a033a41ac01302e646f41048557218e01ac98d809f213e01240e98c03224d2036009919909ee142c8ef91ed054a45942af856100de47bc1c890608aaf05cc8de8013233201b42ab84f70a0e142c8ef91e523da0a948b2855f0ac20f248f786a320c1155e009919925ea0124494912685ef01ac09d81ff013505ce8cc8173054245920b9d19902e620da12bc8e111f9094e377827a82e746647c98253055a449a081c2570139004e7c98103224e01240b98071106a20348b2936100261c6c14986d104f21bbc3f28173002620348b283fb26c1004e4069165233220d48f68173108213cc8f284ed23aa01c408191270092004c08a8f9304ea0b643bd839120c20aec8de832d05ee155c81b480d906a20348f648638cb6183a420c17300e2040c8938049108209ec42fc6b324c121068cc817300e220d48f68103224e0124420809e90b71124912484185760a948de916507f24d8241ac94902e509560748550833f06dc0ae417382e6477c009813b02823a8c8304173833e040c8938049206e05cc13d8449106905ce8f591df04aa47b426586fb02e6040c89380490de21bbc8ea91f10fca00fc98388ad251602a440890c6906b067c912830504aa47b40b98103224e01248cc8b5f084e10ac037828f013e0a4c1fc83d90d8206d4958425582e6477c0819127002647ac12a84bf098a47548f28591093509567c98103224e094c8b280490dca09ec0b98013233220d4830806b0276027c12a9037033e11240b991df0206449c8f5839303fa427c11490c70c22086c2f38cc4906b477c7c98103224e094c8b28707009205cc009811523d646641888da50542431c8de881180da07f404f4253809201bc82241ab8dca09e20cfc17323be040c893804904ea09e437286ef033e027c1ff87e4833f040c89386e523da1bec8f586f123aa12fc0098115233201bc036806b22ca431c83083111b4905ce8ef8103224e012400991991f2612ec04b817304a6479409f81410a12418481b91ed014e067c13a856b23de0aec15291bd22ca0e3c196419f8df6475481b803f0206449c0248013022a47ac16c819f04f61bbc8f89307115a22c494588310152032c863821904364b8484f419fa06e4754081912723d611240d5927f072647c484f85db045216e40cf41ab83564662129d1df02e6004c0468103224e01248cc8f930aee143482286e522ca09ec13c844904a6095615091bc84a705cc8ea8013012e040c89391eb24fe0e4c8f8909f0bb616e42b09061027608a481b819f83d24a1a0b9c4ff23ca05cc12a906082e714148f686fb09fe479408191270092004c378827904f6112423a808d097604548f5813b206e0c149588811029e1a7c4928923124e210494588d90152162c863852702ae127484f85ab03d2086c01d8172820746640cf81030a0a218a081c013020604fc8f2819f027609ac1819199206e0b7442d82531069216e03584ed243a49a43bd4103a332040c41ac929218d040e0cf90610206479412a856123be01c42b28ef084ab13b449a4253834e47ac8ef86110bce13146924103834e41840cf826b002604548f59199028213fc81b830305ba077c01e909f0206080c15691bc82072fbc11b869d17ee187c5fa403d814e0b7401e80610436032c4168833106a217c081834704a5067e12d801323d646648ea893f218e0ac414c82ad23da45948de806f033e04fc0a0850920c240dc98d87d900c2029c84f91f106fa310a0cfc93f218e47ac8ea81df23320a648b2806f056247b4387933507520a4c18582ad237a010c36f826b00264794268819f20c204ec81b83030aa2300c16e852f012e34820cfd1eb0d3e13440ef8013022a251442d88ad04aa25b424393070432427c2d591f10406067a4a2c061106a211c4a28102980715dc8ea826b233240dc181855105ba14bc5f8493f92524662009c93f002525b62d98486927f01b48cc8f931252449c0248fb3237a0aec150904a92530ac414c82ad23da459483691bc90c70ac48f64837857647b20d5c2bb2379048e036809c8027004c81b804510c6477c0388123180647b2091c86323be01c409185e1101a24a2091d19916be218c8ef8071218e20dc830806123d646644b684bb09da13cc8ea91e508da1b5c0919361075224fc0d5909e92db218c88c91de90c7431c41b9061002640dc02291eb10c625b4232916492db179c030804523321c1c15291ed12da22fc97582a1237a028c0e8820321ea427a4b6c5e7094e0f1425f91e523aa1b8c14a4863a332) (q (ReplayFast.packedGroup 6 0x1044a25323888a4c8a825c44d2095440634491009227019c489400f8dda003a81cc057207117b628285ec928f01f44a3427d80ae09f244ec49b113a0bfa9f6c22d045e02b492953eb832a08c29dfc35f032e4efa854c69921514fa6072936ea7cf039c9c353e5884e10741804177814e00ec0bb53e38c32487a9f0c5190cf619629efc65b0cc649a63d19268a7bb06ec23083d4a3d70cdc19d80ad23d54f6e213841d0ea20c1220ac68b045d0f062f5886a877f0f0420583be8813105420988da880f102420388da91db1a5c2cc88ed0bed4f6636b88b526414f5e27993c8801f015400749378a0a24da9eac0430dbe121a9e9c06d02ae07dc0e752ad804a4ab2422c1ed108948f691e87f6a7a3151c24d42fb809e0bea49ec04d0289206640c893ca79f07dc04c42fb8dd60bec13c53cd87fa4cd29e5c7e307414f260a0804501394f1e3218514a78b1a1422387f6901b01f4406494b896a183a0bbc94b02ed4f0e24d854706094ee6374804b09fe4ee29c6c16927194f06276895ca77f0fec1d053bd934a18644ce46c58d8a1d4a397c72f254d4eee37484fb2773151c24c41198d7a1d4a01ec12b03a600f2067c0a70232033a99fc05d03aa4cfa9dbc70f05254ed630183d8902b179440a9318a7671a743dc81cd0c1d02d634480b5015a19bc211822e891716342458516964b09241278b24a763071c0e58030a75f1a543f582170cf221aa9d6c5a10c6e175a9d5c2d306754ea623a84790a994e9e33a9312a7370b1c080939aa74b118434e81cd04714e8e34886951c294e8623081bb04694e7e34e81bd046d23b62b7881f11d94e7634e81bd04714e6e1a2939988ba1d7c903539788c2072411a440581da08c2177c6690cca183a174c2ef080a0ba29cac63b26fd4e4e501824713194e468e78fff0986476a9c7c6170b7d4e3633e87930ff24a5c9c5c5990c3a16fa9c4c681209a4c8a9c1c43706864e0a919d233070d0cf636287a486730cf42138338a70f062c9a1536f88964dba327c67523ca193a9c2c34127070b1c17553818b32226a9bfc18b0bad4df64b08802a6f7039c11552038ebe480c40353798e320a429bbc0b904512476163834512394dd63c98382a6e716a40ae537180ea0a3a985d30b12a54dbe0c48228a6db1bac13c536b864a21f42b85367888642943c9885912b24c8a9aed2bb100d4d6e03c828ea6b31bac13b534185020c7a1b8c37104414cee9198380a45f4c8c9178220a65b057c114532590ae0882991c7430d021fe298fc6810c9d4c763c99110a627146429e530b91c216fa984c28b259d4c1e40b89008e971d3c3a586cea5f702440a652f788ae200a977c3ef251d4bb64b292eb919a4b762bd86a0a58711043c987f48bf341bc2fc52af889a0394114817b030e022c9589238a54b038406a8030a5470d7c1d052a18cca154a949c89912ad4a2641e87f4a50f11a490c87f6a50348ec1de52738a321fdc937d0610a6d49b61de92bb100549ae28c8536a4d306442ec5111888244443fa52678dda126292ec715052149662d2815ca4930a7489a524791ca208c1c3523981ca08a418282ff030e48e2921c305247f0bfc91cc6eb04f548a6223868524471ce43fb520f83120e82904c5a10c1947fe14083baa3e3039411451198d0a44628f7c5190ae147b60c883a0a3d701d401851e592ae477e46686a0a3ab1d440748304a37b0c441dc5199a5b20b9a8b2c87b0641431e3f587ab06b2431a894c7170961449e34d8519221d448e39c853ca2330d64443c4410f2605b41c18887110a215c4a982210ff202e439c8304a2271d7c4025105a20a15b2888d2330705443e40288d50ae1443605c8220a20f11f40af85d6a20b23544035101832e08b287ac8a112c9433e44c8964a19b23842dd50c7a57e201a2fdc4a10bf542ae34d84a10f56186c2cc85f4a1531eac401437586ea0882853c3590bbd429621e867b0192428e0b68220a13f043419d48d78e1e0a4243ec87d11ad41be4758964a0d71c5c43250619142255a828c6ef04ed41364aa88cb0a79412e072822ea06f0f2411c415980a6056280cc05304e9401e37282769f2709dc13a86b3002a0a4a778c07b24c53a8e2d9863524ca0104459896c9b4b07bc2d980412472121a692c6e51887012413c456389f2158a601c07323fd2fbe2cc83308d4701d4351415982b2066a5afc69d0471106e192887b0835257603b921c928b16e44ae493f8de213ec14a439180ea0e42493c04d124e068c913927c90db177c43682ea926b013c13c46018de21802399c0530e6524a60278146924f0134991488980f2173a420c0530dde0e6c13d483791d217d241ac051092d00ce37880570939004e8cc803300261db48f6401380260af480347358e6a0b5a300c057268917fe30085ff0cdd20b62e5880e904f015480c429580a20a52412c53d1196236a399c6e50aaf0e4c13d44f580fa222212dc07b24d105ce36f8484824f0d7c1ec4033a3de004c80381730aae47b40938033206e013c12d4127a332004c80382b9055e46f4893805723aa1f8c26c91ea8067155c8f68033002a004c803919905460ae4157812722ca46f4893870f20da015c0299335218e475484f83a900ba07540a88089104e20949208847035e178427a91e524e6477c2f3882c89eb157c8ef926b24d2479427a852f0e66) (ReplayFast.packedGroup 6 0x1752aa0c04f009a0e72a9fc665047554f621b82e685d710dc175419d802a0672a9dd28529f154e61d08053073d54de015801d01e554d68548c5caa671a1c2aa86690bb954c60258550aa5f192428b552da9f201241ce552b831224d49b7453b8a7654a6830931ea91352246e683ed1875549e2548514aa4b0b4c06d92548fe7188c70842db85b61fcaa91c7a72869548623e853e8c6f18dc2d0924d89124932a8fc1c926115476a2a8e02aa3701e419c551984ce099419b52d9a5b21fcaa7cc39d29f209e2176d2d905d951e63249478aa2f1eac40347a186be1e843ce93f885ab1fbc16a432b86564b3aa8ac5a10c6e1a1c24485d4aa2715dc3bd551183920714018550faa12543603c8334a83b1fb4a0e550b809a013c1d1550986760cd4a83c7152669541600a81128e6b02cc39a43b5876a44f2202c68b089610121dac3b50bbd540e83785f4a8575004225868b10ba242496f942b27e15256230949495db2bb45788030aa031a64a7fc7ab215218742cc81a90bf153f6910868b15e153ee8fc90a8a9e71e8c34494f2926b53e449a839ca9f30e7437783a0a9ef112c0c983a3009e08a29b5c45d02021d7c34d857d0a324daaa7ac44505d64b643fc540586be5012a79c19723f9480e34d9202a9e3030c3a182e8a9df195429b54ed858e5392a75c04703394c1e0e694ca850b0a1c1429306862f11644ad888b062e177aa74c2c705c947f631c91fca9cf1a1c2a654e5888a4c8c96c93f4a9c71a740e6823ca9c30ad489a54ada95a0f62a6bc66b0cc2175a924d4d721ca49247e954d7a9ae0aac15b90c8a9bf1d7c2be9126a21f1a6c88754dd80d601bc19a54db837e4c22a6cc3530692359aa6bcfad053e3ee2a6ac49d0066014417f5499889209bca4c54d3889209bca5254d18cca036405b4fbd85720af415191468b4f0a847de43638b4e1ec43ce83629f571eac0d48faaa84b2224a128234a99f190430854cd89823fcaa65c35f07a953261a482811f71531e11c807304755316224819301d608a2a61c099296e011c11454c1929a52fe4ad90a8a97b0574a5dc663047152e69638234a96f011404c54b5a966399415d8e76a967398c78d82bf1e4d52c678d8f03054e398aa57c42b05fd52b638c80750525040e107806b02050e361c68430a6c701ac9b154ab88ba1d7c34d948f2402201aa54c06d039d529e44783bea94b011417f54a3851a0cdaa50c06f05f9527e19d83350e2a52760379334a437118c90d53ef8e9e4fbaa4dc3f513d1526607582fea43f187490f549790f2523e3af948ea92b1ee40e683d8a927069c11c45318d0214c43fb5491a6f2411c14780790c21523e0808326a91b06a43d583bea917072c11b548987ea0fa4616548786c2055c1ce5475a8ea37baa42c43b0fe9200613f83388ca7194c4014317862e2002a41c7550e61520634d8802a8ff1094a0a547d8c9245baa3dc7a303220e8aa3cc7290a2951de3a88302a8eb0a046c251138d36444aa39c0510bad51c60358073041951be4aa932282f3161c23f853a82eb05e40028174a8db06441b09462a8d709a4a18546987d22a6a90ac44908c64dbc90a80d901d6196c330890528b600c2911c94f24454a8632d92a0a8cf1fbc168843084e3112413887a1073d50d63949434a1f706e487d546580d60272a31c1b324b151862c084a10add048e10a8123041d517e31d85a125cd517605c9276862f104418b83baa8b70d8490d54598f421f92a1ec1112879515e137818d0745515698f9061262510160c98404a8a750549b754518b1a1cc2a27c26f256951363c387f4a8971df440c5415847602b4a0a54498302064c018544789121542989c6810e864c4aa22c59927c1510e224842b071a0bfaa20c28107d244aaa1fc42b08420e7aa1ec10f006150ee0be803086c70d8c3c2481990322512a1cc39f0742014c13c54379492293436754358c921f92a19c6810d0a3342a18c361006150be1f48a9ea85b500470553ff8d0e12249ff85d4a8130644a0451018d16112c8808909045a241496f942b830200c2a14c337284a0cea16bc51f0a420b5aa11c22d284608baa0fc455283d509e03a84b4a84b01d499a5423809a03daa10c22f045a0134962541f88a63562a0ec3630861506e23a84770a190c1e18383a4a83310c491382d10d9d505e1388302a82b08e411d80730225504e028849ca66f009c0e751378a2e4cdc2864fd59faa44dca08c06f051d503e2088320a81b12242a6540b84de0c0aa04c4890c8a176a1c4c38908614fb634493eca627030c2be9312a7eb1d0c9fa53fb8c864fea9bfc64526fd03c622680f10609501e07f823aa80b1184218540390e64e0aa00c44b22014ffe334854ca7fb06442ed4b5f88c62d7a9fdc4890bb54fe636787b7051a0f5a183c42b060d4fde3c4891a8f6f1ecc3db86cea7eb030c17553f3914221d218ac35f06294fc6225822ca7df112413882cd06014f8e3b087630d9d4abe9f492aea7b3138c9ec484589b221126e9c4d71ba54b7e00b92dea77f1e8c9df53df8d224f8a9d3c6f720114e36220938ca72b16849ca539b8af64e9a907c69b27352c961288b2492db112c90743c580ce0f12020c04112d9167e239859ea4230ad490842cb84be0b2a854c45b21514f5e32393de82e701c49eb4043808605ca961c67d25854c8626c9320928b))) (q (ReplayFast.packedGroup 6 0x113491c45f180e617c2b31d6631bee189c61956638c56189461b566188b63542b2fc2b105324562ae6cab11596573451b56518c0a5942b2ec45708aa114c6ae565b888a1fd29a9c1c326a559666fe861f1c293f062218fc095b32bf456d861915b1579e13795e6896f192432084b6a8f70ffca3d534d803e005407d4afd8c3e189457e513f84ca4d320cfc17d033d169e2d3913f05463f6a2d3c2b90b4d595e7e5912d054e45a2a73c5cb29cd1bb6376849cacab17241d05653a63e2d72a1fc00f287d594603d84b6ac9f007c00a80f2ac9b1c6c367564b9c1a1864709561780a21262a09c54b28252eb6b0b8b310c422eb2b24d0d10c15591e15b829d22b13f767ed84c11fb959168c084c32311590e8d084c3235559063fb894f08ae58fe4528468ac7b5884b11cfed2c4640027e9cfd31f9613047e6563b8d6612dab1cc6690cbe1762b1bc34d06a62da2b1ac425083a0e7ab19c027003203dab12c2632c4958c6ae28973049e2642ae2c2512b89513e2248301289e0c12b17c6450a2958b63248514871349241c48f271cc652d61558f02a96752d4a59562baa164ad2b0bc62b2c2d58a603a9612ac4f19dc33c8b529f83111c68e42b39f820aca1b7c5a506dd0c1e07783070aa152d6a5a82b9057a3cfa7ded44904593ee67de8fb8ac4358848e884c323b958961338300ac4713047fa5621899e136c8e142b3a2de3f4415990e2ac3f1bac3a9561d8c021542b0dd50b2589586659786271741585e30f8b36833f16a40cf5615a63e323ab09d37105fa049ab08c6750ce62ec2b07cfcf054e44c2370c6e10dca0e7ab06c6950c9d582e7e18496ac131b8c9a256078cee19cc7065605848e2e328ddd1bb186e188470451bb8c4e186461c4c59a37631643108e40a377189c30c8c5ea17742ec8dd83b72289580e8548dc8ac032da45bd8343175157fe33c86750ce63332183c057060d2b9e33a867315cd3f0e225819300a208a27decfbd1f860a9415d8fba9f873ef47e182a11fc51b1635b86c4abfb1f541d255fb889651ac1d0839f04c651227e0d5fb1f820a647da55fb855e0a8c86955f98d161532aa0d54101f553d63a182c729e9038e071803086df0d841b755f78dd6310a0cfc361033d04663598118abeb384c98f8d18abe719dc33c867519a557c633b8675176d0e6e81c85d7073617525a4cb49173a091c6594b4984a209245a4541988925062af7c6770cf219cc66d55ed884a0572a1dc04d287557ae8ec91e1099e3ff2374c01b01f512563748494a8271ba4a0955e9808e50ec04f55e7831a0162af2c439086e10ec63d52d5840607f496a55e380e25786024809c871f0124a324389871e0e22aefcb8d048e328a592cb25034a2d1c89ac243165d0c1e224805100aa0c1a7dcd5df225644d415f8fb8abbf577c7e982a91f91577e15582a722e157761b0817d02b9576e0de863f0c1957660398075299557362c2864eab8f5734ae355d78cee19d470254318896489ca188430ab8f571c677834f16dd57361a995ccabab039c20a55d3929e4c7a730d191203e0b8c8714e5f9cc2397c2ef55d188b247fa717c6770cea19cc71755cf8cba0572ae6c347069a2d5aae5c43708762d9aae4c6910be94cde00f9336a7131d0c2229388ab8f0d241a08b5cab8b09344e955c38d12412aaa3c021002a068a3cdc79b2a8d57061a082c7064156fe81c935925c61542adec64724a20852addc88f077556e691687f6aaef1e1cabb55b786b255e2adac21d214156ce971901904514e563449394ab631a241175567aace36faad7c6890bad56b60758187045156ae50d8245158156a650f82451589541600b9504ab4f07f411c55a5aa9252a2ad1c0490131568664f82451b35567e67282451c2d559634d81012ac9545e22d87ab2a2e4aec8ff50a3887e19fc851559d851e504403c820aab3703fc9d055858d16061cac24919923242a2accc43b07c64b0c90cd219251d0c8e9008322a3db1e8c8f65597838201ac10955958ebe4af2ac9c045041556468fb8daca7d71a2422680eb27d5563e14f8ffeab1b116ca8b556982ca55a2a4bc45d292d4c0634e9300aa6741449ac92e304fa4064a99558b80420682ac4c4350705561e02982feab0b03b411546538376083a18bc95b0fd6194c18b558388761fdaac0cfd11fa6132c7e6557f8f621ed43a547838e2e1e0a20dc357083555f60b4938aaaf70b1c1a2936aaaf30b1c21e881281e31d4407855658ebe55923fcc4410ff155de0af8382aaeb005c01381a086e721bc409837305cd55ce0138021022555c62498058aadf0f9c1de556d86b20e0295ec45b2a2e1eac0d492bca6bb116c9ae83c2aad71e4c33e81692221545e34c95168b8711fc2e1556982d23362ab3c3e31bdd559628c857d0ae1558e02280f4aac306a4aac555f86ca0f62aaec45308ae37c2aadc70d0d9d3afe20f83d89d7b3af475f8812a9c71184a71473587c637c2197c32f0e690db6208836d05c9556622d87ab257a42a2a56d3a1037652b49ee5557809e1036372827a864f1ddc8b64323864e10341915555a0820c0aa23c58d288d554e926866925054dd60b69374aaa31a140b6931caa9f1684974504180ae4102aa6c06b0225552eaa58d8f07de3732aa5c3e507d2366aaa4c01900420262aa3c79f0d9d55161828301009e094aaa1c47b08ea) (q (ReplayFast.packedGroup 6 0x5cc25d968f1cee3d9481c90410936180426684c905b20dac29385ab2d5e3dcc49f85cb1d2e3b3401a8125043607940688175108620ca94ec06302e612ec9dc8601253a4f0c26784e30c8e3d8a9e1ce6d0996191c73a529d82e6018c9dc84bb253a126a9dcd6b11cda1304734529da53a242621186670852198413192f9045a47dc117890901b656cc13c81810d72531c01852f9834a2c9459c8ba504822d4294ec17300c64a7425d842f08464be4b569039093603a49e1529da53a39c42678f5ea5f305cc031929d25f2133c2608e6902ee39c297cc17300c64a747368f5f09b605dc7a6526982820c12748c7210d9d219e2af8eb4895f01b411e41779d0640e2031c06300da01ac21486670479018e024817300c61ae413d84bb013e027423a96a70976108c21682892d52217c3eb8f651eaa12f47b940638976012404e809f085e19b4211842d00c605dc43384af25f24102433c66d085e12ec024809d00c605dc013809f02e6108c2168263051249ec1048867254a24d413a4867809212ec04f81730cda10bc04e806302ee0a24104927b25ea10a405b8107276a584ca6588671d2212f47848f3705423c7a748c4230cc208b47488f071e3a3b1479a8edb0436119c1d78ca290cf3c8479c84b385423c2a0bbd3c9027e02da031c0490976027c0e8809d02e610bc2118429085a19ac1318031029e219c25793c9027e4ed41b595e902ba07f40da952d2a120c14ace93b900c63c9479e82a11e1d018e2598f091d263ab47a68ec704ba018c23685b302ed12ce25f8f071e3a0a8479a44af8976012404f81730cc219ac144904124d21802144c289095e3d8c25e8f6e895f134425f8f5e85133d347a784c51ea505ce25d84b3095e0124038809f2bc611dc217866d04c60a240b9813f016e00c49da819f1de54ed6217842304ea09ec375830490cf4bd493d815c851312ec14484b3095e39640248071013e10a421688672d564bd410493b51e6a0aa47834867897612cc25795e3085e108c43352f9a5fa217a72cd5e32d6610bc2118f5510cf40e48ea849a89670a24b5984b31eaa1ac6b5982630de24fdcb6044b3851212ec15e82ab09664c1478344b384c61bc49fb8f02895f098c1448e690de20c769fb8e5d2d665a1c73b428988ee1fbc217866d0fda199c2148661085a098c23684b30dae136c35893f70f061b3c37a871310ce016c03d807700e212bc72c83df067e395472e8e7f1cf60edc18e825d1aae357414487570f524be2433c4b309b6098c35893f70976135c26988672d473974b43c2a51cc5219e131847727ee10bc336842d0cd60124af1827910ce4bd493d815d00624a9405b813f27773c841528f0a90cf3c941528f0e90bf49ec10483a08d6312cc26b84db09761bbc37586b30dae11b4214842d074e217c02d807b00fa01c472c8e5d1cea39e473e8e550dfa4eec73d872b063a1ac473f87cf07aa5a1a358c25d0efa0edc3588867051112ceb5984bb096639dc038885f2d6612cc73b84bb00e2012404f95e308ee1fbc33687ed0cce10a4330842d04c64fdc3c186cf04f63c447c687132d7e3dcc2688f7f25ea082477083d91e7e0eccb5156bf84ba0dac04f81d108da10bc336842d0cd604fc0a08eb11d2e02dc03180312bd2053c0ae8ecd02ee4bd42d98f7ead67098c37280368967136426a84bb1ee63dfcb5984b32d7e4d84b60cf1105463c9ab5fc7cf085210b498283dead6712ec2598f3f085210b49da82a71e215a1e3f687172d654ed69b093b5128d59367c58f551f1a3b343be9686a7ef1fbc3f684772c991d1649793f70e895af670a875f1ac95aee39d80071235595630085cb2ca95ae62608944a64f1b5c26d93269d07015c21784231d055a6e3f7969aaab71c4c7b253bb8fde10bc214871312ba0cd43b24e83927e4eec18240378fde1fb423b955a806b00d401b8e82ad6f595430056b58a6a1212b59c6030f755ac626784db1e995abe7bf84cf1ce95ab6b568e751ec6130c7a956adad5a39a42668f4cad5b12fc26c8e6cad575aac7a984d31edd5aae26b84dd1e9d18163028ef0ad535aa426384d31e995aa67af84c11e9d5a9e33384292d490a5614a8304ad473c9c788842f08520cdc7c483132d455a9609f823aad473c9c79f84671aa15a86333842904715a7e78580691ebd5a76333842904755a6e3898764ad3307dc96656978e221d92b4ac7ef0fda098c23a86f10d9d5a4e36c85b10a5a1202b48c6fb0dfa3c22b47cf651eaa130c73b568d8dae1b547ad55e180de5782b45d31101515a262f287030f5d5a1e1bd8818927b011c49e522b88c608e4915823a8c63404c2f386ab0c621e6449c88f2a6af176c2d091290baa196c904512980da011c9ab46078c0e44a2b42c0e70aa151a6a348ac0ad0705440bb56818e524d12b3fc1e10bce18c28ced1a7097e4672b3ec4a1233559ee8bb85b122d159e62d89086acef21441105675a45a4bda7e5cfcb097e3f32b39c26d07e6436ab38c4c321f959be334865f0ba959b634385d4acd7251c3dc9360833b00840ce55bd802e005404a95bcaac30d64ab0566987c611a2b33c26d01414c2e96187932615599603a93b6ac8b591426d84cf22f54dfe344937e9f8310e47e0546382fe518aa19c6772865444e22e9112a77f112c9df48878cfa221a8f5d51923d5431e22d90c6a473) (ReplayFast.packedGroup 6 0x1b740008125006a1fbc3f68263026a078c3728709255a1b3c00e81ab04f61d9c2178423060a084429681d4842300743308f2b04220e4478982a31cf204eca5b92172569078e36e88330a5a14bc0f18f8705f63a5a0f1c1350dba20cc2978845112a0bec0f14895826a1b74419852f116d20ce09a889510660bec74b8561108a3a02419c895026a000424f8da51e4e3a5c2b08eb107223c4415182a11cee3cfc035813b2b4620cc1c74da5826a225445bc8450ac21bec01a8eb30e663a9c38a82bd05763954754935511123adc74e906912252116000849f072222cc02788b71e060af415d8e5d108a3c1245bc04f0002127c15582a50552398c78d884580d604ec42295a291673a2c1528e88912b1b7444a803502a63c9a44ac8950dba04d40008125006a02e42178423060a158424f81531f0e3ac417083911a423c4428682a10fc23cfa44ac76902691cce7588ea7054a3a9209ac6dd0002049401a87ef04c6157c09a8f8f05f61bac3a98e9b0a5e1ccc7c481538df6054a399c7ed03aa1c843a541d58e522b5209ac55f0dba00d436d852d112a39ec02f8039090a22dc920882b124a22cc796813505720a8c0448f451e2a1ccc8368ecf03aa3b8a459cf890df6402244ac7390abe0004092877b009210bc2118d25081a158475a8305102b01ac024866102764ad490b95a28f2f0daca2546dd80023d3c40a8f550f2e3d5c3b386dc8f2f00047a786dd0f2e1ce440a8f550dca1fbc21787ed0846098c38486cf003a09e418288151eaa1b9413187ed0fde1c24367801d04f609e41c88f07255a0004092842f0cc23c741518e690276568c90b944e8f2f00043cb8f4e908b0274419c2090a1920560008f4f0abe15847ac8eab072224fa3cbc5611d551b762af8f588c631ca42864557807e5ad2108c5611d6507b603584ae83c7158474040a98b32095c9c540418e52506a000c5570c2e1de424f80350fda000428980411eaa39dc02f80a90dde2104a6b8ecd0f4a21140f685b3072a084440a8f3f1f1a0a9c8688f1081531de40208f55000239dc2ab80351f1616c499088ad11664a2c93291152cfe3e3477090d12d810106000929d0ef2155c30b80010fda52cc02086ef1082018e1ca94d70f4901063bc855700021beca5986d7006a010437581751cae0af49ec8f308083155c3bc80010df652cc2378035008239f415e8f30808316c49ec87c90f2e39fa005ce79057a3caa000c5570ef200d40248001108249fc129836b0016018c0208ec305763b02031c0350ef2155c0248001108249fc129836b1086002a020c0350ef2155c0248001108249fc129836b00161bec184400b9eaa3b3479f85b300161ef47c6400b83de17940058814800301242ab86170ef200d43f684230cc210b433585d500023d547c586dd0b6202a479f81e31dc218c41d08ecd2c9a09ec13a804103de36941bd86b30dd622cc75185e10f76018c44a83a9170609441fb463180da0124211866103ee568c9428141045d078e79f85b10dba185c24f86670cd6069c2f381e30c1a18c41f78e0881531b7401a8ed51d9a010445992651d8a3b842f390d48003155c30b866b0cc217540248035085e10a437d968d00023d6c76980a91dca20cc7998f17054a3cc2419c00110653b4e01a88bb2482010476988331dab05d41c993270dd6018c80c4001ad1a1bec2ab80352d16000476a8ed79dae3c1415d8f029daf0aa41528f1a9dab3b1476a82a51dad3b16024806d03fa3ecc710c593013d24fe78382a51e3900062ab968d0df6185c33586610baa00d4037893f000202a445f89031c4216c42da8f5d1d8a1df4b4483a90766527479a86b302e938862f38667093e185c335860b009200d48098f831c410006333849f0aae185c33586610baa5a3449f860b00de012401a842f08523b647998ee71db617942d88e2100023e0e0e88f478b260262000c5e500022052799c06f1f660f2409f950928213b662ab86172d1a24fc3bc87e4927f1bec2ab803526aa434449f80a91db20aec76b493f8df600d498845578aae24fa765c8d12ac920ce7a382bb1e61155e76588331f061de47c685571cfe0af47994f838f9e3b2a79ec50700c6028a765c779093e3dfc37d8f7f27723cf47a980350cc219ac024927f0baa3e0c9e18ecb26360e4c101958aa7871b5c93453b99ea63dfc36b80350cc219ac2c9851324fe17547c1932724d23b2a993c0490726080caa481a0a53b39a415e8f1c906724fc3f088329caf39f472b9269916a25123cbc6d70efa1c7c492924112724c9c24384810f2e5aec73c4f85a622244a419c7791efe24fc4198f3d9cea0af4792493f8ef224fc7bf8f3d05763c9276fc567113524fe3bc94b30aaf199c21485570471210e79a82bb1e3920ce0248f530dae1c0c01a86610cd649fc2ea8f830e3e2494491924125165ae44898ecb1dbe0e4cb4c45578092141c97a417580a6155a0b9c6e50fde1fb402485091a4a018c04e87212559018e217842324d100d601a81752d2a1c2c38790410976180403181730cce10a4216866b01a21ccc0c8889707ae182c41988431cfe13347c24843908639d47328e5d0bca07d41d88c2a9087133479e82a71e1d20ce7368f09054e3cda0bac063006a05cc3ee96ac824b19b4330854f05f61532068c4230cc210b433587a32796176201ad29d00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b59852b2d81000600080631eca0e5c0034063890e001e0058577024a000401a842f0846098c00386e52d663d3473680491a4a10343b98f67060a14b40318f69102a033a031c7ef0fda1c240ea86ce800f00040038e6d00023d9478f8063025d033e2b28eac80c700047b28f1f00c60aec79b4063801600047a680cf1ece00d403193551ed63db437c81730fc23d8a067c0011e9a1b5c0058577024a00d417d86ab1d263c7c16c803f0a5e05544589241106224940678ead025e0e447b486f70e3d04be1528f08800f098c003812f026a39e437593f72d45078e1528e5c826b002c2bb807103c604d41088f8f0e263cac1528f1305763d0c1e5913726d1084623b87ef0fda098c37593f70d9e1c4c79682a51e29078e13181e31eae1bac9fb893e83c700d437b800b0dae1c7c492924102aa01c402484770aee049413181e305f61bac9fb88b283c7108c3308e9903c6159475941358092199c21484f725ea08e2097c00708ee002c2bb8125006a1fbc21787ed0852198433582631f0e3d5473b82fb0dd63a5c9fb86cf1e4e14bc7888713025e3e2419b83131ada2dc427b84a9012e0a847bf8d75180a3cfc30e80630baa35ca003c477001615dc09287ef0fda19843358263026a001c1088f551f1214b438986cf0dde3e2c14b8f7f0baa16c47bf869f1c590a5e333842909010846333842904223d6414b848189ee257411d4297927e098c3f687ef08ee1c4c36786ef1ea63d6c3698071006a4d841d48843265612d476d8f5d0df21df42f4829684230124214842d04224d84240807109ee405404f92f504120f62240c21100e2098c9fb86ef26c21c6c925884b0797199c335932b12950846005852d0da6012439c84770aee049401a87ef0fda198433582630ef61c4c36786ef04223c0c78b83cb1e1e1754b4985b102e622c435489310e920d346ff43cb9e2e01c4330866b09ee49ec75d85dd1c39084603886fd054a0aa47988f1b02e63c9427b8209013d05ce0b99692800f04d423b800b006a1fbc3f682631cee39ec73486d30e2611b429686cf0dde39f41089009124a248c920933321da5a4c24080071cea1d1435796a30e264d8403e83a92496178430187af1cfd084673b86fd0df2397473f807d096a52ca0f1c13b015a4ad404c803102f608b20b9d241124a402209ac7390eaa544c005c00103c6002c39c8135079605cc7b282111ced05ceb5981731cd90f2e09a800107963d94243c7df00023cdc00082b91e3d0f2e0f181352d663c9c03f94b305460f2c788413583c6121c09a427380da4f3a09ac71d000204d41398f3705763c7a139c211296504d609a82111cc60f2c139413580161b4c00080351cda04d492089250e3e1be4b4893551ed9121e000839703c6121c1e5852b857a52d2243c07f090d018e3f686ef1082018a257c0490cce10a4a3284af01390846333842904210f2e333866b0e364d8403e932b0796498492584ef0c1d121e38e94b2826b00047a6800b0e7200d4330866b24fe3dac4a28ec71daa080c1c985d51e7a4062005c001006a002c7a68f670dd63c7c3ba8f65090e39b4024827b06d60aec79b927f07263dac09a8ec6890f1dd47b28397857a3c7a005c26308ee5acc0058f551f0e1bac9fb8f271e220a8c73b804900e213ccaf196bf04f5002e131839727ee1bac98284f300150e5e333842904e63c0c15582111cc509ce3338429054a0af472e821189e65a94af141e38002098c7af96b31ee6078c7ba86eb27ee4eea0f1c0011ebe5acc7b9876700023d7cb598f730aae3de40f182d91e9e1b5c72980350fce0844785936100fa4cac1d483cb1dba3dec3be86f904e63ddc790871f12464ccc3d785e10bd24da47b784f7057a39c2139c6f90efa1b5c236872b274e1eb449289230ffa1fec497924112364ccc8fd874704be001c13087af0a5614cc3f88bef090d08460008f5f2d663dcc2ab8f7903c63d3c36b846d006a097437e839704e61b6c36e8f770e564e9c492891b0efa084236ec4770cce098c915969a8db75acc7b986fd0dae00d49348ec8872f5acc7b986fd04ba1b5c2368477006a1fbc33687ed0cce1984131878302ea1b3c7bd8ec90e261df44a283971eed155e0008f5f2d663dcc3f682630dde21049fb855700c71f6c03145579e160aa479c41e380023d7cb598f73024a00d40f18e950d563dd42ab87668d571fbcb0f45579e9e1b5c2ab9241124a1f247bd86f90e3d078e0008f5f2d663dcc7a78035009e4b8c13c836b0dde3de40f18393026a3b22108c7c91ef5078e0008f5f2d661d9c7b941358dae251440c92410d563a7a000c0010dba04d40f18f7304223de438586da8ecf3ce415d8f208e1700d417d86eb1e420af415d82a51ce23ce4785804926aa05d49da8f7b0f2e3b2236dc00103c61dec09a80010dba078c7b986d70df600d479082bd05760a947388f391e164d5438a8f7b11123e1476e42119e420af415d8e7124fe3ce20f1c7730dca04d436e8001024a127c01a87ef0fda098c7ba876d1eee1bfc39581e30d9e1c2c3878f7b1e165a7c1088e952aae3c841518e71102a15ac757421184ba1b6c2378557115a4a2c40593190efa3dbc3eb8f7883c700740d5813500021db4092842f08460c140f187df1e71078e79086e5003a09ec012842f08520ae41508e711e16205419d93b6826b) (ReplayFast.packedGroup 6 0x169e23a82a32299155e287821108ee11d4b3891088a57143c108847708ea078e0f1917e8a1f084426c84cd08ea11dc25796ad004a00748bd82a3055e452c82290f8895f588426684e309b24712108c2110ef2143c23b8475095e121e25f84cb1fdd084610884868a1f11dc23a96228a032bf4586861b160113f623d8ac513a6187c55e87c525d112ce25096bc895f3fa4254c4d71fed121e23b8475090e3fb47fa84bd1ff9121e23b8475090e132426a91c2890f11dc23a91cd09864762240c47708ea1ca4324840d812e144a1e5c64125d109863de860a8423084423b847504c10e5e26d94cc84c309847f484c51fd5098626884bf1fe5084626c821084bf097c1308812872b11dc23a85930c610e2604b850e863b146493743138af6276a184c85927c10a562d39656842311dc23a84df099a47020f1c4c3230d0756394809c82ef055426988b4826b1be426b8308824b01bc98d40d183fa52a2031d6451fa5004e158801280af191c2ed40358b4a57b2009c00b056a45b2005d1b3055a4632003c06f20be002c04f8047223a001a005d033231e4dbc048800b247209d488f82ad236a4c6c0fe9099007a4312005c421059a08a4ad98203223e0ab48da400780de40cc82f918f0092011c88f909904520ab401e8421236a43141e495088003001c009800b1e723c8400082bb1ee50006009800700023c840058f392d2a1c3c259400b8016001c0098f6f000241041b596950de240e401a86610cd60e540ba8f790bb23b2401985b500ae3dcc36a87310e261c543888f5f2d3e03447bd40578016000482083950de205d4330866b0bb2180439196948027004c000904100ae1e8c03140cfa0821e8c30040578002002c02b86f102ea198433585d90c02018e2c6803280af000400984fd09fe52ca009c00108461bc481c842f27a20a52005c0012082108c216800b002613ecb2a401380ae001c0098f7280af002c0009041084610b428088972d6d004e003805700263de202bc00b000e3ce400092fd057e39c2009c00b000e3ce40009695208240e4211842d0f0e0e842e586010066004c7bb871505523c2a009c71d0eaa5142005c00700025a5437a9041006a0e5400980571ef21b5438f8057000e000482083951ef2004cb4a800b0e323dec36a877d0de20dac49289390f3216ac94a8e71057a3c8202bc1770001004e000969500161c3c00390391d063dca005c007000240e4741800b0fc63dca005c007000240e474193ba800f0004820903900ae108c216857700c6001c005850325fa172c24d83a10412027c051806b01d20522005c0cf00025a54009800b0e323b5a005c013000e033c38e800b0001004e003806300021bc4330866b24fe0842003c0cf0e3a000481c86f108ea1fbc3f686010066001c9539450800f00040198601019e1c7481c9451000200cc3788063252a001c81c80130ea23e02009c0010de2018c30996950e2200cc06780070dea40e401a801324fe3b5a009c0130ea23e42009c6d50e3e1d444918f671e26004c9458069263103463be931925661e62067c063000e000437890390cc219ac06885050a063e1c067927f02ea17643a88032819f018c00080d10a0a3c9c0678f650de211d43f787ed1e7e0a8478892a7024903460318001208240e424d8601026a10bc21181d5032203420eac423085a1e8c1d041358002180424d80630de240e421784230cd649fc0ba929f041203468ea80a2819f000423e84ed1cb1018e000806301a2033c35880012d2a3d943878f1f05463c22067c0d100c6033c1cb412f87924dc2067c26300021bc49fb871d019e034600080630de2098c18e8e6c80c7127c2bb80012d2a1bc423a87ef0fda018c38792a701a2145400090390aee1cc424d40d180025a54031870f0fc252ca031c0012d2a018c24f80070aee40e406887091f0e1d4409a849a81a3001c00090390abe3e3c7c487290ea2126a067c1d52081018e38e800120820754b5140078aee0004b4a8739000e034409780631cda001c068812f1cee398c0f18007025e000437884750fde1fb495380ce825f034400090390e7210bc21183052d2a1034189871507123d940978f1e87130c4c00090390e7210bc211830507965a5438a80d10ac21cca189c00120721ce42178423060a0c4c1c483cb8002410402b8475085a19ac13183ca8627000481c8739085e108c182840d06263da2206c001207213b4af180e909350c4e39c8001207210bc211830500020c4c276904100ae11d4216866b04c6159475683cb80d604ec0568099127643eca1d815c8627000481c849b01d212ba068c00120721ce42178423060a001cb4a90412d661c2418985050bda180407480a3032203421c4c56110cd0c4e73680cf8abe39ea005d2752081001e39c80070aee0004b4a80cf00025a543908001207210bc211830500fe15dcb4a8667085214543bd849b0ec6002a14bc55f1e3d08460ba85d883ab01fc217842929660af41c4400b81d25052003c00100161ce42bb90390cda19843218649000e00ca09ad3c7006504962af8f88819f5acc031c7130ef5002e33384290472108c00086010b924104216866d0e7215dc24d94e707420804000866d0e7215dc24d90390cc2001e2a980e9121100060058577000e01fc00096b300c61c6c03e9305249618f428b4063800e)) (q (ReplayFast.packedGroup 6 0x12848d687d723551c26a178ac48de30ffc54f840d0c8e2c043248adf0da62b1436386c10d72009423a942f266a1bc450f885d27d22c645788753149a11fc3a191a28de3057c105840d0c922b7c3208b0d0da611dc23a821b0de259f420686471602192456f8641161a11dc2dc84a1235a45043e083b7235d1bc623b8475216a42dc80784bd028242e2377cfdd099e136c8cd46d3881a1f842068025003a192404e815f041606ec20686471602192456f8641161a26ac562847708ea2a7cad486d30b02128458c86dd23822a1442e85948dbb1ae4365847506d60f8c3c987a523491b4e20686471602192456f8ac50d7211dc365847f0b722bc442e8a850f4a0f8c7f384c323591aa687490d905463eda206c00715be057c23a847b0da6176c9bf8ac5143e001c56f847708ea091435489ab0fb21032369cb19000e2b7c0af8b010cfa1b4c318820f135606ec54f86dd0f0e2b14a17835308a61b9621d92888dbb057c56286db8da6083c0dd800715be18c44d58475285e0d4cb3d916e8da7001c56f86d3035a26aa369cac507fa2a7c22983ff150a0f84358c3530d5f110441e92c28d571a74aed46a9800e2b7cad48215012e26aa318c0970429182632d920a8c072c643a18a4c8b971a4c2e4c57b0c9d169e4a792c28ad71e9c29ac69525ed140629a85b9044113f628c93ae88d718243504211800e2aac1088593071108461088a070d162ac43448ab7158a001c55586710cb611dc23d89910b12571490586932bb62a3455e86190d42242c4ad90a915a10e260038041155506b623b8475035908465628007155611dc23a8247048626444e981ad8b260e2201ec2b10532457201dc03b13d2188c586403b8c3e18ac4f04007807a00ec003821108ea2b1430f86250c562af455b89d3272a281c1238991027e4e7a053c1bd0c19018621382fe807b001c23b803d0ad612fc26b84d123b500f601d8007042212ec012801d013e074427e403b800e11ac2628061007615ac23a84770fbe4674233917c8077084425d8025003a0274003846b0996018423a803b0ef2119c8c0403b800e00ec3bc85a68077007401282110976027c0e88141027e0454003846b0996018435c84750a02204498d918120b240ac85f909100ca029c2f38151043600f401d81ad21fe212413c882f223511ae030821109761ae423b8025003a11d4235809d013e4f2409f85c9204a45ec82b919b10224c6c85e908f007a43e41ff827a8b9311dc23a846722f511ae23a806108ee001c2b5917b0fbe119c8cd4061842212ec012801d013a001c25f84d709a211dc030846b08ce1de48c4446b88ce4612030c00709a2135c25f847700c2476c3ef91a680c3018400384d7097e11dc8b58501231101861088141027e001c26b84bf097611dc2e4850120b611dc81680a7007e1ae42358025003a027c408931b2186425448f806102a2086c01e883f2216202413d936f12d1172626b84bf08ee1de48d5450189760844012931b003a2044003847708ea1f643e685db0c2214022d3c4750b4e12fc26591a08b4f11dc23a91ab09ae466a2b5c47708ea15ac8e284dd238115ae26584c5239d155e231939c8a572ac423f8ab68a1f196c1164007842212ec36086b908ee009400e809f000e000413d852b07fe143c8d490430542454a287c50f0ef212ec00e80250422027c003852b0d7209ec36083ff0aae12f400091b120860a848ab45578d7200743608001004a11d48cf904305424532287c52b000e000400e80250d821ae423a90430a1e4744152914c8a1f084400e80250976027423a85570a1e04fc9e4800700021ae436090430a56027c13d836b03a211ac260915d2066417c12e8069054246d40fe927f072643148f490990b725a0a2abc01d000e000401286b90d8211dc821852b23ba0a948a9452b88ee11d429585a7230d14ae00e8025042212ec04e847708ea461c295813f0ede41542b59192800f11dc0039187097611dc0039109003a0094108809f0d8211dc0128299055a454c9e691a8800f11d400385570b4f463c260917e8aaf001c23a85a70a5612ec00e80250422027423a93c90eea1644181901f22fe155c8c845a78976001c01282110b4e4f243ba8e608b4f11d4295d18b097a45fa003c0070a561dd42e4452b803a009410884bb013e027423a850f027e14ac3608025223e0a648ae832da7424cd2003c01d004a084425d809f013a1b0423a85a70b96143c9e4813f060614ac7bf911f05320ab48ae91b5266a0a4c19683f9000e113a2e5c5a70ede172600e8025042212ec04f86c108ee11d42e484bd12a2172c14c83fd266a45322e4c6c1004a028414c82ad22ae4f348d845a7842212ec01284750a56169c30193c906061722301c7df0b9612f405082ad2361172e87e82ad233d172625d86c108ea14ac2d3801d004a084404f809d027e16442e58299055a17248a693cd233d172e890856b2091172614c82ad0b920b7c16e90348b9312ec360801d004a084404f847708ea28fc250847f148e290c9a99357266a1f648a245a7803a009425d8211013a11d43bd91d1223e479c9e4859105be0c0c81985578a6a28fa295c4c1056243f2287c50f239a13048f0450f898e12f48e84211842214ac28782af0aad143e23a847704221ae4360852b0a1e5ab4012801d2086169c26182a322a5) (q (ReplayFast.packedGroup 6 0x43445c47bd821a08ea301c6030f2e25e2301c2470c05010630b80408f5b0434a84479981720522385c47908ea1c2a3cbc247049226423c1c00106011d9e000842f08460c02385c68b0e151d8e4eb862115b51d1e33c867314211c5623b84750e2a4e442608733899e3faa38ac47708ea47041cb91da8e2311dc23a851908fe3d2c44d46f19196244236ec4a10ad91b6e2c986d3812e052a009c24f049226f2005c01300151b2e33b867515e9180e2c189788b87160c4c8440d8af62ac2103c2071589102e3d3823188c206ec0934207840e102c542823108ea2c6421d840d143e56a43428241135627a40538b0d0b5e2c042cc87f512a623842df86170e6516be3d1864727f9103658c843b040e102c542823128022c0433e85af13d210341f587f5153e254c9d288e127162c32206c01d005e00ac012840b150a112c2d789e9049626acaea8aed16325004580867d0876081c11887f512a6238420686cb0b8510364f4824b1356081c3b186e50cb6114422a840d047516be58c840b150a5004580867d040e485c32d920b153e114c2d789ab285e0d4c37245af88162a1490b865b24162a7c00e802f0056009442e8aed07fe062411886c70d724fa4301875307d2422a103cb190b5e081c4f4824b048226ac50f86d3069a2932369c40b150a112c82580e50cc208a4a21921b068e29a2365c6c70d821ae43658593068e0d345349437021a18a60728148840f16bc233840b150a081c36e86490c520624ad48733135518a63c3823108ea176c58083ff2cf2420a103c46708162a14118847708ea18a456f80070da61b6c10386ee8db708c436983ff08ee11d438a46d3800e11dc23a8209040a420c84484c1210918a623b84750c92144c04b8353135516be3c3840b150a11dc23a86f10b5e18a43248513012e26acad4940103121b6c58046298b5e1bc43c38adf0c52001c2058a850d7211dc00e847500c6082410286d28c53102c542844915be001c2058a85046211dc012847500c60824102885f20fa0d7ca1745af8de211dc012801d08ea16bc3148adf013e018a314c9e9049626ac1208a1f08162a1422595d50ec61d9ca008b010cfa10ec36386c10c521fdc39c885b0b264b22314c43b12b222a438887468b5f0074017802b004a27a412589ab0482287c2058a85089657545769401160219f437887e904621b1c35c8475149a1d4c301931f129a254c4aa88e1119618a456f8f29230614642d785b11136464434b863d161918a623b847508fe18a48e985bd238e131ca774767803a00bc015802515da08c436386b9044a03943a9860321011d8e00e802f005600944f4824b1356090450f840b150a112caea8aed0876412c5268b1f263e115c4ac88a90e8f526c23446f18e521b7656f87dd000d102e58c840b143e56a412089ab13d21b743c986f08dbb102c50f824113d256a44d586dd0de32c0432387328dbb102c50f824113d22c641b582310d7211dc017801d0d9611d42d587a503461b6c84b909307de19248468adf0fc6130484d440b96320dac11886c70d7200bc012801d0d9600ac20586dd16021e943c9874703421bc4384875315da180c84e474796321b74580867d04621d1c30b8641161a166498547478e66102a36ec6dd0d6227a236ec40b2b86293434483f1163e115c36e868f0d3a2c34ab08a9f08c21d1c11784210ec6444c4028a69021a48123b1c40b1632257c4a7931f0e1e2bc23a3ca4d16321b1c35c8477005e009400e802b0172039c57687530d021464301931f129a25544ad88cb2226201429e8a690abe1594086905c8dbb1a2458f95c3149a1b1c3609221085208ec0868a690eca1d7c1a18f2c881726ac12589e908161ac60c586470db9102e4d583ef16022c643c9867d0462444420586b0814f11dc23d86410d3a029a2e1cadf0c52170a3a2c26d069a436a399c007035a2b7a377c6ef2c863f8a38ac6ef21111c4622b8b1e8de300bc00e844d0de11c3e23c84750d161644385c0e70a9d1bc607295c3034208a2206c10d14d108c620689e90462287c1208ac4846310344f4815f0d8e1ae423a81e50e162c040b48a8508964fc4114865b0cc21a2ca7e86f101ca08c438787530c063fc42dc90048e1f057c20689e90e162c040b48a8527e2198432d94fd0d16112c11481e903ce079436386b901ca1d4c301823120061f6c7f2423184621c2e0af847508f61b7434487d30bb908c60af840d13d22c040b48a85089608c4578807f0d8e1ae400e93f104522c6432d80b901ca04ec52682790ea6180c222870b0f0e4c8c4aa8873270a22e4534470b804a0e8c1d283fb084a10ac5628a9f2a120d3453482811fa908c634580e704611bc620689e91356092c56246dd88ea11ecad746d384f20e8a206c6d3158a103430b815f0c8219243238b0d15be2c042cc86dd0de21c2458c8af10cfa11fc3858a850f2616ec470895329091c2e1fe835f0fa625b2378c6dd07fa10343238b010da6009450f816d08c24e840dd8a8529960434b0946dd881a191c580864915be190458686d3158a057c35c86cb153e1bc4542816d143e2c643d286dd08fe2bc4384c68b26f51b763c9864708ee11d436e91c904021f3c86085f323ad1bc6206864915be11dc23a83ff0de207fc38486ef0e161f748d0470b881a191c580864915be190458684770b72) (ReplayFast.packedGroup 6 0x11d40b982b1014105ce23a800109a60ac477e81730fc23bda23ac007000210bc21183010fde1fb477c8f7305be14b46908a3b097a1decaad86ce872b001c330866d0a9a0004217842306021fbc3f686f50d9e0e5477c8f7305be14b451d439584ca1be437e83951e1614b4569439589a65aac3e78f7a865b000477d82b11f0d0ba61708e868527028c3d694108423111c064922e840f10ac210839c81c709b417440d7800e035c07141ad800e037c93e40a7a0c63e8c0e98fa68077001c49e803101a6066a012d1bb004900be00386eb0e5d00967058e110c3a30ea009c46103760fe40934007840e004c053847b0d26001c358870f15ce00ec3608025005e2c54575857b035a1a84485895b22262984086832d067106b60d68012805f004c053847b000e1ac401781ad8c2e06b456c402f800e1ac423d870f15ce1a4c01786a1121a242c1088b0715f20a4c1ca8ae28527166423b847508fe12847a487108423170c009847b0d26001c358870f15ce084423b84750fd64bdc85487a705262a6454a84810b321464548886b08fe12847a4429380261b0401283fd274206ec086829307b500be0098481005d170e23d8965119a0e5400980a708f61a4c00386b10e1e2b9c0178ad90d4111ee108825108f6261c2e189b088f708441288013000e029c4d286b1277a1d8c4ce8673136e485c23d865b0d42482c48594bf1315170e1088251000e1ac44ce8013014e26942cc93bd0ec619cc4db92c3261625340af895b25ee42a43d3898b08c20ff490581bb0cb60f6420f822c88f7001c009885d0e29001e1088007040e1e5c1288978800f0e541088013040e09240538693141a285c51480070c3e15fc323874714221a84295890b0f56256c4ff84790d95084610880130902004c55580070c82081c3b18647156e2af45688617042215fc295823f0f56242c546895b2742444c0868a5688f304349d043958902004a189c8e111910846189801308ea11ec5688395000e08445558207242e4dfc34a85c314ea2adc0538673157a186435c43958c2e0c4c0098479157a0e5434c82070b86482c32d921714ea1ac455b86730d731a84486894f25862b2a358c6b1002514ae34c87eb0b3219cc350890b12b6239c40187ff0bea103c76f4479814e004a1caca8d157a1a648548965119a185c10385c30d4219dc5654313940e1e5c1034013840e004cb18421f92b6444a0bac10d08c6493a017c5770e161b7a015c463213d007634e87e68027004c103821f062612ec00386170d7200bc012801d08ea00ac38786df1c5e11e455b8ad1156214ac34a86a1072a243422680e5118e237c114815f0b7a195429b8739060648940ba809f227e0a5223cc20708f2093c4f84479843e004c103870f1c5e0c4c25d80070c961b7c30b86950d42242c4ad824f0d3a1f9c363421f8626001c31c80132b86081c3b1870f043e093c1cac0070c2e573210fc0070c2e276c2c2821e8027004c10341778dae05da189c207002611e434987fd06261fec32d86710fce20244b288cd072a1a82404c6c7049e2b448898a568ff7004c82580130ffa0c4c349847708f61fec4e98ab1146e2b2c32786170c42189c55e8ab70d3a0984aa147fd8b1e1c2a3fdc24f0d260c4c10f83958c2e0e5223ccaab049e275a009c01308f11fc605c87bd888e08823c1c0e505fd087e4ed89c30c9e27b2021c21f00860ab41588299228d010e021829b29c11d8e34a869116291b4e10481fd0c211b2e514911313ed1b1e4f89113138d1aae22e875f0202443a301c42f0f05103626384e11fd100ee01d8206878348b498f43898cfa16640b4930a86ab000417f4153a196436c1518fae808744ac14f9170808312f40a9403b8eaa010c301840d00760104128875500861dc4301840d007601041aa8b250056007407a84751562281c060902707121924323852a86ab010c01d83550eaa180c20695c500810d5635880a700862b9c3aa8603081a00ec0208251156e1034301869500860f0455e86190d41010634a847708ea11ec4cc89910cea115c402824f049225944b98979119a1a8430b8007132a4dfc35593bc80771b1c3b880430d960d5423187bd0da61a74020803b0ec51b4e20686030d2a010c350869d07811b1e36386c10eca043436086c70eca1dc402181490da6052a295c52b15551b4e012801d0056118c3de93a1273e08d432d950927a610841669348881b1dc402186c70d821fc43b286df021a1b4c02183138626093c20646df8af61b7a3f8c0430e2b160c2bd89988dbf15fc56a460395a21dc436386c104a2093c4db89f10eca118c0868235029607fc04b800715c50f063f58755121624344ad88d1100a1ffc207845715622af428c83c10ad9174e34a87fe88f3281c12189d286ab1b1c3608764808711e423a80430ee21da4afc40438ee2180c3b48025003a4ea43b6804309761fec38a40438eda1fc43b484750aa2092412386030a4e1ae400e8043014209e40748796808711d402191cf056245f2021c4770dbe010c458924110fe24941aa82b10e3e1bec8c24355a3c6463416f82af05320d547ff85d322b11fee3fd809c8fe31dc43b4847908ea15342a887f101d225e41288a068fe3196c36386c10fe254da301c6c70d8211e423a85770ed21534afc865b0fe2180a3fdc65b0d8e1b043f8c7650fcf)))) (q (q (ReplayFast.packedGroup 6 0x253ca26497384ca09a41fe93dc92df2a04128898292d327e41248a8092bb262412289fa909722cc42589b892a3114c22a893f14a125164a2824b049e269a4a5c3592ad525164b7825113c9087e532821f1635250633b9484927f09941338463124d1e8634a8804876324fc3d083b121611e861db87a1225524fe8bc87a121650c3e1878804927b19dcb2d493b858e4a4249cd579125f257c88944658b1a503214bc26504c604bc14b8f26825f09941318465025e3be245ac01b00463d1c04f46a992123eb2159c26504c60aca14ec6a9116a44ec14e8fd6924f043419a491fa206434a48dc26504c643a489282a521b1244e3e283d69223099413180430ee643dc8a4829922e5242615390c891933f2414e912a917316440a648b7a2620a7c8c648b5855e0a647e348b39166093c1218a029167286c1208ac083e307c40f481f303ea3e8a0f8c1f11fc2079c7d241f183e2079484340a79166418c05381dd1f5122ce0f481f303be3e7a458c4990bad225e1a18866912b47e4947487f834e5562433c7b7251d1da63d5876887bf09941348461039a1ee41ef485f87ca0fbc54441c383864d7a426c60b0c1a1e9c0d3926c909709244f240f7803600a4079884d01ed1da61ac956e8c07121c7f445f186765464351442f800210bc30182ff0ed217c2424c5af093651ea422c35f2611210e3f4867d10d5160634b8581094215ca420c463021a08d241fc343251d20f605c9122906705cc98f483182e64b0a40cc2752ccd205611d94c70cd520262d481c70c1d1ff601380210e151fee3f585590abe21ac4af87fe805f0b3419a9225005e0bfa3f7c3ff041d1ede10f88a28f5b41b4995850c85f30f24a0842f385e60be421847a187660ebc89e43b1a1660ec4856479b812a023c0184797815a0134003478184761af620e822e8bab1af41fd835f0d7e1acc2ea4763a07257dc2a8474b80ee498a2e2c7810b8a1e923a3c55104fa0282397c5990d2217da0dfc1b5037e035a38ac9130be64cba003c00718051c4600395bc8e1f001c7de470b800e57ea37cc00728311bd6003946a8de7001ca1846e9800e50ea36fc00728911b3e003879a8d97001ca8846c7800e43ea360c0072afd1ae600387a08d63001ca1546a7800e4402351c007287919b600392148cd7001c9f645f1800e47aa2f6c0070e95175600393f88b87001c9f1452d800e1eda292c007276112de00392508903001c929447b800e249a23bc007254911d600392ae872b001c2f8432d800e4ac217ec007254d0bde00386ce8063001c01842e9a4c21af429242e380e24d2a16fc0710c8e12dc35986128577166415ac67d26150a4e34a85c8824b012c24b4037806e049400082931dda0ac478d429380020ad415d8eea85130bf41ec828e82e7087c4a6403782e600dc3ee812505121f44330866b05261b8c2ea82ad1e4a3cc416f8e631e3a16c426c8da2855b00041718e65055a396a149c00105d2099417b829305c6396a17bc26529610ba600387ed0fde3a42171c001055e0ae477642898002108c2168134806f05cc0928001084610b401b81358fa20e7a01bc12502e65a843ee806d0fa2108c330866b006e1b8c02585ed268a17640fb809b2baa4b8201bc00708461fb414480010fde10bc33686610ee61de439287210602153401b91290d9e04d411680290dd10a263ee836b0fa20a2402384230cc219acb50806d03ee055c970809b034257542f685d485bf000478d8eeb06f23cc2144c00105be3bb477e837b1d7100de67e8a2f006e0a2216fd29b06f20df47614135800204d47758e8b05c63caa149c2ad05323c120b9c12500023be479f82ad1e4d04963ef812502e60a4c73b866708525a74ad3813f01450a4e1498f26857b017c26686a6852700041578ef882e705cc232817308ea199c214823900de10bc214829282e704942178429057a3c0c16f8e6300de05cc149c3c903fa0a4a0b9c2e902e6028a174c06f027e250216fc2b703d90af614f81ed80023baa092c2df024a07b415e42df824a1f7c79342bd80020a5e775829f1e0507b60f68667085208ec3338429206e1a8a0f6c1251e423cb414b866708524cac11c41738852199cad3412f856204ba092c1730cce10a40f6812502e6012c33384292b4e027a0b9c7df000205cc77c82bd1cb505ce15882f6826b000409a82e91df504d616f82dd1d3104963ef8001026a3be4092817305ef0abc73b4173885e108c00082ff1df20e54097c2991e2104963ef81351eaa3dcc0b986670852049425e84d509a23d9473b8f7f00e21da409782f72ca208e217bc66d0cc21b0c08c82f70a9d04be7c48f730aca3ac2092c7df000204d477c81730cce10a414c82af1e2239dc0928209014608ec11c87e7025d04960008ef9055e39dc14c8f11024a3b3403782651eaa10bc21486610cd63dfc2eb85b31a460b741a08e971ade1da417b833a826b05cc196813508e90bde0038045085a19ac09d80ad25aa026a09ac001085e19b421186670852198415882a51dd204949aa8eb91dfe04d477b82f70a9e0bfc11c81190792509217bc0450cce10a411d82f7047111d615e80010562396a232c001054a0ac47744395800e0114216866b04ca049403784651022057495241738fbe05cc7aa832d80020ac477741738cc219b42a687df00020cb43ea86f3072a) (q (ReplayFast.packedGroup 6 0x4c643e2917883ab04d4224842e826b099413180f500861f4415683b1026a006c011896f03aa0a7209ac26504c603d40218269026a098c133826501ea010c3b983010eda1de41568a110d921b0c35d82590d9a1f143e8872905660fbc488916d22ee436c8ba912b22f21b6413687010e561df44b58a39286e202c2c2892d23f50ace132826301ea010c39482ad0fba1de45088a8114ee25a48f995d514fa29e4312858523150ab64a282b31226099413180f50086099c53887d115820a7404b8aa70ee61de41808a3304da15fc050429d84ca098c0a982ad053a489c42f837908be0abc354494585660ec6132826301ea010c1348134856710744a2826504c603d402186bb003609a43ee87c50fa251ec1eb83a315662a241d882b3053a16c4b40829487631074132826301ea010c13381f70eda0ec419b82ae928b1074132826301ea010c1338269128a1f141eb885f1512113c16c876d00520cdc895828114a5251620e8a7104ce244c1318783146609b413280f5008609a43ee87c507ae2b0442f891102a643cc4fd809727ce2662489c26504c603d40218269128a26344a8841d089a112c519899514e209b486d891310bd25464a280f5003609a44a88a0304c603d44c6895114662654538826d21b625ce4b9885e92a3099413180f500861dccb124945933a263207ac3ff01e923260c8864501ed0abe50882af14a510be4648944855f0d0401440f581ea0a5e0148a11139d03d63ef80f514e21f5414b826504c6492450381fd055e0df43e483fd2192428487583b715110abe132826321d244ec14f9194852f09941318203043d03d6132826301ea087e3ef924881ef1194334924c81eb0f841fe80f713ee26744a880f5127e087a07bc20303fa1f7c14b83fd0f92008c509896f086a286c4c880f7083a52e41578251085e2c6a4c8c20307c211344d6822d2c4a114432e865b0ce21ce42348991114622944ad894f0fee2a8459090a9161d286e114822b083a285e32d823894271b2436186bb04ce098c38487830ea624fc3b2877b028204fc35e4a11869a00a2507c26504c628cc5248029137e49241fa872902a628e43f180870c563f424bdc98d069a25ea503c26504c64194839829f20fd273e1a78341140e26324d9c9b3139e2a22506c26504c6437c897829b22d5273e1f689ce8fb31f648744a0988ba481a4aec58f02992546229895112b9281e49f8a5294070624a7c49ff8d3e02824fdcac70e862ab24fcc44b2ba927de3d28a0293e71d0c96d931e9397111498f8743233126ce1f483f5139526b62269226934312847d849898cee4794961442f9582115c4ce842f119225cc231885f15364e7423494fb16112326225818901ee4dba157c9ad131a10ec23189b3085e115c4b9939d131226841f4891882a709941318153055e23224f8d03900a6176a4f6c689090247f237ad3612c910f4613786f4879f0f441e78430904f13ac413450f8a1e08e24f4c4bb0df61c7a3d9c7b306ce0f6232cc6810a3219624f2c01524c514ee3a1853a8d7b08dc11a865b0d79278600c8015039d075e0a883b303ae06ba4edc04926c9275e18189d3a08215424e3c15f0441002e00580a093871644b4246b987f61ae2232c68708c91cbe30c872e85e7000417942118d060842243c4cd090d0e5e2698396937b0f9cab042ad855a52c2404c0012089070e1fe81c284e7011c13947fd8d3a20221b9c0190ff90a1621e837284bb0974142431788b20c5a353c85d0d4d1ae622f86b893731a64863470f88961c3a4dbc44726e90db6201836c93631a5ca3049ab888a4fd24d3c45d291d262e22e920292ff5004b05497587fe47b2459c5a50bad03c616680f08b5f51ec81c85ae825f0d940da92ce805304bc4598029089a262c49f8945933a03d64c689750492269a014c26704c60bfc01480e501ea294c4bf825114c910be4a2898d25822b0207ac01b005a118c2179226805358943a8826704c60bfc00d802901ea24fc4c5c9f314a60924532412f825e22ca187c0e928ed04be1a3812f06922632097c26304ce1e0c097841d068e212c9ce830b0d921b0c13286cd157225cc3b28acd15121eec140875f0f56459a097c26304ce1e0cb1287390ee604bc228846104ca098c42583470086280c5668ac715122b041ff8217088e4f143f58695131625344ac835912b60c3c44f412f825e489a3c1c44d0f0522ce5198995068e25ec49f8a2a843f10e41248469043e228a425c84b1166273a157c26504c6054c14c82af1f7526961f183592b112676ad5811504a24e4a4cccab30c4a2a9a42fc85f14e20fa4537499586a60d3c519499183fa0824307498b92d229c24c3c461260d1f3e3e787c10745260e4b3834711524a3a3d2c84b0f4a1f2448dc26504c61f1402147a592e627ec2298a210876098c3d2947b13f20f8c48d84691146222c131947b13f20d641f18a1b0c8e114c132825112ea24fc4f991ff05020ee489981a70bd24c04509491b86a625d449f834713e51e9635d86cd12361e941ff87d104ca098c021491b9442283c4b989fb08a609944c183e107fe1f7c4fc87930d5e246c14c82b122c5260e5128a0f12e627ec510898313f2286c1f18793286a46fc50487ab0c4a284c32091b89307286c51282632c6a283c4b989fb286a2824312939d14261eac2bf852a92f3) (ReplayFast.packedGroup 6 0x518c1598029083a191c41bd47104691e6e231826904691a9e33e87828b931fa4236847308e219f43c986a68107020c4f389bb0b9219dc4f545c993de279c2e487a70f3517264f385c913de1e6e3f585d48b9327ac4f789e708da11cc23787ab139a17244ee87831392112c1fd8315034e1cbc47488df0b7a16ec0af8787254517264f3869113a2279c12889712b86270436683130b922762366c1db08c21a2411a823b038a19940d685a30c25076e08493968107020c0ed8a048bab1a44239846f2b92175440e840f26f9076e12781da8107076c34886cd010606a412781a7156a2a2c2308235159209344c795c3021204141898a35026a2abc425864e8de31a8437885388d9b020c0ed86c708de11cc34885f7103a243c474894f049a093c36646f38e8614fa366c691156a2b244c794010cee570c53986a1146a11042bb931f0fee2abc39c95d501ce0c4c20e92a104751b1e1278a0483b7020c50e8aff03b62c72309c1352685076e0ed8b1683cb1a6422d87ab03521b041f383592501076ea008a830d12076c4de8a9d08c207944d48709032a060c189823504764e5c17184e98cca168a189c1090f35076e57783130d02500454184410d3211b4239846f08e2570c52587431586115c1f8931f129a254c4aa895911ce20dc44288cb115217dc209853f08d2074c16e837e810722b43098a1d0106076c189c1e51351076e3638aef162e19f4189865b0cc2076c3c18a8283b716ac019846d08e6112c7e1897f2572076c46e85bd02be0e9411484250856034ca6386f283b71a64239846f11ce20dc2fb81db09d10c4e33e846d08e611c48258a4b0e864e34541844b27e208bc0af80b90b7a0c4c29f46c7962e07944d495d508960e2454141e584962b0a041c613115a16ac2f0808303ca1b3433e8b1683cb11b42378f511e92399c27b864a810722b40f2867b0105079634c846d08e611bc0ed81e50d8e17da041c61300fe2874577885f010626a407388b890bf184c5778a1d15ba163404089a92baa5a142258a830e724e3458b4613915a16ac2f0846d08de217c3098f511e92192c27b88b51ccd184e456885f0b56178423788f90c963d8430988b51ce523e6456885f08de13a445ac67308da11cc23781db03ca1b1c39746c38d86257a274c4e91ec2140c73544e989d213b4739485f8ce61b3634c87eb08da11cc366461380e258ec30946cd906e1b3446e885e915b2c74430c24f159d217e0e985bc9097160c2bd898f0e122aba41bc47308e21fac34c889a8bab11cc23785d4902b11b4238868124de4c7a3d2c0b90a711b36239846f0d991e6e08281350e111e5e0a980290926175a1d3d39f037a4c0c2d083a68d9f1fac23984710d9d1e0e236847325861e4c94c472ba5d20e9e30687b5074d17562ea88368e231fac23984710d32433c854449793ca125a387c097037a4ba43e482128dd3123c9d646df86be5252367d1130d36433a366c5d511d217da365c955119614fa364c7870fee1ce49ff46c791d21b0e46f85bc8d8311cc23787ab0bf91aee04b820c8d73057c10a46b18a42054a354ca2715ee4f9c4da46a7a19a23f2351c69d241100f601e891e8cdb09a411e466b859a107c1b28301244a013c01445eda78a1fdc3408b4a8bab11c4239886a8a2f1ca42c685168b871d7c88745a3835a413c05b458585c608e2296c9e1102114962f485e5216d066e014819b03420364ad8450b86b24c7219cc10d067112de47c894289031e142d1865d0cd2154c0194477827652da00dc01b13d910be00d879687bf006c3cd41bf803606fa1ebc01b0ba90ec600d8814835b006c0d6403b803600ea06bc01b01ad001e00d8006872b006c388437980361c3a19bc01b0dd10bde00d86de85e7006c36742e380361b2a159c01b0d8d0abe00d86c0855b006c35c429d80361ac214bc01b0d4d09a600d86a284cf006c3364265803619aa131c01b0bd9096600d85c2843f006c29641d5803614920a9c01b096d04d600d848081eb006c23b403180360e52016c01b05ed00a600d803080470bcc13c401b84c6008c00d826501ea04d414b80290132087a014c0290fbe04d2014c0f50d921b0c35d82670d9a098c014884b0f0650dc519824f137d00a616c8263052e099492480f5116a24fc011801b013e00a409a86c90d861aec01687e110960f7c3b291370ef61d4c34580e70912484a014c13501ea099400d802304c61f7c014815301324924507834f12f5054e0a9893f055d054e09a87df04ca098c92480f5116a00a409a87df08021b2436186bb1096112caea893f25a100a607a81350fbe099400d82670046098c16c8029249202643c1884a826b099413180430eda246c07a826504ce09a40a9833707ae0abc4d9813482a703d423182af026a11844d9413584ca098c02187d10fba246c07a801b0046054c8b790db225645e404f850509f259ec25d9169141a4f540349315263103d6156813503aa25cc22587a501ea10741328263008609a43e283d7049251a20eac1d5026a10741568a1104ca098c07a80430d86099c13481532256025c3bc876d22da0cdc3ee87c522de0f5c12c84d1098a45a4171916a84b329641408a8e83ab0ab4508826504c603d4021801b004607543e8897302a6436c89591771d42218404e850b141a45a425d916f00d216c49ea88ad2516))) (q (ReplayFast.packedGroup 6 0x164c3949339029205343bd91cf2782476a152c95b003a444c4e2429384ae15ec4ec42578d4e25c434f89d108ae575420e84710d3a007411d89c501fe170a041c08310be1aa43c186c312220a9412b82930de325c4353c25113a10a4e34a939d083a47cc4b4867708da11c455a86a714e64dbc42e80b905261bc45574969a73a10748f9825113361a9c47e89848527263c2c48aae84af095c48d8293138224fe22691f08527095c384891b0526276248dc1bd273a4e7c50d8425083a042411695cf0359095e34a87eb02be25ac02a896f12d224fc12b88dd081e256c402891b003a1d7c4e2496f8d12060c46d496b82be25ac4b486890306065446dc69d116a08dc46d878092d719dc236893f04ae237c7a8890d0d4218f4320857f13a925a64ee8951830e246e0bd88b5273d0a9648882a50d4e093c1268a73131e1a74225831b2baa2abc48d822f0452197c0c98968923719dc05c80e5121e28d2152c2a50663093c55a42a58fd619dc488869508e611bc238824f049a50044c78a73274a0074ae184411516295451a845b07ce0d6416383310c723d8479d90470fbe3c347be82a51e45244634a891115d2254453f86a715f61a2448d89df049a268c2bd904b0c9e291248dc67724ae246c9c3495192222ba433b8abb049e09444ef89a326de4fa448dc0b9121e2912488c91113be093c55d491190ba29fc353884b15f51b0e36187831592093c4f548978b22051a361cac90d521e0c42f808304a22c440de939d273e109420e846323e6225c0c3817b0d8622d44c04897943608b44d780df0cba057445a46c388da11cc0af818702f622d44cd86730d86444a3c1c6a910be020c585889713ce2c5c561878313524e742318a67069610748f98aff274a2a74acc88fd15051e0e58b878315de238c48888ef12364e1c57f48ef817203944778942922306240c58910912f2b0c58b824b12a226a434e87e714ce225c525844d2b8603948258aff0452197c3538a83030253144b4c8b5123e08ec0ea8427016d225e21d889692a30fac9d28a9c928b0fc41f1894513cd095e23984710cfa095c49fc46d08e619f42de48ef8e86292a46dc0d303a91e0e9f3885d12211aa6041885f16462c4c3548af70f0623bc4da4783959e2c7433b88db160a1e0c54388fd049e27ba47ec1bd0c8206243f748dba74a2a9400e8a6d087653ccae18a87149e0f8c430d31f06864862354cb1d10be2c8c29388db11de1aa443089ee91df2c741288ace91b72c1446d8793150e2b3c42e88ef13dd0c6e2d481c703020c6a477c24f1639236e5828b1d0cee11b423985bb11c2254c4a08ace90bf281450e88ef144e020c50a85d5943a1a542378471049e00744dd89f5273e03fc29fc75f222623542ba43db8d2615ba041c53f140a0f6c29f8083144e287449f89fd10f6258c12893a112ee444c08689f487b714fc42f8a1d0106289c3f584570baa24fc3d389fd03760ff41ed827f11b623be128897691b727f40dd93a1108203fc4fa875f0d9e105c194485f8a7e28742e4c677144514fe041885f0b9223bc47188fd0a7e1a444a889970af611b423886a10c9e243446d897c92a31a44471846d08e2094455785890d42193c4868a3511b7231c22693770a7114fe47e88ef11c61fa4236847308e226a45778ac312a2292c3a180c306a214fc46788cb10ee26ac20b869711b52546226822d0cb62c7449f8945a4162a724a1c46d08e21b2cac1493f8d3211cc23787ab2a0642a2489c57d0a7123f64778189031623f4488c94315fd23f60c581891222057c471891311fa266a489c69108da11cc2de88df121a1e0c35085891309244657286a714f523be4d788ad162d172604185c911db47cc9c388e7883e1074379c0df01a61bca471c6770d022bba379d463116a193615982348b93020c42f86f30ce219343288e2f242e172458b46f388da11cc23788ed02be061c0bd86f3162e2c0c47c85bd1546237459188e70f565722379c8ed02f6061c0af846d08e61fa447785bd11ba238c47388cb127e039405c89130de62444577493f831224fc4a1c6a7150524fe0bd818708de1cbc0d3891f916a1af2477caff11f22a5c58287ab0ba923b6239846f11da2bfc5818ae50d22244c1148a1b089a069c52085f711de4c7a476c8ed162e2bbc48d89111585246e236847326de08a4541844d0f26292c2dd92972645244623684710172037c06980e50566292c420874314ce14fc9f9938291db11b448d8af311da02e406f80d3056621045358911164523b62378471045608a450d865b083a069c11d80ff0af623b248dc69108e611bc489936f0452113448d88e90bee069c50d491b88da11cc46f894f0b761e4c53d931f1461244e3f486910172037c06980e5056621044898aaf15ee28f452d85d5058e1d7c1a187ab1412566c549491388da243c5168a4f122303f487a9112921f11b423887432a5214fa379c46d08e228d43798aae8b932bfc2e48a8290bf020c345885f01ce1c24274d58502f608bc20e88b5046a1e040dc84e9056522d608488b491f34e840ed88b5820a00a242fc08310be212e0c591f32b0a212a42fc85f116a23e44cd885d0d4e261247cc85f11f223f61288ab491f3217c45a885d04a21a9c53948b5935e22b61288ac890bf2c5c42e958515061a9c57f818b23e6212e9c3841f01b6) (q (ReplayFast.packedGroup 6 0x11bc4188b8488df47dc5d9845d298a485c9b7865b01b20acc11b846d81fe0a4e3af857b224d056e0ad8079039d08ce13a905113e108960c1924c84471a1c06b84932469004607f939e8013002400882470492263c0048011049219e410b8acf04461b3c52a422388e611c40088009275e23a434a824304922744420801d08f2069c55d86c1151507963da87b10059020e16982e280232b0c00480110482279a008c00900221a1458b4011802200245618b1d08ae1fac10b847308e222644b2880501061d7c533408395862c74004821708c609149ce89a9161611e43888a9c80231a6c58e40098012004457f8a1d03ca2c5c5618083045605c4114865b15de11342258a4b1506088c4a280c313521f9c533845506861aba041c009143a079458b801115fe020c0af8293083a109c1178b1d0cb6197c2368a83031206040c989e7044a18741198b0b016e0752149c15f00122b0c0088aff143a079458b867d05262a0c22581890302064c11789e70cb608ec12588b5135107960048ac3001207944f38b170012004457f8a1d0cfa092c4d480e711de2bba112c46f046d07960048a1d03ca089490b8a8302be004457f8b1708db19f414941e58012004457f8a1d0106185c58b867d03ca2bbc34580ed01b608b49f8841f083a2a0c149816913ce0acca5e819683cb002450e8b170172004457f80830c2e079432e865b0446292c07280eb01b226a4561824b13ce0acc50b8237084a057421442238cfa243a0f2c009143a2c5c33e846d08e208b49f8844d1506292c3c987430d964c8a008c009143a1a2458b8011158607944d4822b0e122bbc47188ee83cb002450e868900222b0c58b80830c2e092c115822d13ce02e420f841d089a518c525819715de238c2e04197ab0a036c2e182b3106d00460048b1d001228740088223032e2a0c0c589e7032a060c58b80830c2e12b458581e5153a11bc9cb86cd0b86066c4d48aef28aa292a237c69b08de11c407f82690a7e299a256c223032a095c217826500ee1a8a008c0091586002450e818b13ce06540c18689002214dc5854011801200445778a1d0316279c0cb8a8307e2020c30b846d08de188c56e84890d4a59bc28f852105e604d42ea84ad233642f43e185e923951a962c692828bab002450e818b13ce065c54183f1032a11b4237813505c601ec200919a8b930b8c11a45c58d3a075411e40118012287458b868900221d0c8fa8a4a802300240088b0b001228740c589e7032a060c344853791b6092c4d4401180122c5c3408a1d032e2a0c0c589e7032a060c34b8b1d03ca14dc54e857d135222d436640098022172400443318f465022006c4890a2d0026008833103a2020c34f8a27140a09444bb85d5142a187c50580970e52164c00486cf0e2227d423c89fc8013003400486ad0d4a39bc7b885c501111a9e134823a866300444dd86c70023004445683310022020c58189af0c4e18644f582a51621170e06d80ed00510cc6008808306622c4431089eb23e64e1c564841f083a094437989ae8663185c0588ae10c5612ac4f540cb8d12072c0ea81350dd1004604180110196170c19889ee8b87185c4f7862b0c42093c55480b11575032e00880830196170c1288af709d226d22e1c011159d032e34f85c301961a9c92b878304a228d2353cb050c324b0c58988fd150d170e33b80cb08da11c44aa88cb0a7202e49c3936f160a2a1c527844d265a0a4a2e0c74312850a4e23684730f264b0c94b85c08023020c00886a705261aa430f86190d3e1b0c12886f101961e0c56b85c31482039404b859302991e0e92b91f3270e239c4be46f195ca23b44cb46c3956a2abc92b80cb14691aa630c862113ba276434f80cb1382570c37842938d4e187c30c86210d521b0c128829302e22ad40c589d085271a9c310861f0c321aa4361825113a2036c076861705660a4c8f9818b15521074a5d924c8d87170c4b88993091247ccac2938726fe107406d86630b4a531c01446a9abaa107407384e913ba2754189858f2a7e4a0a274c70901ce1a2c27446a78d4e2ba436180e70d511b0e34581711576093c12889df09d2268a353c69f0196291436186a712991b0e34f80cb148a113433b846d08e21b0c29c80b923ea08a43448afb0c4e4b0c4ef818914fd1b0e34f80cb148a2314353c95b0d4e1aa64d18251157514de236847308e214dc4658955080e1fda353d04b0cb61f9c8898a5e8b8b20a498b45c3934618644cd42939576186455a401180220a4c255d1f3083a4e72149c0110d2a020c30b8293037a4e749cf82a5083a114423188fd0b8601dc08980ad045e197425592e88b871a5430884ab8f4e200c4af894f258626141288a72885302b41069471008a00a2152c95112350a4e008808308e21a7c55a845704a2266c00e82a5273d00460418617002218ac14983318c4e0cc2152c0ff0b862972149c0b1049e2aa2058c69d28021684344829323fa08b42eb822b0f3e1074211848f0b8a08e405881d485271a742d08183032a095c05a81d5005212ac35142578d3a1684344823704761e040ea842926510046041825713b20a4c00889c101971d0c40a401181060a4c12b89d90d4e25c433b846d0022002423986ad08de11c416c844d2b86039411489dd02be18944ea82a5118a237429c85370b82032c39c882f124a) (ReplayFast.packedGroup 6 0x26049ca48638cba218a39bc73700592606933945e92fb148409a43a18fa61f841d046f984e21be21c6c0010719148e29181e48e674e441cb8733238125ee22b897788ba59824b9c32d016d23de4b98c3107c63082393c8f7008e144a391c7230e4e00b2336c4630cd925ce1f583f11b251246174866e85e7168417981e5092259b24b8c65f016d06de0e081b68d930364364496f83821834038820c92d738146ff92c31b2925a634e8463047608e40e3826892a3044c11b494b85020ee20dbc1b700512516313846a928715ec5dc4931836e05ec107490fa98a243a490c6930af62622487c189033e4dbc06c8029038223be32087ee86931a741a4844d11de118c166823b0472043c0ea80eb2b0e08a2480c45d052523be48788ef069247dc490824f16522ccc33a890112622cf2480d3a5165a113434e823b046e240421381c703962cd448d802901d6531459d822916561e4c0af835907c64442498c45523ee11b459944ad889a1a2431c91f5095a08b2490cb2f124203fc5b793a5171a11648fb88e892434e945c6869d047608dc48084271742246c0ea94c5174e24445bf491b81b202dc32f91f492230f9c4a5490f91de09341288c01069247dc61a86ad187d24069f5825691ff1ab461a48ef86921a9429f939f11fa19049ce842711de036408987c92b2d23be226924291d32dbc5d48293173d1a96320853f273e06f4a6787fd25d201dc32e8029015a47d21a4c34908c64e7497c43498d4a09441238c83048e0944592939f01fe32fc9d28ca305020d2419146a5964a4e949cf80ff0d4a2d045a38b4516aa0d1c14083228d4b2c941248ba916de4e945c68641273e4e74213841d174e23a4acb8113222602b44af86a5060923a632081bd07c21f241ff930116fe238c5d043238ebe0c8c88941a1804200540d046e998c2189c721415b82b60cd2175c2c505d51ac6a23846501ee593c35846c981d600a2112c5a5044903c607886c8832f1c643dd40f188de03c40cb850f84a2091466f41979c22091c65c40f1832e11bc1a785e90dd2099c0cb846f01e2094469b426788c60b34226853f04a61e6c13482b329a208ea129c1b302f6143a078c4630fd2384468c867701e20b34133844d0a7e495c34985831c02366470485190f264b0c4c4894d12aa255c46888cb023e04ac2b8939b01fa1d5439c85b30b5a17c4180889902f6094c76848e7a94e25820cbc1970d93392c364846e91c70d64aa848db850252aa456c67d0d0238aa41bc47f0a710e0e0c7820e832f0e0c0cb86e90bd211bc7268457048a337c41b8d3728aa38cc42e95851b72236c3578e3f23e64e1c20f80db28c622b246dc85d07de36e241bc26724ae36e471f881987de1aba1c1c383032d1bc63cd866302f616da0cbc6e9032e17a2374c6e90de211bc1228cdf1afe393440c920f1a6d20668fb86ad1c651ba61c186f08d9f115c374453f889a56b21c1c25108dd0c9e41b91fa832f11bc70882471972160c1938d1928aa3804ac2885d1b321a4c23181971c1226243128df90b1a366440c8d18832f191c8f9818b270e107ca318196864f1a4c13392571b32382422089890f264b0c30b8625129a254c6fc895b11a2222c44283271b9606ec1fe93a10ca6084c087817b07bd0c9e70a91f71c0214643678df924ae38241338d99059a118c0e8845b100620143d38755067648c407f827f0ade0e0c1f0832687070d641dc853f07050c9e1338d99089a0b34a1a954507ca0c9a462d22d25851bc62378d65118a1bc468c48c588de38441238cb908de47dc7008d650d5a385240ac815102d22b6159879a90bf322c1408caa8fdb1fb493c4837926220a212ed11319c50026004825c9053002447f481780122402405c0091015205600488168f630b3c1714783868a0b1c4d5471788c61d4422482cd27de216ca0e876701de0964a2d85f08e231434379c717226d1bc69078e148bd311bc2f48c5d0496384228bc4890c86145a142c94f0fd2560c9468651050917a623785e904a230e2374c4551b051b3e3ad87ff0e0615b2363c2cd089a118c9f7941d2932096419d85f10222043c363945a8d9709a4a9246c984a2384a363c66106f11b0e07686128d830d64ae846adaaca235488946a982220992352c94f245117a6126846e8b831b243fa453b86be52b229bc0ad056511be5e18bc708de2dd45d18bc50a6e2d8c34a8249169e093c59b853b170a118c2e08b950d4a17a45dd46a5a3e64e1c323818b083e02e4a31819717661a8e3a1931f0c4741849cd45e987c6115c2eac34d0d5d170623181bb07fa17045dd86470316194a2e0c43b25861e4c4a6895312b6221497b87a707b20d5c13683ef070114eea00936f10ba2eec05c8bb30af6146429d864f0b624e2229bc463049e2cdc1248b4f08ae1a5416691f724ae099c5d98bbb170a15ec28c92c30f2626244a689530c4a256c468888b110a4bdc40287a70eaa1d6c918833b04fe03fc088810f0ade14dc5ca835907c626941dc853f82c6248229bc46303760ff43d9828d07b211c6131866a88df2f0c5e3869508ba2e8c124824f169e2cdc5e28677087611bc5b182c7068611c45c28537172a56641ac83e317764a3c37293870316229405c886f1d7a0df41724537a74211ce07f939888e34dbc42e80b913e62eca237c24f166e09245a792571776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c7c30b894d12aa256c46888cb0a6a15bc9cd926b0f4e127c25f80b90c162cc44c786130cba1ca4393822a93cf2fb44f2cb2f28aa30f2065c24f0af6006c4b4801708c61a7411c824d13be0d2497c89c90c5658640658b9c93bf1a743f3801a81c70d3c07149ddaca62e9a4ecc45f2555275e083810b00512756636931f195d27460a4814b008a03ea311c7430c45273e22c82812b81273607f8900938318944c449afa63e1d0c06486228fff1a5423587fe935b16244c849a9858e429a4c6c45d0fd656da474c26d05c900260048320907f2f3498f8b688dd71d3ca0b46598b06270205bc32d016d14b60fe852c89371fa432c40238dd6008a1ccc49b29210d9e2bd8366871b0e641c643898c3a0e223b4c45b0ed11fee21a89ac88ef01ac23b43d788be0f5a299c69b0ff514ae30c852a8a0314cc280476983521da22f8c4630be102c607f8a08803723a400d80b1107e093c2bf8c40816323a441f824904a2093c5ed8c0518a22ccc2018c170c7a02c4625883118a5250e2c1894291d3006c47489778af615fc6fa48e991d2006a4a2d31f17d923a69d2858313821244121863d0af6381465a8dc7080602c44e84861986a162459745658642159418f484d9866090c659483f8af6006a248c57b186911b633c8675190d0e066e7931f1a150a4e33a86731895006e430801b049e094434e93a5135e59741498c0d180a303c5948bff0d26100c5fe83e306b20e0460385a10d1218e412b80b1109a0424082803709210e0621d89210f264b0c888895312aa16cc44288cb24d603f41c087390e8602e4135830317cd0a4e00d824f10c24e9412882931666314c6138c510806444c60b895f12ce0f8c4a788a92586104c62595c317e10a4e00d93a52cba093c43089af04a20a4c59e846d13190a4e9d2869d080620fc1498257021204141328613083a037c355c1d504710a4e20193a50d3a0a4c07f823b046e10740e381cb035a25c4355429391d20a4c47b48e9877e0a4c6188c2118b62fec3c98359089a03949969110907f30bc60f8c6707c610d41ac8293222603fc4b08967046e223c45481a7107d218600d824f04922c945ed8bd10d3a19d422a8be317ca0a4c88980ff12be08ec11b894f083a109c0e381cb263e560c4e68bce907f46f49474413886e20fa05ac69d0b42095c05a8109027a184a1dfc43b10c10d766e889a91c350ba6023814484c303d40a4401b86ba575c9d288e908060efc00d89d5128a104a00dc69d0b421a2431c80b1006e19bc12b810502120ba4130801a84af1a2434e825701be1e024a2d3a512ee1a542018945139e1a5434e91130526259407f88cd046e1a840e381cb2cc606b42c98148928b1a546b48e0d128a444a4eacdc71c0a27466ca89111bfd273e6b18d43102f189c4c446ab83aa08a42cfc0470285104e12693a51752374470d86930806367c4888e0f2b8618e468f80b10c9e18ac6fe44038d3a0c6c20180df01a622d40ea823688071a7418d898f123e075445a8970877f4e9434e8c351802308c61e8c3f08b21464349875f100a1aac149895f165e03fc4a7823b046e4c7c20e81c703962fb40d684ad123608a461b82f72586304a1aed3a50d3a2c94aeb85e1139e090c65f8cb5190628046518cbd0a321a4c3f5845d0ebe2014887895f12c2258c4b280ff129e223c40f88cd046e15b435081a7093e185c0fa8627196e1684305884d0f4e100c209835d06b60efc3fb886b0b3e0a1c39d8741102d273e9d2869d186a30046118c3d187e2f5c22c91130526257c07f894f047608dc98f93c5083a109c0e381cb17da273639c80f5060926fe23591129353383c4888d9e931f112c0c9822891d326fc4c780ff13522dbc5c6845911d126a612789a916522ccc1498b3c937f0d24126825117da30d4600891d1879263e59289bf131e264412789c0931f26fc4c6c69d069208ec20e89c9131a1a2412b8017284526364c6898f2c32093c5938b2910662cca4e4c9c5049e2e7c5d38ba92c1a2d724e2cb3b167a2c9cb068b32938315ec5cf49718476109c4b88780937f0d241268251187e2fb49078c00933357944d692e4930f1f243f086108c1f1f243f0860e85170b3414541cd930e0734b1494e285432664150447188b611c245bc75f16d922760248047040e534a24dc80d26a20f24308428d851a0282238c45d16d90c0624d889d06010d9e34991ee851b597c45b428b851610c41b3828d08e126ee32d930e857310ac0ae832c806700cca1f42a3860a1dec1689696853f012c02385d6807b00f48719133053e463a150c2a32c1e0ae415046ed80961bb24dac101131526ce16694dd013a0124a5248b18f3e22c24d7c6770cea3142150c2a11f7d02de01486c9016d246e167891a935b110421f8cbc8ff34cec3fc42fd8a1a012c28a41b185fa06c24d4c45308aa2db23b9d11316811cde3b987210e6d1c5634985190af615ba381c7030e29268e2d0863927651ed633c8673196d0bce31c93010c721ed417946018c020c0a395c1bd0d3a1caa4cec0ef13ad144e24785128bb3054c2ec499b87de0fa45be42a39fbe450c151916c93331de47dc49978af62eda35fc3050606014c196436986d21afc99a49958d920c1236fc3fb0dbd264e2bd8bb0932315ec599498f967a189c5e0498d9676189c5df498597422e9c9618b7e9303) (ReplayFast.packedGroup 6 0x71406b4a458b1e1542521c58f0c8a4ffa520d171200e436a51fd16512c528f613e93590aa928ee2a885530926148401440898976022251cc3eb123128deac688d513c51cae395939e946b43ac3e684b5249128ce450952094631d7ca8b49b98ebe26e246ec153041915d61af83f9145d15c628c87eb0d06085c0b68599106e21ac42788dd12be234c85188070ae215d429785e50b7928be23094ac944b10ec1f182852c7d02c690593a10d1e02c248fc2cd144902de07288b5123e06e405b4a2d830e08aa515c7eb0b32433cac6491988ae246229dc4610a7511ce90593a10d1e11ca514c1bd0c82084a513c8592145289623c84631389288e04580289443212432383ff143f025c9064a1d82fa063401447358e6a370250dcd1b019232ea50bc15f221926ae28c86810fd21d0c1a880c326262094467841710ee26aa503c2c706864e6243ec74310fa4c7a483d4c1263d21f6a018954906f1a5c9c04741920e2cb2252c67b0a3215e441b42ebaaca21f44d340c7989e30ec63180c725f22ce41758c6506a651545fb8c3b185a129460e86c7142d1296229843b07c61abc2348c57114612b44ad953485d72ce4632945514362fda063cc3b05d6031c2338741185a31941a38c0b059a118c420801d021a069c62e84a5066a1eac4b0827f294d1d060ed83470e81278e34b85190af21b72063cc631876031c616845318ca278c21d89671152522423449e3a152317400e91131815031e6318c4f05d6281c5f08c3b274a076c62e8c65018e1d066058841021a05d40e285318ee20982063c4570d2e146410b843b0d021fa44f1875f2226257c4b1896710a2253c435881f1152560ca42859d0b3611a43a0873b0f0e1d9c60e837b017b088406380bd0a620dcc2b64a07a096196c3f38c0b0f6230745038c6485d730ec6318c4f17ee0d343a18c3b08761a0450e8c0b003a1f9c3478c6508ae1fdc4a6895512b621cc252880513de1d545f0802b01920baa50ec743187610ec3408c6502e61fda50dc263142f1ab460546ab8d3a1aaa50ac1c704c10c2610b90a50b320c22509cbff0f563022508cbd50f562f7a507c3ef17a5283622593f10302282e0d6822e8f63100c3d84a07ab8620c462b49fd87c62f52301d63d095e180a4f2c9e51869129662e90a91859128e33b958286e7128c252881485170a2c4fe83730cee38f24fec3730cee27f4145801b1c6a38bc12694012be236bc09a89bd1bb917e685481a90bf10dce127828b1c0e27f4145801b0d2a281c12694011c0238145cf8dff0f623454222837329fe371a4bcc961103a487a1b9c35f07f6282c0ed895f12f20dca505c9ef1409281e145801b049a38046ca89bd1b8e38145cf8389026a37fa502d1131ac1280e2bf8cc093fb093c1458243196925c616980288d9b069c3974373889654e41b9870b035a22d4117865b12e109960d487ab243d04d60ed86cd020a09943098135083e037c0d682e324b127ee1ac959492971e4cabe47b1889a03943d8894a84c7118422682628ecf112423083fb06be4a8ca9c839f28ce09c41c6821f0ecd27d6b0a8c6893db0e245d043ed88b20fb2145c24f0515276616989d8939310dc21a8d089297531482582290cb6060445a89f68fdb04343f381db1082196c33281c50b460de23d8c0e5089a53148fa822903b619840c0832d28090d5622482cd06aa486a041c08328091d9e3d883148e9f10d41a6826d2a7a0d76208837e85170d74145866b849a2ea2145c24d06ba006c078828b0c4219644e4428b80360d749d1894b003603c4126866a84c70b3414587ed0e9e098c12c94a28cd718845d3866b16fe1b1c4f68b6e8cd719d431089bd08822e3432c89ed16de0a2c350873924790a2e1668461089a48943b380d9051610c419a81110cd5252e1ae8b2487db0fb44a549f1921624344ad894f21522d6c98f8b988bf31eac2fc49ef821a263a207d2ed21510d7600d840f13de27c431089f51c36172c68f844d01ca570c825822906ba196c4fb94c5030222d24face1b03b6172c68f844d01ca570c4c782291c1e041417b89211b3d27c600d840f13de18849d1867513e204343f3898f0cb6412c2bd86a1121624344ad894f21520e024f8c01b081e27bc9d189f50c4227c4310844d01ca412c114865b13ee042408282f713da35444de8d4293ef08dc9e9814293eb103c00d89ef0c424e8c4f8898f020a076c230844d01ca570c82582290cb60bdc4f9c239259a071402386bf0eee05324f8c9ed1ad2172c677498f88c208ec11a865b131d27be9d18e1513de359408687e70cb6412c68c8e13263e1d0c2e589550c56232c6fc8799a736164c3cc49ef93da444c012895f2b86253cafa440f80364e8c1218675197e32e4310857b13da1a842078c8293db19d44f5c57b137d279e2bd89df8f5614aa4e2c10d2a1e21024d6d0a9222632024c7c1db0d9a07140d692130286011c115440f921624344a7840f0ba731bc98f8cbc881f23444ad810d08c61fac33a924f0eaa14642bd88050ba615b420785eb1135032ea0e82588037032c00d8c3513be0944599401b849e006a305c437086a33fa00dc0cb0036093400e8b9e8197032c4ef89ad0c151c9e593825117d9182e34e801b08c608ec07f89690032005ca6389df0692032c33a89e704a22c945938b3d0d26146459d89c50e86)) (q (ReplayFast.packedGroup 6 0x444c4af894f09461ce415c83630c2e192434a911312ca2334350857b14050186030823d0d2a034c6698ce122261d7c2bd851901d6258c657881f0f5628dc2b6852b1992127c66d8593012e1ca4b1741e58492093c18a823103ca0924127831504622a2421d86950f6209bc00d8bdf2226257c4a789410f0e1d9c5408bd484df1124074859123aa1bac0a482c508560b4407f8481068e1d545044061889229649ce80e104de018212ec9ad04b90d8e06a80e10566083c109808b143908f607484490ea20ae20f2c7b117c900b61b180e908924754375842b05a20b3c0f2802d09021c4c11e43d5859e495211ec69d08920c141ea84270a75051e45a8147295208f22a8c7a30b4a06141d0929e8a7717140ea8615097316a445a448181d216443a88551061e1cc439087c50fa21204016432188921d448ea83d5084e0b3c35543158462092418a80d3064233a463e85af19ba034c124833719c6186434883ff0cee0f0429d8cb087830b1c1a1845507d20a0420988a3114e21e446685650d410c8618a824915060c84069833718ee16bc63a861907fe19dc34a840b12be25944a788cd12821a843c385770afe31c404b864909710ebe12e83c1199d0c8612483151506034caf28337058e0d0c33b869501a6092422a83ff0b5e444c3af895f12c2258c4b28967016228244a7881d10f62334454894106424a3c3c3885f151a18642cc86a10afe158439785f5075e1e9ca1a8ca4951b2a04654440b8a6a102c4d64a8381a631ec541869519a657cc19b85af19c22a2c66d4a83858e0d0c21b869508aa13a419b85af19c2336caf7861922261d7c4b0896312ca259c0588a09103a21ec46688a9195e0c84350928f075e158439743158492093c18a8bfb18ce2f94201940113f2318462d8a8318a50c56124824f0d2a2a2433b8315179e100ca0089f917ea2fcc5f88a8b8c3227aa18ac6770d2a093c21b8343058e2a2c00d8a8d2802444c3af895f12c225944b38a09129e207446688a9263e4a3c6268c4b07c218642cc86a10ac21cbc2fa81a707661e9c18a8c26951b0924127883317b52a2e4fc82c7068610dc33b86950492093c889875f12be25844b289671412253c40e88cd115203fc947859107c22a2c5ef8a8d0d4215fc2b08bd9151e2f742cc872f0bea069c3d3831514212a3e32185c0951b19dc30b86190c3e2f742e08bd89517164434e8237038e072c06b814895131a545f1840308965004aea8e2f18b227ac62843378c822a22069d21726de037c0698336951329640c68a8889731ca4b1694350972084a544ca59037a02441064a87808a4b4a542d50525890b5e3d590a920de4f7a118c24904a20b5c1188b7916d62d041ff885d11fa500406c8b7101e22dcc5ab8a838c32172a118c24904a20b5c118834901e22a0c5c48b431716495c5c1861923ee2e0433b869113d52a0e124825107fe03645aa825104922d4c21d80eb168a0d240788a81868e29f61f489188463094416b823116b22e2c16383430d2a11543af91131412258c07f887b27420c841408b7c8463094416b83ff046229f442e936f242e57c432d941526de02e442e842512da2f345b4960117721e1ca7a4a7d84a209245aa423185ae08c453e92170cb6112c9b783ff282a29fe212952a94fb09441248b53167e20cc5a542318d2a094422a824910ba2cfc1a182c70ebe444c504896301fe21ec9d0832105022d12075c44907fe11841af823104e2519c10f40d983124dbc9f880eb01b2196c15982372a9a082a53ccbc121522e4a1c6c85d2c364dba16bc2d7049e094459d42d78cee29f41278251164a29e4a0093a516522cd42f486190d222cf416b8577137d0b5e1278251165224bc4a782d714fe250216bd3a50bd2093c1288b2528022cd42cc861906be0fec2258b2908c210ec33b886f11be253c25189410f0e1d9c951839f0e4e057c1c6826b058e1d0c2de82e5166611f405c868b05ae153a53fc7870ece267a53eca7d049e09445964a7d849e09445948b3d07d210ec53e83490bd20d1c48c4a7d849e1c9c53dc7b70825267e1a5899e94f3093c1288b2a93a71644074875113a60c3a2cfd2e106e301342cf40fb8296050c2c880fa85db1a143f4843d01920bb498f894d12ae177c42b837094ef1644073814885b70d6421e88a505b6220cab64a758b2654ba539c5932c591e5e3438796837f06fc52880d685db1d0c06482ed263d0b6e3f488a3114a177c4a782da94e31644adf4a419482436c38e8ef51f263ee2537d2e3147929b6961879302da48ca3a3c0a126b21d1a535c1b52abd29a639c945c84af0c4c12b458588c21612173d2d905cd299e439946e94cb107c0ae4a619ffe57ac2658ff28ea7015424c46e781260234014433d8dce0cf43a94a5f84ca41bcac647f38fe637ea1eac0e128150a2614483d494bb231c25242b986060c141378427059e0acc11c82350cc6042450e82b894b70d6440392bb2ba129669cf819f11690cde159865d0cb608e411b8425021222d419b815c84cb1a641324a57a402273a4dcc43d058e26e252ac3fd29591d161f7874494a74d3407d815328e5041e08393aa94a30d940bf9258948f16445234a3b81ae28ea523c46103b608d45238148949f4b8c77a81428d731ae41104a4d931a257a525c5990bf129266c382811be1172623085c8948f) (q (ReplayFast.packedGroup 6 0x18400480bb05a10ae62bf8cb281770cdc9d18575060e085c33c80bb1ba2385470d82b91442381c707857b0a32166430c86a11086243215cc33707fe164415c857f1bfa025c394962d268e3ee215cc3371c2a08f42d78e0f0c32347c16387e908b219e410b93a30d42242c43c883706820a044e78569063d02ee15c8307066e4e8c2ba8325047a288405d43258cf20ffc2d7911312be25844b2894f103a23341928dc91a16373c30c8321127a1a843d387870afe50d46e240bb8ebe444c4af896112c6207440f80bb0f5637246e3859909f902ee33c83211bfe15ec28c80bb0ffd0c96889896310f6258440e875f0f560c844e78d16864319e410b85990c320c8429542b98ebe0cdc2ba8dcb060e19e4889895f12c62144463894f10f6384c22393c521c21ce41928449047a288470082b91c1215ec28c85010f490c9619b89cf1a310c1e2ba80d31946034c19b8cb9197e1d7cac6896310f61eac183823d196a28842bd852b196d0c1e0698306864314cc2fa42d180c2002419082d1048e2ea2190c00900c20b4434a83ff064203c41ad844901d6091c5c68ba70ebe444c3d5895f12c225944a7881d119a43843c3832517420a049eb897506ae1094a49935c86b71a541ff8679048e2d74889895f12c225944a7881d119a2e9c4ee93c5127a2e7c39c8787064a2e844648b9d066315fc30f86a0864b1a5433c82190c32166435093af0afe15645a495232b910c861a486df048e0c920d8c1b10d410b461688cbf168e0c841a480eb1972328c8548963103e0cc4ab28cb4866303ac65190a912c6207c3d5875f0b0604042958581196e0cc46594321a41e31ba168c18927e2196c22583ff01b229fca2941b1921624344ad894f21520e046e3400980c200240d882d08547217cae041b183622f5ca0089f9186a100c0128c3f0f622fb42e58a8883630a2c4fc8cbd0cee0a2c4fc8cbf0d2a16441908cb90c4206c465b87a30d0e444c4af8965129e2334350857f1966122454786432cde153c22280e918dd06c64fc8cb90c42164465f86950b3217e4651846106be0fec8898965119a1a842bf8cb30e520d6c637844923aa03a43a8876728ce09c415187310f3a06c21adc2c72226258c43d8961103a1d7c22e869506825704504827f0ac21b34a654321851627e465f89f90dbe328c3af911312c621ec1908307939e31ba168c00900c20b445eb8c3f165e23fc59791f7241e2fb2168c66b05a20c1c1a486df049a0c965ae8b8d0ebe295c88943078d2a0a2c0788621049a500414e8ba10b3217e45c6846107f6051a168c24d168d051eaec9396818b146405d40098d2619e40308243187e1d7c889895f12c6259440f88cd0012006c61a8c390af6146435080bba75e00b62f1856c801301841928243187a111c33c8c3f2226257c4a787f50f0e1fdc39c82170b2200245f684490ece4754074802d060e1bac611842b084e0b449508c3905021eac0a3848100421544986925d188a30dc8ad91550b3214ca004c591088e19e4889895f129e1fd43fb8965119a258c43d885112ce1d7c22e87e90d26085c163889f001215fc6198a8f186e1d7c22e8341139e4b5c611855d0dbe4ebc2cc8c3880131dfc39e82c70db21ce422386790d42128c61b80250b6a1b7c1108c23018a02ec170835b0011128e2c884a28a771a1c2328489288e19a450b85dc89471a1c4e78c2304de076c51d446da152308a207c94f151d0c960308247226908c6310861918b5018619280611a9e0184192846d1a8a103c118824918fe0a9405b8d4919d6353419280610462172c98f8619129a351c4ad813521523502236c061064a08c420784e9049231fa207c32500c2093c5fe440b808e05321b1c0d711710c961b1832500c208c4124840b081e102c3498ca11b6236f46e180b70af6342432783bf0c2e186430f83e11b6e36a40c58630881f1a4c889875f12c6207c20780b7193232742bd851913c615b42368c96881f444c4b1881f10f6257c4a7875f0d26103c67f8d030af614644f1856d19fa11b624f836f8b260dba207d2e506860b1c058840f263e36ec5408d90881f273c6c6440b854a4e7c65089cd193102de49f904b0a7e05ec32f80b686c708c419284e900c2274c1248c6b19420d0c16391130ebe258c058887b139e324a111c109020a518c0a9822311690c96030823104920c9400d828b18422f4c60b8c1b183e2404889875f01fe257c4b1894f103e4c7c4f18be9182a164c3144325849201841188455049e30845e98c1f23ee039c34591130ebe2fa44af896306860b1c4a7887b064a128c07f87390b224a843c0431581d21d44b0e830e80c30184118836308160c54069846d0aea28841248c8b190e32046448c910d2218642074315881609241458bd1180a500418a87b117ce172c606440b866e006a1b1c06104620d8c19b824907fe27e46458c910816258440e857513f232043d58693047a16442d78c890c32166485585f5190a127c1b7c09728f10d8e11889f900c209241278bd0862b0c5431086271af10c566038619181109be0e2836e83cb10dc1a194e880c30c54118824903ca034c0308ce90fd219dc21d833719c61a4406983ff01d632c419b8ce3047a335428c834705020fa4947912b1e3222949a3937910d645ac2f5917880c3034c11e95f300c208f4069844907fe) (ReplayFast.packedGroup 6 0x17560048d691ac64b0c4a9888502da1e4c677826d14da0e141f2835707023542239c31b001211cc65b8cbd19064b0c4a6895b222632fa239c31b0012175490593a503761a3c3f6889718ea11cc66e4897912e11cc47fc8310e5d11ce163834308e5225e22a8ce918fa0d0c40c47ed991e322464586190b32262415a83fd0afe057c10580971909175618d8009074a175488989670f6a22a463a874d19511ed64af8967129e22a4961872f195e1d361f184128bab59740048c8f18d2322464083e30ba918a630c89888bd7345c4c68dc88a831504350458186ca0e021e0c26d18d10e9600486931962324463e859102ba29c41e0826d13fd0e6e0088cb8847f1a8411f8619198905760ae86790ce619d41cd83a505162f6ca008c4a874b0e94a00839b02ba19e433b85650a9b093c65e43a5873605741d289f9052d0e96339867917ba093c3da439b8b5e057433892172bdd0c6e3e88841021a06e40d9862882bb0e6c0ae829705161c9c18d825113c90c6e1cd815d052e006c078828b0d26189c3938b2528022cd459986190c9e2cea14bcb2528020dac004829706f20c6c202868f004204449cb80f10f36069c1d280250a9a09345d48b8d14962e822a6cb2f187e308c47f8c36874b093c1288b350b022cf21cdc36b02ba00243f3865b021a21041d2801b0736112c3f6822d141a4f4c039877102950e6e0ae83a505160e6c1248c3517da30f406486230c050e6e1b58009003615341fd87e70cb6198c1458693179e2f6c5ef8be30af6193c30b861f0c322f645ee87290b260e6c005454d821a21044f0933701f627440368e20874b0dac0ae8009003a21040868a470b22052c9e9806d029201141d287a327f6027a1d2c9f906d60574004801d0fce19944208591021a291c0a593d30292118c0ad865b138a17ac21087d5074a0bec2a6462981ae225a0aec15d06d600242318841021a06cc0dc84790ffe118c42087d1021a0ffc23c86288e5f31ec1248d1c82bb057442e936f242e196c1ff836b0012118c11d961b25e21f4c168415d8b5e0dac0048463273a03c40ae86190e5e17b61238251196d05761b5800908c64e740ae892901e20ffc23589350aee42a43d5895f12c2253c40e85ed127a4f7c0d3823504721c8408786630cb619943a695dd022228743cd820f04164a54022854e927b160c397cba104922d322f6c5830cb2265c12495cb0bda2d2c3a18b3e88d71a4423589348e4308e4390872e926b577c1248251168924a64948b5504922ea2494c24704a232fa473c8e7215123fe2c189de919342a465448b998ea091c5b0455d94ba2432085d34f0aba042c06b92fb0051217e68b86191a311c8e39187e4895f4d84257933480e701cca8d47ff831a18c2314d50f084218a23e8c841037206cc23c810d08c602443184629aa1e18a40a142d1821e0444168415d86be06ec00983f929b6482c9d08663021e2874107820b02ba1e6c02487ce8f8b37948548e488d4f51b49eb86a68f4b44ec7eb82ab23291ba64ea8ca68c07251461a423184621ba2257c7190c210de634592df06f112a633c867517b5121eb1e8603095e121c254454da07215323cec57b18a51dfe92f91168a97152c0a4473d8992477229ad22d0a691cbe11a823925a64a82390d2a100a226ea389c4772a61122e31e848a85ab0b5415646eb8fae0e8a370c4632a1e08d22f5d50f084217aa36fc1ab07451b36370943888db11b461f40cb88c60b349f78449019605d2335c049125118c64b895088c5310ac49a46278b06264230ac06f013117ae4f0953b02b710ac0ad402f821a118c166844902ea03a4a0e802e8b8b0b4c92a431b88c60c6c20282692a4a171217bc2f70451160616b8b2c8ad31adc35987ba8acb19dc33c8be28abb052c0a4808b01ad15461a292d68a7f117452b87a08a67024451145018d2a15fc4df44fd85163132251c2c706824d02190c0ad00510c562c880e906420c520f2c0b903c90c961458c388643025c4ae43078e5229ca168ca1d042901862c18b6e8013018400482d1060e350c2ba8d51066e35940698c830cf235ac19287ab0d220ffc854896112ca207446683210d42358c2bf81910c8e18c46af446b88d642a2192c3371aca0ffc30b861f0c32357c50f8d62860f018400482d11a862dbc1ff832501b20c1a192cb6f19de0c1c6b5869516de0c946b08589089647cc47e8d691ac603c430c864e890342a43d58961103a0c82192c85d16de0c1e1238c8285a30b4400480611a86300414589f90486320a168c00900c200b65b7824d1801002616883070012018419289d3016e367c6ca8c950d2619d4016401f803e0054045810901f50c96183800900c2367c1928cfa805b0d6c6cc91130ebe14642bd895f12c64ebc4df881f00590d6e4e6939e864b002403082d1064a32542218217058e117434a87eb0ebe20144af881306ae0d6c6c5838188c229521adc45d0d2a1d7c52b8804864b13a46ca911312be253c98f8d9c860f0b44004806118260a2c1838d9e863f04d41898183046a52a40a243078b22304c889895f129e090c64a95d50e12039c345841d0866367433b87f70e724a844e187810472015401842d180120c7c183800900c2367c16891f70d5a3652183c30700120c7e0308b7e860f00240308d9f241e33ea168c247192902ee03a93968013)))) (q (q (ReplayFast.packedGroup 6 0xf8c4c145bb8aba1294004869309d218642d186730b76444c4df895f0af6253c9618d2c8b7734fc4908d2e8b4733e467889e719d90b76079855d094a002415285a305ba16ec6f688311bd516ee1a183e32b32104c3db8e4e85bb19cc252855d2cba002421a84e9054a35d46ab85190af60d641f18d810f261abc3a1938905ba1fe22d1c55d094a002434984e90c32168c2dd85ad8ce616fc2bd85cb0b5916fe6ef88311bb916ee1a186190ce610d41f1831b2b32104c71e92eb114d16b64df8df28b471574252800909d21864b2e85a31aa6172c6ad45a3869a0f8c21a831b0d5e36222aec4a52416076c23083fd0cb652b420f8365141512963f38841021a196c33281b9036606b42d18a2d0051128e2528cbe84bb09744d68c8a88e7115422b8c9087b732fc8548ca2847f118423940f3847e0f6c45c80f30b76091c5d880c92bfe264c28c8bbf263e1d0c82643db847e0f6c07995ff0fda0924123815d12522d745bf8b9f0d2a4294428890d0cb21a821edc23f07b6128c4948b47094b31bc9078c82894708fc2ab80f101e657fc11f83db0aae16fc3498cb50b3203e44948b4718de19643f580c30a3214ac350846b0f561ea448593a10376234444d80ff13621c543818e8487b708fc079815d04a224a43978b4b167e0f6c5a0834309462d14acc8b52894727349d043db847e09440798b4b02ba1cbc2ab85bf12422d4a151c2c708b20bb211fc0f3047e0a8c12483db1c1e37fc704939f0aae03fc4808d6287b70a8c124823f01e657fc7078dff042e05746cb8d1701920f6c30b861f1bee025c2518d63120226e407f93a11b91128e21f884108f2069c6e48359215255644af83e110a21ae21edc6910af626fc3508d63121611e44ad9602854708fc0798ccd19ba0f041518cd687834e7c2ab80ff06df240464442a381e63334aff82a286b70d0c18dc3e312310a8e63a815d193615ec151861f19861ca404b859314ea09f4b3342a38d2a26fc3508c89121611e44ad88c8847f03ccaff823f04920a8c18d87eb0d2a0f041ad93a1274a03fc70089011ac90d6e0ae836f042e0f6c2518d1906b633ba251c97b0d2a085c852884f10b2256c40187a10f4e1a543f596bd27c2165c1e543db9b8e34543da8d60878305741b782170aae380468c80c9214a15ec28c884f10aa214444d88cb121a03f42d686a086df00242ab8d9886370a8c0ae8e071c2a347c6cf93a5273e4e742ab90a51ba203fc2288d6b109e21e425142a385460dbc0ae831b0fd6186434883c107b626fc230845d06de057418d87eb042e444c2bd895f1a2a55e41ab8a5487b7186434889bf0d2215ec2408dc6878335841848cee86df057418d87eb0d22210423c81a705ae371c1848d0a86371a4400484790902362a151c15d1c0e347c6cf93671c3508fe07995ff047e0a8c9d093a501fe0c6c6718ccf1202322a18dd3a101fe482c347815d063618641b787fd07820f6c163875f120202c41a18cb487b715ec64343c18c3226244df8c8e86df33542bd85190d42242c46883db093e12841b78cca854703ccaff823f094a057418d87630aba185c34f862507820a8c44bcc7306b631da151c7b712f615043af91131202258c07f887b273e0a8a1e0cc8b190a06f404b85930782083480c80a08abb1a4c3fe897b112e15723fecc7313d631a22aec55d0ff9225e45188a512b6253c3d0875f13ea321a3fec6a1121a245c4a788a90a8226fc4fa476382ba0c6c66a8c7d196232fc64883e3077e33a2252c15d0636186434884a5135a25944b388cd11521a842ae857b18e515762bd8541887a321c65a8ca706860f8c94744a599aa31f46588cbf19220f8c2bd8541082508fe07995ff0aae1f4408684790d261294667857b0296050c2c980b9047e157466244a58d2657fc30c814b028615dc2c980b90d42242c486895b118e1d8c8548ca7094a32923b1ccd5094a332a18dcc99001232842ab8479193a279c64940f3abde03cc124824706361d8c5d087ed8492091c10b815d0c3211bc9d28557171a24a45ae8b7f16de1ed64c6892e8ec703cc124824706362e84079831b0492091c10b815d125226145ae8b7f1f822e9c3f5894d02da0ad42cc80f1274a155c5c6897b13522dba2ead3a501e116fe30c80f081e70c6c07985bb8bda2d322a7c583131103ce18d815d125203cc07893a5273e155c0de854f0c2e1a7c3128b490b1a1ca4a82957325a6068c10694110ec60a322a7d39d08a206f49cf815d0e5e1a542f592c30f2626244a689530aee256c470864110061e9c1e587fd10c60bbc2cb85bb0b7e11f40af84290a9d03ce0ae831b0e5e24a434a86190b32175490593a10376196c33285eb13124b0c3c982b50aee254c0af88e10b7611f42a780ad01e601141fe820a8e5f2d0c390c251192917ae65e825116a5175630c846b126a42a43d5895f12c2253c40e93df034e175400492c3191e1ed465e45d58aee057423187210e7226643fb858316a511ce0dd8213295a02441b288f886370c6c00487fb08e609242ea85eb0e5e345c44b8e0e8e5f4e94124816d0fda444c44b895f0b4e1cba44bc2c70ebe0d0405847ed9c36385415dc619057517ae124821700121fb470785eb125d1fb600487fb0492085c3f688ff042e0024889895f129e26349618dce8fdb386c6e88d1f0fd24b0c22c83591275) (q (ReplayFast.packedGroup 6 0x85c49c41b184ba32e40d8896684bf38541248ce284a703cc323822303f6057402c84e9191609246b2422388e2163c11141fb82ba03cc0df83110cee016400484e903f6094c12f8287001b191c04b800c850f0a1c1bb82491b890a1e1bb8ca484bf164422e84410cee1fa429383590f5642a44af8961129e223c3fb87f5151e1e443c583a50aba085c12f881305921d24496880b050e0f941dd455d86ee31c21d2d0a912c6207c4af8691131a195c10b835b057232cc3af86dc86630f94a8b425383f603cc0ae8059001206fc188844109d2094c2c8833104923542198c4410cee42a44af8965129e233454782490d220cc46af42538d22178433b825d12be25944a788cd0fee1fd439c878714860cc464241fb81e605740df831100b200240fd82530b220e941248dd0874b085c34884410cee1fa41ac84590492347c16395790bbe24344a68a8f066237f2129c15d01e601640df83110cee13a41d28cbe83f70574079805909d232441248d6a837f1a1c90593a103b606ec3328105037e2944537802902a60244ab840598d0e1f9c42087d1269e094c33281b903660acc0fd80d7092628f402c431189d203cc0ae864704a600242ae85911332088c2b58e1b1c260c446e7456b8ad609246704223a73a4e7c21282228ad715ac1248c7b06b632ba2b5c24919d10c4668e831119791576323825309d2323c2a9c2491ad111c62d0872a86ef187c2804311842e26e2173c2490d4215fc66542dd886a0c6a129c7e710824d3c33181b903661e5a0f2c34d250d06c6454874c81e70b7412980f3036209440f242dd84a606c41288e0e84a703cc00481b105ba2f045b08b7308ba444c3af896310f62e841a1825325ae0044078425388ba10f41a1831b25ae566c5c941e59ac6483c68b40f385ce160c0d880f302f60b742ab80f102ba38bc0f2831104a611040c3837705ce1a4c350825108e2515442f447182f637fa1bbc90b121a256c4a790a90fee375c3a18d0c86230b9c16e81b101e6155c078817b0b0638bc2ab8693030e1f144b288cd04a2592c35042e785ba06c4079817b0aae03c45b08bb1177e4c7c4a6895b030e29e2129cb831a0236aca2a8db483cb2f047248d3528aa38c20d8c2dd01e6079417381b104a603c4079939f273a1074a10865d01fe4e944bd80090d2a0f2c3d3880312be253c961815d062209446b486ad12d50c465bc8901176d094e12985830c32002434a86730d422624485895b21520c4490581bb08c24e841fe865b2842107c2a9856b07b10c466ad85ad1a25094e30c800906ee094c2308997118a11c485488b70f4106c617381e505ba03cc2ab80f10c32118c3398377030e094434a86590361061e90581bb07fa0c4432d81872b2608aa1bbc5990c320ddc2ae899725860ad44a6815f12b642a42bd857f17562e4432485a387fa194a2aec61906ee1a5433986a113122edc4f8852b241606ec9d083fd0f4e196c75f942086ef05745ac8b810b962e22173c2dd01e61a2c0bd82e7273e4e74ab9841d045e170c0358077037a261c51442e781e6079416e80f105ce0ddc078861902f600242c185538d2a19cc4c4854f937e35a21bbc17b001218641738599174e0ad40af837685cf09440ae8d070b3218640bd80090d161a54173837702be0ad45b38343058e1d7c18d8a092b362e621bbc17b2b0a1a2c0b8822d01b610741598235297201aca3887e104150b9e00486190b322de496182b5129a057c4ad822d2152107c20e8a5516d9094e34a8673131226fc5bc417bab0a05ec0d986cb056505ee231879b047205ec129866314c9079616e81e505ce0ddc2ab8e071752347c6b5891d1c350dde0f282dd06ee03c220cd39b17710dde30c86910ce6250c350890b121a21bc1bb8989179a34fc71e843d018614641a7826d05ca105c20c883686ef05746848db10b96370a173c2dd05ce03c42ab93a5001209441bb8bcc85cf079416e82e686ef2decb00959917350b9e30c8691128615744c485a283cb0b74079868b03ca4e7c0de939d0aae1904ab9841d045e170cacb8077130d07960ae80f10d2618640f28ba91b3e153c70d41e581e2166430c86932b0a1a2c0ae89c90c4a482c188866500121ae422a82512c022da45e686af058e4b0c3c98989056a0ddc4aa82e70aee21cc39c81e50aa51ae65bd854f1b1118962d1855d1312160c5cd845307c658dc35745a384a22f322aec15d04a22e2a188d20b03761bc216ec2dd0622345c07982dd062215742748e0f02e637fc98f8e0c8abb12946b1431185ba03cc2ae84a5054a1a4c27483111a3219cc30c85a30b7f347c4f58d1486230b7407984a500120a9418885bf1c2a20c470945bf894a0a946b243118ce60b74079855d0d2613a40ae8619062216fc6e889eb1b8d16fe30c86730d2613a42df90a912be25944a788cd0d4215ec4b545bf9c0e172c70d431185ba03cc2ae84a51aa20b7407984a509d235ac4f38d6085bb03cc2ae84a5001213a415284352cba0b742df8d3519e634c46948d0d22261eac480835907c60c6c4b083112b7516fe2ae84a5001213a415285bf1bc235e471583e3077e39022dfc55d094a002427485bf0c4a379c6eb88331bc918961a1843507c60c6c72483bf1c6116fe21a8d7d1aaa16ee1a6831a85bb03cc2528009086a157415282dd0b7634e467a8d0f2226) (ReplayFast.packedGroup 6 0x13f22b9c9d314e115ae23c89ee8abb19f44a545538c4e031a149c293018d12a614584a88a8311e42ba451f8012352a289c2d901e50f561b5800881bb03741ea428b83a20a2a252c76d0e6d0e9e31d83a68947247c004427d84fa40648288056892704fca4f446b82da0aea214c09708331ca453a435da6c2492218dc35d05c90c461f7874e85e7114cb3442ed8afe2702151c61f0b9507ee34992dc8363345c1368746831f17440d140f3854603cc0c781b101e212ac12382510aae07ea151c2f301e6063c0d880f109560a8c32c857b04922d2a151c2f301e6063c0d880f10d3a06f498187a70c761684306849f05461a549cf80ff273a155c228880312c6207c2b9875f0e2a2dc2151c1b105e6063c07880f309560bb412382a285e703cc0c781b1050f0a1c07842ed831e06c4079846f095624a2143c1bd0d0e168434e82f30a3e24520c7c28705da0c440c7841901e647cc20f9463083a062c9c386470b460c6c0d382510852342a20cc15d04a233ea143c18f050e0c44176815d01e610640c586470b4609442358dcf28aa371a235d387031647cc20e841f28c6191c18d81a708530d641f29558883309446ca94551b390bb618880f3031e47cc20f9463083a062c9c381b102ba0bb45ac8b5d0c8e168c18d847116b50bb6188828705da063a1d7c359074b0f8caac431b885208d2176c0f3036257c48f9841d03164e1c0ae86470b460e94235831b075e106433182ed047211c61ac83e310fd11ae5cf89dd29822e3218dd38703161ca432385a323e6108420e85e113360c6c54292f1258a1dfc289431ba3e61084219841d047608d433192e70f0e0c6ca8795c68637115c18d86e5173110669c391f3083a16541d7866304764b140279666875f191c0c5868925ce175c3cf9616874b2e045c4890716f90c4618883a504a2347a1d2c2870622094470394551c350c46143818f01e64e1c05c81b116d22ee441f8bcd12aa1d0c4658418850f03cc425818f850e063c0d8824706210a1e0c781b1074a2cfa0c7c287048e06c40c78249173e03245d3862313b90b26123824916fd0a1e0d8818f050e17ac128945519690a1e0d8818f01e62d2c5aa8b53263e25344ad90a9059218245a2418f850e091c0c74287850e063c1d2c25118dd0a1e0c785830362063c0ae83a5125210f412383af01e6191c0c786870362094423581bb07fa482c331828703f511ae33b846b07b6187c4af8b49129e16342e043af848e06c42f543a5848e1c820c7c1b1031e2cfc0d8831184922d72176c57f171d063e0d889290bc2063c079864702ba06c434f85770afe2d2424485170e523bd4286934700790b2632390a9168a06ec90583fd0cc60a1c3b9418f8362589c34880f306222d1c5d382ed278a438439c87870592063c5a4861f08d606ec528879b137e2dba176c691036203cc4a6895712b6233485486a105da097a188c1b12c4e1a4407982490bd60c44ac1965b0e721e1c164818f1692187c23581bb14a21e6c4df8b40862306c412496270d2203cc4a6895712b6233485486a1168a0bb630f920b27420ff45a48665072a163496992828593191435842a398fa3354a2a8ce8850f084c14f81be84bf0924b024223847208d43318111021e054c3cb820d249a006404e41fb89462d1a0dfc79b02fe083a0c7c18f0926015a0d8c1bf044607ec0d880f304a623b4323823f1bb2343c4d78caa837f06fc0fd8223036203cc323823f04be371c4d78d0a84bf09240dfc1bf044606c407988ed0c8e08fc65886e9129a256c4d6422381e6094c0d881fb04be088c00488ed05920a8c143845b042e00241248e0105da0b1c6b242a3842e34e471b82a31b050b2663b83af1915097e111800903f60b24854895f129e097c1ac845b08e24c7c07988ed03620e944b1881f0cee33bc348831088e307ec3f4800901e623b40d8894f074a085c68a95791ac10e962e98cb48593088c004825f03f606c407988ed197e085c68f8e07054635aa12fc3a903f606c407988ed0876088c004825f21520c6c4af89670492253c45482c9068e27d2164c54118e5097e1f1824918fa33541df8c9084a74e7c084810502a606f431d86bb08e107ee0fd825301e6191c11f82491b9d094e0798647047e23b4657423f88f208fa0fdc1b104a6097c0fd8d1d049203cc4768c77003a225c1d241fb84a6097c34a82c908b603cc32381fb042e092411184a5131a257c40187a72a9e384a252c6471aca1684387847083f703cc4768cbd0362094c12f82c9075203cc1f181fb14f60e964768c8e85930574004801d1b75094e0d880f311da1a44129825f2152257c4b1881f059231ec33c82491a2a0c462df875f0af6031634880c48593097c854895f0fd603cc4768253061600241ac8459087a55e41ad82171979097e079825f0492386a12fc8ed19d1094e111825318d20924677425384a6088c12f8553087a16ec641425f875206c407981fb0011094e079864704a606fc6ae823f87fa08fa0dfc0f30362118c3f38841021a11e40df42539b12088e1d481b101e607ee23187e7108204340dfc4a50fa2198c32d81b90366191c0a18a53002e18c20d8c15d01e606fc274864703f6088c0d88cab0492372a0d8c25309d205740798059001206fc18887e903f6191c111825f036231dc143c2491a3106c61ac845d0362))) (q (ReplayFast.packedGroup 6 0x291c33381a702b603a42278431058a0ae410b8249187e308c236835908b64afa15ccbd717ca0ebc5ea42a3806e0a4c3fd856506d61a4418382b907360a8c16142d792be103c42642c38586085c1248c3f1846293423642c397ae2f941ad8bd485470b1c3f480370462291c07f82c3042e092461f845d22261d7c15142c397ae281c5f242b993a608c2151ca0912be204c428894f0fee1fd4170837485272f8c1248c3c84630b0c01b82310fce0434420865b034e0a4c4c7904b02ba0a8c00d828b1832306c61082d718210a4e3f3868f006e0a2c149801b06ce0f3c17386a1121a245c42888a90662057418682b9186e2f5c8528bec857305741248435141e2f3c5f28457069a11a2118c2c300120ae401b828b0012006c1188c0918be31544188c60846300dc1458009092208c407f898f0546069c35e8237046a02e432d841d078208b40af830f08820aec62d8419186d0c3e1878c66846300dc1458693046230146298c35140e2fc2118c03705161a4c25182310af612a2118c03700360a2c01286190462095460344a99312193c5f94491806e0f5400d828b127e0394825844d02be196c24889f701fe12a462582bb18a112a625182bb18b6240460344a3981a24046334491806e068423089f288332fcc1ad8c28857300dc14582b8879f0dbc012861904922f7215cc2e705710f066028c0d0d462f9a1cdcbed04922f3a1b7cc3904922f7a1b3cbdb049230d2161c2c3006e006c145810d1082069c1b395c3280204d41518c1f182e308460d8be9120e3042151c0370516006c1cd82a3189a314c61a83af184d0a8e01b828b00360dbc98f894d12b60a8c2368324854700dc145801b06de4c7c4ac88a912aa232c3a18799054630ac1a682f285474c7c4a6895b054630948548c48873730bc6338c3d075e317a1b7cbfb17ea2fb41d78bea86cf1f9c3338841021a118c01b801b0662057422783670b2605244e880af266e0f3c19a436785160d9c1248c35064a30f45f682a310990d9e00d828b17b62f7c5e78be305462f62198c841034e1f9c347810d08c60a2c01b82cd019605d419a875504fe01e419881c5061a006c145836f049230fc1928c230f560d9a1b7cbe517aa28441b3c35926b90cc607a82610286164c3b5831993b60c0a186cbd30492304a183cbd104923002161c2c3006e0a2c004830d05ce00dc1458135060e1e72186c2c300120ae4004803705160f5409a830718a62fec6078c3f18ce23dc1df4307806e0c1c1ea828b061a30145f88c350c160d6c613430d806e0c1c145830d061e0954236922d0c050c3e5fc8c2f187a10dc1ad430d80360a2c6008c0d17ce284c29a931e860f006c1458c0918722fd462f84fd0d9e30ac163874306862892161c2c32b8600dc14582e785ce092424842e78af62f6a161d5c300120ae601b84a900360a2c15c8249186a30fc19293a3180203163af89bf018a444a15cc03705162f945e88bd704ab444c4b388a904b9063e334865f116258e207ec75f066100de079891f006d03164af8963103e0312067c64705cd00de1ea80f313a60ae41b780f3006e025c20c86490e52164c0a682e701c2095201bc0f30946033c01b807f012203f4320839a81fb25dc21f84730d2619e410b830f0d420d9cb2c843f08e61a4c10b87eb0782257c4b0896312ce21a440f83190a3211cc30f83071aca372cb5e828106b20f942b6889f09960c341614037806e03cc2518473019e08640c780fc88e725ec6b584591ba103f64bb843f0d2619e410b830f0d420d9cb2c869301fa0f021b3cdf50c3e380207ec963103e257c07e83199abe37e43af80c481fb14644b1881f12be231c183861f01fe5af40a1856d017212fc07e430f9216245c4ad88d106320c3a0c7c6410e564e749cf869d04a60d9c32e86690b5210742138109031e03d4ac34319878235ac70d8dd11bfa38543f48359060e278c18c889e87831a4c3d088032d7a444c3d58d5087371cac25c939e85cf052c0a681050212038415988dc85730dbc15c8649047d0ae634980f312ee08fc9d086170c8e03fc15c82e71312128a1b7c249019d0d9e0de820c861f281470343078e2a12cc1b342e79c1e358c4808dfe8573386c6b489011c09033e07980b7019d097621a834725dd05fe187823d0ae5033e07985d3019e025c20c86db0c92164c3948307029a01dc07480e101ea06cc106817f04ab1274a0992ca80c71bbc2338062819f03cc06795f30ba61a4c25187fb0bbe095465f8c8319660ae44df89010c3e0e6a12ac0f309461fec06795f30ba60b9c12e8255190909762e980f309461fec06795f305ce17ac2ef857b05da09749d0823f01fe191c1b7425d81e6128c1f784730d260f041d3825d12ca259c46688a90d4211a430f834719150f066448ca907822a0466b45eb84aa323a173c0f309461a4c6748c9119960bb41a383ef19ba4a3c1d388a719c6233430f82e68bbf321c66a8cb504ab444c1a383ef1129033e3a8830f0ae60c54074859104aa49dc06781910c8e58e22e9c91f01e517463a8830f0ae603a442d45cba446257a198c35906610bb634982ec8b831eac473448b8e52122a06cd3e901b10c9600d83248b7f1a1c51d45bb8d3217e22d6c67d0a15168e2c18992894b1c9425243a78d3a0e9a0fdc67503f50bce21a82f286f350041bc44fd8036) (q (ReplayFast.packedGroup 6 0x1842238679043224a45b7800908d62e8488980c512be1d44428894f21c21e1c29d83771691031601b802d048e086449480f3069211bc3488679173e196406240f7803a0dba030c02d00c2090c61e4061805a091c01b8ba6805b00b40308b2501ee320c00e8145197103de186802d00c22c940178c950ff608c465f8bd70cee051465c93a519460f9c1ac8911196e444c4af88830a6a03dc426402d805a018418681b1051609348fb854d02ba0a8c5bf81cf01e24e9434e89690816241436141cf83620a2c8fb815d049a00b41518b7f00c20c3431083cf044a12e20d8c02d00c20c340d881cf052e1534609829301e21a744b4890501da05c43098047186e122c1768c328527018401681b1039e0a5c60991f717da1a2c597858308c60c342f0840f186e089461982e709420c4c051826d010a3ec20e7c061005a06c4597858308c60c3400d8387064a113413182cd0d8e304c2078c37256e4fac3cd81cf04d254320d8c01d028a30e207bc62b0a0100b603083d5061a0024016823101ee0a4c0a2859105864b7c0d8833b122220c46a893a51ac90cee0a282312baa10743848e090d5615fc023848b1bed06c603082310b220b0c349830d102e16448fb80e703610a4e07b802d04620024030830d028a124460040f7805a08c408a800900c20c3461f846d1c2a095c9d28e0f12223742016c00900c20c3401680f7052609341c180f1274a2e34488833a8707093403080f7061a0e2419dc57f09f90a4e2c18b2e81ef0a2c430402d80c203dc34a802d00120c3433b8293070e0cec1268817137e18ac27e433b80c203dc29f8b2e8527018407b91f7051630d43568b2e81ef2ea41268c3e811f2f045b989011761018601b830d01e60d2407886910cee01845a3808f0b0603dc38b8c95081e17b432381f709120f6c1498b4881ef00dc1868061168e023c2c180f3059a118c1a480f10cee32d428c80f7192a11249f7941d01d609641ed833b12be043c088944f118e20f41aa40f7861a018401b8b4701ee17b404780f3059a118c65f834901e219dc3fd864703ee328c1ed845b06b21eac4af896112ca253c44788cd0fea07ec3c3861f16920c9c0d381b32ab20f0c1f0827f072a09a419a432788c608d411c810f0222198c32d85d883ef191c1c140f7806e0c340308b470b0632fc079834901e2103c2958c950f5603ac651408f806e0c340308b470b0603cc1868061078232d43a88c83197e00dc1a480f10d22280433b8513168e0024193840f0d4217b430b861f1692145c23280f703ee023c332852112a10f061868061006e2d1c64186ad197d0186079826701e647dc92b8037069203c41e0854f00121964030840f0d5a37fa2a7ce0f1c0e00242c4840e878303cc8fb9257006e0d2407886910cee2ea45d08b9f15162dba186ce1b061a32f408a83c101e647dc92b8e2f022a0d2434a964b1c0a0f442c4854e8a7f483c393430d9c360c345a98231028a338401793a5003a274c6578c8f0ebe14fc63d430d974e00dc11881450b22575407387091c26107412b92df06190f4613380f2805f00bc1ea4355859a11241aa83d105fd169e00e8c1a8913122428b87290b1a023c3988c450a190e0e1fe83828af71d544004383837606fe1c181be8acb0fc44fe454d821e549229ac6372aee5452259c4b30cd913f65d08225173912e65ce8b5d03a254cc05183f3010e09b47d787e11f6912ce134952503a912a6321872280c301846b4840f1ac50c9e220845d121624344ad894f100a200c3fa87f70eba1d643d48791064d128e0dd8da08587095c16144919872444c12b895f0b4e30da236c145049e2ea220cc2570b220b0a164c2c90e5d0d9e20f8366881f1a44314440b965e2e844888b8c879f27b459743c1974e093461e438785162794393401b80360d240794307828a08c41838c090e124e940af89a517fd0dd659982251661038e06187432626233c43b80e286d31d7cab288d52b190d9e2e1822e86630da421842258e52163428b84890c86089428680710b864a0c4be9552863f0f943604313a5c64064115430f887a09b41f98386861b102c35542e986820a0486442e7a4c63bc403b823485c33bcc931807702850b5e6008c132b6e2fb215cc6550ad900be118802f02b90a4e4b2861f23bd05161188293001217440ae82a3028a093c1218c9485270ae422081450712178412782930462575420e91f701ce19dc2c8803705460b0c68b8e0f1ac61174889875f12be258c4a7887b0fee0d0439c92d72542501a161d5d5083a1c24073831e85270514121824f057211041c486770c4208c42c88037052632fc65b8c830a020b5c88942b9828a18841188591049e0b0c38495d523ee0ae470d815f086634746b489bd058e373c09a91132c0e38344af859910de237c2de847d2d0a09b41a092448587090c2a642b984620a8c149c1450486093c1188cbf021a26f45238ca2828b05141188591006e00240868a7702920c34074815c828b08c414981450547043453b414584620a4c2c882312baa108420e870902be47dc07386910bc200dc15182bb0572495411a814527a6011c17142b981fe0c4c5f98c37180e281c62d42a3a3ee1c240738c6717f230f4606830f140e04d407f92df05d21722149c36b046216442f080370ff60a4c3f482a308c604343f388410292) (ReplayFast.packedGroup 6 0xd2c0cb808f03f600b44258e4705ba378a016c34b08aa06c400484411be238ec7238d3d06b2062c01641fb8012023c0cb80f3028a0d2c0fd869905ba34440808a0683f7002406280f3028a065c1a581cf88aa0dac39a86ae83630b740ae419b801238eca768d3c811f065c0798145018a47dc92b80090696023c16e95991c8d023e004808f1be1065e0798145069603149d0920b01fe1a3c05d8197109600240cd8e47140e34ca0cdc455103103de905865b07fa4e840dd846101ed065e05d920b0cb64e842309421083e295205dd20b0cb64e84ab983fd037647d436480bb00d6128c3e3821282bb00246ed891d1a21051600480f3018a11045e5869902ba2e5c1ac83e30f560d6c18b8b65129a05120aec009274203fc8898a0712be2d944a78145a4ae039a079c009174a38640798dcd0f56051468d8345058e26d20a2c00923ee0da470140f3801203145d28e1908c206ec9d0920b07fa03fc32d957301e6346c1a282c713161e9c07bc4a307b202ec20f92c7045d03ce004844d23ee495c8fa822d1c06382c364815f0d0255942cc879300d6234c10988df271d039e9618bbc818b00246c28009005e01841a58e51018a34ec16380e70d1604044c587a70f5637bc23081bb07fa128c1ec8a6b01760d9a073c009005e01841a58e51018a34ecabd8e38818b002434c87eb23ee495c71c8e450b3219ecab2936b0a32234c20b886a811f1ab46ed40618012385a01bce032af6346a017c009179100b616387e90d021d0c06194e50f0621b43c388750cae28cc02b401b801209b46884009805a0924127803700360184047800917be00745e887b7005a0924004824f006e006c0308bdf003a2f440178bd3274a15941188413039e0e6a004c061003608c401b802d049e27e406285a70011031600d8231054603cc00d8231006e03dc20c801b04621a2c8fb80e7011e1a540308037005a093c6038c5517e61a7406240f7811e006c01b802d049e4b0c3c9894d12a6256c4429113060d03ce00d82310d1647dc073808f0d2a018401b802d049e317c5fc801d0d3a3034062c78101fe281a047c061003608c401b802d049e09245f28c6113f21c2412b93a518ce30840af8c5b186223dc2d64061828a006e01b802d049e0944592806101e2006c9d2869d052e2cb459583e3011e2ca44b4854d120a03b40b886131676057c2d68b34811f00b41278251006e0184078801b052e2cac9d28b2d07c60d243938a7b1679018601b802d049e09440308b2501ee2ccc0798b35044a2cc425085e108c60b9c5d680c50e4e023c595953307de09b487787e1221103de0168037164a094412780f3166a1a240628727011e2cac59d86a30e864c7c05c895312aa08ac442887302be0c42079c02d049e00dc062872704a2023c5958b3b0cee10d459e84570d2a1fac592859925860aec207894d12aa255c0af855312b621cc0b887a10172156c44c8417069a23a2062c037005a093c128808f16562cec0308463167a2c9422691f7059a154c2078b3527d61aa41d882351236199c0d382e308622cb41ab83a4811f00dc0308b250d8e0572030c5e1005a094401b824f167a115c34a8009165210d459d867700c21c9c4cf835b058e2cb4230808f166a444c503895f01fe253c142823b018a4c7c39c8665175a119459940c5805a094401b824f167a1a5459289eb0a020dd2047c037005a093c1288b29167600244188b3c80c300dc016824f04a22cec33b8b2900120f5459e8695164a11348fb8b330aa61d7c889890113d61464207896112c603fc59a888f103e1a249f592b70ada08b40cd85e70bca4e5c3a04037805a094412480f3006e0d242378061011e589c5aa846316a603145a180eb168a42a44af894f290a1e1c1ff945701ee18643538b4c81ef023c0168251006e09245aa80f3069211bc03080c5168603ac5a290a912ca23340fd871716950316047802d04a200dc1248b5316aa589c03080f3069211bc0628b4d03ee191c5a290a906b20f8c4af9559129e069ca428787064d03160478037005a09441248b5316aa115c079834908de186417689212586103c5a48b4b129a15dc4ad87a10e52520a047c3d100c300b4128803704920024062806104aa2d02030c061001200b4128803701e60d24237925723ee023c5b98b710c322482047c0f323ee495c06280610cee00240168251006e0d24237869101ee2ec42d1808f0ebe444c28c89eb01fe258c9d0881f172615b41ac83e30bce556207bc0c500c220c400440c580c200240168251006e03cc1a4846f04922d5492b91f71782250c2074061805a094401b824916a601840168251006e03cc1a4846f0d22495c8fb961116f22efc5458bb680c300b41288037179900b60308197018a00b41218219028a03da030c1b1018a00b4121821907aa065c11880610fd2085c600814508ba0dbc9d28c23039e0b5c49741cf8b2203a43a893db0292267408286aa836303140168243187d065e062802d04322c92062c0f3018a0b340168247006e0d242378691043224a423181b10592112407583ff0e2e4fbca0e825f04b212049188ba1032e21243d194348363031401b802d043224a40798247069211bc030846b174207dc323825f08b642a43d5835912be25844a7888f21c21e1c19381a707ca0ef2062c02d048e00dc079834908de))))) (q (q (q (ReplayFast.packedGroup 6 0xd3413683fd20ca37bc10187ab146900a6029800d0012033c0148ce71c9a38ec72389d302da1e4c69e85730e8a0d3413690e920ca1f0c3ed81f92b6900a600480d901e605b43c992c312a6255c4428857134a428c05c80290b2205340a480910fa222d42c082551ab100a600480291bb503ce0048e2d04aa16440858d7a81b3002466c867d01b1033e004843b1b8236e46d6869b13a634141a680cf1b1e552c48c40cfa74211e407f8a070a3d014e004800d00a636fc6728e510012392c72285990fd61a0c10b86990a320c244358d3b12be247c8898d8480a70024340843b0fd2003429380292a96014c0f28df119ce39347238359042e05c2029c0090d02033c06c80531c7e238c6f440538012115c029816d26ce1abc2d680f3068e247c6ac40538012378c12a89071af6247c699402983b64e84905846107fa06ec23c823f145e04143338649083e10ac1b280290e960244105880f00a611ec17f81fb00c61f2c9db84a281b3002421d8cdf19b209543c98c8d028a11e465640cf80121a6c21d8c9f1b7207946d982170a3211e42cc851f108624ba055c0091b7e274c2b987451a750166004874518f1003600480ab0c8e01646df8e4b1ca238e44e9800d0b2234ec71385730e8a0d3413683fd21c602846f784dd0f5643943e690ea80b300240558647047e552c00480cf1b8238ec6f8817f0ae6016469e801f1b0e09b414782e8819f002421d80cf01b238cc12a817f00b235fa06cc00904aa03640bf805919ee35640c5c34d1231036600482491aed033e0048db91b5a363c0bf80591502147a055c0090a4e191c11f80ab1b7e394406c8def06b20024323823f1bde392c1248a311b0902ae00487e90c8e062c11f955d0d0610e410b85272a96079412480ab1b0e29247268df10d2e146406788a304b9033e1ac888b11360c7c2f783b88157002434d80ab04aa35fa055c0090c8e08fc055809704aa35642c98907019e33da055c25501550926231810d0fce1f4448f89c50286198c32d82d314a502ae00487e914c635646b88519120e0d648548145094228dc2bc895f12c61e2c3c8875b0eae204c40f88290ade02ac16541e5801237046dc8d8f120e2a04682891f0a3d062e0048ce719ca337c64f8647047e32b448390a918f2259c48f88a904ba3232085c8410366042a03bc077188905c628c8837110226da06dc009036e00b4078818b176a036c5e581710175062e00481b7179600240db802d01e2066c5b28bc9263e05c64a6895b2226155c5bb40db8c82062ca2f85a123e64e1c31b8171083e036c12481fd26e61e5c3e18071299d06de00480750336346c01680f11c32155c9078d6681cf002403a819b1a36380c70b82430462038a03ac02d01e219040cd939f273a155cab9841d2b8e06dc345822f0b86565c03580e700ea1f349719248836f066c01680f10aae571c9ce841d273e03fc25581bd274a1904a1088630f4e06dc004941f03c906de00493a52a9505c6ac2820d02e2036c0db424f8012346c70b8e03123a359a126c0091a36547470b42498d12062c2d093870c760a7c4c08931041e07042e142478012341469d86af1a65090e0048d1b04da366a118c0091a360d3c5d241fb801237ec69387451b4d073e226832d0d920bfa0cdc267033506c60048b87174a2e5c1f181968337002422691f3005a03c40cd87a70f724e7422881fb07c206c4a6c822d039e00246c28e5128ea52aa116c00929b2359c6e688db1c3106c60048b77174a0d1c0d841fb805a03c40cd82af273a109c9cf9573089a1904acb899483cb07940e7c43b08d2228c4ad94810012361c6e081cf1c8d07960048d851ca2537c71c41b180122e1c5bb8ba517922e5cacc8bbc833700b435280f0832f00245c38bc9172e16b45de40e7838201dca6740d98012559a05dc009170e039c5e4402d8176062401683ff01b24dbc42e92170cb6118c11d92f1071a1f4c10a417b8eaa01ca0aec45302b902ee05d802d00122e1c133817b1a0a36b4a2a8dbe81e700242208d111a6634f43c9867d0289038e98993f329e102ee07980e3017600b40cb817b0012099c0cd8ddb1c7634ac1a882dc83370024a2a8d111a7a0d4c16e4197801203cc07180bb088200b45cb83e301b22d940cb817b1769065e22981878d021d0c0f2415d888211a4372865105b5038e00480bb005a2e9406c8d1b01c605ec70140f3830e00b206cc2670059031622086810e86539420887f881770024016803700c210d45e481871bde0f8c1338d3b06a2246201bc0091ca100b6004802d006e147c1ff885d242e36146bb865b0ce2482c06c8d591ace33dc6c387ab283e10ec3a186992b72200a01bc0bb018a0ffc42e936f01b2485c05c865b0ce203cc07b803702ba1e1ca3f896c82bb10ec1a5819b02ba0516a6087f4806f002442e80371c3103de0048ba5176a21f45b240f3801221745e48e391a7655ec72840c5801200b45c38dc1018a483c68240c5801247dc3568dac81770024016920b01ee196c3d392171b3611540048b871b821a64080875f100e258c43d881f0aa25594ac88d04811f0024a16402d801203140168b771ace023c6ac8d8705ba42a41a8895f19ee253c92b92c31af5023e004802d1ace2ddc062920b1b0e1a3c05d8cf728aa35dc42580f71af61e9cb3a92c2805b002406280f3028a) (ReplayFast.packedGroup 6 0x9349d2864f0d8e1ab415140b387861a24228868b0cc2196c03083d5004a16ec1c4849106ea112c1268461280a531411d823901660b8a0b1c3590d0e11441f2955081f312f431784d50c663fd2062c84121a2249a061c27525c601240a64065822a06dc07980c5022a06dc13e824504da0d4403294f10aa5019608a81b703d609f4122826d06a210f429382d901f2030c438887510ee08cc43488851186228441082d700ca0dfc1ac850f0a0101963c687950cf609b417f852705b2045407c80c302de058c2dc85b5085a0c1c042858702f21394160853902721cfc38380650a362052287c3fd274a482c7478e8d01e21a3ca2240c5822a06dc0f5827d048a09b41a880c50aa508ce08a81b704fa09b41a8852705b203e4061864704664042216c5b90b6a192480b9039205109f616c8115036e07ac061824304620c44341831b02da114413e8115036e030c16c82430462149c07c9010863710f418d822083d7030c16c811503d606dc216843d0a1e090c11883110d06195c110885510e653c4030465786f6018453394f08a1f07ac08a81b707ad10b60f58115036e03ca1fbc51f07de0a8a1ebc3ef01e507ae08a82d90b5e19540f583e9048a03f416b920b274a1a3c287859901ae15f44d541eb8a4e0b640f58557049d07ae08a82d90462149c32a80f906d6030c1f081d1085a0ea40dd93a10aea0d7c1eb83f72612445c087889320362874806884700ce07ac805442d822a0b6432a852701f2030c32b81150caa03f411880f902321b141ea82930f7610b232bc11505b208c406190210e86018232ac02d11fa03c2329c11526de06da0aac52f02aa496c29d465187d60fc427e464f86ea018422889110921193632682a308ba0a4a326c45708aa099a304c56d0c1210fa1c1c1670705185e08a824b25f2185c06346458fd61fa401b463ba8024be231bc58b0aa20d1c2b842378d3a285411b4635920e0a4a315c62b069d18ce31784c7200118c605096472b1e3efa317c4bd09aa13742628ff689ab138426f873c897b2984af584e3099a476a206c4f71de50e5e25e8733072e1032264c4910526297c22844bd8e66132426a84bd1fed13267f784c9238918b60458091028204fc4b985328c5727e406346298f5605fa313c39b04be15fc20b89bd0675189618f8623848215fa310c0610aa6187e120834a83c7078c7e58fd083c7078c26c84cd22f51866ac08619230e138c8c44619899a133c8c746018fce196c8254495892a18022ddc5990b75185ea6383788c1b1a644bc92f68c171a14854814512be1e1c42889c707450c6e42a885310e6221418d442d8f56408a1cec42d00020e72304c5650a26244428f46038ada0d6c907857e8bf30b242bc838d137a0a122f7d1f725f117b61d8831f06221a1422385c9263e255c0f3932481c30384af345eb85460a0424845df883e52ba2ecc43b250d1486207847f0a41160e0f785828ba71a6c5034009801255a22e8c0090fe5031e00480c68b93002450d42bd80120af22e1c0092a95169e004955c8b470024a44458b801253622c4c00928e9160e0048dd28b0300246f4457f80122fda2bcc009172d15c60048b768adf002467b456d8012302a2b2c0091b09156e0048e388aa70024672455180122e922a7c00917691536004862e8a7f0024319453b8012162a29ac0090c5914ae00486348a43002471f451380123562280c009195913f60048d8e897300246ed44ab80123752248c0091b99122e0048dee891300246f844818012388a23dc009177911e60048e2c88db002462b446b8012378a228c0091c1510fe0048d7a8837002472244198012391a20bc0091a6d103e0048e248817002466f43db801238ca1eac0091c210f460048e4a879f002472643c3801230ea1e0c009157d0ec60048e02874b00246fd439b801234121cac0091b590e360048b86870f002460e4383801236ca1bbc0091b710dd60048d9a86df00246df4369801237021b3c00918b90d960048c2c86b70024632434f80122f821a5c00918c50d260048c46868b00245b2433b80123442196c0091a750c960048d2a863f002468d4317801234ca18ac00918f10c460048cba861b002467343078012331a17fc00914310bb60048cd085b7002464f42d780123362165c00916a10b260048b38857700246bb42b980123232157c0091afd0a8e0048d66852f0024713429380123862145c0091c750a160048bca84cf00246c3425f801234f212ec0091c51095e0048e1e84a300245d742498012369a0fdc0091ae107e60048d2683cb02b409d956282ff1a5c403896112c6207440f82b90be905c620e903c821700246b38245191903f60048cad048a3732079c0092b41036621382cf0c99035e004959e819f002467382451c3102ae323954680a700240148e110012014c6e68e171b3632ec055891f08c6210408687e70fa2386400f8d1b03661b6c0a186630cb637ec06b8e0326ce28dc70587550c8e041c52940ab8012359c00480531b9a366c07e8e1880a700246cd8cbb2742482c23c80ff1c321a3c6b3875f08ba08fc3238e0b0ae2380c004823f0c8e366c65d843f042e0c5400484791ace346c1638e1908ba1d7c9d080ff08c2385c3f48a550682106a014c009001a014c0148dbf1c9633947288e391c8a05b40048dbf13a634ec00f80ab0ae6)) (q (ReplayFast.packedGroup 6 0x22a431b82f2828b1a1421c8463056a1e1c0a2837e856b191c2ab8385064d062e165818b01764be4142855103d61a1421c857908920ffc15a8463059a4fbc38b8557283a0964237924f028a044408787872c560d5215ac55108a610e42b8911312ce22a431b846881770b2c0c5802f25f20a149d2846f2742154434d80eb071a06ec1fe846106ae0b340fb877f08f602ec1f7816d0b32253415a895b0a4a4bda1abd2f903160a142a880eb071a0c2612a857083174be41a282cb050a1fac34d835708c615440c583fd273a11bc0fb920b274211ec32d86650222043c1d5838d0612153c5378744875706ec1fe801329962874107820b0f9e1924af0438588e211ba1bfd39d01e1062e2a8857907d2062a1b9c46304721e6c33195dc83170a141ab8551059615e41a284430aae062c237435785960d142218217050a15c422e8345058e1a6c3f585512b8e0d5c2bc911312be259c40988a908d20eb41d5837286af0a1422e82c70fd60dfc1ab8813125d0dfe1fe81bb08c20b1c142869b27ba0f6413f87a706e71d7c22e8a3f100d0db625d853a867f17241d843338a020a0415c430f82de1ec419889f9061e124425c833b0b4e1a043a185a3250d0c3e0b787b10662168c18743318876111418f430f82de100c4fc87b128020864315830f06620ec448c828a866305bc20189f90f62500410c862b061e0cac31a831e86571a042d3928712321d0c12f430f87aa0f6c20b88ad08760fac2d38743250d05be0b78579050a154422982c907d610ec48c846901e2228c452869d12b6253c889857108c625a4482823b061e153c340931f250e0d1439c94c5059a513a187c37925f105be97c863b02de118c187843b0496185c1b2869d06b60d9c2d18918861f124405983c3011e4fc40c9896906560a4a0b7d2f90c760c3c063824b0922023c149816f065717a401285ba861f17bc301824b063e0a8c907829285d70bac14942c185820c7a00dc01b09f90c2e166944f0dc10bfe16b824508a10b061228314849b124414982a30f5652aa11ec3b1048a0bb203ac1eb049a0d2c11e811500c201d406b423d822a195406b41eb806e0184017824d069608f41b782c10052155c0f542c186de10d424583e9016e0a94196818b07a108f613e80d3047a154a13ec3ff04eb034c48f87d1021a1b840a581430856108416985912a8108f60308565006e08f412983d10ebe122cac6896310f61594229858907d20d1ca079516847b085c2b2848b083619fc20d80370d361d7c19b83d11456563428c89630ab621ec11e89cf0659040608082a284cb0d4c118424d80c20704125802e8467099491d948c84470c2c1a3828f2881083634e81092915070601b848b00c207440e083d1035226f43d5860d06de106ca008620838301840e08403003a0dbc0f5c2550ac907060e88620837f025c43286d282a725bc36440ef835a050a076c42b0655038e4de849081bb118c05980610aa2038c0db939d06220f5407680dd076203042be864703ee03bc1498491034e1eac11c8235064e06fc331810f02221f0c0a9820d0bae558c81d903081df15f428c80c10d0a085c231939d07aa0dd422087e90c8e07dc14984910b860d6422d87ab01de0ef42cb888d10a2231c11091070a71037607680610aa2038c0db83110d0a085c231939d07aa0dd43f4864703ee0a4c248835908b61eac09781a7037206cc2e180ef077a165c447879712c2043c2e280af2b1a037411d8755089e199c198833e825f191c231822281df1eac22d8697077a2234448888f10d623ac4b085fd0ace5632076c46301c64e741ea86970aa206dc188837500c211442cc80ef01da0ec2077c2170182289c24d40ed86ea018422887930aa2038c0db83110d0a110407681c105260dd43c983110d0a118c9ce83d5088203bc0a2849081df0b34188837502da118c9ce83d50b32045c1fe81bb274219943d9879b094a04bc15a83330c3651441d240ed86ea018422887930aa2038c0db83110d0a110405980ed0922045c33281c10ea203bcaaa855483830dd40b68551063e08c412180bf0636428c42a885310e622141b6838481db0a4c1ba845100c21e4c3428463273a0f54220814481c715440d280ed04c60c7c1ba83c3274a0f540e0845108c602cc0308551062608c4121808101c60ec411283a505ce028c4d041c180c21e4c0b4855d11ca098c411830f063d03b61e1837501da193c1e1849107aa06a41f3835900c2154414987690f564af444688910eaa231c475816b044a0ec4989831f089a0b349f592b70be105ae1ea8697074a17442fd40ed8aa225a400b801502c6184c9f580ed0499058e32783c282c319540db4117a4160692059c5510166196c0d2920b09220704188806103d61a3422881610172045c05f812b063e058c3a8837510b60a8c14083230525058632d867107aa16649058491088e085c1e08697052642a43d5814512be25843c4878f10a2253c421881d04421fdc28e872d02d605842da83730be907ae2a880b30cb60694905849103820f54188867100c21a1c1d882930182191c22390a9028a257c3c38851118e08840af85db08fa146448941c18166154432e81a507964e942ab81798f4e08b2059c0b30aa206dc329802d07aa067c0c4868b11de0704364824c81671a2c344855107860a4c059816f8762) (q (ReplayFast.packedGroup 6 0x3ec9e9818a80470164065810d0c8a118c11d868f0cb6198c00e88410ad6291c063802b2072038c03083d506220ec418f833f018a50cc10b85190e86008c2bb9389104a1e1c2cc85dd08a1038e12095e50aa60bb418683152866115c3a1834d07ea4a1a015c10d148e031c2b58059019600acaf2862107ea065a015c05901ee00ac062c061021a291c1d8805901960c7c198856b28660cfc188801d07aa118c420815b01ee08ec333866302be0dc494282110442020c1718787109e108408388d1018a1d543b089e30f0a12a40b0402b840e0e8c01587610559016607b8841021a118c07780e30ad607240e28a470b3e031c0ba805906ea0c440b28147149e090c8334147a49e0b3407a82610ed60cd40a185930631016607180ef021a291c063856b00b2090416d405981de04340718a47018e21040e281c90ad603dc231824100b214c49274059949e0162071c0ef1082069c00e80e3037903be00e8841021a1f440d981b901de014a071c01d01c6194403a843b03a2043442081a7003a051c53b86010c4e061c1e7848905160d341954187821a00740e886010c4e29dc32880750876169c231823b0d1e21040d381c7030e12e20e3c1b107b60ddc98f8359129a256c44588050af60ee20d8c9bd120e0e520b5c8eb02d5051e0a381b1037b0e1c1e1835b06ca0ebc1b341b18482038e1ba83d501c60a4a0a3c2db06220c3428083af081503de231810d108203dc2b58a4707920ce449382cd05a61dc44e840f781ee118c086823b0cb600744208401028e27e49f89401141a4f4c03d807302961dbc2c9816112fe192c243418b908201b43e8801d013e164c011c463021a03dc0ad80cb031610cc210844b0056543c19a876107f6072415683d3268e0e8c81c866b05c620240118279269e1f9405d86b70c42031c97a84a903620fd42f641b1832e0c7c1d8831108a21d0c0b3908a832f50cc120831505da0c341a687432c81056e1af815a8317032c08684630476052c0a4865b0cce0114a96806d141a020c0a3c0f70196051c18f86230629051e08680f713c24cdc06580fb1022164c0a480b913a24f4c231950f08420b140ad81a700ea0cc42d1814707860f54149849106221704854868504fe257c19c894f0eaa2a3c26441478b4e0d3423488a510de0b9413595fc81ef043423193a1273a1f444208143036606e40d6827d00a502ee288839702c1028e2438160805f0a8c125856c802f11fc0b04001850a005c05d80a3277e11ec2a8835f089600bc33e80010f0e52144a6895b222615c422f82d4800300bc0c58345002e028c1fd835f0176112ca7b839f04d600042b895c7058e03dc4e580b9082a153a07bc0a3002e02ec07b829d08c2051a000c01701460fec05d844b06be0e7c00089d90e160724422418b8146118400b80a306be0fec13880bb298a112ca33821f24e2049c03c818b000210c416782f105ed062e2259487039d028e0518197002e0d140178551069a05ba051c0170176028c487818a832f02ec32a8016814700bc00b80bb02de1b1c31b4017871a02ec2a880db0592005c23d816907e200bc0cb83890ba9005e05d80170aa2036c051846f0bf20a141c682630611028e05d84ad002f02ec0d8847b0d120d142a8828508ae0e3406d82c907e210d400b846f0bf21184017831304da0d3423488a5129e4c7c2a7822502c2028c17384a1010e3ec20d8c38d0176036c164801708de0e2401740178176036c164838d002e11ec0b493a50361005e0de81c70b4202ec34489690396005c0ca861300a218e42eb41c796be06f61a285710aa20e3405d80db05920fc420988a312b6444c142418b817600b4237417985720c342e9831482c30e940bc8251048a06f40b0830682f3071c0bc83ff0a8209d40bc81c70a8212ac19b840f04ba0a5c21d8a8103f505e60e38297049205e41528253274a0c1c240818b0956170c342850a82f309240e38297081e00a447684e9016e120412b81f90cfa16643c986970e8605e40f5834d1e5d07ae19e8f2908ce1f547a041c784ba0d2414b81c703d612ac1f58241060e007420181fb0492444c4888967090222a4ae1841303f107ae9d281c7849a103c34c81c7052e0d24120830703d612ac23081350ad60b9c240864b03f6444c3af861d0b323cec8d4895f236e210c3b88559236109361fa8348838f0d240e38241060d071e0e384ab069207ac2078403080107ae3d581a9137a183412494010901071e14b834907f609241208307026a4e942408389081d003612988ed001906f61a4824b04a1062e124848102da0c1a0bac3f507e60dd2004c009069e0e1c0b6846c801300241c182da81a303440de80790b9e05d4068906d00f2549c38d80f9038e0d241d2824b0482094418381ad029905d606883c902ea1a7437a417581a20be40fe817503fa03442d088890d660be4995906d05fa1eb40ea8615269e12720bac01d01450466013844b06f258cc17b40d1a68e41b4068851503160f2413f81a707c2097420785c10955034683683c900f207f4068949d05f25524a83852d126605d4286877b0a9604620c5d06d079212ec29680f882f31fa428c9293264505c691f8170828b051412680f0828b16840bc92e8817702ec2a8857907d20b2c05d92f9050a15440f5857903160e341ac955108f605142b8911312ce) (ReplayFast.packedGroup 6 0x437402581dd0931043602090e3021a046486e893721c9079e9989248839f01040f990e2824b1f34872411ba0e20a1205dc7c321d1026e838826280df16c4990923704c9017e1e690a08083010402f90ea8083026c03780410a0e3eb43ee90e5057e436c9249427023640fa02fc06f0082141c7d6809b01021f7487282bf21b613ec86e80390dae13bc86f805f0df60a5c492892324824a2c13a82630a4e17cc06382012141026e03780410b260002020c06f0082437c27b8fad0fba026c8724041824a4374050806f0fba127c05d81cf00060104808864908ed01063ee804121c9073e31e806e824b01bc3ee90e50a063eb404dc7e1057e436a037c7dd21ca01bc09290dd0136028410381cf21be0b7c7d6409b824a437404d85470a920c0c808854500de1f7487281e721be08947d68209040a4bf486d9065045643a41d1824906f60b6a0f3c12521ba026c2a1854503da17fc4a387dd2492049486e809b009601c40eec5910139049603786410fba439412e8fad03e2103486f409b8fba439404d8fad024a43740f890df00de1904206412580de026c7d686470249026e03787dd21ca089412e90df21ba026c32084968137191c037c06f0fba49243ee90e500de3eb4112828c80df01bc3f090da80df1f74872806f04a20282037c3e10fba439403790dd03e2437c982804280df07741f087dd0096010c0378591013507763ee90e5018e077486f81f121ba20b40f341dd83ba1814850428da60a437a128c251040e43742e690de8507164406341e783ce419213dc7790141092686d906521d20e8c1bd839b017e164400042038dfe1c1c0fed0e7072243220acc1e302c243940ac90dc837f0f1c1c5419f803a0aea0c7c7d70d9905a612480630c5102ae222826d07e605a43c992470ab902a634b80a880f3504414780792b3a02ac1094171a41e0c320b6cf9b006a414a0a9d113052505164ad814482a30cc44af8967129e22a498f8469063d0516889830c825f444c21f41078c4209040ed86850ada0d6c06391130b22172c2df40f58a26444c24440e981921d0c29e407b884e10740b8403587fa04bc00080970412051423a803507fe00a403d85a90e5501ee097800103fa051423a803507fe00a44c38145025e000404580f5041207f423a803507fe00a42578091012e2524835886505de1acc316827b007a0a341818119021a01ec4e992fe80f7453c8c0829921fd015e899912f03d644b201ac12f0002051424884750116024404b81fd04120f841ff8375006a504402982a30bd61164149869b0ebe296c3d38611037e252490e86b32272458413d82b121ad00d61ff812f000201840a2847503fa082410183e1020e00d4074934f0d0e14cc45992592082177a01ac2cd0116024404b81fd0412080c0c7803500f6496420f84250602542402b813b24fe177a01ac2cd03fa080c3168035092505160978001003a04bc000809703fa082410181d107fe50441f08ef5028a169c07c81530916006c28984fd21c6419485090c902a20a0c0b685e1035e211c47886af0a9905b687185810bce08741ee90de82a703e46838153073615bc140907321920df43ea913a82a7169c1f0815304da0dbc28f87e905020b1c8568f0108d2228c3e483b482a7428486483b70f9243aa0a2c491063e0a8c12182e8825f04540a9819f028a0c7c097941105460ffc1218ef505d104be1ff811502a6051418f82ad03fa0f840c38375048601941d88075062202fc08a8685063605b40978450828b0ab408a81530412080c14e94110bd641cc1ff818706ea0c440b6814508a10a7608a815305390ab608a81530c6e08c414ec29d022a037214ec2cd03fa534c1b9419f8922054e00082090406036c14e80fc81b7000432980db005a485c42e80f10cba196c07b819f02a50a760008353048a033c14e82dd01e24e7c2ab80ff02160ccc191429d800209141ff82da852f12ec38f4285897614fa13ec4bb090509d625d848484e312ec29a4265897614aa131c4bb094d058626c816084bb136c0b0425789ae0582042c08502c109462698160849b137c0b042498c360582112c4cf02c1087e26681608423132c0b04207898e05820fdc4c502c107e6261816083e313040b041eb897e05820f1c4e302c1073e2708160823313740b04073a4be01ca010c0210231055626981548397034c32a41c9822a09920e3c835092906f622582f681cf045407341b7a7ce0b0a0cbd3a1131d062e09d8a86830f04540db417bacba11ca0adc423073905663718752828f05840f190f10c3104362688160820f0dd4248845111c60c42019c651006503ee33e868505ad03e61a683470add03de08a80f7005a03c49b7939f0aae2a1207bc2c101ae515411e40ef85720d1c18840e38b424cf433740cb842a07c406340c587260562043c0190042027a03dc0f513ae0522039d347222e0cd2031c4a102c10166043816080670d941f18386805715a4a2c40238a2a03e40b0401d821a03dc02c801d274209d200ec05901960074086884100464cdc4f0802b018a008c231810d1082007402c815b01ee08ec333865b13f2112c9f89401141a10c49e9803300f601cc0a5876f0b26018c0b040c580460164231810d0476196c00e884107860f540629401141a05ec26440c5821a008c00e884113c24cdc02c80cb0057)))) (q (q (ReplayFast.packedGroup 6 0x542a007c463022a08d4088810f06a603741b983ff143a003c1054039943a1fba018c463022a00e411a82390cc60d4c06e83ff2bba00c201cc353037606cc08a80dd07fe00c401c82cd0dc100e608a8230806309a4168800f913a08c2003cf99205e025403140058166485a001c0031f5a001486d8007057e4392003c00521b6000c7d680072142017402090e303c2003c875821d057a0ecc86f8031050a13ac27888f111f643740508847105600e415381d7035e02248649065029e04a408e807d202240fc02683208063010487180031f5a001c85081e1001e43ac15e90df000a436c9828908801f001486d80031f5a010487182a721921ca410f966b21bd001602080031f5a438c00281e30fbe4392002c0072142000c7d6800f21be010487181e10062000c00790df000e4284020800503ce0872002c0031f5a0014832800f21be001c850804121c6078414288f1108e00fc99f4005801e437c0018fad000e428402090e303c200ec87281e3000a139c86e80390dae0aac864807d0e36011410e828511e6490413a8527279a031a022c03b21ca010487180031f5a001c85081e1001e437c0f1800509ce437403780ba800b000c01d800f21be02840f380031f5a0104871803b21ca078c00790df000e42840f0821d050a23c447d88471056001201fc3a906b900160018fad0082438c87281e300ba078409980892492001403e9361096a0ea410e81ae8077003c86f804121c6000c7d68007214207840f6803b049a05840ac80a121ba1b8c41380550a8643a427a9345219216ac2e3860721d608743be8705076e153425b87ae8077003c86f80031f5a001c850804121c60784018c4eb21ba01bc3ec400f80063eb400390a100ba010487181e1043e179c15e828521d623c494582630df60492003c00721ca000c7d6804121c6003c003872921c9003e10f825b21bd001e0018fad0082438c38e9249057e434400390db21d64cac15e90de800f000c0e78fac80070104871807100b6000c003850509da439486f86fb007600fc1d48045001e428406883cd219243ac0348263117e499448182712d1216ac3be86ed21d1003e022803100e2001c27690df0a0a439437d805b0142010487183c503b22304832892b001e43a436a8296808b149c022803b00e2001c27690df0a0a439437d804b0006016c050804101a243240348263117a236402f403f80620104871803f0231017e1b681151f6500fe01881d1000e012c03884ed008207b401f804527a64b84966869d03aa1a2424685c70a46038a022c03100820434871403f80620104871810d007600c40e88071000e13b486f850521ca1bec025800300b60104871806d01a24f4c0ab90c900d2098c45f926504e216ac9548403013100ee018804121c607d486d403180e2001c27690df0a0a439437d800300b6028402090e3050a23c4945856104c640fc2af806903f9001e001805b014201c402090e303da001c8088031011a025c09d803f03ea077c0f490db21424194068815721921b9c0d6803b015e06fc37085eb04820cca01fc115018e0a1429388f511b20db2018c0072022000c02d80a1000204dc022806b01e202b44b48112800f016c050812d00020104871807121ba00fc02d80a10a5e01dc832812d0172000c0a4803121be1434101800721420f140ef811a800f01c41018097008e016c050852f007e000c0ab800713ae0294b3290c900d2098c45d9241105e09f406685ab043253aa018c05b00e24374050812d09f20554872400380b60284038804121c61784001805f012604ec808806721ba00fc297807720ca00c485085e721be13e49a390e521921bf40bb40778b6607a4132923704f9019e02d85e10006017c09d901100e2025c049804121c613b486f85e7214200c483281e90436031c384834e80bf016c2f0800300d6019c86d803500be012c04c405f8082016c03390db0136428406890c90bc2000c02f81b521be1c0403b90e6836b016c050807121ba06d4808805f21be13e40bb90e480bf019c02f90da836b019c86d803500b61784001806b296d026e038804121c6179c86f84f909da087402d85e10de5019e02d85e100060284038804121c6019c86f84f909da01dc87290dd21ce160c37b817720ca404421790a10e220872033c04121c6179c85085e100ce569402090e30bce4284038809500b6178400180a1000204b429b901080cf010487185e7214209cc83281ef00b61784001806b00e2019c872850521ba16cc04d94b7018e554c236409b80b6178400180a100e206d41ef80ad202204b400040678082438c2f390a10bca43ac868921080b701c402090e30a1213cc27f90e521be437402d90db0b06419404d80670bce09cc850409b80b6436c038804121c6025c2c781f5018d019e02090e300e21424872805b21b613fc86e84f321be1bec15490c90b064194023861504e60744850828500ce026a08cc1e920c9016e038859300b504360ef90a080b701c401a84f321be017c02d850921ca13fc86e86d713d1016e038850921ca13cc86f86fb09fe437402090e3124a248c920928b1156098c832805b115d017e01a804121c617842f3810d0082438c2f285e700be43aa086d5a5214101c602090e300e2437c10890e503f609ea038c865021a0284038804121c61acc38690e504ae) (q (ReplayFast.packedGroup 6 0x15ba044c0f91481020e00e80f9026a4e9404080030ae609dc0618ef50d660014258864b028d020632680f9008e01c41f7826d048d01c61c3851f06de05d40374045803a23b427482a50702007407c85c3009a000c520903925c63bd421482e10fc2051a01bc02f00820084aea801d00e2031c022803704be099c14583f5077d011601095d5005e010403880c707ea01c4aea80c7003a011404180810112283433886610c9a03e404680750aca065ca02832f0ebe0fec8ba408d803a0c3c2ec81970e8603fc2e982ba8113007407c832d0ade0fd403740818c9a03e4ad981750006020412340838d124adc505408184da0e5428f83bf06dd01c600e80f911da034cad98003009b011c00e864d01f201341cd831710320cb2026c01d04da147c1b7875f058e01bc05885c2808b575400e80f903b6083432680750662011447680d32b66170c001801b008e2464123826d06ed011e12f826d06d1011619880c7061e56cc200803b04be59cc1b4403b8006006c0638a390c4e59cc1bb4021808200bc000803f0076092c1a580c7008a112c010816f080a01c43014045800200ec063868b0afe0c4c0228386808300bc020831f003a01841518341008e034c18781db032e2834082865b037a037c2c24047863e0a8c1a083750486000c803831320a23bd47c986890f4a1e4c2284041805e08c402080b3008e08ba020c02f000200ec1e182310082089c023c44b0626090c0014041805e08c400081d10102011c020940100420184026816f274a0d7c038802507f6020c7318fd1280a192c0c7881b05ea00143bd4083a98611dc9cb4047805e08c412192e3000500be0238001007e0154041808923ee031c040824b005d022600091f7018e092c06e4083a3ee031c000808104961b1c0174055808e072c0cd4047a3ee1134ae1893f2096039405b865b0ce2031c3d881a12aea020c23093a50b0a006402380550d7e05343ba80050c960b9c05140838f62007405b893f2b8607040d0817502f610040b18609068e088c37284fd0f2611aa017c11500ba00ba03bc07722f901f68b4916b03d645ba03bcfcf03f24612037c43b10cd01b63f186ea80573bd4692802b188501a622880170761019607c82a306820c7a02fc069003a0ae42a9805f062a0c44186911312be253c036806f05b61d9c3c387a300c901be034801d00dd01b61868069003a0ae4280911312ce22a415c83110aa610ec1f480ef251d01a600092f900d20b6c036806f85720c4412a830c80d30c4400092f900da0ae422a800f0aa615d421d850107d201a2036c06d0aae102c007830d00fa0c42036c05f062a003c07581f705ae0c44186845705b60f5c357855280bf0c4416c805f0a0201b416d806f00024be408b83f9037611849d080130cc603fcaec95dd02f209a4087818d0072082c324838f0f9d01be186855300be140416c8311003a05e415c80ff2226291c4af95d305d901b6036855306220c3422b836b00be140416c801d274a0ae4029817906860d3c07f911307e2291c0a882ec80db154c188800106a20c3422b836b00be140416c92f9274203fc0bc81f707ae1abc16b405f86220fa4188805f0002007415c834308a610dc034c469028a228a02fc31106a2045421b92f907d20c3448c840b0aae017a032c0fb2909017e0b882b88053212401440338066017c1e1405d8afa0ec202dc0050b29002e02d800525f21ca40058001048a017202dc00525f21ca40058001001e0c4417682db0afa0fbc02d83fd22d9016e16d83ef0afa003c002805b006a45b202dc729000a51e4a979361208218c2005c00107fe03dc07580fd00160c441f4805a8017000411e80f7001e0914060857d00ca407418582fb00150196000800f00d9016e000823d001e016c000823d0afa0c44037916c808b09b40014005808a164c000858d00ca001412580c7005a039c31f818901b500162bb807701ba0014063857700020204017c0010202001401780c70762093c03480b9027220e4765829280ef000400280c701020ec428c844b011e010403080b30cfa064c0c0816f045e11849d2835f017203c434b859900e2093c08094150d9204e43339397107220ec218864d26c6101c20482c51cbd01c623082690f3608ec3338082800b000400280e680cb01142c980010b1a4be4032805d01ee1124038855708c60b349f780f101d65074370825900620c2c088810f285248c43ba83550e32465c0f292b5009e3f6415b800280e30004036c5750bd6019a02ec00101ba017408540658b1a164c000823d25f20914038806d00ca0c52038c5930002011497c858d047a01c403b855701e2033c03e81bb274203b408b866708c61b443bf83d722d642c42f3947c80fb01d407e843b14f901de122805a80e30004122823d00b601be00092f90aae03c41ff80f3019e0ff416e80fc80db000407b92f880d3000412592f9016647d202ec05d0761019e1d882eb0545017e019849107ce0dd202ec6ad0525016e15c86ad061901162c9803f00010106000824b25f202cc9f8403f801e045431b81c9022a4be42f780c704961b1c06e402d805a03c201dc18710ba03da007c00f0b1500c614987ab0921003e08a8557001e06ec078802d006207fc10081b3037204ac08f81310c9203f41a980cf24c61eac06e80631f3a3fec7cb82690f82) (ReplayFast.packedGroup 6 0x4600e800f0b22005400280110026017c12080c704a600a2009c009002623b401780c6802700241df887d0192017ca0088ed0065004600485770576144c28c86810e864c7c4aa88cb0a7a03a405c805f270e500405a80c7055e06c4133400f8012164400a80050aee01d40078019063d003e2bb8005002a164403a8013001e031c19885a707d2008419283170d02005c00e8011005900861a68469114a253c98f828b00de067a009c0130675003e00e800e80330ec403486810031004e23584b90cfa005c00c400f8012005408a802b0b2200142bb800f005e004c18f825f06760c5c2b7824107d6244418a806f080600da009c021263e005c009402f85160aec19283b109720d0c1f5806e801f045400a802b0c9a16440028577001e00b4010828b07b611e4a8084b880431a043a18020805b097c19d83170ade011420b400f822a0054015864d0b2200142bb802d001e002401783db08f212e4022c75f02d100be2908017062e241c2354013a45a004a015c02b00e9004632680210e86097c2b785190ebe00448874021866249ca00cd31f0e860c7200ac00500324c142c885770012007400d807511ae4de49ad828f05224dc4a08805f2866111c00a820d0d66050c24c80b9008a0124063884907fe56740af8221109e256c07a864d00421144020829302d20f52010c3e90042011c017405580820f540318ff88093017c120805909220a4c7d583d4808b014c02240198036015409f801900924e7c0294049801200642008055028204fc002805b00924bcc03d823480b70c0c3ba80428033015409f80050012016c043801929a6109c11d82350d3a52a200cc05b00120154002809f041a006202dc0550282112409f809101b21ddc18240558036007402a80050b22031c02c800900be09042f580410ee23f1202ac0050b22007402a805d00be159402d80530a3e0fdc0e1851306b255441d3843e80bb1594072844d27d208a4ae1851f07ee057c0e3800f087e0a541fe85ad0a250156004801d0b2200142bb80550bd6124422c804100c20ec41ea851900b901862c8800504a64e749cf81c700d21074213813d22a21dac182405d85261a6c0318031220901561a3800900ea015402f805b00a6170c006939d00de106420e8427091244641b4405b8aee0ffc1504047868e003a022c05f018e090400484910066011a00cc591018e00142bb801d0c9a006402f804504820a4c1ea85d100c600c40bf4019828204fc226904b0032196c4fb404780be090400e829306ea0a8c4fd83d4808b017c120801d00830a4c3af82a2805b106400b828a80330504114400f8576005c21f40098012268c00c81bb07fa07dc32393a12416084c11f820f0cc6196c332829f00d60004016815f019e1934085800f109e000402f824501ae1a143de80c1017e08f418f875108ca027200cc01b00be4be43108685088e191400e82170012268c020829307820f0c15183d50d321d7c889895f12c621444a7881f278a438439c87870db200641d887430a321cec18f886b0ece166c2ce837502ca02f200cc68503b600242c88a470b7e041400c826f0b0a0dd495081650fe1010602f92f90c421a14223801d00120904083835b018e15b48898027003216940e2859112be16142db8851129e19940af822114d24f12004c0470036016c004804500ba11441ba87930786001c02f821701f61fa49d283d5015214641d889d30081017600d805f0482001c00e805b008e01141ad846d0ada20c41c3405b808a006c02f80fb008e001c00e93a503b60fec02d81a7038a0174120835b018e15b41b18591148e05cc45a93c50e721c4a02ec00708a20a4c1e182a3004a0f5434d81670b32085c889895f12c2214446f894f108620743de85bd278a14642fb80b908fa1ce41d88a4500c5016e0238007003a016c1af801b08c2532c09382890f664d1c38c94a1002a06740ad86f900ba1efc36f405d8f8e008c053828280b711840e6404788c24e7402d801b008d016e2a08006808f014c003404580560454003402b8002006c030805f274a187c2a08052802704bc20c4007800e006c97c4007800e00040c3805f05fe033c122801301ba06ec9d08001030e55cca8281a307fa040c105400f8ebe045c347800f12b621e440389a70f4e09fc25140138002061c02f824501e6003c03a80fd0b860d6406e89b7054617aca4b8880800f006c02f8001048a4be40678013008a03c4018822d00364be400080cf01ae017c023801301fa091402280f107fe00c418f80bf001e118c00381b90366016c02e83ff088e00ac305405d842a0b443ff405b8c9207fc302808500c63f32003c46307fe08d41b98111021e063401c820b0c92103403f818b071e1f3c003401380260d7c1fc93a1037615d4a8f810f0f8e00e2023c01b25f2016c9d280470ae9016e000801b25f2017c12280cf008a03c4018822d008f112400d92f90002003c02f824508c64fbc166871700e65354005805b00ba26cc03b4045801e155c08082a30bd60c8a020c45107aa0dd4055831e807742c485783470bd500de28f8343073500be7ed919b044a4682010d16b1f9208948b8401b805e0104010801d01f200dc20f84330896011404185c30802022402380710102006c2c881b6803700742e184010112006c023826b01f200ec3a2820d0446))) (q (ReplayFast.packedGroup 5 0x3c28f8887087d0056004807509120da488c84188017002403a849108a244641ba40078012168c0028001003a0084151849107860a0400580070e520052003c0090b46008400b800b000a000400e800d000e008c1ea82a309220a041e1802503d21f24018915e804b00242d18021002e002c0028001003a0034003802308020f54151849105020f0c03a801b00be1a1410b87e9005241ec83c81f3004a17447d087a327f6176c1d8829309da523434c9077111a178c428886b0a521ef2014c02307aa0014000801d054600242488281078601d43428447001a0e4c01e80250332061445a82930292523405c96771119001e46b80068047002424883c307aa06a40028001003a0a8c1409145007607a40f985d1266e41d47dd81570dcd002e00d80090b46008400b800500020074a48800500020074020820d0d3a0a8c0048491050211641e1805f001a01d4005895f12c2258c4a7888f10f64f14ae08739063e08dc07f832908220fb41dd81a703a6077c3d382392176183c83d80c527c900860028001001201d400d805f003a09042b6835b00330d1c03740178012168c00d805f000a000400e82a309220f0c14080170c7218f4106845100b20a3c0b387e11f7649ec83a4017800a000400e82a30012124414083c30b460f5400b864308a208cc1494017800a000400e82a30012124414083c30b460056149800909220f540d4948d0f5605ac4484013ac120046025801080170014000801d02a60a8a003d0472822008a002c115000e004c004803f0036069400585c301ba17ac0028079225500160098009022a001c00d81a5001603742f585c3002a017c01a8017000a54bc28b93c72082123c1d893610c62030409981211f2a4ad40b640178026006c0d28035022a001c00580dd0c8e0024042801724ba20341cc8054802f004c042801b034a00d40048115000e002c06e82a329921242005c647003604543d183ff0b5e0644a2b81232812002a00ac115000e006c0d286470e5200543d183ff0b5e0644a2b8122802b004c00d81a5007e002408a800701ba00542f58031050e019a009c01704960914009818700bd005e00b82450396017a00ac18700be045400a4017822a18ec003401581ba0024122822c802700241ad807506ca031c08a83c3000e1a1c009857f06a205bc1c3803302ba0b74122878701e2017c8fe869d030606542598602802704542f780c6802301440a6400f8a260d6428f400d801a002403a400d801e0054008831f0012004c00686270c4a02d402f4013802200540028591001e0c7ca00805f109209040634011803a164400883b105464c7c4a6895b02a5) (q (ReplayFast.packedGroup 3 0x19400480c300a6000c129804d04850026004800500020074003801b0016007c1478065001e00d40488a59003a006c00f828f001a16bc008936d04f21acc35a876503561dea008c0970006010c009856300220814036401180fa0a6c02b400f800a0004006814d0296041450e800f116a0d8c027924907fe01b4065400f83660052005c007000a0004006800b001e00440a6814b01aa04241598a1d002b0ffc1054011800a000400680070016003c224808b0022009c0be81b306c20e8401c4011801a22d4130400f81220044070400b800e0014000801d001201d400d805f0b86014c129939d083a109c00580150032) (ReplayFast.packedGroup 0 0x3801b000a0004006801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39113 : (runProg 6 (evenMask 217) (s39113,get4 s39113 0) p39113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h79 h80 h88 h103 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3233 u64 64),Z6863,(R u1 Z3 1)⟩,⟨Z601,(R Z4145 u96 96),Z601,Z601⟩,⟨(R (R Z1460 u84 84) u96 96),(R Z4968 u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2220,(R Z5719 u96 96),Z2220,Z2220⟩⟩,⟨⟨(R u20 Z158 20),Z3563,(R Z7233 u88 88),(R u20 Z158 20)⟩,⟨(R u20 Z941 20),(R Z4450 u112 112),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1733,Z5103,Z1733,Z1733⟩,⟨(R u45 Z2337 45),Z6032,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3737,Z7527,(R u39 Z310 39)⟩,⟨(R Z1143 u88 88),(R Z4656 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z5436,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z6401 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z491,Z3995,(R Z7646 u88 88),Z491⟩,⟨Z1329,Z4829,Z1329,Z1329⟩,⟨(R u39 Z2037 39),(R Z5575 u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2927 113),Z6636,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3337,(R Z6977 u88 88),(R u65 Z25 65)⟩,⟨Z696,(R Z4182 u126 126),Z696,Z696⟩,⟨(R u93 Z1486 93),(R Z4990 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2249,Z5768,Z2249,Z2249⟩⟩,⟨⟨(R Z192 u84 84),Z3613,(R Z7308 u88 88),(R Z192 u84 84)⟩,⟨(R u20 Z994 20),(R Z4506 u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1770 39),(R Z5126 u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2456 u64 64),Z6115,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u16 Z362 16),Z3774,Z7548,(R u16 Z362 16)⟩,⟨Z1170,(R (R Z4730 u126 126) u127 127),Z1170,Z1170⟩,⟨(R u109 Z1906 109),Z5464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6464 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z509,Z4026,Z7691,Z509⟩,⟨Z1356,(R Z4852 u96 96),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z5608,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6751,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,Z7084,(R u1 Z44 1)⟩,⟨(R u16 Z789 16),Z4343,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1507 29),Z5012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u124 Z2278 124),(R Z5841 u126 126),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z262,Z3649,Z7359,Z262⟩,⟨(R u20 Z1010 20),(R (R Z4534 u96 96) u112 112),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1821,Z5148,Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R Z6188 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z392,Z3855,Z7579,Z392⟩,⟨(R u20 Z1202 20),Z4754,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1950,Z5509,Z1950,Z1950⟩,⟨Z2751,Z6513,Z2751,Z2751⟩⟩,⟨⟨Z547,Z4063,Z7733,Z547⟩,⟨Z1385,(R Z4888 u127 127),Z1385,Z1385⟩,⟨Z2161,(R (R Z5646 u112 112) u127 127),Z2161,Z2161⟩,⟨(R u124 Z3081 124),Z6811,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z7165,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5046 u127 127),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2316 109),(R Z5983 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z285,Z3710,(R Z7504 u88 88),Z285⟩,⟨Z1111,(R Z4583 u126 126),Z1111,Z1111⟩,⟨Z1837,(R Z5181 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6272,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z466,Z3883,Z7619,Z466⟩,⟨(R u93 Z1286 93),Z4806,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),(R Z5533 u96 96),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2817 120),Z6573,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z574,Z4100,Z7797,Z574⟩,⟨Z1413,(R Z4916 u112 112),Z1413,Z1413⟩,⟨Z2189,Z5687,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6832,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6887,(R u1 Z7 1)⟩,⟨Z611,Z4150,Z611,Z611⟩,⟨(R u29 Z1472 29),Z4973,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,(R Z5732 u96 96),Z2235,Z2235⟩⟩,⟨⟨Z163,Z3570,Z7242,Z163⟩,⟨Z962,(R Z4470 u96 96),Z962,Z962⟩,⟨Z1749,Z5108,Z1749,Z1749⟩,⟨(R u109 Z2362 109),Z6052,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,Z7532,(R u79 Z331 79)⟩,⟨(R Z1147 u88 88),(R Z4674 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,(R Z5442 u127 127),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z4002,(R Z7654 u88 88),Z497⟩,⟨Z1335,(R Z4836 u126 126),Z1335,Z1335⟩,⟨Z2045,(R (R Z5586 u126 126) u127 127),Z2045,Z2045⟩,⟨Z2952,Z6660,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z6994,(R u65 Z29 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4188 u127 127),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1492 93),Z4995,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2257,(R (R Z5782 u112 112) u127 127),Z2257,Z2257⟩⟩,⟨⟨(R u1 Z200 1),Z3619,Z7314,(R u1 Z200 1)⟩,⟨(R u20 Z998 20),(R Z4515 u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1799,Z5131,Z1799,Z1799⟩,⟨(R u49 Z2495 49),Z6128,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z366,Z3797,Z7562,Z366⟩,⟨Z1174,Z4737,Z1174,Z1174⟩,⟨Z1928,Z5474,Z1928,Z1928⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6473 u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z522,(R Z4031 u112 112),Z7698,Z522⟩,⟨Z1360,(R (R Z4858 u96 96) u127 127),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z5616 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,Z6772,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,Z7088,(R u65 Z64 65)⟩,⟨(R u16 Z793 16),(R Z4350 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1531 93),(R Z5020 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2288 124),(R (R Z5852 u126 126) u127 127),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z267,Z3674,(R Z7489 u88 88),Z267⟩,⟨(R u29 Z1057 29),(R (R Z4547 u96 96) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z5155 u126 126),Z1825,Z1825⟩,⟨(R u113 Z2517 113),Z6204,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3866,Z7583,(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1207 20),Z4758,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1963,Z5515,Z1963,Z1963⟩,⟨(R Z2757 u56 56),Z6533,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4071,Z7738,(R u79 Z555 79)⟩,⟨Z1394,(R (R Z4896 u112 112) u126 126),Z1394,Z1394⟩,⟨Z2176,(R Z5656 u96 96),Z2176,Z2176⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6818 u88 88),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7205,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4404 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5088,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2322 109),Z5992,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z3718,(R Z7509 u88 88),Z289⟩,⟨Z1118,Z4599,Z1118,Z1118⟩,⟨Z1846,(R (R Z5192 u126 126) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3902,(R Z7633 u88 88),Z475⟩,⟨Z1304,(R Z4812 u127 127),Z1304,Z1304⟩,⟨(R u39 Z1993 39),(R (R Z5540 u96 96) u126 126),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6588,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4104 u112 112),Z7820,(R u16 Z578 16)⟩,⟨(R u20 Z1418 20),Z4953,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2199,(R Z5693 u112 112),Z2199,Z2199⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6839,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,(R Z6947 u88 88),(R u1 Z14 1)⟩,⟨Z615,Z4164,Z615,Z615⟩,⟨(R u29 Z1477 29),Z4979,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,(R (R Z5738 u96 96) u112 112),Z2239,Z2239⟩⟩,⟨⟨Z178,Z3578,Z7251,Z178⟩,⟨(R Z984 u84 84),Z4476,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1755,(R Z5114 u127 127),Z1755,Z1755⟩,⟨(R u45 Z2383 45),Z6064,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,Z7536,(R u79 Z343 79)⟩,⟨Z1154,(R Z4687 u126 126),Z1154,Z1154⟩,⟨Z1867,(R Z5449 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,(R Z4008 u96 96),(R Z7668 u88 88),Z501⟩,⟨Z1345,Z4840,Z1345,Z1345⟩,⟨(R u120 Z2072 120),(R Z5596 u126 126),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2964,Z6680,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7014,(R u65 Z34 65)⟩,⟨(R Z722 u77 77),Z4319,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5001 u127 127),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2266 u60 60),(R Z5801 u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R Z7332 u88 88),(R u65 Z227 65)⟩,⟨(R u20 Z1002 20),(R Z4520 u96 96),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1812 u103 103),(R Z5137 u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2505 49),Z6148,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3813,(R Z7570 u88 88),(R u16 Z370 16)⟩,⟨Z1192,Z4741,Z1192,Z1192⟩,⟨Z1940,Z5488,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R Z6484 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4044 u126 126),Z7705,(R Z537 u15 15)⟩,⟨Z1369,Z4869,Z1369,Z1369⟩,⟨Z2150,(R Z5624 u127 127),Z2150,Z2150⟩,⟨(R u124 Z3028 124),Z6797,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7093,(R u65 Z68 65)⟩,⟨(R u16 Z797 16),Z4374,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1553,(R Z5027 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2301 45),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z273,Z3680,Z7493,Z273⟩,⟨(R u93 Z1077 93),(R (R Z4552 u96 96) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,(R Z5160 u112 112),Z1829,Z1829⟩,⟨Z2522,Z6221,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7593,(R u1 Z408 1)⟩,⟨Z1215,(R Z4763 u112 112),Z1215,Z1215⟩,⟨Z1973,(R Z5521 u96 96),Z1973,Z1973⟩,⟨(R u120 Z2776 120),Z6541,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z565,(R Z4079 u96 96),Z7748,Z565⟩,⟨Z1403,Z4907,Z1403,Z1403⟩,⟨Z2180,(R (R Z5662 u96 96) u127 127),Z2180,Z2180⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6822 u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3530,Z7211,(R u65 Z118 65)⟩,⟨Z927,(R Z4426 u96 96),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,Z6000,Z2329,Z2329⟩⟩,⟨⟨Z293,Z3725,Z7514,Z293⟩,⟨Z1127,(R Z4604 u112 112),Z1127,Z1127⟩,⟨Z1850,Z5422,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6365,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z480,Z3975,(R Z7637 u88 88),Z480⟩,⟨Z1315,Z4817,Z1315,Z1315⟩,⟨(R u39 Z2001 39),(R Z5546 u112 112),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6605,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4120 u127 127),Z7846,(R u16 Z582 16)⟩,⟨Z1425,Z4957,Z1425,Z1425⟩,⟨Z2207,(R (R Z5701 u112 112) u127 127),Z2207,Z2207⟩,⟨Z3176,Z6843,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z6953,(R u65 Z21 65)⟩,⟨Z671,(R Z4169 u112 112),Z671,Z671⟩,⟨(R u29 Z1481 29),Z4984,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2243,(R (R (R Z5746 u96 96) u112 112) u127 127),Z2243,Z2243⟩⟩,⟨⟨(R Z188 u84 84),Z3591,Z7272,(R Z188 u84 84)⟩,⟨(R u20 Z990 20),Z4488,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1761,Z5118,Z1761,Z1761⟩,⟨(R u45 Z2394 45),Z6084,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z356,Z3765,Z7542,Z356⟩,⟨Z1164,(R (R Z4704 u112 112) u126 126),Z1164,Z1164⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5458 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),(R Z6449 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z505,Z4016,(R Z7680 u88 88),Z505⟩,⟨Z1350,(R Z4847 u126 126),Z1350,Z1350⟩,⟨(R u45 Z2084 45),(R Z5602 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6729,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,Z7039,(R u1 Z39 1)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4330,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1503 29),(R Z5006 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 Z2271 124),(R (R Z5809 u112 112) u126 126),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z247,Z3642,Z7345,Z247⟩,⟨(R u20 Z1006 20),(R Z4530 u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),(R Z5142 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z376,Z3843,(R Z7574 u88 88),Z376⟩,⟨(R Z1197 u88 88),(R Z4746 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1946,(R Z5498 u127 127),Z1946,Z1946⟩,⟨Z2734,Z6504,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z543 79),Z4050,Z7715,(R u79 Z543 79)⟩,⟨Z1381,(R Z4875 u127 127),Z1381,Z1381⟩,⟨Z2156,(R Z5638 u112 112),Z2156,Z2156⟩,⟨(R u124 Z3035 124),(R Z6806 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z7131,Z87⟩,⟨Z830,Z4382,Z830,Z830⟩,⟨(R u29 Z1564 29),(R Z5040 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z5968,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z281,Z3691,Z7498,Z281⟩,⟨Z1095,Z4564,Z1095,Z1095⟩,⟨Z1833,(R Z5173 u112 112),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6252,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,Z7606,(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z4800,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1978 39),(R Z5527 u112 112),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2802,Z6556,Z2802,Z2802⟩⟩,⟨⟨Z569,Z4087,Z7769,Z569⟩,⟨Z1409,Z4911,Z1409,Z1409⟩,⟨Z2185,Z5674,Z2185,Z2185⟩,⟨(R u124 Z3093 124),(R Z6827 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7219,(R u65 Z128 65)⟩,⟨(R Z932 u84 84),Z4434,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5097 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z297,Z3730,Z7522,Z297⟩,⟨Z1139,(R Z4620 u127 127),Z1139,Z1139⟩,⟨Z1854,(R Z5430 u127 127),Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z6380,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z485,Z3980,(R Z7641 u88 88),Z485⟩,⟨Z1322,(R Z4824 u126 126),Z1322,Z1322⟩,⟨(R u39 Z2031 39),Z5566,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6620,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,⟨Z1442,(R Z4964 u126 126),Z1442,Z1442⟩,⟨Z2212,(R Z5711 u96 96),Z2212,Z2212⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),Z6864,(R u1 Z4 1)⟩,⟨Z605,(R Z4146 u96 96),Z605,Z605⟩,⟨(R u29 Z1469 29),Z4969,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2223,(R (R Z5720 u96 96) u112 112),Z2223,Z2223⟩⟩,⟨⟨Z159,Z3564,Z7238,Z159⟩,⟨(R u20 Z942 20),(R Z4451 u112 112),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1734,(R Z5104 u96 96),Z1734,Z1734⟩,⟨(R u45 Z2338 45),Z6036,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z321 u15 15),Z3738,Z7528,(R Z321 u15 15)⟩,⟨(R Z1144 u88 88),(R Z4667 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,Z5437,Z1859,Z1859⟩,⟨(R u49 Z2589 49),(R Z6404 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z492,Z3998,(R Z7647 u88 88),Z492⟩,⟨Z1330,Z4831,Z1330,Z1330⟩,⟨(R u39 Z2039 39),(R Z5576 u127 127),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2933 113),Z6644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3339,(R Z6980 u88 88),(R u65 Z26 65)⟩,⟨Z714,(R Z4183 u126 126),Z714,Z714⟩,⟨(R u93 Z1488 93),(R Z4991 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2251,(R Z5769 u112 112),Z2251,Z2251⟩⟩,⟨⟨(R Z193 u84 84),Z3614,Z7310,(R Z193 u84 84)⟩,⟨(R u20 Z995 20),(R Z4507 u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1782 39),(R Z5127 u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2492 49),Z6116,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z363,Z3793,Z7553,Z363⟩,⟨Z1171,(R (R Z4731 u126 126) u127 127),Z1171,Z1171⟩,⟨(R u109 Z1917 109),Z5466,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2662 124),(R Z6465 u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z510,Z4027,Z7692,Z510⟩,⟨Z1357,(R Z4853 u96 96),Z1357,Z1357⟩,⟨(R u109 Z2115 109),Z5610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z6753,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7085,(R u1 Z45 1)⟩,⟨(R u16 Z790 16),Z4344,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),Z5014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2282 124),(R Z5842 u127 127),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z263,Z3654,Z7364,Z263⟩,⟨(R u20 Z1014 20),(R (R Z4535 u96 96) u112 112),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1822,Z5150,Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z6192,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3856,Z7580,(R (R Z400 u80 80) u88 88)⟩,⟨Z1203,Z4755,Z1203,Z1203⟩,⟨Z1951,(R Z5510 u96 96),Z1951,Z1951⟩,⟨Z2754,Z6516,Z2754,Z2754⟩⟩,⟨⟨Z548,Z4064,Z7734,Z548⟩,⟨Z1386,(R Z4889 u112 112),Z1386,Z1386⟩,⟨Z2162,(R (R Z5652 u126 126) u127 127),Z2162,Z2162⟩,⟨(R u124 Z3082 124),Z6812,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z7177,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4401 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5049 u112 112) u126 126),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2318 109),(R Z5984 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z286,Z3712,(R Z7505 u88 88),Z286⟩,⟨Z1114,(R Z4588 u127 127),Z1114,Z1114⟩,⟨Z1838,(R Z5182 u127 127),Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6280,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z469,Z3884,Z7620,Z469⟩,⟨(R u93 Z1287 93),Z4807,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1986 39),(R Z5535 u96 96),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u120 Z2820 120),Z6576,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z575,(R Z4101 u112 112),Z7803,Z575⟩,⟨Z1414,(R Z4919 u126 126),Z1414,Z1414⟩,⟨Z2191,(R Z5688 u112 112),Z2191,Z2191⟩,⟨(R u124 Z3098 124),Z6833,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z6905 u88 88),(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z4151,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),(R Z4974 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,(R (R Z5733 u96 96) u112 112),Z2236,Z2236⟩⟩,⟨⟨Z172,Z3572,Z7243,Z172⟩,⟨Z979,(R Z4471 u96 96),Z979,Z979⟩,⟨Z1751,Z5109,Z1751,Z1751⟩,⟨(R u109 Z2364 109),(R Z6056 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z332,Z3758,Z7533,Z332⟩,⟨Z1148,(R Z4675 u112 112),Z1148,Z1148⟩,⟨Z1864,(R Z5443 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z4004,(R Z7660 u88 88),Z498⟩,⟨Z1336,(R Z4837 u127 127),Z1336,Z1336⟩,⟨(R Z2056 u56 56),(R Z5587 u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2953,Z6664,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z6995,(R u65 Z30 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4314,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z4996,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2260,Z5796,Z2260,Z2260⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7316,(R u1 Z206 1)⟩,⟨(R u20 Z999 20),(R Z4516 u96 96),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,Z5132,Z1800,Z1800⟩,⟨(R u49 Z2496 49),Z6132,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3799,(R Z7567 u88 88),(R u16 Z367 16)⟩,⟨Z1186,Z4738,Z1186,Z1186⟩,⟨Z1930,(R Z5476 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R Z6476 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4032 u112 112),Z7699,(R Z533 u15 15)⟩,⟨Z1362,Z4859,Z1362,Z1362⟩,⟨Z2136,Z5618,Z2136,Z2136⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3427,Z7089,(R u65 Z65 65)⟩,⟨(R u16 Z794 16),(R Z4351 u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1532 93),Z5022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2290 u112 112),(R (R Z5855 u112 112) u126 126),(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨Z268,Z3675,Z7490,Z268⟩,⟨Z1065,(R (R Z4548 u96 96) u126 126),Z1065,Z1065⟩,⟨Z1826,(R Z5156 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2518 113),Z6208,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3868,Z7588,(R (R Z404 u80 80) u88 88)⟩,⟨Z1209,Z4759,Z1209,Z1209⟩,⟨Z1969,(R Z5516 u112 112),Z1969,Z1969⟩,⟨(R u120 Z2764 120),Z6535,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4074,Z7739,(R u79 Z556 79)⟩,⟨Z1395,(R (R Z4897 u112 112) u127 127),Z1395,Z1395⟩,⟨Z2177,(R Z5657 u96 96),Z2177,Z2177⟩,⟨(R u124 Z3086 124),(R Z6819 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7206,(R u65 Z115 65)⟩,⟨Z883,(R Z4415 u126 126),Z883,Z883⟩,⟨Z1659,Z5089,Z1659,Z1659⟩,⟨(R u109 Z2323 109),Z5993,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z290,Z3719,(R Z7510 u88 88),Z290⟩,⟨Z1119,Z4600,Z1119,Z1119⟩,⟨Z1847,Z5418,Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6356 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3915,(R Z7634 u88 88),Z477⟩,⟨Z1307,Z4813,Z1307,Z1307⟩,⟨(R u39 Z1996 39),(R (R Z5541 u96 96) u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2869 120),Z6592,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z579,(R Z4115 u126 126),Z7825,Z579⟩,⟨Z1419,Z4954,Z1419,Z1419⟩,⟨Z2203,(R Z5696 u126 126),Z2203,Z2203⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6840,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z6950,(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4166,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1478 29),(R Z4980 u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2240,(R (R Z5741 u96 96) u126 126),Z2240,Z2240⟩⟩,⟨⟨Z180,Z3581,Z7254,Z180⟩,⟨(R Z985 u84 84),Z4479,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1756,Z5115,Z1756,Z1756⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6068,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3762,Z7537,(R Z349 u103 103)⟩,⟨Z1155,(R Z4691 u127 127),Z1155,Z1155⟩,⟨Z1868,(R Z5452 u126 126),Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z4011,(R Z7669 u88 88),Z502⟩,⟨Z1347,Z4842,Z1347,Z1347⟩,⟨(R u120 Z2075 120),(R Z5597 u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z35,Z3376,Z7016,Z35⟩,⟨(R u79 Z767 79),(R Z4326 u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1500,(R Z5002 u96 96),Z1500,Z1500⟩,⟨(R Z2267 u60 60),(R Z5802 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R Z7341 u88 88),(R u65 Z232 65)⟩,⟨(R u20 Z1003 20),(R Z4526 u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1813 u103 103),(R Z5138 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2506 113),Z6152,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3823,(R Z7571 u88 88),(R u16 Z371 16)⟩,⟨Z1193,Z4742,Z1193,Z1193⟩,⟨Z1941,(R Z5489 u112 112),Z1941,Z1941⟩,⟨(R u113 Z2719 113),(R Z6488 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4046 u127 127),Z7706,(R u79 Z539 79)⟩,⟨Z1370,Z4870,Z1370,Z1370⟩,⟨Z2151,(R Z5633 u112 112),Z2151,Z2151⟩,⟨(R u124 Z3029 124),Z6798,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z7096,(R u65 Z69 65)⟩,⟨(R u16 (R Z798 u15 15) 16),(R Z4378 u96 96),(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1554 29),(R Z5028 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2305 45),Z5922,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z275,Z3682,Z7494,Z275⟩,⟨(R u93 Z1082 93),Z4554,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,(R Z5163 u126 126),Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,Z7598,(R u1 Z414 1)⟩,⟨(R u20 Z1218 20),(R Z4766 u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨(R Z2785 u126 126),Z6544,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4080 u96 96),Z7754,(R u16 Z566 16)⟩,⟨Z1406,Z4908,Z1406,Z1406⟩,⟨Z2182,Z5666,Z2182,Z2182⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6823 u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R Z7215 u88 88),(R u65 Z125 65)⟩,⟨Z928,(R Z4427 u96 96),Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5093,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),Z6001,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z294,Z3726,Z7515,Z294⟩,⟨Z1128,(R Z4615 u126 126),Z1128,Z1128⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨Z2574,Z6367,Z2574,Z2574⟩⟩,⟨⟨Z481,Z3976,(R Z7638 u88 88),Z481⟩,⟨Z1316,Z4819,Z1316,Z1316⟩,⟨(R u39 Z2002 39),Z5552,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6608,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u16 Z583 16),Z4134,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u20 Z1427 20),Z4959,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2209,(R (R Z5707 u126 126) u127 127),Z2209,Z2209⟩,⟨(R Z3180 u64 64),Z6848,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R Z6973 u88 88),(R u65 Z22 65)⟩,⟨(R u16 Z682 16),(R Z4170 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1483 29),Z4985,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,(R (R (R Z5752 u96 96) u126 126) u127 127),Z2244,Z2244⟩⟩,⟨⟨Z189,Z3594,Z7280,Z189⟩,⟨(R u20 Z991 20),(R Z4494 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1762,Z5120,Z1762,Z1762⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6088,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3767,Z7543,(R u16 Z358 16)⟩,⟨Z1165,(R (R Z4706 u112 112) u127 127),Z1165,Z1165⟩,⟨(R u45 Z1880 45),(R (R Z5459 u96 96) u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2617 113),(R Z6452 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,Z4023,Z7688,Z506⟩,⟨Z1353,(R Z4848 u127 127),Z1353,Z1353⟩,⟨(R u45 Z2095 45),(R (R Z5603 u96 96) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2975 124),Z6735,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z7054,(R u1 Z40 1)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4334,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5007 u96 96) u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2272,(R (R Z5810 u112 112) u127 127),Z2272,Z2272⟩⟩,⟨⟨Z255,Z3644,Z7346,Z255⟩,⟨(R u20 Z1007 20),(R Z4531 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,(R (R Z5143 u96 96) u112 112),Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z380,Z3848,(R Z7575 u88 88),Z380⟩,⟨(R Z1198 u88 88),(R Z4749 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1947,(R (R Z5501 u112 112) u126 126),Z1947,Z1947⟩,⟨Z2742,Z6505,Z2742,Z2742⟩⟩,⟨⟨(R u79 Z544 79),Z4051,Z7716,(R u79 Z544 79)⟩,⟨Z1382,Z4883,Z1382,Z1382⟩,⟨Z2157,(R Z5641 u126 126),Z2157,Z2157⟩,⟨(R Z3051 u127 127),Z6807,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7139,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4387,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5041 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2313 109),Z5976,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z282,Z3704,(R Z7501 u88 88),Z282⟩,⟨Z1102,Z4568,Z1102,Z1102⟩,⟨Z1834,(R Z5176 u126 126),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6256,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7610,(R u65 Z446 65)⟩,⟨(R u29 Z1266 29),Z4801,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1980 39),(R Z5530 u126 126),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u39 Z2804 39),Z6560,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u16 Z570 16),Z4088,Z7770,(R u16 Z570 16)⟩,⟨Z1410,Z4912,Z1410,Z1410⟩,⟨Z2186,(R Z5675 u112 112),Z2186,Z2186⟩,⟨(R u124 Z3094 124),Z6829,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,Z7220,(R u65 Z129 65)⟩,⟨(R Z933 u84 84),Z4435,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5100 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),Z6016,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z298,Z3732,Z7523,Z298⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨Z1855,(R Z5432 u96 96),Z1855,Z1855⟩,⟨(R u49 Z2578 49),Z6384,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z486,Z3990,(R Z7643 u88 88),Z486⟩,⟨Z1323,(R Z4825 u127 127),Z1323,Z1323⟩,⟨(R u39 Z2032 39),(R Z5567 u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6624,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z595,Z4142,Z595,Z595⟩,⟨(R u124 Z1443 124),(R Z4965 u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2214,(R (R Z5712 u96 96) u112 112),Z2214,Z2214⟩,⟨Z3228,Z6854,Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3235 u64 64),Z6875,(R u1 Z5 1)⟩,⟨Z606,(R Z4147 u96 96),Z606,Z606⟩,⟨(R u29 Z1470 29),Z4970,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2224,(R (R Z5723 u96 96) u126 126),Z2224,Z2224⟩⟩,⟨⟨(R u20 Z160 20),Z3566,Z7239,(R u20 Z160 20)⟩,⟨Z953,(R Z4452 u112 112),Z953,Z953⟩,⟨Z1735,Z5105,Z1735,Z1735⟩,⟨(R u45 Z2339 45),Z6037,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u79 Z328 79),Z3739,Z7529,(R u79 Z328 79)⟩,⟨(R Z1145 u88 88),(R Z4671 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,(R Z5438 u112 112),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6408,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z495,Z3999,(R Z7652 u88 88),Z495⟩,⟨Z1332,Z4832,Z1332,Z1332⟩,⟨Z2041,(R (R Z5579 u112 112) u126 126),Z2041,Z2041⟩,⟨Z2942,Z6648,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,Z6992,(R u65 Z27 65)⟩,⟨Z715,(R Z4186 u127 127),Z715,Z715⟩,⟨(R u93 Z1489 93),Z4992,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,(R Z5774 u112 112),Z2253,Z2253⟩⟩,⟨⟨Z194,Z3615,Z7311,Z194⟩,⟨(R u20 Z996 20),(R Z4511 u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u39 Z1783 39),Z5128,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2493 49),Z6120,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3794,Z7554,(R u16 Z364 16)⟩,⟨Z1172,Z4733,Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z5467,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6468 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z511,Z4028,Z7694,Z511⟩,⟨Z1358,(R (R Z4854 u96 96) u112 112),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5611,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u126 126),Z6757,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,Z7086,(R u65 Z62 65)⟩,⟨(R u16 Z791 16),Z4347,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1509 29),Z5015,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2283,(R (R Z5845 u112 112) u126 126),Z2283,Z2283⟩⟩,⟨⟨Z264,Z3671,Z7377,Z264⟩,⟨Z1042,(R (R Z4536 u96 96) u112 112),Z1042,Z1042⟩,⟨Z1823,Z5151,Z1823,Z1823⟩,⟨(R u113 Z2515 113),Z6196,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3857,Z7581,(R Z401 u80 80)⟩,⟨Z1204,Z4756,Z1204,Z1204⟩,⟨Z1961,Z5512,Z1961,Z1961⟩,⟨(R Z2755 u56 56),Z6520,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u79 Z550 79),Z4067,Z7735,(R u79 Z550 79)⟩,⟨Z1388,(R Z4892 u126 126),Z1388,Z1388⟩,⟨Z2170,(R Z5653 u96 96),Z2170,Z2170⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6814,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R Z7203 u88 88),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4402 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1612 16),(R (R Z5050 u112 112) u127 127),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2319 109),Z5988,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z287,Z3715,(R Z7506 u88 88),Z287⟩,⟨Z1116,Z4595,Z1116,Z1116⟩,⟨Z1840,(R (R Z5185 u112 112) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2552 113),Z6284,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3885,Z7625,Z471⟩,⟨(R u93 Z1292 93),(R Z4808 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),(R Z5536 u96 96),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6580,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4102 u112 112),Z7810,(R u16 Z576 16)⟩,⟨(R u20 Z1415 20),(R Z4920 u127 127),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2197,(R Z5691 u126 126),Z2197,Z2197⟩,⟨(R u124 Z3102 124),Z6834,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,(R Z6920 u88 88),(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z4152,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1474 29),(R Z4977 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,(R (R Z5736 u96 96) u126 126),Z2237,Z2237⟩⟩,⟨⟨Z174,Z3574,Z7245,Z174⟩,⟨Z980,(R Z4472 u96 96),Z980,Z980⟩,⟨Z1752,(R Z5110 u112 112),Z1752,Z1752⟩,⟨(R (R Z2381 u112 112) u126 126),Z6057,(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3759,Z7534,(R u79 Z334 79)⟩,⟨Z1151,(R Z4676 u112 112),Z1151,Z1151⟩,⟨Z1865,Z5447,Z1865,Z1865⟩,⟨(R u113 Z2604 113),Z6421,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,(R Z4006 u96 96),(R Z7661 u88 88),Z499⟩,⟨Z1341,(R Z4838 u96 96),Z1341,Z1341⟩,⟨(R u120 Z2068 120),Z5589,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2956,Z6668,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7003,(R u65 Z31 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4315,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1495 93),(R Z4997 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2263 u60 60),(R Z5797 u112 112),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R Z7320 u88 88),(R u65 Z221 65)⟩,⟨(R u20 Z1000 20),(R Z4518 u96 96),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1801,(R Z5133 u112 112),Z1801,Z1801⟩,⟨(R u49 Z2497 49),Z6136,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3810,(R Z7568 u88 88),(R u16 Z368 16)⟩,⟨Z1187,Z4739,Z1187,Z1187⟩,⟨Z1936,(R Z5479 u126 126),Z1936,Z1936⟩,⟨(R u49 Z2687 49),(R Z6480 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4042 u126 126),Z7702,(R Z534 u15 15)⟩,⟨Z1364,Z4862,Z1364,Z1364⟩,⟨Z2138,(R Z5620 u112 112),Z2138,Z2138⟩,⟨(R Z3021 u60 60),(R Z6794 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3430,Z7091,(R u65 Z66 65)⟩,⟨(R u16 Z795 16),(R Z4352 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1534 93),Z5023,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2297 45),(R (R Z5856 u112 112) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z269,Z3677,Z7491,Z269⟩,⟨(R u93 Z1070 93),(R (R Z4550 u96 96) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z5158,Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3873,Z7590,(R (R Z405 u80 80) u88 88)⟩,⟨(R u20 Z1212 20),Z4761,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1971,(R Z5519 u126 126),Z1971,Z1971⟩,⟨(R u120 Z2772 120),Z6536,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 Z557 79),Z4075,Z7741,(R u79 Z557 79)⟩,⟨Z1396,(R (R Z4903 u126 126) u127 127),Z1396,Z1396⟩,⟨Z2178,(R (R Z5658 u96 96) u112 112),Z2178,Z2178⟩,⟨(R u124 Z3087 124),(R Z6820 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,Z7207,(R u65 Z116 65)⟩,⟨(R u20 Z894 20),(R Z4419 u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2325 109),Z5996,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z291,Z3721,Z7512,Z291⟩,⟨Z1120,(R Z4602 u112 112),Z1120,Z1120⟩,⟨Z1848,Z5419,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6360,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3973,(R Z7635 u88 88),Z478⟩,⟨Z1309,Z4814,Z1309,Z1309⟩,⟨(R u39 Z1998 39),Z5542,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6596,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z580,(R Z4116 u126 126),Z7835,Z580⟩,⟨(R u20 Z1421 20),(R Z4955 u96 96),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2204,(R Z5697 u127 127),Z2204,Z2204⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6841,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3324,Z6951,(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4167,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1479 29),Z4981,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2241,(R (R Z5742 u96 96) u127 127),Z2241,Z2241⟩⟩,⟨⟨Z182,Z3585,Z7259,Z182⟩,⟨(R Z986 u84 84),Z4480,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1759,(R Z5116 u96 96),Z1759,Z1759⟩,⟨(R u45 Z2385 45),Z6072,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z353,Z3763,Z7539,Z353⟩,⟨Z1160,(R Z4692 u127 127),Z1160,Z1160⟩,⟨Z1869,(R Z5455 u96 96),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z4012,(R Z7675 u88 88),Z503⟩,⟨Z1348,Z4843,Z1348,Z1348⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5599 u96 96),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2966,Z6718,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7017,(R u1 Z36 1)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4327 u96 96),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1501 29),(R Z5003 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2268 u60 60),(R Z5805 u126 126),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7343,(R u65 Z233 65)⟩,⟨(R u20 Z1004 20),(R Z4527 u96 96),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1814 u103 103),(R Z5139 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3830,(R Z7572 u88 88),Z372⟩,⟨(R Z1195 u88 88),Z4744,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1943,(R Z5493 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6496,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z541,(R Z4047 u127 127),Z7712,Z541⟩,⟨Z1376,(R Z4871 u112 112),Z1376,Z1376⟩,⟨Z2152,(R Z5636 u126 126),Z2152,Z2152⟩,⟨(R u124 Z3033 124),Z6799,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R Z7111 u88 88),(R u65 Z70 65)⟩,⟨(R u16 (R Z799 u15 15) 16),(R Z4379 u96 96),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1555 29),Z5036,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2306 45),Z5960,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z276,Z3684,Z7495,Z276⟩,⟨(R u93 Z1083 93),Z4556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R Z5164 u127 127),Z1831,Z1831⟩,⟨(R u49 Z2524 49),Z6244,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3877,Z7603,(R u1 Z415 1)⟩,⟨(R Z1225 u56 56),(R Z4767 u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨Z2787,Z6548,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4083,Z7761,Z567⟩,⟨Z1407,Z4909,Z1407,Z1407⟩,⟨Z2183,(R Z5667 u112 112),Z2183,Z2183⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6824 u88 88),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,Z7216,(R u65 Z126 65)⟩,⟨(R Z930 u84 84),(R Z4428 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5095,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),Z6004,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z295,Z3727,Z7516,Z295⟩,⟨Z1131,(R Z4616 u126 126),Z1131,Z1131⟩,⟨Z1852,Z5425,Z1852,Z1852⟩,⟨Z2575,Z6368,Z2575,Z2575⟩⟩,⟨⟨Z482,Z3978,(R Z7639 u88 88),Z482⟩,⟨Z1317,Z4820,Z1317,Z1317⟩,⟨(R u39 Z2003 39),Z5553,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2878 120),Z6612,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4135,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u20 Z1430 20),Z4960,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2210,(R Z5708 u96 96),Z2210,Z2210⟩,⟨(R Z3181 u64 64),Z6849,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z6974 u88 88),(R u65 Z23 65)⟩,⟨Z688,(R Z4171 u112 112),Z688,Z688⟩,⟨(R u93 Z1484 93),(R Z4986 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,Z5754,Z2246,Z2246⟩⟩,⟨⟨(R Z190 u84 84),Z3595,Z7284,(R Z190 u84 84)⟩,⟨(R u20 Z992 20),(R Z4495 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1763,Z5121,Z1763,Z1763⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6108,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z360,Z3769,Z7544,Z360⟩,⟨Z1167,(R (R Z4707 u112 112) u127 127),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5462 u96 96) u126 126),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2628,(R Z6456 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z507,Z4024,Z7689,Z507⟩,⟨Z1354,(R Z4849 u96 96),Z1354,Z1354⟩,⟨(R u45 Z2096 45),(R (R Z5606 u96 96) u126 126),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2976 124),Z6739,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,Z7082,(R u1 Z41 1)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4335,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1505 29),(R (R Z5010 u96 96) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2276 124),(R (R Z5816 u126 126) u127 127),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z256,Z3645,Z7353,Z256⟩,⟨(R u20 Z1008 20),(R Z4532 u96 96),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,(R (R Z5146 u96 96) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2511 113),(R Z6185 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z383,Z3850,(R Z7576 u88 88),Z383⟩,⟨(R Z1199 u88 88),(R Z4750 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1948,(R (R Z5502 u112 112) u127 127),Z1948,Z1948⟩,⟨Z2743,Z6508,Z2743,Z2743⟩⟩,⟨⟨(R u79 Z545 79),Z4052,Z7725,(R u79 Z545 79)⟩,⟨Z1383,(R Z4884 u112 112),Z1383,Z1383⟩,⟨Z2158,(R Z5642 u127 127),Z2158,Z2158⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6808,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3471,Z7140,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4395,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5042 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z283,Z3707,(R Z7502 u88 88),Z283⟩,⟨Z1107,(R Z4571 u112 112),Z1107,Z1107⟩,⟨Z1835,(R Z5177 u127 127),Z1835,Z1835⟩,⟨(R u49 Z2530 49),Z6264,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3881,Z7612,(R Z455 u77 77)⟩,⟨(R u29 Z1267 29),(R Z4802 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1981 39),(R Z5531 u127 127),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2805,Z6564,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z571 16),Z4095,Z7776,(R u16 Z571 16)⟩,⟨Z1411,Z4914,Z1411,Z1411⟩,⟨Z2187,(R Z5678 u126 126),Z2187,Z2187⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6830,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R Z7227 u88 88),(R u65 Z130 65)⟩,⟨Z934,Z4442,Z934,Z934⟩,⟨Z1712,(R Z5101 u127 127),Z1712,Z1712⟩,⟨(R u45 Z2335 45),Z6020,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z299,Z3733,Z7524,Z299⟩,⟨Z1141,Z4652,Z1141,Z1141⟩,⟨Z1856,Z5433,Z1856,Z1856⟩,⟨(R u49 Z2579 49),Z6392,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z3991,(R Z7644 u88 88),Z488⟩,⟨Z1327,Z4826,Z1327,Z1327⟩,⟨(R u39 Z2034 39),(R Z5571 u127 127),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2895 49),Z6629,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z599,Z4143,Z599,Z599⟩,⟨(R u124 Z1449 124),Z4966,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2215,(R (R Z5716 u96 96) u127 127),Z2215,Z2215⟩,⟨Z3229,Z6856,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3237,Z6876,(R u1 Z6 1)⟩,⟨Z607,(R Z4148 u96 96),Z607,Z607⟩,⟨(R u29 Z1471 29),Z4972,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,(R (R Z5724 u96 96) u127 127),Z2232,Z2232⟩⟩,⟨⟨(R u20 Z161 20),Z3569,Z7241,(R u20 Z161 20)⟩,⟨Z954,(R Z4467 u127 127),Z954,Z954⟩,⟨Z1736,Z5106,Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z6048,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z329,Z3741,Z7531,Z329⟩,⟨Z1146,(R Z4672 u127 127),Z1146,Z1146⟩,⟨Z1862,(R Z5441 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z6412,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z4000,(R Z7653 u88 88),Z496⟩,⟨Z1333,(R Z4833 u112 112),Z1333,Z1333⟩,⟨Z2043,(R (R Z5580 u112 112) u127 127),Z2043,Z2043⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z6993,(R u65 Z28 65)⟩,⟨Z717,(R Z4187 u127 127),Z717,Z717⟩,⟨(R u93 Z1490 93),Z4993,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,(R (R Z5781 u112 112) u126 126),Z2255,Z2255⟩⟩,⟨⟨(R u1 Z195 1),Z3618,Z7312,(R u1 Z195 1)⟩,⟨(R u20 Z997 20),(R Z4514 u96 96),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R u49 Z2494 49),(R Z6124 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z365,Z3795,Z7559,Z365⟩,⟨Z1173,Z4736,Z1173,Z1173⟩,⟨Z1924,(R Z5468 u112 112),Z1924,Z1924⟩,⟨(R u124 Z2668 124),(R Z6472 u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z512,(R Z4030 u112 112),Z7697,Z512⟩,⟨Z1359,(R (R Z4857 u96 96) u126 126),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R Z5612 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6768,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,Z7087,(R u65 Z63 65)⟩,⟨(R u16 Z792 16),Z4348,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1510 29),(R Z5016 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u124 Z2284 124),(R (R Z5846 u112 112) u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z265,Z3672,Z7390,Z265⟩,⟨(R u29 Z1044 29),(R (R Z4546 u96 96) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z5152 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2516 113),Z6200,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3861,Z7582,(R Z402 u88 88)⟩,⟨(R u20 Z1206 20),(R Z4757 u96 96),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1962,Z5514,Z1962,Z1962⟩,⟨(R Z2756 u56 56),Z6524,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u79 Z551 79),Z4068,Z7736,(R u79 Z551 79)⟩,⟨Z1392,(R Z4893 u127 127),Z1392,Z1392⟩,⟨Z2171,(R Z5654 u96 96),Z2171,Z2171⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6815,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z7204,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4403 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1623 16),(R (R Z5056 u126 126) u127 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2320 109),Z5989,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z288,Z3716,(R Z7508 u88 88),Z288⟩,⟨Z1117,Z4596,Z1117,Z1117⟩,⟨Z1845,(R (R Z5186 u112 112) u127 127),Z1845,Z1845⟩,⟨(R u113 Z2553 113),Z6288,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3886,Z7628,Z472⟩,⟨(R u93 Z1293 93),(R Z4811 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),(R (R Z5537 u96 96) u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2867 120),Z6584,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4103 u112 112),Z7818,(R u16 Z577 16)⟩,⟨Z1416,Z4952,Z1416,Z1416⟩,⟨Z2198,(R Z5692 u127 127),Z2198,Z2198⟩,⟨Z3105,Z6836,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z6921,(R u1 Z12 1)⟩,⟨(R Z614 u80 80),Z4162,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),(R Z4978 u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,(R (R Z5737 u96 96) u127 127),Z2238,Z2238⟩⟩,⟨⟨Z176,Z3575,Z7248,Z176⟩,⟨(R Z983 u84 84),Z4474,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1753,(R Z5113 u126 126),Z1753,Z1753⟩,⟨Z2382,Z6059,Z2382,Z2382⟩⟩,⟨⟨(R u79 Z340 79),Z3760,Z7535,(R u79 Z340 79)⟩,⟨Z1152,(R Z4686 u126 126),Z1152,Z1152⟩,⟨Z1866,Z5448,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z6424,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,(R Z4007 u96 96),(R Z7667 u88 88),Z500⟩,⟨Z1344,Z4839,Z1344,Z1344⟩,⟨Z2069,(R Z5593 u112 112),Z2069,Z2069⟩,⟨Z2963,Z6676,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z7007,(R u65 Z32 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4318,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5000 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2265 u60 60),(R Z5800 u126 126),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7321,(R u65 Z226 65)⟩,⟨(R u20 Z1001 20),(R Z4519 u96 96),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1811,(R Z5136 u126 126),Z1811,Z1811⟩,⟨(R u49 Z2499 49),Z6140,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z369,Z3811,(R Z7569 u88 88),Z369⟩,⟨Z1190,(R Z4740 u96 96),Z1190,Z1190⟩,⟨Z1937,(R Z5480 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R Z6481 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z536,(R Z4043 u126 126),Z7703,Z536⟩,⟨Z1368,(R Z4863 u112 112),Z1368,Z1368⟩,⟨Z2144,(R Z5623 u126 126),Z2144,Z2144⟩,⟨(R Z3023 u60 60),Z6795,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,Z7092,(R u65 Z67 65)⟩,⟨(R u16 Z796 16),(R Z4367 u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5024 u112 112),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u45 Z2299 45),(R (R Z5862 u126 126) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z270,Z3679,Z7492,Z270⟩,⟨(R u93 Z1076 93),(R (R Z4551 u96 96) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5159,Z1828,Z1828⟩,⟨(R u113 Z2521 113),Z6220,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z406,Z3874,Z7591,Z406⟩,⟨(R u20 Z1213 20),Z4762,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1972,(R Z5520 u127 127),Z1972,Z1972⟩,⟨(R u120 Z2773 120),Z6540,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z562,(R Z4078 u96 96),Z7742,Z562⟩,⟨Z1400,Z4906,Z1400,Z1400⟩,⟨Z2179,(R (R Z5661 u96 96) u126 126),Z2179,Z2179⟩,⟨(R u124 Z3088 124),(R Z6821 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,Z7209,(R u65 Z117 65)⟩,⟨Z926,Z4422,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5091 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5997,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z292,Z3722,Z7513,Z292⟩,⟨Z1121,(R Z4603 u112 112),Z1121,Z1121⟩,⟨Z1849,(R Z5420 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6364,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z479,Z3974,(R Z7636 u88 88),Z479⟩,⟨Z1310,(R Z4815 u96 96),Z1310,Z1310⟩,⟨(R u39 Z1999 39),Z5544,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2872 120),Z6604,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z581,(R Z4119 u127 127),Z7844,Z581⟩,⟨(R u20 Z1424 20),Z4956,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2205,(R (R Z5700 u112 112) u126 126),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6842,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6952,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4168,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1480 29),Z4982,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2242,(R (R (R Z5745 u96 96) u112 112) u126 126),Z2242,Z2242⟩⟩,⟨⟨Z185,Z3589,Z7262,Z185⟩,⟨Z988,Z4487,Z988,Z988⟩,⟨Z1760,Z5117,Z1760,Z1760⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6080,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3764,Z7540,(R u16 Z355 16)⟩,⟨Z1161,(R (R Z4703 u112 112) u126 126),Z1161,Z1161⟩,⟨Z1870,(R Z5457 u96 96),Z1870,Z1870⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z4015,(R Z7676 u88 88),Z504⟩,⟨Z1349,(R Z4844 u112 112),Z1349,Z1349⟩,⟨Z2083,(R Z5601 u96 96),Z2083,Z2083⟩,⟨(R Z2967 u60 60),Z6722,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7029,(R u1 Z37 1)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4328 u96 96),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5005 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2270,(R Z5806 u127 127),Z2270,Z2270⟩⟩,⟨⟨(R Z244 u77 77),Z3641,Z7344,(R Z244 u77 77)⟩,⟨(R u20 Z1005 20),(R Z4528 u96 96),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,(R Z5141 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z6164,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3842,(R Z7573 u88 88),(R u16 Z373 16)⟩,⟨(R Z1196 u88 88),Z4745,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1945,(R Z5494 u112 112),Z1945,Z1945⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z542,(R Z4048 u127 127),Z7714,Z542⟩,⟨Z1380,(R Z4874 u126 126),Z1380,Z1380⟩,⟨Z2154,(R Z5637 u127 127),Z2154,Z2154⟩,⟨(R u124 Z3034 124),Z6803,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7128,(R u65 Z71 65)⟩,⟨(R u16 Z803 16),(R Z4380 u96 96),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1557 29),(R Z5037 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2310 45),Z5964,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z277,Z3688,Z7497,Z277⟩,⟨Z1091,Z4563,Z1091,Z1091⟩,⟨Z1832,Z5172,Z1832,Z1832⟩,⟨(R u49 Z2525 49),(R Z6248 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7605,(R u65 Z434 65)⟩,⟨Z1254,Z4799,Z1254,Z1254⟩,⟨Z1976,Z5526,Z1976,Z1976⟩,⟨(R u39 Z2801 39),Z6552,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z568,Z4084,Z7766,Z568⟩,⟨Z1408,(R Z4910 u96 96),Z1408,Z1408⟩,⟨Z2184,Z5673,Z2184,Z2184⟩,⟨(R u124 Z3092 124),(R Z6826 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,Z7218,(R u65 Z127 65)⟩,⟨(R Z931 u84 84),Z4430,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5096,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2332 45),Z6008,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z296,Z3729,Z7517,Z296⟩,⟨Z1138,(R Z4619 u127 127),Z1138,Z1138⟩,⟨Z1853,(R Z5426 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z6376,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z483,Z3979,(R Z7640 u88 88),Z483⟩,⟨Z1321,(R Z4821 u112 112),Z1321,Z1321⟩,⟨Z2030,(R Z5554 u112 112),Z2030,Z2030⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6616,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z593,Z4136,Z593,Z593⟩,⟨(R Z1436 u60 60),(R Z4961 u112 112),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2211,(R Z5710 u96 96),Z2211,Z2211⟩,⟨(R Z3182 u64 64),Z6850,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R Z6975 u88 88),(R u65 Z24 65)⟩,⟨Z689,(R Z4172 u112 112),Z689,Z689⟩,⟨(R u93 Z1485 93),(R Z4989 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,(R Z5756 u112 112),Z2247,Z2247⟩⟩,⟨⟨(R Z191 u84 84),Z3596,Z7285,(R Z191 u84 84)⟩,⟨(R u20 Z993 20),(R Z4496 u112 112),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,(R Z5122 u112 112),Z1765,Z1765⟩,⟨(R u16 Z2453 16),Z6113,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u16 Z361 16),Z3773,Z7546,(R u16 Z361 16)⟩,⟨Z1169,(R (R Z4708 u112 112) u127 127),Z1169,Z1169⟩,⟨(R u109 Z1905 109),(R (R Z5463 u96 96) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6460 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z508,Z4025,Z7690,Z508⟩,⟨Z1355,(R Z4850 u96 96),Z1355,Z1355⟩,⟨Z2107,(R (R Z5607 u96 96) u127 127),Z2107,Z2107⟩,⟨(R u124 Z2986 124),Z6748,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R Z7083 u88 88),(R u1 Z42 1)⟩,⟨(R u16 Z788 16),Z4336,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1506 29),(R (R Z5011 u96 96) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2277,(R Z5838 u112 112),Z2277,Z2277⟩⟩,⟨⟨Z261,Z3647,Z7356,Z261⟩,⟨(R u20 Z1009 20),(R (R Z4533 u96 96) u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,(R (R Z5147 u96 96) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2512 113),(R Z6187 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z386,Z3854,Z7578,Z386⟩,⟨Z1200,Z4753,Z1200,Z1200⟩,⟨Z1949,(R (R Z5508 u126 126) u127 127),Z1949,Z1949⟩,⟨Z2744,Z6512,Z2744,Z2744⟩⟩,⟨⟨Z546,Z4062,Z7730,Z546⟩,⟨Z1384,(R Z4887 u126 126),Z1384,Z1384⟩,⟨Z2159,(R (R Z5645 u112 112) u126 126),Z2159,Z2159⟩,⟨(R u124 Z3080 124),Z6810,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,Z7152,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4399,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5045 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2315 109),(R Z5981 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z284,Z3708,(R Z7503 u88 88),Z284⟩,⟨Z1108,(R Z4572 u112 112),Z1108,Z1108⟩,⟨Z1836,(R Z5178 u112 112),Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6268,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3882,Z7616,Z459⟩,⟨(R u93 Z1281 93),Z4803,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),(R Z5532 u96 96),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),Z6572,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z572 16),Z4099,Z7789,(R u16 Z572 16)⟩,⟨Z1412,Z4915,Z1412,Z1412⟩,⟨Z2188,(R Z5679 u127 127),Z2188,Z2188⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6831,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3547,(R Z7232 u88 88),Z141⟩,⟨Z936,Z4447,Z936,Z936⟩,⟨Z1723,Z5102,Z1723,Z1723⟩,⟨(R u45 Z2336 45),Z6024,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3735,Z7525,Z300⟩,⟨(R Z1142 u88 88),(R Z4655 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,Z5434,Z1857,Z1857⟩,⟨(R u49 Z2587 49),Z6396,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z489,Z3994,(R Z7645 u88 88),Z489⟩,⟨Z1328,(R Z4827 u96 96),Z1328,Z1328⟩,⟨(R u39 Z2035 39),(R Z5572 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2902 49),Z6632,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z600,Z4144,Z600,Z600⟩,⟨(R u124 Z1455 124),Z4967,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2217,(R Z5718 u96 96),Z2217,Z2217⟩,⟨(R Z3232 u64 64),Z6857,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39113 ok39113)
