import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s32299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 7583834161) (lf 9298167906335885885470) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 138551887888456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1130538762775740532) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049477) (lf 878307491996762156) (lf 95118293049477) (lf 95118293049477)) (node (lf 1405189058732695606) (lf 1135023665605214292) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056395) (lf 138002668584968) (lf 2056395) (lf 2056395)) (node (lf 65428660084791) (lf 1099008059235991560) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 999903581552459918) (lf 1080976068271767619) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 90170355646484) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7674728318260832927758) (lf 3293443) (lf 3293443))) (node (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9298276004821570879540) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 1044931880975925296) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309881) (lf 882802288551723056) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 810743601713020974) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 136353133035596) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507057856721) (lf 936826793187459080) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25840603750411) (lf 1008901984982138926) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466539) (lf 8855220876281263800364) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 738675560435449868) (lf 16980386013) (lf 16980386013)) (node (lf 8121147509) (lf 9002749775282748817420) (lf 8121147509) (lf 8121147509))) (node (node (lf 29140078338053) (lf 15033172003) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 9150503890549486485550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 138005084798996) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 1098992666072973332) (lf 3195157) (lf 3195157))) (node (node (lf 90673421238059478307651620) (lf 8265096193911231774748) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 9298122883533751631926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 138004547862584) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 936857579513495608) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 12080971828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843415) (lf 136353804124246) (lf 1843415) (lf 1843415)) (node (lf 16577880243) (lf 936839987327189000) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023082331209736) (lf 864791188510081078) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 8389107757) (lf 105564659515436) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1044920335097200652) (lf 1843297) (lf 1843297)) (node (lf 1007731) (lf 7674737324360576057356) (lf 1007731) (lf 1007731))) (node (node (lf 8412526040113757855906) (lf 16913031292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 136351119769646) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130500274499485732) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1044943972181000214) (lf 3440927) (lf 3440927))) (node (node (lf 8707709976289488437388) (lf 7895981169550786134046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040681615) (lf 8265060184905422045248) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590605) (lf 1130517868967493702) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359067) (lf 9076843027138708570180) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 107214062026798) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 12886278208) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 10402037768) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 1098986069003108360) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286299) (lf 1116998268757762112) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 9150593961442522431532) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130500273023090702) (lf 1892581) (lf 1892581)) (node (lf 8389599297) (lf 1071934784021905422) (lf 8389599297) (lf 8389599297))) (node (node (lf 127004935774343) (lf 7527046286976412385308) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012103) (lf 9150485879449511854132) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044872) (lf 1130517866820010022) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440941) (lf 7674737337554715590692) (lf 3440941) (lf 3440941))) (node (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 131954281152576) (lf 7583965257) (lf 7583965257)) (node (lf 16175194343) (lf 1107999867945271376) (lf 16175194343) (lf 16175194343)) (node (lf 3228009) (lf 9076897076931306881104) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548871) (lf 3162487) (lf 548871) (lf 548871)) (node (lf 132503030849709) (lf 9298275992726942973982) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544200348022960848916) (lf 116561923440716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7584194609) (lf 792710503452475400) (lf 7584194609) (lf 7584194609))) (node (node (lf 774704907278172292) (lf 1008900885470511148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 516139) (lf 1117015864165466208) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 138004547862536) (lf 6510321749) (lf 6510321749)) (node (lf 13798705064517816729654) (lf 7674485122781442850828) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 1843359) (lf 13691543628) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 96765278027796) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 9076734911060837531662) (lf 3482023) (lf 3482023))) (node (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 8855301946572114755638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052578913616040) (lf 1071953478740197424) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3473723) (lf 8560172052492199690288) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308936883) (lf 918829992770109486) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672278) (lf 9150593983432754987092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367919587536) (lf 114354578161672) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 7084360466799689891884) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 792710508485935116) (lf 16980353229) (lf 16980353229)) (node (lf 8121147449) (lf 7231916387398939181068) (lf 8121147449) (lf 8121147449))) (node (node (lf 10773348923200854310916) (lf 1117024657037197379) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 8855392014166615818286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 138000520839190) (lf 7449944167) (lf 7449944167)) (node (lf 3162391) (lf 936838887815544854) (lf 3162391) (lf 3162391))) (node (node (lf 97318390292645) (lf 8855401011470265925660) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 123157516910646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623227781164) (lf 891820488761327684) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293511) (lf 1098992666072973368) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 774708756708950046) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573477) (lf 954863187835650102) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711950549) (lf 131956428636256) (lf 16711950549) (lf 16711950549)) (node (lf 68727597867093) (lf 891809487940616200) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465171) (lf 1080971125167358006) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559197) (lf 109962706092076) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 1130533258238197772) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 9002947933666353479692) (lf 2056427) (lf 2056427))) (node (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 7896026217641687826484) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1044949469739221014) (lf 3178789) (lf 3178789))) (node (node (lf 61026184060943) (lf 95668115193886) (lf 61026184060943) (lf 61026184060943)) (node (lf 999913480043151502) (lf 8265096213702441074752) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298240007368016167084) (lf 1130533262130511942) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 112163273637964) (lf 13624254603) (lf 13624254603)) (node (lf 104465887019174) (lf 1080973873006903368) (lf 104465887019174) (lf 104465887019174)) (node (lf 104576584825608356753915930) (lf 90170355646472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641074869) (lf 1062958370958917640) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 891797947900542990) (lf 1876131) (lf 1876131)) (node (lf 8121098337) (lf 7674584203072756809742) (lf 8121098337) (lf 8121098337))) (node (node (lf 8486285992611741450374) (lf 9297933718055750565916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9150503893848021368884) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 1071947981182058534) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 8781587017975575740452) (lf 3408175) (lf 3408175))) (node (node (lf 8781442908838841073806) (lf 9150485867354883948574) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 8855355999663247949896) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 1071984265065775208) (lf 16040911023) (lf 16040911023)) (node (lf 3178861) (lf 9076870070726705397868) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 1138821) (lf 1138821)) (node (lf 106114751766697) (lf 810742502201393196) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916741) (lf 117661435084876) (lf 14295916741) (lf 14295916741)) (node (lf 62129454063665) (lf 936825693675814920) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980775231620) (lf 1135014320024813612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548467) (lf 1135039058768003184) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 138005084798984) (lf 6241820749) (lf 6241820749)) (node (lf 136905775308983) (lf 1071933684510261260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 123158188507292) (lf 1080980466318344259) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412161093) (lf 105564793733166) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 138001997414420) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 936838887815544852) (lf 3260681) (lf 3260681))) (node (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9298059833138968330294) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1107982275759226928) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 9002902917461288992816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 92369916755996) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 11678318638) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 131955623329876) (lf 16577650887) (lf 16577650887)) (node (lf 1085498367650955440) (lf 107756703105032) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288457225) (lf 918833285130903604) (lf 3288457225) (lf 3288457225)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 76974068793356) (lf 1826911) (lf 1826911)) (node (lf 66528306077753) (lf 8781442889593360089100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95119098552453) (lf 16107044931) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 114359611818006) (lf 7986864231) (lf 7986864231)) (node (lf 3375389) (lf 891809487940616214) (lf 3375389) (lf 3375389))) (node (node (lf 130304007577765) (lf 9150666010240467468316) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966988999) (lf 138550679928886) (lf 14966988999) (lf 14966988999)) (node (lf 139104127639757) (lf 1044942876092203076) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 8707755023276515573828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1543626759) (lf 1080971123556745246) (lf 1543626759) (lf 1543626759)) (node (lf 134152566751396) (lf 12215189558) (lf 134152566751396) (lf 134152566751396)) (node (lf 2040021) (lf 9298276037806919712880) (lf 2040021) (lf 2040021)) (node (lf 68727329169461) (lf 107756703383560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182836931262867980292) (lf 900825483422752832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16980091061) (lf 9150503889449974857772) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1130537656284774412) (lf 876645) (lf 876645)) (node (lf 139104664527069) (lf 747675606019391502) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10847144912193109418018) (lf 864783497901375516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 7822284277342989189172) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 792724804284579878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1107999865461932054) (lf 3326245) (lf 3326245))) (node (node (lf 91277957880799342247591950) (lf 9150395795362336374814) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770662473870) (lf 116561118134336) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007367613317292) (lf 1130538759688732742) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3514795) (lf 9076843028238220197958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957888523) (lf 131952670957680) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252682399910) (lf 954875282463555660) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056413) (lf 138000520839176) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 1044949469739221000) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663780156267462668) (lf 13422362659) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1044920335231418382) (lf 1892515) (lf 1892515)) (node (lf 1729450434685173856) (lf 792711603501269006) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 128104447402149) (lf 8264925057125391384604) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 116560312827956) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 96767425577008) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211569) (lf 9076861023945032040484) (lf 3211569) (lf 3211569))) (node (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 8265096218100487585864) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211053) (lf 1130538761970434152) (lf 7584211053) (lf 7584211053)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 864788446912544936) (lf 1008900885806055468) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 9150666036628746534988) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 1107962482066030600) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3154239499) (lf 864786790463569966) (lf 3154239499) (lf 3154239499)) (node (lf 1564851) (lf 16912810108) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 85221546557452) (lf 6241755165) (lf 6241755165)) (node (lf 9150697582724241866934) (lf 882782497342144524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 14228676692) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 138004279394324) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 936857579513495572) (lf 3408145) (lf 3408145))) (node (node (lf 59926672416805) (lf 8265060165114212745244) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 8265096208204882935862) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 114359611818040) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 9076861030542101807152) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 918841536836894748) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412517) (lf 1008905283852566580) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150857) (lf 8855446079352376918102) (lf 14430150857) (lf 14430150857)) (node (lf 16577896691) (lf 936838887815544840) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435924489) (lf 1116991671687995444) (lf 5435924489) (lf 5435924489)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 891797947766325260) (lf 1843423) (lf 1843423)) (node (lf 16712130793) (lf 891789696731381772) (lf 16712130793) (lf 16712130793))) (node (node (lf 125905424130181) (lf 16643981379) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 9298167915131978907694) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 138004682096662) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 891820483057057814) (lf 3490077) (lf 3490077))) (node (node (lf 8707709976289488486564) (lf 900812295054622750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 9150485886046581620800) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 1130534361507938372) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473749) (lf 8707800059272789360708) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796967) (lf 963875884648546368) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040009) (lf 85221546491912) (lf 2040009) (lf 2040009)) (node (lf 139104933028083) (lf 891820483057057800) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256632915856606773254) (lf 1008911880586788928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 738675560569667598) (lf 942183) (lf 942183)) (node (lf 1139548160517701820) (lf 891790796242731022) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100617059377319) (lf 1080956280015552540) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 105565196386356) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 1130511269750145062) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 7674638258362913259556) (lf 3309863) (lf 3309863))) (node (node (lf 97318524477583) (lf 8264961087021922041886) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 1648379043718709294) (lf 1130533262801600592) (lf 1648379043718709294) (lf 1648379043718709294)) (node (lf 3309923) (lf 9076843033735778336848) (lf 3309923) (lf 3309923)))) (node (node (node (lf 5167751181) (lf 1597608) (lf 5167751181) (lf 5167751181)) (node (lf 66524816023607) (lf 13691584588) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 138001863180296) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 1062977062656868360) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551816850382935736334) (lf 1008918477656555596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 7896026214343152943150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1071941932995690510) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 936826793187803150) (lf 3187075) (lf 3187075))) (node (node (lf 1044931881915957412) (lf 95667980976156) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928551710733) (lf 9298167918430513791028) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 891809493645049904) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 9002947947960004640806) (lf 3424567) (lf 3424567))) (node (node (lf 4362477615) (lf 116558836432926) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 123158724870216) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 1130537662727225452) (lf 62129856913489) (lf 62129856913489)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 11216124835161333678124) (lf 123155906297886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 639588113840177160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479093893) (lf 900827139401121836) (lf 112710479093893) (lf 112710479093893)) (node (lf 1405189058732695604) (lf 14228455508) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1663131) (lf 127553751547912) (lf 1663131) (lf 1663131)) (node (lf 13798705064518622167094) (lf 1108015258624950280) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 1302685) (lf 1080976073842098252) (lf 1302685) (lf 1302685)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 91269867290644) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8707745986390446866446) (lf 3318163) (lf 3318163))) (node (node (lf 3154485291) (lf 8264961085922410414108) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 136351522422836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855486620552901755048) (lf 1130531061630828592) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326265) (lf 936845484885475376) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 819750800967778350) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 138552156323916) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 1062927584632881160) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222795) (lf 1080971124630487086) (lf 11745222795) (lf 11745222795)) (node (lf 1466523) (lf 9150368781461153497132) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 747682759690207244) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 6494001588452941152268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 55528894341157) (lf 15033720928) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 9298077843139431333934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 138005219033108) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 1062977062656868372) (lf 3277077) (lf 3277077))) (node (node (lf 90673421184014633310388236) (lf 8855392004271011168284) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 117659958689846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 138004682096696) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162439) (lf 1044943972181000248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 864791195288076342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 138552827412566) (lf 16711868617) (lf 16711868617)) (node (lf 9224480056519836713138) (lf 1062940778772611080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 878307492667850806) (lf 1204243) (lf 1204243)) (node (lf 8389107741) (lf 7527172396562072010796) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 1044912087619141644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1007723) (lf 8560181039900245147660) (lf 1007723) (lf 1007723))) (node (node (lf 8412490009117514285188) (lf 6346391615862070296604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 138550143057966) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 882795697320525860) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 1062958370958917654) (lf 3473695) (lf 3473695))) (node (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 8855355995265201438784) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590573) (lf 1044943975603830854) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391835) (lf 9076861041537218084932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899020807) (lf 107215269986368) (lf 4899020807) (lf 4899020807)) (node (lf 65424633159703) (lf 918844286421270600) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 16844488712) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 1107993268392067080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 1135012667535679552) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 137998239203342) (lf 1925349) (lf 1925349)) (node (lf 8389533793) (lf 1098956382188781582) (lf 8389533793) (lf 8389533793))) (node (node (lf 100617059360903) (lf 7895981168451274506268) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399365) (lf 109963242962996) (lf 14027399365) (lf 14027399365)) (node (lf 13282196226605860028488) (lf 1130531060959739942) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457325) (lf 8560181053094384680996) (lf 3457325) (lf 3457325))) (node (node (lf 131404458745999) (lf 8855301933377975222302) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096337) (lf 9298276011418640646208) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058031) (lf 1130538760359821392) (lf 132507192058031) (lf 132507192058031)) (node (lf 3260777) (lf 8781713156148537688168) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 286739) (lf 3211639) (lf 286739) (lf 286739)) (node (lf 106114751783081) (lf 136350046027806) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879316) (lf 8265105227498765598796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722499121) (lf 76969572139016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918820095354028164) (lf 1080958479508570156) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 417835) (lf 1135030262674980960) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 130852286480392) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538359) (lf 9002650696090946486284) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1581213) (lf 13690830915) (lf 1581213) (lf 1581213)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 16844783636) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 8707908115977032499214) (lf 3514795) (lf 3514795))) (node (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 105565330604086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1130534360165761072) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 9002893910262034235440) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3178881) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 963865989043896366) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 9298167936022699835476) (lf 14430134471) (lf 14430134471)) (node (lf 1085498367919587504) (lf 127550328307720) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1006739465) (lf 13087653934) (lf 1006739465) (lf 1006739465)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130500272888872972) (lf 14832738461) (lf 14832738461)) (node (lf 66528440295481) (lf 7305703363693911605260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348927598900822020) (lf 1135039055815114819) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 9150539919346505515054) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 16844783638) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 891803990382395414) (lf 3277079) (lf 3277079))) (node (node (lf 130303739125925) (lf 117658213859356) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 9150666024534118629430) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 1130512371275055172) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 1108015258624950328) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 864777994370547742) (lf 1543577607) (lf 1543577607)) (node (lf 103366241173668) (lf 1008906383364194358) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843413) (lf 9298276029010826690656) (lf 1843413) (lf 1843413)) (node (lf 68727597867061) (lf 936845484885409800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801122323) (lf 1116992774085738550) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980123837) (lf 7822338316140471222316) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1071941932861472780) (lf 15101305041) (lf 15101305041)) (node (lf 2072701) (lf 9076734909961325903884) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 8855148809891132719132) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1062963868517138454) (lf 3195173) (lf 3195173))) (node (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074081079438) (lf 8855392024062220468288) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8855504637150434525356) (lf 1071965573368102982) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375457) (lf 9076734941847163109446) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7453250302387237781643) (lf 116561320149076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974220161190) (lf 1117002670025932872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 91269867290632) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 1071965570347876360) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 13087801408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 136350985551916) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1130512367651176462) (lf 1925351) (lf 1925351)) (node (lf 8121098305) (lf 8560027918612425900046) (lf 8121098305) (lf 8121098305))) (node (node (lf 8486322021408760414342) (lf 94568469331996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 112162266251316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 1130534359494672422) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 9002947946860493013028) (lf 3457327) (lf 3457327))) (node (node (lf 8781505959783715651726) (lf 109961766567966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948553) (lf 9150503904843137646664) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796782) (lf 1130534363923857512) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3195245) (lf 9076897092324469669996) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 132503030833321) (lf 864785697729937452) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470319301) (lf 9150593979034708475980) (lf 134704470319301) (lf 134704470319301)) (node (lf 7583965233) (lf 1044912086343319560) (lf 7583965233) (lf 7583965233))) (node (node (lf 918828892453707908) (lf 11544059948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548459) (lf 16107503728) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 135250333057032) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516142806) (lf 1098955282677137420) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 303139) (lf 1117009263874179139) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 7527172397661583638574) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 114359611818004) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 96760781733908) (lf 3293449) (lf 3293449))) (node (node (lf 59926672416811) (lf 109961632350236) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301381) (lf 109963377180726) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1130538758212337712) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 8707800048277673082928) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 864790095776448564) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 9298276022413756923988) (lf 135804116164807) (lf 135804116164807)) (node (lf 1085497268139327664) (lf 108856348950536) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435940873) (lf 1008905283517022260) (lf 5435940873) (lf 5435940873)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 137998104985612) (lf 6510338135) (lf 6510338135)) (node (lf 8121032761) (lf 9002803818478277361676) (lf 8121032761) (lf 8121032761))) (node (node (lf 125905692598437) (lf 16107724912) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 117659421818926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 138004279394326) (lf 7449927751) (lf 7449927751)) (node (lf 3391773) (lf 936845484885409814) (lf 3391773) (lf 3391773))) (node (node (lf 130304007577741) (lf 131951865233436) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730823) (lf 7896107289032050409536) (lf 16040730823) (lf 16040730823)) (node (lf 139104127639725) (lf 1130531062973005892) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490125) (lf 9002902928456405270596) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 1134993975838007326) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574692) (lf 900825489865244736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950537) (lf 136355548954736) (lf 16711950537) (lf 16711950537)) (node (lf 112434676557187077582258228) (lf 108856349229064) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645083369476) (lf 918839882200670272) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1130538755796418572) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 792711602964185102) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10847144907794593103878) (lf 918826693429919772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130500274633703462) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1108015258624950294) (lf 3162407) (lf 3162407))) (node (node (lf 91277957943850287122169870) (lf 9297969747952281223198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 9150548936441364922432) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1044949473161969744) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 9076861042636729712710) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1946263557) (lf 136350717468792) (lf 1946263557) (lf 1946263557)) (node (lf 1107989974220161190) (lf 1080976072030158924) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 10402332680) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 1062963868517138440) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861581) (lf 13422362691) (lf 12684861581) (lf 12684861581)) (node (lf 864796144030826654) (lf 98967723868206) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 1130531059349127182) (lf 1990891) (lf 1990891)) (node (lf 1729450434685173824) (lf 7674638246268285353998) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 128104984289447) (lf 8855220867485170778140) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925323) (lf 8855401024664405458996) (lf 1925323) (lf 1925323)) (node (lf 136904835899561) (lf 138000520904752) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 7674728331454972461094) (lf 3391797) (lf 3391797))) (node (node (lf 35737416622125) (lf 8265096195010743402526) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898653896) (lf 116561655005256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 1071986464089030764) (lf 62129856946257) (lf 62129856946257)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1080961229026328744) (lf 1080958479844114476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269653364932) (lf 9298239989218691383372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 738668406630367240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080497671) (lf 878307492130979886) (lf 2080497671) (lf 2080497671)) (node (lf 1564843) (lf 7084333445201925619756) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 76974068498444) (lf 8389369885) (lf 8389369885)) (node (lf 1117028512710705334) (lf 891789696731103244) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 7822338317239982850094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 129752774836244) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1044943972181000212) (lf 3457297) (lf 3457297))) (node (node (lf 59926672416781) (lf 9150503880653881835548) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 8855392018564662329398) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 138002668585016) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 891820483057057848) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 954870333855924252) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 1080962877890625588) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868629) (lf 123159664394326) (lf 16711868629) (lf 16711868629)) (node (lf 16443662547) (lf 1062939679260966920) (lf 16443662547) (lf 16443662547))) (node (node (lf 5436219405) (lf 12080930868) (lf 5436219405) (lf 5436219405)) (node (lf 4094074909) (lf 8265006130714777223212) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1130512367516958732) (lf 1827031) (lf 1827031)) (node (lf 16712114409) (lf 936825693676175372) (lf 16712114409) (lf 16712114409))) (node (node (lf 99517413499013) (lf 16644595832) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 123156980039726) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 138005084798998) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 936856480001851414) (lf 3522845) (lf 3522845))) (node (node (lf 8707655931444491223180) (lf 918826693564137502) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 109964048269376) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091597) (lf 1130537660042870852) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539285) (lf 9002947964452679057476) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 94569275613228) (lf 4765048839) (lf 4765048839)) (node (lf 31339772698647) (lf 1008911880922333248) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867253227720) (lf 137998104625160) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905641320629) (lf 936856480001851400) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044238822162438) (lf 1008911876090257472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 8855401020266358947884) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 747682759824424974) (lf 843843) (lf 843843)) (node (lf 9335178535360133824700) (lf 936826793187524622) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96218610196615) (lf 1116985077034582044) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 7896107282434980642868) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 891803996086911014) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 936838887815708708) (lf 3326247) (lf 3326247))) (node (node (lf 131403519221927) (lf 100066161770526) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 9298167925027583557696) (lf 6510223437) (lf 6510223437)) (node (lf 1648379043718676526) (lf 1071971070926241872) (lf 1648379043718676526) (lf 1648379043718676526)) (node (lf 3342691) (lf 9003074071839315427408) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524816023605) (lf 1008922876038611028) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 108862053597192) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 1099005860212703240) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399830) (lf 1008918473160097859) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575601) (lf 8264961095818015064110) (lf 12953575601) (lf 12953575601)) (node (lf 1990819) (lf 1130534357884059662) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1062927584633225230) (lf 3195139) (lf 3195139))) (node (node (lf 127554691580068) (lf 7527082315773431414812) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 123157382692916) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 1130512369932877872) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178809) (lf 9076734924254977064998) (lf 3178809) (lf 3178809))) (node (node (lf 7583703087) (lf 8855401012569777553438) (lf 7583703087) (lf 7583703087)) (node (lf 14295916691) (lf 131954818023496) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 1108015261108060268) (lf 62129856913457) (lf 62129856913457)) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3309941) (lf 155655) (lf 155655)) (node (lf 97318524526761) (lf 9150666011339979096094) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 8855392030659290234956) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 76967156219912) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552835717) (lf 918828892922937388) (lf 112711552835717) (lf 112711552835717)) (node (lf 499763) (lf 1080981569588297814) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 138004279394312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798705064518622036022) (lf 6493893502061884063756) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 12953313437) (lf 1117004865827602499) (lf 12953313437) (lf 12953313437)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 137999849668628) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8707800029585975410702) (lf 3350935) (lf 3350935))) (node (node (lf 7181033515) (lf 100066027552796) (lf 7181033515) (lf 7181033515)) (node (lf 100344237589254090412032012) (lf 138550545711156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 1062946279485440048) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359035) (lf 7305793455477668479024) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 864786797241565230) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 8855401042256591503444) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 132507057660081) (lf 1098956382188716040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 9297942734051098345516) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1130494775330652172) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 7674593209172499939340) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773132750418740527108) (lf 15033172035) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 137999849668630) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 1108015258624950292) (lf 3293461) (lf 3293461))) (node (node (lf 90673421238059478307651596) (lf 9298113862040845713436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 9150593966940080570422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 138005084799032) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211591) (lf 1044949469739221048) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107763146522757) (lf 13087506460) (lf 107763146522757) (lf 107763146522757)) (node (lf 93091568025198314593337364) (lf 900819992307105846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761481) (lf 9150666047623862812768) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 96760781733896) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 900827140072210486) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 8265042159511796252716) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 1130531059214909452) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 8560226075896518934540) (lf 2072827) (lf 2072827))) (node (node (lf 8412526037914533249156) (lf 7526983236581629083676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 7379517383576880857140) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 891802896575283236) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 1071965570347876374) (lf 3490079) (lf 3490079))) (node (node (lf 26941189316623) (lf 94568603549726) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 9150503900445091135552) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 1130531063107223622) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440987) (lf 8560226107782356140102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1188989884648439812) (lf 109964250382408) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93694038668630720082395158) (lf 954873083440300104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 10402054152) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 936857579513495560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 1135014321366990912) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 882790748645785614) (lf 1990885) (lf 1990885)) (node (lf 8389533761) (lf 1107963581577740302) (lf 8389533761) (lf 8389533761))) (node (node (lf 127005875364007) (lf 8264916049926136627228) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 8265060178308352278580) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 1062940781927301158) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506477) (lf 8560226089090658467876) (lf 3506477) (lf 3506477))) (node (node (lf 7010555477762724118670) (lf 105563719991326) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 136352327729216) (lf 14027432137) (lf 14027432137)) (node (lf 16175194287) (lf 1062977065811017832) (lf 16175194287) (lf 16175194287)) (node (lf 3309929) (lf 9003074085033454960744) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030849705) (lf 138549069316126) (lf 132503030849705) (lf 132503030849705)) (node (lf 102762974726246480931749908) (lf 8855401037858544992332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161873) (lf 882782497342062600) (lf 7584161873) (lf 7584161873))) (node (node (lf 918828891447050372) (lf 1080971124496269356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558540946620442) (lf 15033761888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 138004682096648) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 936825693675880460) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843357) (lf 13691805772) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 107762541953044) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 9076861011850404134926) (lf 3178761) (lf 3178761))) (node (node (lf 11745452171) (lf 8855301932278463594524) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 8265042165009354391606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1098975076504469552) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3211649) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 1008901985317683246) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 123159530176596) (lf 16577650899) (lf 16577650899)) (node (lf 8892402629997261095088) (lf 129749619998728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288457229) (lf 819754099167117364) (lf 3288457229) (lf 3288457229)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 76969572261900) (lf 16980353181) (lf 16980353181)) (node (lf 8121131113) (lf 7674638245168773726220) (lf 8121131113) (lf 8121131113))) (node (node (lf 88255274414894044026257412) (lf 1135039060579942512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 138001863180310) (lf 7047274567) (lf 7047274567)) (node (lf 3293463) (lf 936839987327189014) (lf 3293463) (lf 3293463))) (node (node (lf 103915728511141) (lf 9150593952646429409308) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415751) (lf 131953610063926) (lf 14027415751) (lf 14027415751)) (node (lf 132507057873101) (lf 936856485035114564) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391821) (lf 7674737355146901635140) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 878307491057238046) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 1080963977402253366) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711852233) (lf 136354475212896) (lf 16711852233) (lf 16711852233)) (node (lf 66528305913909) (lf 1044931877552914440) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 12215148598) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 1843409) (lf 1130534357749841932) (lf 1843409) (lf 1843409)) (node (lf 8389566573) (lf 9076861010750892507148) (lf 8389566573) (lf 8389566573))) (node (node (lf 56628540203047) (lf 9150296715071022415900) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 100067638165556) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1062939682415673380) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 1071971067906097174) (lf 3260709) (lf 3260709))) (node (node (lf 91276186993368266130636814) (lf 7822230222052832739358) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159822) (lf 9150539929242110165056) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368015970476) (lf 1130534361642156102) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408225) (lf 8707908146763358076998) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 123156577935456) (lf 1155085) (lf 1155085)) (node (lf 135252682399922) (lf 1135017068535447624) (lf 135252682399922) (lf 135252682399922)) (node (lf 1810643) (lf 137999849668616) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 1098987168514752520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606868) (lf 918844288233209928) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 138550008840236) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 936833944174329870) (lf 1990887) (lf 1990887)) (node (lf 8120967233) (lf 6494001589552452780046) (lf 8120967233) (lf 8120967233))) (node (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8265096207105371308084) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1130537658029604902) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506479) (lf 9076734923155465437220) (lf 3506479) (lf 3506479))) (node (node (lf 8781505959783715618958) (lf 7896125284738862252062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16175079633) (lf 9298077857433082495048) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1130537662458789992) (lf 1974385) (lf 1974385)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3342711) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 900814494748966956) (lf 132504104607917) (lf 132504104607917)) (node (lf 16443482325) (lf 9298167931624653324364) (lf 16443482325) (lf 16443482325)) (node (lf 132507192107241) (lf 1062926485121237000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 11543273516) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 1135043456814514296) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 138005219033096) (lf 6241820701) (lf 6241820701)) (node (lf 1117028513516142774) (lf 1107962482066096140) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 319523) (lf 1135023662652096579) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 8265042160611307880494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 138002668584980) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 114354578456596) (lf 3326217) (lf 3326217))) (node (node (lf 59926403964965) (lf 7822338307344378200092) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 9150503894947532996662) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 138001863180344) (lf 68726792478797) (lf 68726792478797)) (node (lf 3547567) (lf 9002947953457562779696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 900818892795478068) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 136353669906516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1990771) (lf 114354578178056) (lf 1990771) (lf 1990771))) (node (node (lf 5436219407) (lf 1008905279020490804) (lf 5436219407) (lf 5436219407)) (node (lf 4362575901) (lf 100067101294636) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 882790748511567884) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554793) (lf 9076590794773249785868) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517145063557) (lf 1135043453861691459) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 8855446057362144362542) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 129752774836246) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 108856349229078) (lf 3440925) (lf 3440925))) (node (node (lf 130303739076749) (lf 136349911810076) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 8265042170506912530496) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091621) (lf 1062957274601717828) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 9076689904751377694788) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 10940039198) (lf 4764852231) (lf 4764852231)) (node (lf 134153036538020) (lf 918839888374759488) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843401) (lf 138554572243056) (lf 1843401) (lf 1843401)) (node (lf 112434528969722038816768052) (lf 114354578456584) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645553156100) (lf 918841539252813888) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091053) (lf 8265096202707324796972) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 85221680791566) (lf 827459) (lf 827459)) (node (lf 1139548161054703804) (lf 78069083848718) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10847144912192639614982) (lf 954855490448949276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 9150449850652492824628) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 137999849816102) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211559) (lf 7231871364596804927524) (lf 3211559) (lf 3211559))) (node (node (lf 91277957943850287122137102) (lf 98966650126366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395977) (lf 9298122889031309770816) (lf 53331750395977) (lf 53331750395977)) (node (lf 1648379043718709350) (lf 1130531063778312272) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3162467) (lf 8707908152260916215888) (lf 3162467) (lf 3162467)))) (node (node (node (lf 3020136461) (lf 138551552704636) (lf 3020136461) (lf 3020136461)) (node (lf 35737953558581) (lf 1117004869049188428) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 16844783624) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 1098992666072973320) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 990895282651873420) (lf 13423370312) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 7084369475098456277038) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062934733740933134) (lf 1925315) (lf 1925315)) (node (lf 1729448235124916288) (lf 9076590795872761413646) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 128104984289445) (lf 9150368772665060474908) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663115) (lf 117659824472116) (lf 1663115) (lf 1663115)) (node (lf 128108474212521) (lf 882802294390292528) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424565) (lf 7674737338654227218470) (lf 3424565) (lf 3424565))) (node (node (lf 3288719405) (lf 9150539910550412492830) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 8265105225299742343240) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 1130534364192292972) (lf 62129856946225) (lf 62129856946225)) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1080969475564880044) (lf 1116987276863143980) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 131955086458956) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 792711602964119560) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3154239495) (lf 900815593925050414) (lf 3154239495) (lf 3154239495)) (node (lf 1564827) (lf 7527055302971760164908) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 137998104690700) (lf 15101305045) (lf 15101305045)) (node (lf 1112522164304265398) (lf 1044912086343401484) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 8265060175009817395246) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 138004547862548) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 1044949469739221012) (lf 3522833) (lf 3522833))) (node (node (lf 59926403915789) (lf 9298077833243826683932) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9150539923744552026166) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 138004279394360) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 936856480001851448) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 1116991674909655092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761493) (lf 131955757547606) (lf 1761493) (lf 1761493)) (node (lf 16443662515) (lf 91263223513096) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436219401) (lf 12080144436) (lf 5436219401) (lf 5436219401)) (node (lf 8389107765) (lf 8855301941074556616748) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 936833944040112140) (lf 14967038111) (lf 14967038111)) (node (lf 136905708437736) (lf 1107962482066391052) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 9150666020136072118318) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 138005219033110) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 1044942872669356054) (lf 3359007) (lf 3359007))) (node (node (lf 8707709976289488486540) (lf 11275583518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681671) (lf 7822338327135587500096) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091565) (lf 1130538759554515012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408215) (lf 9076734940747651481668) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 107213927809068) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508519) (lf 1080969474960392256) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 85221680726024) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 1044942872669356040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 237595) (lf 1080969471201927232) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 117659287601196) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 1130494775464869902) (lf 942187) (lf 942187)) (node (lf 8389599345) (lf 1044913185855029262) (lf 8389599345) (lf 8389599345))) (node (node (lf 127005338443943) (lf 1134999475544096796) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 8265042163909842763828) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040712) (lf 1130512369261789222) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375405) (lf 7674728330355460833316) (lf 3375405) (lf 3375405))) (node (node (lf 131403519221903) (lf 7527136360068471586846) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 123158187999296) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 1130534362313244752) (lf 16175194347) (lf 16175194347)) (node (lf 3178857) (lf 9076861048134287851600) (lf 3178857) (lf 3178857)))) (node (node (node (lf 95118293049483) (lf 878297596391964716) (lf 95118293049483) (lf 95118293049483)) (node (lf 1405158271937331252) (lf 1080980470076670036) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056403) (lf 138001997414408) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1108013059601661960) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304816) (lf 9150404811357684154414) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 1130537656418992142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 1071934784022183950) (lf 3219847) (lf 3219847))) (node (node (lf 127555161366694) (lf 8264952078723155656732) (lf 127555161366694) (lf 127555161366694)) (node (lf 44535388872717) (lf 9150666023434607001652) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 936845489918836784) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211577) (lf 8707908129171172032550) (lf 3211577) (lf 3211577))) (node (node (lf 4362477613) (lf 117658348077086) (lf 4362477613) (lf 4362477613)) (node (lf 16309215443) (lf 9298276015816687157320) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 1130537662861443182) (lf 7584210993) (lf 7584210993)) (lf 3342703))))) (node (node (node (node (node (lf 286727) (lf 3342709) (lf 286727) (lf 286727)) (node (lf 106114751783085) (lf 131951999451166) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 9150539935839179931724) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584194641) (lf 76967290437640) (lf 7584194641) (lf 7584194641))) (node (node (lf 112711552966797) (lf 918841537910636588) (lf 112711552966797) (lf 112711552966797)) (node (lf 499755) (lf 14362673238) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 129752774836232) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 639588116658765836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581215) (lf 1135019269370642508) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 96767425511444) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 9002947934765865107470) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 7527136358968959959068) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579047833768) (lf 1130533260654116912) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391803) (lf 7674728336952530599984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 900815594260594734) (lf 12148170899) (lf 12148170899)) (node (lf 12617996332616565440534) (lf 117661971955796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 132506789224625) (lf 108856348934152) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 792718755963994124) (lf 14832803997) (lf 14832803997)) (node (lf 8121147497) (lf 792710503989641228) (lf 8121147497) (lf 8121147497))) (node (node (lf 10773348927599370608674) (lf 15033983072) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 8265096203806836424750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 96767425511446) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 891802890870751254) (lf 3326229) (lf 3326229))) (node (node (lf 90673421238059478307602444) (lf 116558702215196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 9298167919530025418806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630434348) (lf 138005219033144) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3260743) (lf 1062963868517138488) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 92369916772382) (lf 1105927) (lf 1105927)) (node (lf 93091568025196665124454420) (lf 918834390816620598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2040023) (lf 9298240000213807661152) (lf 2040023) (lf 2040023)) (node (lf 68727329415221) (lf 882802288551657480) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 115460667555987) (lf 1008906383028650038) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953559213) (lf 8855337969871575646252) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1062934733606715404) (lf 15101305041) (lf 15101305041)) (node (lf 2056435) (lf 8707800028486463782924) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 7527091336166825705524) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 936838892849070116) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1107994367903711254) (lf 3522847) (lf 3522847))) (node (node (lf 61026184060967) (lf 8264925058224903012382) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065159878) (lf 112163071557696) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368016167116) (lf 1062958374113345606) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539291) (lf 8707800060372300988486) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597722763) (lf 112161461657676) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 1008916278968844360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007711) (lf 16844505096) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 1044943972181000200) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 9150666019036560490540) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 1130511268139532302) (lf 1876163) (lf 1876163)) (node (lf 8389402689) (lf 7231862345302922264590) (lf 8389402689) (lf 8389402689))) (node (node (lf 6715398561535624495238) (lf 9150359765465805717532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 8855355988668131672116) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1130533259983028262) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 8707800041680603316260) (lf 3359023) (lf 3359023))) (node (node (lf 8781505959783715651750) (lf 8265042151815214858270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 138551351017536) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 1130533264412213352) (lf 16040943791) (lf 16040943791)) (node (lf 3342697) (lf 9076861061328427384936) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 132504104607919) (lf 783720904437121068) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509764628) (lf 9150548943038434689100) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7584161841) (lf 891789696731021320) (lf 7584161841) (lf 7584161841))) (node (node (lf 918828892453707914) (lf 1116987273641484332) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564861) (lf 1117024660258488432) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 134150821412872) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440055) (lf 1044912086343385100) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 1008922871206674499) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 138001863180308) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 114354578178068) (lf 3211529) (lf 3211529))) (node (node (lf 15772016811) (lf 9298023790048298139676) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 8855337975369133785142) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 1130537658700693552) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 8560181059691454447664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3342721) (lf 1409359877) (lf 1409359877)) (node (lf 16308920467) (lf 1080959579355742254) (lf 16308920467) (lf 16308920467)) (node (lf 14967038151) (lf 9150666041026793046100) (lf 14967038151) (lf 14967038151)) (node (lf 1085498367919390896) (lf 91262015422472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435940877) (lf 864790088998453300) (lf 5435940877) (lf 5435940877)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 85221546852364) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8121131065) (lf 8560081960708442816524) (lf 8121131065) (lf 8121131065))) (node (node (lf 99517413531813) (lf 16107462768) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8265105211006091182126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 138001997414422) (lf 7047274535) (lf 7047274535)) (node (lf 3326231) (lf 882802288551657494) (lf 3326231) (lf 3326231))) (node (node (lf 97318390243469) (lf 123155772080156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415695) (lf 136351656640566) (lf 14027415695) (lf 14027415695)) (node (lf 132507057873069) (lf 1130517868833275972) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440973) (lf 8560181070686570725444) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764803079) (lf 1008893184392585246) (lf 4764803079) (lf 4764803079)) (node (lf 134153036538034) (lf 1116992774421282870) (lf 134153036538034) (lf 134153036538034)) (node (lf 1745097) (lf 138553498501216) (lf 1745097) (lf 1745097)) (node (lf 68727329300533) (lf 1098975073886666760) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801122309) (lf 13087719478) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058205) (lf 8265060173910305767468) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1098963530625744908) (lf 843877) (lf 843877)) (node (lf 114852565098911132447113276) (lf 738668406630432782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10846928735012479320070) (lf 86871887822876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 7527136372163099492404) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1071946881670430756) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1098992666072973334) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943850287122169894) (lf 8264952079822667284510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 9298113881832055013440) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298226494919463764140) (lf 1130537660177088582) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473761) (lf 9003056051943247773766) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1946263563) (lf 131952670539811) (lf 1946263563) (lf 1946263563)) (node (lf 135252212596902) (lf 13423149128) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810635) (lf 96767425511432) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 1107994367903711240) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10478164998020038606860) (lf 1080973874818842696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 7084360467899201519662) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1130517865209397262) (lf 1892547) (lf 1892547)) (node (lf 7584096321) (lf 747675607227482126) (lf 7584096321) (lf 7584096321))) (node (node (lf 97318121824421) (lf 7822203199355556839452) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679563) (lf 8855392017465150701620) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 1130538757541249062) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 8707908128071660404772) (lf 3178801) (lf 3178801))) (node (node (lf 8781505959233624260750) (lf 8855355976573503766558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 112163608428616) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 1108013062084804712) (lf 62129856946281) (lf 62129856946281)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 918828893258481708) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416773) (lf 123158993305676) (lf 16443416773) (lf 16443416773)) (node (lf 132507192107217) (lf 1098955282677071880) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080497675) (lf 13087637548) (lf 2080497675) (lf 2080497675)) (node (lf 2056381) (lf 16644374648) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 698136016963354636) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516011702) (lf 792710503452557324) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351843) (lf 14227767363) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9150485876150976970798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 127553751547924) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 936856480001851412) (lf 3375377) (lf 3375377))) (node (node (lf 26941055082509) (lf 7896125283639350624284) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 138001997414456) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178821) (lf 9076734929752535203888) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 810737553593761820) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 954862088324022324) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255893) (lf 138552693194836) (lf 15101255893) (lf 15101255893)) (node (lf 7986913395) (lf 127550328324104) (lf 7986913395) (lf 7986913395))) (node (node (lf 3288440841) (lf 1116991674574110772) (lf 3288440841) (lf 3288440841)) (node (lf 8389140541) (lf 7527136367765052981292) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1130511268005314572) (lf 6376054815) (lf 6376054815)) (node (lf 16712130805) (lf 882782497342423052) (lf 16712130805) (lf 16712130805))) (node (node (lf 125906229469349) (lf 16644333688) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 9150593962542034059310) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 138004547862550) (lf 7986798663) (lf 7986798663)) (node (lf 3473693) (lf 114354578456598) (lf 3473693) (lf 3473693))) (node (node (lf 6936768500368374268044) (lf 138548935098396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 8855337980866691924032) (lf 16040845521) (lf 16040845521)) (node (lf 132507057823949) (lf 1130533261996294212) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424597) (lf 8560226106682844512324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 954868685393788992) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 138555109113976) (lf 2040033) (lf 2040033)) (node (lf 112434676557187076642734132) (lf 127550328602632) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 47832447049751) (lf 954868679756505152) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 116559775957036) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 137998238924814) (lf 876647) (lf 876647)) (node (lf 1139548161054572732) (lf 882783596853772302) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811120685952352403462) (lf 1008898685977493532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 9298023803242437673012) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500738633) (lf 882796796832153638) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260711) (lf 7674593222366639472676) (lf 3260711) (lf 3260711))) (node (node (lf 105015240155303) (lf 7527091324072197799966) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448841) (lf 117660629778496) (lf 5436448841) (lf 5436448841)) (node (lf 13503521126143666995246) (lf 1062963871671484496) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3195235) (lf 9003056057440805912656) (lf 3195235) (lf 3195235)))) (node (node (node (lf 5167620109) (lf 1376419) (lf 5167620109) (lf 5167620109)) (node (lf 66524279136309) (lf 1135019267558703180) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056415) (lf 107762541953032) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 1107999865461932040) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 954875276826345539) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 7527091332868290822190) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 14167657960940944228416) (lf 882783596854050830) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 96768366002340) (lf 9297942725255005323292) (lf 96768366002340) (lf 96768366002340)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1130511270421233712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506485) (lf 8707800042780114944038) (lf 3506485) (lf 3506485))) (node (node (lf 62125695688749) (lf 9298113863140357341214) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933395) (lf 117661166649416) (lf 5704933395) (lf 5704933395)) (node (lf 7584211049) (lf 1099008061853302892) (lf 7584211049) (lf 7584211049)) (lf 3260783)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880040) (lf 11544100908) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 65426781003799) (lf 9298276018015710412876) (lf 65426781003799) (lf 65426781003799)) (node (lf 132507191877809) (lf 78069083783176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3154370575) (lf 900827139535339566) (lf 3154370575) (lf 3154370575)) (node (lf 2056383) (lf 8264925065921484406828) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 85221546573836) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 7674584201973245181964) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1117015860944044099) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8855355985369596788782) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 138004682096660) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 1062963868517138452) (lf 3178773) (lf 3178773))) (node (node (lf 90671650296583557193433100) (lf 112160655638556) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 116560447045686) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 129752774836280) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 1044942872669356088) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074117765) (lf 1080971123422527516) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 1135006073419169844) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711950551) (lf 9298276023513268551766) (lf 16711950551) (lf 16711950551)) (node (lf 16577880275) (lf 891803990382395400) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023082331226124) (lf 13087703092) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 1130517865075179532) (lf 1826975) (lf 1826975)) (node (lf 1024123) (lf 7674728317161321299980) (lf 1024123) (lf 1024123))) (node (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 131953073193006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 792723704772952100) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 936857579513495574) (lf 3408159) (lf 3408159))) (node (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 7896125303430559924288) (lf 13624729743) (lf 13624729743)) (node (lf 132507057627309) (lf 936857584546742342) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 8707908145663846449220) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 95668787241006) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508503) (lf 1116998271979421760) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 137998238859272) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 1062957271447273480) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253979) (lf 1080971125838446656) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8855446056262632734764) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 792718756098211854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389599329) (lf 1062927584632946702) (lf 8389599329) (lf 8389599329))) (node (node (lf 127005875314855) (lf 11275567132) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 8855337974269622157364) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 936839992360697894) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391789) (lf 8781532974780047196196) (lf 3391789) (lf 3391789))) (node (node (lf 105015105872015) (lf 7896071241543333707806) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223433) (lf 9150666030031676768320) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090799) (lf 1130537660848177232) (lf 132507192090799) (lf 132507192090799)) (node (lf 3211625) (lf 9076870055333542608976) (lf 3211625) (lf 3211625)))) (node (node (node (lf 112711552835723) (lf 810742501865848876) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405189058262908980) (lf 1117009267095699540) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1728667) (lf 114359611817992) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 1071986461069115400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14966579343) (lf 1080976071694614604) (lf 14966579343) (lf 14966579343)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 16844505108) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1107963581578018830) (lf 3285391) (lf 3285391))) (node (node (lf 127555161366692) (lf 98966515908636) (lf 127555161366692) (lf 127555161366692)) (node (lf 59928820162573) (lf 131953475846196) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 1130517867491098672) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 9076861025044543668262) (lf 3277113) (lf 3277113))) (node (node (lf 7583703085) (lf 9150593953745941037086) (lf 7583703085) (lf 7583703085)) (node (lf 16309182611) (lf 136352864600136) (lf 16309182611) (lf 16309182611)) (node (lf 62129856716849) (lf 1130538762373087342) (lf 62129856716849) (lf 62129856716849)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ec014507b89c241e627185eaa0ef01e44cc412990321e8c8334035822600d40ce8128a0eb019c054469b80ce023234bc69709da1a6a839c1190a9a05b23bcc8170ef106260dc81c10312022a838c067011541be07380e10115200640d8800a0db09740aa506b803a13f2834c53b20cf0c0419750658602016c19848038ff2200a831c1190a9213f2830c7d50e19417e25c83c89c3302ec05e8e18a09315747a6c1531e8b1f543ee476f90321dba7a1c7a310321c3279ac355069231f23dbc8170f6d3cce27e86c70c7e1212798c53d0b013cb617f83169e4f20643d14f0f822604a2770c6c71dc13b8e17f8505069e0c5a770c63b09093b7e11d8507007204aa76ec27f0ea620643bd4edb8cde1b5a049c4bd0201023e0478011012519ae1ed80be8cbb128c18e83a288bf15dc1f78632871b19ac32e84fc870f0e1c22f838c885310a4383c7070e813b6662486dd18993b465ee8ecf98921b9462746d989521b623a5c6c50dae1b6431c851b09f91bfe38786fd801a1bf437d44198a2e0c821c9c51902e2160a0b3c5fb0a521582004c5070251001e05c804b009e01240048f3f1db2001c1dd8f44800f012c004804f008e013479580b71e62012476c81d920ba3d0400386b31e69001e0258009009e011c0268f2b016e3cc40248ed903b241747a0852900c6001c54b845914dd001e0258009009e011c0268f2b016e3cc40248ed903b241747a080b91e7e059c0318007000205bc7938f350a0e157c3ef87e30dfa1bfc3a5877f02520a040c8819d05ea08743128f42801302dc05c806300960134024804700123ccc76d8f2d209204642a7905d02d23d240b78f291e6e1acc1c983c51e990e4e7a485290a0e3cdc00380010abe1f7c37e874b025608ec7874009809601340248ed10012012c02483b507663b82004c54f009601240238419001241741c983b51dc50e4e20c80470232153c004816902de41740b38063009601240038001076a3b747678ed50a52141c2af87df0fc61bf437f874b0efe04a41408191033a0bd410e86251dbd002620c854f0096012402381d900121a7c1c981591dca3b8e76e8ee31da93b96313835f0b0d3b8e18486ab1dca0d74769c431067d0e4e34f854f023205ac0b98edd1dc63b52004c41903b2153c031804700120564184835d067e111c53540098832153c08c80b700c6012c0248047072605ac0b9816f1dba00247674419816e3b4a209c4130832121282ec1190a8605cc0b450578a5217dc2b050478d0e134c2af5045845a0ab27a3d04f0ef93b5e11f8f6a99af064410e4ad195a2266c03c896687631fe43bf416784ae02dc05c8063009601340278049008e001c000904707623cfc76c8f391e623cac0ec811902da059c27084eb0a4e15342a1816f1e8e3d047938f350a0e1aac2af87df0dfa1d2c0948191033a415c7a143b184ae012c0268049008e0ec47998f2d209240da1d8c257009601340248ed107270c24025804f0092011c08c854f206e05ac76b8357067e0eb41da83b1208a335c66a820d07263cbe21584849daf3b5c797505b860e045c0218028a0b30fe42425057872a18942e550558a3a0e6c19050538946121267dc81b0e4120163ee87f390321fca381c7031009132e67d8cf909090e4e265839307e5414682787dea09b149402183248f3f1f243cf5047a08e095c05c804b009a013c023904d1e7e40dc796504da08e095c05b806300960134027804720a23cc4795811902da059c2a685490a8605bc7a38f451e823c9c8268f34a0a3095c823804b009a012402390371da30ed4768504f90361d2a826c6ab0011412e31c8698a08f095c05c8063009601340278049008e411c824904b076a0ecc7688ee10232153c0b5817302de3b747678ed500121a7c771c6ab0d623b9477186390ea310c434c40098a52141400380010012157c03c87e702521c16382875080d7039c0355047816e02e4025804f0092411a825ced903b23caa824cedb03b23cb2775c1d902de05cc7755043893e0dbc1f383a2a0770ed4821473da0761cf2769c04b00923b4c824503585d240d2824c04b009e3cc2823cf33208b3cc4769c3b51da5410e1d981ea9daf076476b5041823205b281fc2c704220bf281ec0a703d540ee41487caa07335f41da8d78a06f04642a7816ca06b0b1c17e40098a520022391c72301a540ce3fc87228fdb203c3f650318c7219c2817c4a105a240b636286d8a057206c3cc50298a9e05aa3dfc7330f991d7e40f875e8e0f1c1c3df5027a03e2794085894ea04b082c17e501f820e407a811c79f0f921d3a810c775102e1cd280fc1031321002600480010a0a0c5c2af901d8f32206c3ef501b830e079a2c4c53f0afd161e2c384e10b1120963858824a033151434a5017854207ba80ac11b023a0ab2809c1870379404604a81eea01f0a4c0f3500d8d8a0b542e286da8e131c2438d80bea0171e44399c81f0e65402609782cd036d1dce3c8881f0ee5401e185830d09094016160849b1fe1400e1fa8428a003166c0d24fff844a3ff60c382cd05593fee29083269ff31d243eac8190ea51be637c87d509bd1dae3ff876a8ecf20a43b3481d903e20727fbc78f1feb20a439e47458fa21d127f9c2cd03711c2e38587389fe3037403a80ef1fdf02fc399881f0e312b4603a807715a13fb62c882a70909) (ReplayFast.packedGroup 6 0x2d867ab806520c2424a5adcf5b0a86426c7b58f1104a208fc5b086b9088e3db42118b5a96c31abc5b050d59e5238e47ad804721a6019438987c90eb2424c7ab805d02e6432e77480b11eb1424e12d90d882d705ac71c5029823240a2836c7810c6e1a1c87a875a8f330c1c193476f8f32206c02d90ea8ea71dbc3a94bb78a2a1612394c8190e5105ae7b28f5b176e05aa3d1c54109fe05cc87c90ed0f45314612d8154976f434c2a0830906c23b4c19f8f6d1e521074025825f00ca1c3440c872921bd204e183804121a9135626a84d3099e108c851825f0f52204c34347a39ece14247ae416b9ec205ac02784cf065f434c85641df86de0f320b5c1df065e05ac7ad432f809a01248898f5682d7434c19780650e261f243ac86b91eda1e040b58f568f030454836416b8f023d8486980650e1a20643948541176e04640b5825721c11e0619786b91eda1e8c3c08f568f47077c02787a318a12ede0ef832f02e63d5c08a804d220a434c03287130f921d640aa85390d723db2580d0d321251e06026825d221e43621c8c1c71461077e19786b91eda0e440e190d30f02077c7ab4781809a14e484a41df8f023d842a081df023205ac12b90d31e52012c032870d10321ca48704781865e1ae48844391865e077c35c8f6d1eb63d6434f8f290096097c86980650e261f243c08281040207e45178577144d077e197857d0af23d6405b8e9f01623ba47ad81771602077c7b683911ec20f147b485fd17f5077e0bb857d0af21ad47b58bb71eb63d640ef81e105fa3da416285fd21b62d7a5dbc10720e92c0617b8bb703f617f48658b00a22b162c2d2510f8eb61e343d5910e865f0cbc871c04b1e510cbe8698065065e438c7b051139dd241760ec905ca22313bc2788028a21f013c834510d8602098c85190d9221742f43d4432f865e44267b68391809e0e443d1c7a310321c3487fd0d3219b013c03243918a6e419a197d0ff065e14fc1c8851321f24332197cf59065e43fa86bc3090a2601041ad90d5873e0c92197d0d3219a3d6c0588ee90722013c0328119009e0c0429f87150f1a1eac86a816d03c23da4299832ea1ab1c4c3e487810e1e206c3cc830104ae435c86a4391872243fa883c4bb0909441612d8f2887230e44866cf57009a433488050c3a18641a2881c4051ed50e461c890ff9ec23b4e184853f06c23b4a1c8c1191ece14fc027839102d243fc880d0d300c943fe0e1804f0e2a1e343d587fd18a23d640588ee903c23da42c585f521bb14cc2eb4c51a1923da41fdc53320cd0e460b98f59016202dc7748c511d3d03fe0338119060e0104192832700520e741c883fb01fd31460b981190a7e434c628862f03c243740b640ff890a12ec07f907502b21a5a628d0d302e63d647ad8f670a7e352487f86391ed61abc30482f70d9a2f7c62882cb0da943fe34a90dd809e095c0ac8f2920ea03dc032870d10321ca486e80d8a1fb013c833463d8c7a0ab287dc2f7050143e60b986230b0143de1ad8582a1eb1e3440a50f390361f5c26f48138f92204a878c11902d543be223833ea1db15041ad85170b0943ae3d29068a1d30454026906d8a7241b2873c2ff00660c62872c6390d294356869851304fe08c486a8f6b21b708fc78850d58c72435286bd0db21ad42be85785c6a1b7144c34f854321ca16040b98f5921a60c0486d50e5a1a60c043118f590d52436c7b646898e661cfa342c18f0559136634484d90d09438e38688190e5215041848361067e10c47b68f2921c2097c7ad50e18a820c241b0833f1e52012c20e90df81b643760628f10a1b71a7c35782f71ed609f428a86390462435633b8403082e435286cc1150a76055286bc6a91ed9435618c8f5ca1a700bc78850d1838a054a867c7a9217a054a866c7150f1a1eac83450cb83c23da2864c1db20b9431e85a8558a14f429c3ad509184b61ac411f8edd21214316007801f0a42105c19350ada15a0192861c7a3103243063868064a17f40ac3d250bd8f921d6285dc4f30bd542e6280855ea16f157c85ad06721673c9c3ee50b1838e054a857c4f30ce142b638a878d0f56419a775c23f01a50cb6180832c8e5b3ca47b6825f083a38e40258119061235246a384bb215a01047888e9f018a10ac223843d01b61cbc396878d0f9220543c090af0a420c841b784850952174484c823104960a3c136902904fe02ac05b86ab1dd63d62857cf6b0c6e1a9434250ad9e523db412f841d061210f419384ff0a42145c28e8f6b1eca3d9c31b86a50a561a1c40887f90fc642ae300855a8f4f428c3d380da9ff70c1c7fd40038096036c0018064a153098c84850a78f1a1f9c2ad50a586820d642af85051eb91e9e12a87a6a14714dc2118330a1434224027909f8fca427603282718f921c4a137c26f053209c284dc5150d76161276fc1131dbd426633882290ba1424608a9090a12f045412e81551e8a158284ac11502a6424e8308064a12314bc02b8154a11f0454062825b02aa1cae06d875704ab1fe4395425184aa0a44128502980c240a2846d08d16ae0b04554508d856e0ac41598aae8cf72a343738a98827f045c01f813e8ceb0dbc1e445d18cf6139433a45cd8ba2138c2e647638ffe1d8a845c64b0c9a2f3a844c52d0abd421e0c181d2a10b14940a3508380ce0222840c0791d8d41fe1768268a0fb)) (q (ReplayFast.packedGroup 6 0xc9c7ac80ff00c20cfc85284cf0a52158c7b485ed03b617ac2c686011ecd21ce08a83fb0396433a40dcf611c72013c40d878d0e2a43fa40dc7ab01fe20662969066901f1f9c40a904690171e3438a872f00051fde01780648e5b028c01446d184ae43ea197c11521610c9e1938447064e0cbc3688e391e2211640178f5b0d3e0c2407f81f10aa63ca4025872d06a63d74381833f0a96153c2a38f6d04de3da412f85fb0c622932396c30901fe019438a87130f1a1f243f3875902ce1cb47b48547067d1cb607f806100be3d5c4048ee8864f38e407f832706a63d741a0832f0da23d6c3fb84311eda3ca4355825f10e6293c13780610a9e1cb40b447f79c7203fc19383531eba0d0419786d11e221fd67ad830901fe3ca4381833f0a96153c7b6826f0d56097c527470381fe01848628f5721223daa193ce390da20cbc7888f5b01fe1fdc794802f01fe012c03287150f1a1f9c1938f6d0d561c0c5354327805e012c03287150f1a1f9c2a587f5064d202629790d08ffb1acc07f47f7888a10c453586ab1ed91fd602f830901fe0cfc1ac83c51eba3da43f5c5050a5217ec2ae432f865e3d823d1c5030d5a42223bdc52d21690cbe71c804f01fe0d34296832e8e4f4074844470381fe14ac35390a48da307c407f855302fd1056302855c87871d6c26f878d0fb505b61e1848482d7015c84740ff82da3d5c7ad8f651c7203fc0b58f6d009a1aec20a8f6a82d73d9435c80ff82d603fa20ac7211e2105ae7b285131ece14547b58f5b1e521abc36687031e2103fe7ad8e3901fe1054794816d1eae096c02f8ee9009a04547b2854102d60d042c2857f02ee17b430e86231ed23d9c29a81cb0b16201c0aa441582da3d5c7ad8e391eca03fc2a0830902d60d0419f841d220a1b447b58415009a14e4352906c8da303fc0b583411eca15047ad816d1eae441471c804d022a14542c2857f02ee17b430e86231ed23d9c29a858b02aa1d6c3c687fd0ba910567698f6c82db05b407f8f650a8205ac1a0830900c243ba0b6ce391eca03fc0308f5b0a8205ac1a08309067e10747698f6d1e52097c025816d1eb21e8c0b990c921da161c84d8f691eba188c7b582ff1ece18dc352800a82db3d9407f80611e52012c7ad8ed31eda097c2a0816b06820c2419f841d02da13fc28b85150a263d747b58f6705fe18dc3528415001714c4005416d9eca03fc0308ed31eda05b429884159ed20f14193416d82da0c9e0588ee882db05ac1a08f6501fe15042bf85ed1eb601847948ed31eda097c184833f085612ec20e8d491a8e0efc1e284851ed205b41938f6b0c6e1a9434388110ff21fdc2ed43279eb63ca47b6825f064e0f3e3548bae82db3d6c7948f6d04be04640e1816d064e3dac31b86a50d0e202440c877b03f20a02193c41503e23db47ad862f0d520bdc3688be521320b9c13640ff9c720f3c07f800f003e3d840b583411eca0d1c7ae851708a20c9a1e7ce3901fe011c7b0816b06823d941a38f5d218a3dac78883cf0a8614fc7ab8f6d1eb61c8611f86a50efd0f3e7b0816b068e3d747b2851706820f3c2bf46fb90361faa1e7c0ff003e003c7b28f6102d60d1c7ae851706820c9c19284a31e2243147b58d491eb6094411f83cf0c463d9c36986cd0d5e2e021e7cf6101fe1c9c02e90ca81ff03fc34f8f611eca1ae435d86fb1c710f2e1e58475079d1bee7b58f6d1eb605ac1a08f65009e0d1c8698f5d0a2e3c44128823f0df63d643bf87211ead1dfe12e8edd0f011c867b2817314811bee17b82830efa1dfc40d87f90e421d5c3c08f57016202dc08c8ee90df63a7a395c80f0fe91c960cd850907024452391c04f018a098c211872b21b103fe07f8e388e0713fc5b08723047e1c943818656900f175c3ad878d0ff91bee183804100ce0c9c0148403082e030c76b80d281ff3d8407f8f571e523d940b583471eba145c1838f5b21a614ec02d811506020d04849875510361bec3908b01064e01047888e9f211e031420e8423001a3db4037853f20c23b5c06847d78eb619543c688068e4714547b585171eba2d8401d87228e4f3d6c7ac816b06823d941a381771eba145c2c2853f1eda1c9c79440ff9eca150c0b5834101fe05cc2c285171eba0d1c71c40ff81fe432c71c478590521e1414640ff9eb23d6c79480ff1eda1c9c71c400b8b161a1c405881510361e343eb872f09be002c06d4727884614dc0b583411eca0d1c8698f5d060e145c3938327008202dc74f472784be105c5808f6b0e4e18dc352878d102a1a1a07fcf591eca150c0b583411c720d1c7ae851701fe1612580c403082e3c447b58723818a3baa07fcd491a8e02dc07f8e9e82d73d940b5872300c23d5c02f8ee91c72011c7ad8b0121a61ae40328f6d0e2642f43c04b019eae3d6c79480b11eb22c0429c85351eda3da430e854106c210c42bf84e50d252c0612d811516020552391c16b0e463d92868c11521a1435631c869296c3145c28a91031eb92d6e289858d0c2a172a3d3c7150f1a1eac19647239c723d847948b5b1eb6011c869836708b211142278f5d16c2434c7ad8301008e150c78880c50e463db4211825f0f4d1c8e7888f5b21aa41843ce8f6b0ff208fc2028722a1ab3c448308f6b0a1a101418c50618a2a18e433b86710d320894168824a96b73ca471c8f6121aa3d6c02390d316b6) (ReplayFast.packedGroup 6 0xfcc1cb8fc30a22449c79251319fd23a0c7ee913102ea05cc7b88fab1efe00c429a913706820d447e180410a2e1e6479284031ea6031411d912501a640cc3ab51379fd244c40b98f7f0a6a3a0c02681751ee200c489d8faa99af335c09251319fba3a0c8988f7f1e5244d2898ce83226244d60598f0ca2633fa429a8e83009a3eac8989135226e3f4c1ad8fc3006644ee032870d22731f548928f52a26f3ffc7a9513582923eac7a9826f04b62912898ce8306820d441a58fc31fa6010428b87992262017c21d8d46a2670ed478647fd8ffa3faa884cfd31fba150488451319d0643b47728fc306a23f72897c54f02d1444e741834106960d1c889512d835e4472895c6110692157285fc37720ce42fc79651298d663f9a893c03b047604aa892c05704b61c4a891c5230289448611282ed04d9447e1669012a23b14640a1511ba09e1f7c2ae43f987f2441a88cc4a318a1445e3d087050255444e7ee8fc30a2e1c82887c5430a3243c40b481451a92050a886c5250289442e14d81bca213189c2c151058a4a050a881c1af02854406819874ca1ff1acc2af4f45872e0fca1d5c52f1e890e961d2846f075543ee29d805b038e3fb2393c5050e4e3fc287cd05d06de11ac1e350f583c215248204f6183c23d82824d0491fe1036606280d8a1df196427e50eb85ce0bf23c3c7630f0d438e26890d8a1c31a1c3e287e2a1bf063c27e50db818e00a286cc1c90bad42de2968505216d434e25f8100a1a340742ac50cf86f63b8a865c36f074142f62508400a16314043018558a14b015c5274e398a0a38e27a2c8090c223d12381d0670bf21c0a851c5010c061572850c5e50c5d425e28186b10abd3fc601b8ff0a12b143418c5093897e0bbc080508f8a2e0c92842d067216615827ffc25b1ffd41b61e6836f20d301a404550618a7e1ad486a505d86de0e8a2b1c74708d115862b184cf0ac121ce3558872a0ab1aec20d504d87b229a2824d01d20193d167a2900ca08f4034282803b0fbe40ac18c480980a6202281bc52f02a54036282855ca003151c19f4fff9e9a442c7ac4ff186fa3b8a7f6cf671e993db628186b10ac53dae2b986b90d76190c27e4f699e9a14ec0e28f678f561d6c0a94f6583b63d862a48168960311ac5804f5d897219d276dc54f067d351e2a0833e8143028437e4b0188de0f22439c52f212d20a60269094903f0d348504817857e3fc2408c52f160110562808414862f0bfc18b47ff8a5e351a3fac52f0fe91fe629988728fb701343bf44d580b213523ecc6c91fd91f4616090008e430c1c39047258bea1c923e4c05b22191f1e18090a28f67016c8494009822600223cac6c51db503b606e80ec81f3037c07c40fd81be03f2367c6bf0d9d049e0898126825b044c096412582260492095c113025503be06e80ee81e3037407840eb81ba03aa189c2ff06250c5617f831486370bfc18d40fb81be03ea0abc11502ad053e08a814e86630c041984153822a054a0a8c11502a10cce18083328e8f1e543a3473b8f2a1cea38ec7950e391e363e887b28f071e343c147158f1a1c52006c7c900191ea63e487a88f631ffc3d8471b8ffe1c6a3bac8170ee91e2640f87888e03207c38047ad903e1eb23c5c8290f151f163fc881089bf1f6c26f47c38fb2137a234c7c708d11f063e284688f171f0423447898f8611a2146c78b05191e1e3c4828c8e031e1c146400d8e0200327adc05507f53d6602d90d89eaf045c84240358a1600d27a6c05b20d1024e07180928db31b1436c46d7860e415220cc30708310e4e2a18392818f039406346438d8e190a0b4c11902d103d607080f4828f045c0a34145822e05120a0c1170281050e08b814286470c1c1914329860e0ca22c8c6c90b211b5636286d68da71b1436a44018d8a1b4a19fc309067d0c3618684008203038c08046db8d8a1b6a192c30706490c8618383209e53017482e4f1180c240da775c30720993ba6254900c8e430e5c19241c185420a6c13541558a5e04543908154837706ec14981c09dbb11bc1e64ed78bde156274fc5e50c6138e629587212151204e28e88129a930bb47ff47398e720a343e8878a8eb71e343ad4317806e01e418b4d47822a059c0e38f4c98a30dbc1d3472f8c6e108c131872e960304540e385fb2091292e7a2855c94931ea43e487e5102b183c2ae472f81b61a1c87a872e8feb1aac3c087219e8a157a381d0b30ab911ee23d843489b312fc210c36f078d03fe71c90e301fd107e2fb855a81ff3d6c71c8f11064e0d0407f83531eba0d347b08b011e52031420f841d08623db412f80db0e5e1e3440a84d8883f0c9c1a080ff1c720d347b08f5b1e220d4c7ae8f290e060c1c2a9833f0a4e152c2a78f6d04de3d5c0bd825f0e42423c3fa841f0842115c2288a4b14921224261840716c31f343dac81f0f692c0618380ff0d621aac7b58f6d218a10c42a5833e903700cc032480f81ee0442405d00b05f10c9e71c80ff10360c9c20e84311eda3ca47ad86ab04be202c295880e94d704540e581528ffb101418cc2ff06311f9e2fb855c864f0c9c8718e38864f3d6c19391011c710c9e71c90e3064d1c4e08a8154864f1c4c3e487590e2a1e343f3881b061203fc79487fd149e3d5c030854f064e0cfc7b6852b2149293e08a852f18a10c9e40d854b0ffa1c543c687e70612))) (q (q (ReplayFast.packedGroup 6 0x44c47e140d58e1e33ec741802f007e0a0c7e18525072e3d5c0478329046203a420180d485071c3c827902b1d0600bc14184ff0a321ff41a98fe6850700fc38883b105ea051c0a1823102ea44a4141482983523c947d58f0d226a3f7489d8f9903220bd4741802f01563b340d78f71047604943a6874f076209c414190ad225106a67418f0d0352087e0598fdc8353087c2678f251d063eac0d48f7f005e3c34024914322763e64527806510521c3c0e1904f043a06440928f71035e02ac766412584760492527d13b1f323c948a1821f09fe3a0c7d5802f1e1a030c1a08a4f1fce14f485685830e1e1c340ba904f0faa3dc48a2823b0386335a527c34109fe141428385031f863dc48878fea843f3c94741802f1e1a012489a8fdd2286087c7f38a4f00ca02ac1a98ecd1e8b3f0c2668f44949f06a47bf821f1fce3a0c7d58f0d00921c343ea8a4f1ea5087e89a8fdd22763e6479291431d0600bc78690ad0e1e1c3482787d5043e070c8a250ad9d060124061806501563b3488990aca28b06a47bf8e831e1a012406181530a7642b28a1c0c30c3e44ec7cc5135a26a3a0a10fc21f043a05d40c88f0f1ee145063b78f2c9e8b0d8c7a250e38a4a438a89dce8301623c32899c171028941e635d857e8ffb1ff48938f708ffb13fc29285230ffa3f0a212c7bd08493fa6020832283533a0c78681a901623e62798c52500860ca20d4c0c303b615240d48fe702e618747f4907908b23cc283cc0c30c3a41e27f4c0c30a92076c0b9861d20f2160a0d4c0c31e1a3a0c0d48fe906aa0d347ee90ad87663f4a7f4ce83009202ac7668fe91ee200c40324fe99d0605bc0d7803f0286149440d8fc28353030c0ed85491d063c34024870d1e4e3fa47b8816f03513fa6387904f1f563b7c792470389e6138c33b41a982d201847e9834d1031030e0d48fe71fd21c0c8998f710a0e14a43f380c31d9a3a0c0038e8301863b340558f0d0fba02e48568fdca267030c7668e83000e3a0c0618ecd03523f9c7f480b901563f7478685f7215a1f743818fe903523f9c294855d201a13fc2818fc31fd60d8c887c41721c7010c3cc50ad9e4e1c0c7f481a91fce14a41da90671fa53cbe80e8f2c8e07030c76681a91fce3a0c1aa8fdd069a1c0c7e9442f885e3cba381ce83015644ca061c1a91fce3a0c061834106aa0d341a98fdd1fa63f0c0208397227a3bac19184ff0a423dc42018feb00623c947a98241018a034e069812a81873a0c88781a91fce030c7b88507215a3fa42948e8300ca09c43f287e6818742b474180c31e1a012403280c31e1a3fa40d48fe70a521c34138913b0fe61f947cc85fb21c61572061c03f0e063f4c184811700be019c01480c31e4a42b474183b5077e45047cc81af0d36420c07484ab07423d5c1188f530096019406890330e2145061da8fdd017a3a0a89dce83009200fc0d48fe71fd21c3413887d50fca44ec7bf913f839640da89ec3570e4144ee7f481a91fce14a40d7816f028613fc2918fab0abe1ac47f550ad8e3e3a0a381ce830e3e42b474145db8a521c0a0d4ce8303523e6405e8fdd016e3b348988fc30066176c1da8fd3222642b67f48533009e42b289cc5111e5a3c3c1bb81910d3544de0948748a263145c1b2872180821c82887c04b1ea53b960b8910e82db0efc0b6432f8a6a0cba2edc5db1e191c7e0178f24835b08f40d645db83523e640588e828bb3176426b85da83533fa47728ecd035205d40b98f711f563dfc29a8f25047644e4741802d0e3e1d24092807501a203147a943178a223cb20d4cee503523b3489b8e82835b143c09541a9835a06a47b88e831dca3b3401686270b0e1aec7d58feb047a143c095874d07620c5a896c53322030d1c83343179f563dc47f5823d0d3e094451d828308ae1bbc51c41d78e2a01920d6c1ad1fba0d040d48f711d063b94766802d22023fa41b2835f1f863f4c288853302521d243cb83171e1d06a67418ee51d9a00b40d481d70a4e15047e99101221342b474141d78a3206b47ee86270b0606b47ee81a91d063b94766802d22023fa41af8fd30a6642b20d6ce831dca02e476641a983ae06a40d68519022e3a0c1a091091f860c1c0218eeb028a1e6420b824f04520dc427e85411fa60d2c7ee862708a2161a1b8c3710b2144261a08e8306a20d1c88441d78a32050c0a0800f225a3dfc2a1816921e2075c112826ca25b14640a180431fd214d47e18ee51d9a4404741912d0e1a1f540a981c3226244de05c8fdca263189c10d512d9d0600b40328351068e02ac7ee91331fa53b96741913b1dca00ac018912d1ee13b967d591312276189c8808fe91d063b947bf8535227a1c34032834122263f4c2a083b50b063c3428c81cb1ee244dc0a9513d9fd214d489891010faa3c9c0a981cb1e1a0ed47e9911320cd3b967d591312276189c8808fe91d06150c7948f0d227a019438687111e4e0ec47ad8fd306be3b9481483930b061a7c12b8f710a2a09fc11e8feaa27b150c1a091130b0e0e4c2c18fd30d3e3dc427f851520523fac12b823d02563d1e7a3827ea2033a0c02680491efe3ca478640d3a202034a89dcfe902e63dfc29a8e83009a05d47b880311f5644c4313913702a6072c78683b51fa6444c86151379d0600c43aa8759209e09c40328341226d444e7419113068e01047e15137899a) (ReplayFast.packedGroup 6 0x328c8bb81e70bea071c66088a30af631641a3889e83930a5415381bd06ca039c0728117005211cc241905b075203844428835039201dc66341c9852a0a9c0de84730906039c072836520b60ea408b80290c12047c094829d22f2079c0e4436582520a5415381bd01ca0a740738365032e21240f38119112e00a2424c197039321f4419848301ca11e407381c9023200a418483d0832f065c8ba8cc6832f065c0cd8d4c839321240e481c51ad12126241847908e611fc66d81c7099520ce07380e301510d960948295054e06f424180e5053a11cc07380e31b0a329c6c48d3f06ca06741d48307005204640f38d5110fa072c10fc0a919bd04a614a82a7037a120c072847301ce04a46c28ca70c1234fc0ce8365074e0ea41838029023213a46a8885b043e00d46bc87490a76016c3ea815301c621241dd809f19bd0d9669f819d01ca039c442837f070235f46ba830700520464274832506ca05e442d4609994e361414a82a7037a120c07280e108e6039c08b905b00520ea46ba8381110e01d441c435b868e31ba094c295054e06f424180e5053a11cc073860922f604a40f2835b022e416c01483a9061220cc6518c97196a32e40298f69068e3162419c19b111621f21adc29d052a0a9c0de8609025207948bd848301ca11cc073883303360d6c43e8029060e0ea4445c8850702355c0e28ce49067328c64b8ca1038a066443e435b853a0a5415381bd0c1204a40f2917b033621f41ad883307d207ec445483381c2066c419807711090d6e14a82a7037a45ec094860910b613a4241847908e60e9c1e48885043e0d6a2dbc0e501ce45f2094d17b052a0a9c0de8609090611cc1dd83a7078a0eec07280e70b6e066c442835b06fe0c1c82d8d5f1b7e00a407f853b00b613a401a83250e920d0409445b7877603940738cbd0c1645fc6508199110a0d6c183802909f613a427884f710b6222c2db8324a2ff0f1465c83bb197a0394073811720b600a465a835b068621a448188ed0af60daa8bec143022e139c014488581ca039c442888700510d6e1ad837f06f632d21adccbd070236b210fc48308e60d6c10f832486b70d6c0bc460981ca039c08c80290c1245ee66380b7190d18262398483060e0ea418491790332142c443917b196a32e401e86091982181429683452237446c004460988e6120c18383a90332221c8bd8cb506f6182465e517b81c206648bd46098c361824446517989ce0c2418380e122f2066c443917b80ee20d28bcccb519723284284814302e23164660803306a6013c302852d213e15728bbcccb198e140414a82a7037a329c072829d01ce328c0f381c710fa0664650811720b600a465a83091972016c1a2881090fb0394073887d10f600a28bac199194145ce07380e520b632d40158c5906a615743f2827100ca02c40278c97076a32e23cac4a505a21e528b8c07b01dd45be0ac817c8b6f15ec0bc8117005204e427e45ad8b5a16dc27e516d85ae12b48aa902d0cb245a28b5c30706160e828b4c5b50b5613f28b3c65f0cda13f28b2c4b317ad458e27684e10ced1f4e2dd83a88e3b123c8b0428786de020c1d041a7817e1c743e940838a421e6404180f48347069c14381a2a2af08348ab447b897611ec1e841df87d2077a8b0c2bf00ea03ba8afc4b513c945761b783a89f6f3edc73883471f89456e1a183511ca54566253866322a9455e0ac81e8a2ab0b5c36a5125895a44928a8c2b303e645428a9c523028d07b60ad817683d307b414d81e8a2a3060c0d2514f8b760e828a6c15904dd07060ac81c103cd452e28c8146a2931b7c60051478ca209128a2c2cb205901ae1ba806aa28701b40cf51418a3e050a85dc4ed21751db631f830c8e8b1d143b6513b82b2079a89ac5230a3e1b6a894c18303ee0692892c2d72059444e2bc817e867b0cf41e547c38cca1b52006c00d0f85443e2dc85af09f93f7616a8fdca21304bc12550f78a8615fa87ac12f02ed42b6112824ea12b14743cc500389421b527f5c4b701ae19fc8014fe78ef21d027eec4a11f311eee39d87ba9fa706dc28f81449f870a641274fab80ba00a27ccc5bd20593dfe2a2869290433b8433b4777857a194406682450eee1dd4385882101e21b3c036859303793dc615081b89ec30a6c0dc4f5388ca0e227a2c7b7080d3d0e17481ea9e4b3c941c24f2b8572124403d80cd01e13c963d887369d0705640f24e3f8a320502335c079013e07d407e866b0e361d0a717ce831c7e016c02c8e2e9c7f3a0c71f80571c653a0e025804d009e3caa414c0651e860cc238fc51721ed03560d6823d1e8d030e741871f018603541e28fd31d060eec7ee834b105202f47cc48299e4a03547948f7f1052030c74183c521863f4a414c0c301aa20a47414f2581aa030c7418f251053013c4144f2581aa030c4148e830e3e3a0c7f3834d0a5a4422786c05d21e9001e00380649d9b1da40e94cd787ba4502527c61b0b0520a61e28fd28ffb101484a44db8a4a0d8c390428380ba3d8213ec25b04f9087e1d983a6835301041ce832481b300fc0a140d59e1a3a0c06a821e81431c3439487d50e1e0454892825b018a136c0a780a101b1035641481a91e4a3a0c7d5802f1e1a01248a1913b1f3202ac76680d500ca42b47f383531e890356387904f1d0600bc06a8f7104763b7c0958fe70a22)) (q (ReplayFast.packedGroup 6 0x14f40e448858a26160a13ecff104fa02b40588c5884fb3fc4094907918b2325c442805f00ba32e46518c9f195e1ecc3ab8759076209c4657804701c2038c266811105ea326413e802f047e01946678341068e431465a50799fe202dc05d887f18fd3fc66538c6f017221fc6be4f6b86120f1a7b4c69104d938fe2f281e69ad30a9c14e80e701c602a41e281e68e470cac3914d5782ee160a68bc5130b1a185429e87d90b91340e32c864299ab3c44665c29d05463b4c1364cc18cb21b52650c3b519e12bde3ec85c69587144c14a84730b06161c27586bb0daa171a557cff902a51f6614a84730fb12a7629e82a7053a17ac1dd81e4918b31ec1a28c76913f227c1a983551b59227e63f834f18ed1fee024804b19a904a609487fb10fe2212445c4f30b9d221605e80b719791fee43f81290ff6316243fc29501c20a740718849899a0bf40884723890611e41e34007805a001a2fac58d20c509ce6ba8d7d0a3a1c8a094c1291b02329c1398c6f06aa0d346be85f51af109ce0948d8104e600ac6538c6f000e21246b8487d8a0a141c6ba80431a7d212613887e50e1e413c81588491aea14147f88d7d21fe14a42968d89076635e2424c0431a7e3b7c683427384e604a401a80e701ca21f4424802890fb04a465382a7052a045c0db8117023203840bc885b90b601d441848499b0220d46ba83091af21414653803718de35c4359881e906f039407384f920f920d628e83630e470e54192427384e6329a1adc36b11d904a6653827301ce039409487230052142c01a8621061235e41838d7509ea144c1538295053a11cc151836906361fc435c86d51b2235c42e481b707260d6c6a8826b04ba2312391c1290a1600d428982a7052a11cc08b84f7036e1c8c31083690b921f663f886d48e470a541538117036e04a401a8513194e120c2398d7d0e4635d41d1837d12111c8e08b8d3f052a038415183671a0e1e6420b8d8d04a6090441b807510fd173633186d48a1703940739110832f13ac2e74129994e0a9c14e81970a7a150c0f3812918dd09ce6be80b918dd065e0cb8035194e31bc0cd82730637144c310831a8337341c6ba829508e60a8c23f86bb1b1a106c6b8824f080a08fc5b84197806a329c1538295008606dc6378197033609ca10fc015002e144c151847f039318542c6857f1ed6160a0cdc367052a11cc31083950fe21b542e641979a0e31bc2a185410a7e35442858d788253039c07180ab043d00d609481971b0a329c0e48d75008631bc0158035033609ce05c8d7c8337360469f8c6f0bea35e41a68272806b010c6538d0718de005400b8295054e06f40cd85f5006a35e42a1853f1aa2142e6c887231a4d066e1b38ca71b0a34fc0ce8d07052a0a9c0de848308e60a8c1d38d7d08320dfc20b8d8d04a60904555403586ce145c69f8d85006a1d240ce850b0226341c14a8473054617d46bc819b0c361fc436d8d8d04a609043668aae83370c046c2848308f211cc23f87d91b1213f42c58533033517d61da80ab19bd09ce2fa80348393065c6538d8502520a5415381bd090611cc187850907020ea40e4819d1a7e31bc015883504e63cb43d0871518de00ac0034273854e0a741518353068e0d446c08d791afa38fc1d98ed3076a05c481d8d891b2209cc66f8d711aa2072c12e8af6906b31bc14a82a3026a21241a983471b0235e42a08835049d21261188d0700563cb43ce903300ea03440628d268fd3012c69341c988e6120c18783a9032e329c6c2838102520a5415381bd0fd231bc0e48aab026a285a41ac3412135072668380e112c207240668ac315960d4c1a3843d1b02351c6bc47e9861e01140944197832e321c0cb80b7198d065e3f48c59032e1fee05d8c7e832f1fa40cb8c59077602b462e47f18a2a41e23f4c0b7032e1fa40588c968fd302f41dd8cbc8e4b0e041a98f2c8c1302c467645f58e9e09c4003431b86d215fa0e4c0e112c203342278aca833718d437c4197833604a40158197063607240cc850b1e1e1d243f98c8b0386162c2fa85d70a660a9c14e8c5918f602ec81d8c7e86370a9c0e1829d1916162c2fa8c5901761c9463f87e920761fcc86e8c7a839331dc0218c68832f066c094802b0636065c0e4850b1e1e1d243f982a7053a070c05e80b7197a332c81d858b0bea175c2998cb886370a9c14e819b03d6070c07280e720b602f405b8cbd19960c6c81d858b0bea32e4299804f0bae419c3d487fa863732d41a3831a86cb0ed46ed431b996a32e41a883b51979072605b8ca08337066c07380e3015a07240548c5c839302dc0cdc295054e06f40cd8197195e328414a82a31932092c11d8ab08337066c66580b71915066e239848301ce039482d83a902520a5415381bd0b1617d418d819b196a316428481c9194605a4293854f0a8632e46608347009e45cc2ed8cbc8337066c3048381142d0c6e07380e520b600ac09a83650636182605b8c768b6f10c4136431b833603841c085090e4a2a744b08aab0fe2071c3cf8f2d063603346818c6102e20d4c68b43658bea162c07380e520b600ac65a8c590a120724651817119820d4c2949173082a32f43ef902b219d07260e38535009a201c0a94129852a0a9c0de848301ca0a7423980e702520d9408b811f20b616dc304802907520c240e4917b033645e46658cb51972) (q (ReplayFast.packedGroup 6 0x34fc3d087058e0a002243ec52d01c200fc69f8d35008235d443e852d217d0e5e13e8035072e35e46c4804f1a9a00ac6a24d4d890611e43a883c69a8b14b401a80e1007e21f469f85db1afa0e6469ac08f032235121cbc03501c202f41cb804f0a5a34d46ed83990ea2023c015803f0322353c6a2d137001134d6296803501c217ec69a8cf520de023c0158041007e06446a18507223534d6296804f216a1faa1cbc03501c2372c6df83990ea20e5c047802b007e36a40c88d450fd641440044d1b8322024267ac399073e36b2663c02b006600c46ba8d3f073e06d40484c878a0a3cb25c8cd8106a635d2563c1cb19bd0d5e1ab83951dd5288635c85848fcf00fc3f349b9808602824c0c3690d76161a2dbc54f205201842db833e8fcf147c0da81428ea30e64837471f8c46144c2e541d781ca039c27a84f7005102860d89140806b1c7c6eb803501420da46f240a1990e00d438f8dd701420d746e340a18a5a013c0508db5006600d41a090c1009e02844dc8db481431c7c6eb8363006b1c7c6eb8035001e1d446da80a103ae33d402f8dc7190e34d41a68de52262145c8628cc70f32346c6fb87e7005a100c0628d4d01a7143c12080d28fcf145c8988295054641e41538295054605d40de824f1ead028601a80a100ba075c67a40a1990e1d446da871f1bae35941cb8cc7005a02843f341d7990e1d446da871f1bae0e5c0eb47518ea21f9e38f887f1bad1d466438d9f006a1f9c6b280611b8e017467a80330e3e375c3a8830f008e003c070847301ce0194387870d209e3c9c7ad8df30c3e13341f9915d011243240d78d4c8fcf00cc3a880a182921c7c6eb80e303e200d4023829501c20a7423982a3099a04446cf82691a6a40b412d8b91171a02845228981200a1b8c1088217158d02860328d9f0142346a3a8c035001e007c38f8dd7053a0a8c6438353068e00cc6f28dc70a8233b46b28d35144235343f386270fe2367c1348df704b6035434f86a50afe37ec27287508fcf00d402f87e719e9288601a805f19ea150438f8dd704a61f9e0588d8484a7146431381750b05075e0558cc6806b039c1298de5190e075c01a8cc701c61f9c6e3852d069a013c0558cf50152070c0ec90671ece35923f3cc8703ae331c38f8dd7076a02ac67a41d784a6379438f8dd701c2038c1cb8db50a0a075c6e383b31be628840158c8706a61f9c7968377011e3ffc26683f3042a04423f3c5290e3e375c1cb8db50a0a40ac3ef87e69443094c6f2871f1bae075c6e383b31be614a418483971b6a141407280e101ce02246768029076a06446b2811719ea353402981cb007a2aba0ebc2531bca1c7c6eb83971b6a141407080e7144241f4861837703ae02240c881af1a9a00f4896c3170f421c1478741d7a0fa1c7c6eb83971b6a14140158f2d190e1e8402781d6a18714b438f8dd7072e36d428280e101ce022c047802b007e06446438d4d009e3c3c4dc8748872f01041cb507d869a321a1cbc39720dd28861298de50e3e375c7ff83971b6a0d1438f8dd71ffe0e5c6da837704a6379464385050a5a00cc5108f2c9fff0a9c14a80e101ce022c047803f03712886027879713733c9c8804253990e1c7c6eb8fff226236d407190c320fa359402682531b8e0d1c29d8f4d13721eac3ad81530386027c83a8cf484a7359438f8dd7054e039414a829d0546039c18483b50766150467a8df303de072c42f8029007e426c6a68d1b1bee094c1208a20a0fb430c38f8dd71ffe44c46da82a7052a0a7423982a308fe150c0b4907d061240ec6768627007e160c6a68d1b0a2a37dc129841b048243fe2028a36a0fb430c08c871f1bae3ffc8988db51b8e41f41a38d85054e039414a80e101ce2194014803f0372285404781ff07d229a2861c71f1bae3ffc8988db521fe361468d90c31a9a14446cf91270e923c9c0588cf5076a0eec6e38df3009e44b2861c71f1bae44c46da803301ca039c08b803f02e200a46b28309009a371c1a390c2a1ff1c7c6eb91311b6a05cc0ba8d651a9a367c02690c90e921d3c3ea82710f0237ec0198065068e3b4c6e350c98a22449c68d4fff8e3e375c6638fff1b8e0ed486450dd887e0fca7ffc035198e039c071832b20fa359402d853b1ffe3d343d5875b02a6070c05490c999ea02ac6434fff806a331c64383471ffe36d283ec48308f23ca486483d09fff039c072905b1a9a346c6cf823b052a0a8c125871f1bae038407180ab19ea02a42668111041629023b7c76f062d33b607280e702320184014471fa0fa43fc6a68ced198e0f4c07380e321ba361488881911ffe017c38f80a91b6a070c0ee81d9007a14446f98d650a6a321c0268aaf955e3c3a7ffd0dd1b0a0f4c897805d1aca371c643834b1a6a3ffc6cf512f890611e407380e3015207741e3471f99da331c020830707a643746c2911101ca039c071805f015200a428581dd041208146f9871f1bca17e443851118906038423980e7011e022402083a0a1ff33b4663803f01c2039c86e8d85035e022286ec0bd190d41f664380b319e941e612781449fe3113c7984ced8172321a667c54b067d32e6280855c996b01848974c978ec61e4a62ccc9718b202ac0578c7e98b331640598cbc992f317464b80b919d932be07080e30221328e17a8110993f18841e341c98a26007400f82a308fe) (ReplayFast.packedGroup 6 0xc6c016802f193200d406d831b006200cc30480491a85182601a80db0a67038407381b501110c6e06d803504fa1d4418d8722864f05c43f3431b84fa0cac0cd80350012144c23c858d0c2a0c6c2e385c906ee0e640da83270cea143405e8d5f0ede33d2286c0e701c6078402e80a88a0f02f43044327817a0c9a18dc0db04fa00d407080e7011617140444317803e41aa139c513054e0a742c686150a7a160c2f582730776056c0f24273890611e418d85ea8337002401a8507062e36240cd81c90251066e01a85070a1a036c0cd8d7904e6204c6ba803501c2039c045808906ee06440da8d3f0a2244b218bc0350a1a141c18b8d7d01b6066c6bc8273009e038407385330172419c65380b30f4a204c0448cdf2056413c6ba81b5227234fa286c02d198e329a283c3171afa00d406d819b1af209cc00485070a7e1fa4285450784fa00241b38d7500660c5c01a80db033635e4139848308f2141c51383c7003a007c01a8513052a11cc2c6861509fa1d2c31c85c70b9236341bb8191036a14348968d3e944f09f418b803501b6066c6bc82731afa35e4027848308f2038c0598cdf20ea0f1c0e181e119423542283c3170336120c23c83c7033635e401a80db04e60c5c6be87e90a0e09f407180b319be078483a45078a0e36423f4cd910166337c02e85079aa21f24693431b814a0f2218bc00906d200d418b839904f90c5e01a80090c42141a139c341068e0d2c139421f836a05da0cdc19b00be337c06d80350156329c05987511af9066e18480db19da354402680090a8200d407280e101ce04a401481d7198e435c08b8d751a7e14440cd80650e1e40ac82783171e1e0ddc68d419b8a260d041a88d7d0c420e6457b40db801200d400781290082036c6ba821f068e0d446bc8d7d0a82066c18d421f801e04a406d8d07007e34fc0208d75005635c43f48a27213a1d3a06dc0350012036c10f800f0252120c23c83c70c420e641b48506906720cc31083990a0f13341f9421f8012141c2a180db006a120c23c887d03c20f241b4821e8a0f2b1c01a800917222a742834b91801e0d7c0588cda953b18842c68a9c958f01340a480db006a00245638ac3172214f443e81c31942335605e8dbe994314ec7f64b918292003c1af80b119d243ec67c4b458a7a087a561c00f025200fc310839906d22b0a563c00f025200fc0208341106618841cc8ac382ee2b0a419c833068e0d446df48339b520d2c6d6435f854e0a740f3883281b7003c0048035090611e42a080db02920d7c1b0821f1ad20f3243ec58d0e5318542f540db8012003c153829d0e52036c81d8cd481b7036c004800f025200fc43e4a278a22449a43ec00f052a0a8c76983610496332c05e8d1301fe37846988d990ff708ec12f8b448e53002401a835f0a0f02f46af435f8a82003c094803f0c420d7c39440db8012003c094803f01b6141a394c1771109036e1a883411a8e00d439480db1a251ca62a087058a2618841cc90dd0afd036e03183510682351c20e80ff1da614446f08d31018a3664893825f0e921ca406d4507801e04a402080bd0162141c6d64009806a09f4004834110262e44382834d06a6227c3fd8da88e0b002413e80350682204c5c88db1068e1c146e14397822e00fc0144009801209f46c083970e0b02f40588ca11ba50e5e01a8dc3072e352c01f8704872f013c1cb8db1006600d40708511017a02c46e98cf107320eec0478de9032214cc89b8f0e8e0b02f43a88dd2872f00d41b2c04100930e7c837400984fa00d407080e700920e5c004802b006600c40178cf51a1a024438281b5064d00261cb804910fa09f4024839700120c241b28ced008236b46ba87fb8162141e1da8ce486cb09f4024839700120d9401a80e501ce1fec82d870501fe376c6be8d5f0a0e11fa3fdcd691aea02c467247058a3a44f21b2c03519ea003c8374009872e012413e80350012003c02f87510e0900261cb804910fa00242828397009209f4153829d03ce0d946a88d7d1b12132c01f817906ba0ed45638a2689971d4401a43659ad202c466d836508ff01344084009872e0124184827d19da00fc43e8009054e0a746be83b50995002643e830919da00fc01a80e1016211fc3ef87e52056413c1388cd900ca023c3fd8191076a002407f487d878a0ecc382c6091af9132e0f5817f196911fe23f83650fd6337a23fc32b012a0d943f5903886cb120c23c847308fe0d942654397809209f41cb8705008200d407080bd016635d466f83c51b1214a42fc900d0fbe40ac8278d451a6a023a382c39704fa1c1401a80e101ce02f40448d3520463512382d06f04f90e5e024827d006a00cc0178d0d06b2204a024c27d006a0e5c43e8049005600cc018802f0e0a0e7c686470581c2039c04881b51a01012601a80e101ce012405e808b0ea2022466c8191036a1e84382832699b30ddc6438cf4809300d40078cd91a9a0ddc024902b190e02f467a4cd9807e003c0c88049209e002405880bd19b20eec193404980921e9405880bd103233a41dd8dbe8093039c071804f009a01246ad8ce903c202a26a6c0e1011d21f643e8d789a8b0ddc1cc839f1afa3b8c6ba4d35806a06440da80091a7d331e07080e7198d21f6027803501c2039c663803501c2039c43e808b0ea202241bb839f1afa06440da8d751dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x44441d34d57a02a437c1564d5185be0b6c4ec4d4f83f207f454f4d4d807e44726a5c03f210534fe16e8d3e9a8b01748784d438aee18c269fc2db15f534d611482ac9a63035c07c4d279342132c6014d1b966e027c4ff4d1789ca138434c4d13894e03d2686c30b1ed5341e7fb82f89a0301041944a2d83f228b267cc63f09f933d618e83a0991f167c6474cf1896e03f2676c2df01f919761f2865c99d3084c0978ce58ede092a66fcc4f17ba116466dc6e11899336601f910299af035c25b80fa99ab132c60b4ccb80da3142663c13702fd32e624d9160994f07c40fc81fd151a2cec572812f030e3fca650c4fd1932327e0b2826a99331a2c34784fc991f01e40d24c8b8bba178427e4c838c8a19a43678493185931fe0818a0298ef084c6354c73823e05fa637c3eb0c6131ae097817e98d312ec1e64c65830e06e22efc5df0bc613f2335c2e50cd531861f08cd683db08340f647f985d21fe20ebc34903ad31762978cb88e4f0d243934b91869e4122287c345216d020e2908082872f14a41cb421f8a1e087a5a2c04f22011f4e25487d295ef0b3c127412580720492563c04d227d2b0e15f889e8f3f0b443cf472385861c8a304c49f0c111ff601d87fc953b146489947c780b21f1a419c4bf106511e628f847894970c246764a2780864412510c4ad22a9237e0308eda918b010c7ab489f893245c244ec499101645c243fc2d10cde093a43ec15920fd217e15981fd05f1020e19084ab0105212624a916089971264265483385e2029c08044338a9610cc19f4815902a13f436382291ff91d461138750902b05742f1901a885310a407d47fb83fe205a3fcc20f201e0bf23f4c2ed1d051f6617782688f3f1994369476f85420a4409781b88ea3079c0f580671f551d3e1668f7104991c8e24d80ee8e0b0a6c14782130b7e06f2304c36f07ce0e9a2edc3dd017d171605f87170e323fd43d68f5301f9160625580f48a67171436c450d9fea1f2c261450b8b7e141e1f48c50899701dc07741f385b607cc0c182f9051a09640e64479807e06d40a3439b871e0e6c24243ab809a40da1cbc5011dad0e56251836f07f10d9629f8a2086c303940738396864f10c434b42738a3642ba10fc2410255075e02d85da82a7292c0a941c987ca19d206dc25b02a902461ca85c68013002406d834101220d6463b836119060c240e48ced04fa318401f8c6918de075c645821f0fd5075e004827d01220c2406d81c919da00d41a0835918ee0d8464185050056318401f8c6903ae323c28d8c6f06ba31fc308858d20c618e4649852b201a087e3ef904f04e507261ac8c7706c2320c2828c6f06ba31fc1a08c6b075631741e28c6b068231bc645881100ae31920cdc26d1e21036e0cd800904fa00d4409809101b6320c43f889e81b709f418485130a82072467680db0a66355a0e4c54104fa003c01f8d470e0a3b4c6498c6918c2319414a82a318fe31cc665824b04be08ec1ef84411695066e004827d012200d414a82a30336320c63281c900be3b4c6b48c93064e31cc6658c6918c2092c3fd41c990fe120c23c81c9168a0f320e4cc5d10fe31bc1848483054e039423c829d01ce33b463581e5038a227401481c90799066e004803504fa21fc63f881318ee31bc04885530c22066c282800f06ca1f7c3f5855d191614ac80084311925066e13e8309006a33b410f4091852a038414e80e3109200240cd8091006a09f440988c518ee141463d852d18de120c23c8c7f22561f7479383c707923d342868c6a86cb413c01f8c6118d209ce76f8c72843f036c299817914d1024604880091905066e0488009006a09f463d8c8303360d941b5419b8a5a002413e8c6f06820d8c0cd8c7683af1ff412091168337141401a839901c21d44047803f032231a41af904f0fbe2052048c035090611e40488369033618541e3419b801202441b38c6f06d2066c10f853d006a1634004836718ee0da463f827d06820384073827303ae06d401f808884e709f428986bb0b0205dc08b81b5007e051c2e4827322cd066e004809106ce31dc1b48c7f04fa0d0401a8513090611e4193819b03ae0f1c31c858d20c609ce6398c6f052a0a7417e861305ee237a0ebcc7318d200f464781ad0e9e1e7c3fe8c6083370024649803504fa0c9c1b48c7f18de066c6398c6f052a0a7417e86130d520bdc5ef419b98e631a41b48c7f052a0a8c2be86bb049a323c309823d147502460048295053a0a8c13980910a860e4c3f8824d18de323c6348c7305fa08f417b8b58812309cc01a85130336002463781d7001e011c004803501c2039c13e8c8b18d6204c1978c77043e1d541cc904f012206440da8c6906bf00f42888f0e83af002401a8c6f0252204c0eb8ac3043d075e01a8129102609cc289800903ae142c3ec85c707320d7c10f8d791afa36246a88d7519be016c1a187f886370394073885f10c200a2139c0350c2a120c23c8c9e843f31ec63f8c8b18ee31ac1a190fa81b703840738089009316fc0454009806a012406d800904fa0d044098832833714f41398d170b06087c09440db84fa0c2406d8ced0336017c6b4419b806a0c2406d8ced00121504153829d03ca21f42418479079a00d406d87508093036c02484cb04f901260cd804919aa036c1848ced063635a4283819a8637066c02f85068093) (ReplayFast.packedGroup 6 0x1cdc3b181a29f8702e470f44298cfe0fd425b84289f57061c10281b89ed741d400790709ecf0f4c0808f61812a02fa3f0c7ed0fc13d6e1f58e649d073a0c0408e8317b90926150824903713d5e17482fc9d070b3454682111d060bf27a9c5bd1e1f3d8417e4ef385d23b6e10382fc836706cc07a4ed98a9217aa76bc2cd0cda170c3694ed38b7a18aa754cfc305f93a1616184ca9d070b3414c91089ccb0cdc1e54e1d87d218ba704d10f1ad213f26bcc2cd0b0135d61a28e649ae3209c3674049809206da69fce1d1d0a02e47794d1b88d611bc1e84ce59c3a38240578e4a99970cd425d83c698c33b646274c47861a1212622c75d17b92bde1098ed0945b089413441eb812a17940f5474f827a1d3a43fc511007a31823aec2f501010bc6104818705e21d723b0c08709563142396c2251aea3524363872c8ebb179481e475185a2320a2d4c5bd0f3d169e2d484d10b4d1cb61128d4905da1b246504467825e084c0dd40818102339433284671442199457289af00ea07f4168879f0daa164c66581ed8e6e1d8c0f681a288cf339416880810cca119c256825101ea06d436d4467810233944d786651dd2305c15a84cb0e6e1ec403b87950f3e30b42c985bd18920f741c3831108b22fe222ec66503e70b4412741698cca2882040c081145a05a407082cf08ce089457b824b0a4611746a48c4f095a07ca22ec467044a05a457b8645059e092c0408c4f095a21fc07a810300da35e48928593036a353c59d8a03185a2b948a8809f03061d743b0875f1fea1d9c3db879101fa03e46d881d3039a217c22e84630a6a05ac205446782d20204233875119bd0cf62f480290e5a0cf2605c3dd18151d461678c4f095a2884641912501ea040c32f866d0b2616f40368d511246249c5d48c4d14062b9460b85df04f20acc0fe885f0f1e1e443c98ff50ebe1c6c0d281a30ea2060408f8095188a07ac14c824a988b0834546475181f202fc06b83d7187611145fc446782d20b3c69f84671ae21d4425680f5020601b43ca91250b26311c5d28c45166e27fc68d8c290b8a304c2c08ae10566060c75491288b8b0f7424885c4988f119c62347518ea2119e69f81690102040c7418d4f1752119c6264ea984b21d7264bcc9722a1119e59d8ae5140609e42334e83989e37ee2de912488cf0acc0c1885f0f1e09667fa809f04b2119c07e475181021d426d6d0070e9504d609a824a9017202c2654ccb89521294665416982d2337e6268c478dd631223a8cc4b0dd6311a0b4c751044a05a443e8a8c945b1b1462741698ea208940408a2d02d23394168887f190626bc59d8ae5056a332c03a81830e6e1d8c6da819e82d31d4411282cd19ca1b142de86d319be197c336816899cb02046274ca782b21f620b4c11101c61f6417782ad04da15340c5831702d11d465d4808105b61d4462782d1190631344d78ae5182e09e415a81fd11391d4616d82cd189e31344d787510b7a09e415a87330f22329c17c4a2d83f228b46a78b3919bf0b44109812f0b7a3392665c2b51a4e132c4248ace990716ec36c4823856a132a3a8cc4f135e16f436c82b519a9129e2df83e90946332a040c0810d963b420f9c0f5007e21f40a1408183e602046d686cb19be0b3c15b86e10bca248c4938ae5189a07f4546820d0af218c431583e90b26305c03c84a702fe047c09a81a30ea21d8c57b882319051b5e0d18c8303d9129e5fc80f5094e1b5c61683111d5137961eb8311070d1d4614c82a10ea136b613081f29acb17941f4863098ef1f6408848158af218aa3b7c19f03db047c12840818d963b440f98187059a08243b78927151a04bc80481ed049601f4040811d1ac91dbe0f98a8d022208240c382cd025e06e42c980090b7216bc1788923124e205238bc09503d50986419811083e71b2c76882b703e608941308d4f0dc22cec5728c4d05ba060c38b87310eba37cc64782cf1bca305a38bcb3b1fea1d9c1468a0305de1f640a481cd0e170254869426196760b340f98225056e1b2c3708923124e31346ba826114060a3439f881d0ede19ea146cdb1050f111c61d426181c60bbc1368c990d92062c15641f3856e1b2c35f8d3f18ee353c3708cdf16762ea45728c4d030607cc16781031406027c12c87170eba323c60b84ab01ea01b405f9151033e0f4c2c9811f04a219a4143425981be3fd43b382610f0907ce5728183056e1afc6f989af0e621ccc38580dd1b5a1d9c3c8828d03e6167c17c8095013e305c12c8a0307d20dbc0e784bf0ba60f326fbc4bb03bd37ce5728cb9135d31de3708c4d0d9631dc33d476f859a084c09782510496320c2c9876e83e70adc35f87310e661c2c3b3879103e5160604385809bd308a41254dc380da370a6f2c24b0956047c8a180f48e131c243a14ddb8af208626ebc9c3197225226e5ca9f197225c26bac6671ae931de2bc8c769b8f0b9407e4dc3859e1602396c0a50e59039607282271ff936fe0e6814904d136d608f824a9b63027c1728cf09b5b01d465c8da9a2a2367e3b187369b3304ec8384d91a0ea003c34d4d898ce2093a6c2c57b18ed33d62518cf49b0315ec6bec20d22dd35e616e82df138d35d6166824e9ae307e41008b349aaf0a8414982a71aad35a61b985909acb089c0144261839a098407c4a1983fa28626afc1e71a8a07aa6adc4730906)) (q (ReplayFast.packedGroup 6 0x48c80782430e321cfc5018c49013e36c447e81cf017e30ec60b85d307a60f841b78ccb17f1048e5728123135d1bc625485bb0a0d1b0e25485bb06de2f6a091cb3b0102048c5bd46c18cc610020e7c18304863b32091c787020e074c44f8c730306090c3c8876900ea0afc06e85ed032a1b2c17c8abb04f61cdc14587630d821b0c0cf81a5151a24844928c4d0de2048c2bc882d0df643cc2d08377011e330c294852f039d31ce0838bdc848701d4399824308c2458255dc075057e03748b080eb08c208d23c3c08116f6041c0ca89af167608740e98183113e2aec2548c73109233546164235847608d43c3819e99ab114481b4c7380ea037415c87370e661d8c3c881a5033e164c20090370cc631cc066823b10be2f22639cf131a120a2a55dc89f030601d406e82b9011e32a47538cd505170ae4145489f85ba2f723f4d1291b3e227a3e8c63922c61a52123cdb51675090e15f80dd0e661d7c38080eb046f08dc0cf4195989e06544d74221812a36fc3f4419595ca2aec6518abb151a08843e88111048e32e450187350eea01d4161907f1752313411182e30c9609dc7f68d71032a090a123c21719721cd43ba82c30af241fc5d4822308a230b432880cd048e43023e8c7d114063b4459d820b05d20bf414a829720fe2ea48788c4900ea31ca878ccb90e623fd466b8c3b20fe088c39a877500ea0b0c8608c49185a07fc1ca808f1d4d435e0f38dbf854221f2110cbdd151a2aec86b82e7044205642f287f884432cec0fa900f03063fb41108dbea1af1f4459d8ed105da082c17e829110f92aee6278107151a43744d78abb01022dec87890d717ba440613a8ba8a1af43c41618ae519721cd439987750f2244045c382232182435a880d0c9175143c62bc90f122022b9465c87370ec601d41618d7d04662cec5ee818305ba3fb2878c57921e22b92880c1f122de074a878ccb90e661e446be8b3b17ba437e16e885ea1bb041c76850d788a22f22864c2db10bd0a2e39887370f0a1d8c119c28b0466067a7f6c2c10d7e037439c8cb898e7166c0ff8fed1ae1091e03a8d7119721cd43ba82c118e606641234c7399721cd43ba82c11fda31cc1234fed847a3fb20f2c16303c90a2601f81d58a3205120e8c1d505120742861c43d185937ce28c81ba9b7f403c5728df31406060c398809f1b7d430606691469c3b179470e50bfa16e114461650b78576125406680ec99af0b8c66b4fed80ea32e43668fec9fcf010c886426781ae12dc1338fe701f53d5e1078f568ee70be43b98242a15f1c8c03683a4a13b4084122507f81022dea6b8c49b058635c4391507d837a06e401f9122a0f3008c00a808aa0ef00fc12546579752313433f8c3a8ca7195c2698652a0d73aec72a80ab1df131161e8833507e5053615981a481033114040814d05d20b448128a8ca0b7009400b80888cdf0b4433784a50db5399604a8e64a0b30fac2b3833706d54146805885ea00b180464446d799221b34644418d85b60be2040c6d7031a3b44040814d041a296a741c5190a2a094236bc6d7029a06341078c608daf313c0a6818d041e042c0f88e8315ca40146f98c4905821cdc39d859b0ec6209c36b4ca1814e17940f4469989e613ac34c418da0a23112035c18d00d51a1628f85c88ccf05740f4465b844a199c32d8ca08bd31b2434245e78bce17a427e5051829a41261628f56a07b38647654d358d8e34d2811c03f04a11f0e16887c29fef128c82c49659fee259403b8ace9a7f2aec6274ce599ca34fc05580b31d593fde03a90769d5315ec6374dbf8ece36fa6a7c24f19b63b8433848fd80f2176a47cc8f911fa00a206cccdb01b2092a66dc24b0a46093a0a6c14d18890dce1b985ce9577336c5ee45dd86de0fa41e685dd1fed074e6a781d316110536085814c8ebb15dc1f7862883db12ac283414d829a26ba0e9c1f903ea2aea0a6ce8303da053416881d30f2a1b4c36a859309521d745724dcb813e17120f6ce83153e372c59a81ff00ea053416881d30f2a1b4c593859303da21226e5c14d05a2074c3ca86d31906164c59d90230ebb0afc03a81f50306372c12ccd9f034905364d7875d04b1052e1f49118801b05340a5800c97b731441d0876f8082420a12cc1d31d0609645ed8b0915760b0465c807503ea060c39b87630edd096659d82c503a63a0c0838ea9049e403c1128ae5057e060c62782591be53aa616281f11d5140de66f8bdc83a7074c6224ddb8c5e376c31441df897e077a0e9c10703a536d61708ba883a7074c6da4dd78b261b620e9d023167619bc162900f1bae280c4d7809f030607d415f8075189230b424a8849102e1cc439b87670ec6074c2f981a49baf320c6eb82fd042e2a326ebc9af05ce403c0c181f5057e372c12cc731140609645d44dcb857e21246934db5820e19147418db51bae372a37fc6ff00c9375e7418c4f0fa32b9456f89af030601d465c87370ec61f446244adf83f607d456f4db5951a0b1410b90eb151a085c59d82c505fa0b1414c8db51bad3ff62bc86329baf3a0c5d49023189e060c0fa900f058240dc7fe8dd72073367c0cf50378582060c0fa82590e6237ca811ce8315c9372e59c8971153e2cd46e5849b0586166c6b8c73b1ae1403e1728a02a00b26bc03a8ae49ffb270c03a89489fef0fa41e685e109fa16b429083a09fdb) (ReplayFast.packedGroup 6 0x2fb2634ca2503ea284a630c4ed09c219c23b0c5bf07d21d82624c46f078d2c4e1ef83db162531161ed8a629857093c31c8b6d99b63622507c1fd03f2283a5add0b70d12335a56fc4f909ce19da360c4a50d8123f616f8a028fd301ec2ce87e8913f0ce421a438d894a0e3436a47758c9a1dd23c9c5130a361af2339c2c905f915b62918672848b15b41228b788adb192c2b6431785c20c5c27e477389fa005c0a340218042006c05445e7a00e33e42424317862e009405445c58b861984369426785c6099a145c4a5205908d6334824e81e30374145823501e103e607c8a8c878732641e1456d8c922db21e1c16504dd0a1e16590ea8473088c3ba420585960bf20d9c2cb0b9903e607c8cdf185503e661580f901022dec4938923036609d45d48ecf144244943308659040a16cc27e8c991575081616b85cd185a44942c98c490402248c49382f515ca081459d821d113e31841218c1700f20f0a102cae505ae173461691250b2628843308c490402248c493815905da2b7c2e58c170b1a063c03c81ef012a040c50182df0b8906ce6158c49040202045bd82b11246249c07c82391442449432286610cb206cc1028b3b050e16cc27e856d02ba31845ed8ba90ee6047c0bc428785ae4494510820101022dec1588923124e179c5ed8ba905f21e3c7fa81031406335c14345e78cb219843628b5b18c2090a102c2d70b9a30b48928593095a3124100808116f60ac417a889f05f21e443af82051b3e305c07a806d0787040c6e58a02840b44942c982d7095a2b94894806d01e906ce16b8a210cb219848928c49040202045bd82b11246249c0d9820515ca0f0c5ed8ba905f21e3c3c98ff50e36040c5018cd71876179c634824309fa305c2c788fd012a3112634d12505ae12b463443c383660f0c16f883314050f0e0408c49040206cc1768159040a2b9451086590cc244945bd82b11246249c17c87930e362b7c2e58c170bce0f0a0d9d12505ae12b417a81b298d315b40ae8c7296b70bb40ac8c6102fa355c5ad81e6878731a447e4151822a0f0c0a841b383660872693c54b1e6532860ac820d194134262bc8d7c8b030b4c2c04cc385c62ea2660c18305721c02651c2bd0d9d30ae6158bdc98e703d423c817a98d3063c8084c45897631146344c618ada057c0be423998563b420d0c75f0e0208e40d04c2b821603e233ccee10cf10656098819492cb0b54660482784ea341a405c5210ced1f862bc817c8eef147c2e34775857635c485b47678d1236c2170c023003a02a2122c64d185506de17082230e71065604281b681f303e41224123857642dc81090c081f303e4091819515191cee2de907d0da5190e1039034848b091408845db8bb62d4c6618b4a8bb7176c6618c728bb72f6413b8b868b5f08b4135453388d63b721ffc20502b20bb480d428d87fe190a122c83301f1065616381ce81f32a340ca811116760654501809f135e02045bd82bb024603e416a8211051a1cec60b807709961cdc39a871b0eea176c62485bd228a1b4c87584a50c8a2ea44b28c2d04460912146ca0301022dec4d782d50a6617342d787311fea0a322edc1fb0bb51cee07c8d9f024516be15d90b71a4d03e60ca812301f226bc0888c4f01022dec15d82c704221cec39f873309961c8c60b806d0b5e318239dc2111676280c6d88c3b058e02045bd8c4f093643ac5d4896504460bf414d8777218516be38282fc81f306546518195024602044d78b7b17ba280c62782bb058e084407c82fd051a1cfc39984cb0e46128c60b428d851a2cea07cc9af1676280c108900f189234245d480f9010242fc5bd40f981022dec0fd809f0e621cdc39a873b1fea1d9c38d8775104e36c407c8c3b0b5e305c03b85da8b5f0b1c111849b05760bf414e829f072a30b432890c10d9e096c2f881d0894701b438242478b2619143674195951a2cec09184a305aa14cc12381070102227c4d78b7b17ba065460b82bb03f2202a285c633077618aa251c247020e34fa123cb3b0b5e091c0838123010226bc5d48b7b17ba0ad413a81f905f21e4439984cb216e305c6168d9f189e0ad412381f905f21e44399872300da128c2858ed08ee7088c13a87728b5f041c09182ef0b5e0b544d78b3b17ba0ad40fc8d9f182e01dc26587e10e6e312438d82130b7a15e4816863308d63d9a6cfc2d50a652bde80590b68fc32f740fc82b505de01dc26583dd0e6e1c6c38580be8b731f842d245af95ee048c86e857905de020449389230b5e18cc6cf862a8b5f16bc2dc8c990d7a09b4228822d0cf1367e1dd90d295ef041c57b81228b9b12942e64d71819a4272684c2c7042243aa66ac5bb1c39332e2dd8400998709d413c8b7698e709ec5d24bdb85b62ea23e9c3070616416c3e9478789521e1a59ac3ef0af618ca0cacbdd04f63132091c1950246044256fcadf10f9048e419812295bf4534148868f048525965d4827718990656091819505962a340e7c2e92049048e5728123039e04423c3c5c10cc21002121c4a90db21b542d885c121dd073e4d7819505961e1c641896502462cec0408b7b030607d480782430e32280c04f81cf017e2a3460b85d307a60f5c10b86310af62fe23c3cadf0f0e26ba56fc1ff15be2cd23c3c0810f0e2dea55dc15f04dd1e1e3c38b3a848b033412249218a8213f23c3c18300ea))) (q (q (ReplayFast.packedGroup 6 0x552001c25500061c4a12ac6c71a6634f46978d2d22e61a7434a841d0d3e0cc485990888007096c00187b3214a3712001c6c70eae1d6412a82710006019420e80330d3a36f2389c6c71ac635746b78d590d2a1414019869f103d05ae717833302ea0a9414f82690a4e05ac6b18c6d1aba35bc1a687130e1a09c479387e50662425c20e8d6d0d6e1a5a389c34d0d1b01940178d0482d738bc199817502d615146f88c951a7a37441a690a50eb209c42d3c065005e348a0b5ce2f066605d4152829f04d215440b5825b18ce34cc697834d0b4e1a5c3bd88c28b4f34bc1a684e10a4e1b1c362841d0d1a0cc43d287a920561f9484b8d3b0ce2105c2018d2d0a0a439a0b5c52702ea1c4c3ac87a90b4e10746908d2f02d63442690c3310d720d34699816b1a311ae6633816b18c5169e29387130faa1f743ab83b10eaa1bec0ba86970d72169a5d0c5010bde156a2d3c69f09c237146e6827f0462415c63e83411e6a0d4c6e08dab0086231441a83250d6e06446e483771b9e17bc36685a68d731a5c34f85270e261f543ee875904e21d5c1d884e102ea1ae42f682131742348464290890692156c63c8c810a02010c41a8c889a430d3413f9171046223125d0c561190a09fc03282310056051a461c69f18ce34cc69c834d20ad1ae634b869f0d8a2ec45d686e505010cce152829f04d20aa423b847d02fa1ae446185270a7a15040f384350666369c6b78d931a7a37fc12d8ba0866738bc14f82a504d22be419982a9053e079c6bd8d5d1b9a09745d0c1c715fd0cce154829f03ce0ccc692825f08462e8a199c78104ba1d643d483331a722bfc0e38d2895f30aa414f81e7054a09a46b98d551a56365c6d1826308462be257ac25d079d233e14b829f05fa0a941348af51b2d230e08b82a5053e09a40be85190d721b243638f6d09fa05f418482a5053e09a446188f51192233c5a4cc951ba20d1c6de48cf919e09741318d2a919331b46ae83471ab1230e18482a5053e09a414b834106d215ec3e482fd1192354c6928d6f05ee097c46148c99192097446748c99b2634f46f1825b0c2623223e4cd551a56365c3e48da68d731b1c29f86b90d292bd6154829f03ce35ec6ae8d2f1b9a096c0e382f715e91f5e69190911c011a1e8b986871a4a35746828d6d04be108c11f8b488d0f1aac12e86871a7633fc6978503047e18dc3eb8f588d0f1aac85287570f8a1a1c2118dcf21223442343c25d0d8a05ac5d08b490d0e191c6904af9838e2be28bcc6b30d4e369a8bbc3b31b5d45d66b0805b1b813db636486c7022e0c1c29284fc82a3071c2c58150882b1b24154829f082a35546ca852f0fd640346d185ed0c22151c2f5903b1b35105618486c909021b1c155847708e2045c20a8d2709fa149c2a38f6d1b7236f435581669edb14143f5855f0d5637fa20ac51f0a4610542978d671ada18147b64415882a425c6fc51738a5a14bc6ae51719b8a36cc1a38c84a2ab14142818dba82a7014c0e28152898f131c21750898a0a0d1484451478a5e157a199c05908460cca0a0c51902ea06c40a041538a5e054a829c36f20a5450e019850906314506019852d213e403289fc2a3053a09a23a9c753040531463118c50a27305d489c513d835e289a89cc1af1a99419629d9064a26f08f47dd5133851e0a4446f826895ef2bdc17c4be987be0f6c5f4424d858a093417e4f0f858e3c3a897c7bf098544b616586d2a1871994861512b8b761b02894c2cb1905449e2d883709da713044074e09857603b2698ce0906a60d347c245c5842a3b4a146c2d50b89087e1718d30814700e410f406b814601aa117c22f05190a9e15380090b260a540de4031806203fa397c05b0e5d227615f889ca2470b8c57f474f8a2a1d3a88dc54b21a9446615f80eea22f0a3c136511188b2111c19f50218a2e4082886c48f0916254a882c4b5096627f2881c417049d371e04f8dc6a1e32bb4742896a9c23339405880ad016a38421e6c47709020f32701c0bd0176380a877c019001e02227c7c54f09f91cf605d80b5017a380a1cfc39f0e793e26245848914e12016402855a9c133e241a38f8e831713f40c58e089c9b393472383451c914376270833ea1870b4436d50c183ea2b0285fc1f903fa2a9a126c299051e0932807c117201d366616681b91b3206f2811d02320e1427623b8481078d3dc6045813b1ee241da337c5bd0cdd40d62478816a04b06d4128486390c607e4430502180821e62808c2b501dd403e08d81b8a017122c2448bbc9fdb147c2e74f678b260022799c521213131161ef8c449e273bac190852104a13b764b4862c9da3145428c824c979f145c3cc4967891a12245e742b3856a0acc4b34ecf932201dc5e34ecd9e2205ea6e5c2e705d23c424cac48f091612244ca4dbf9c16391405d8e5484930b341244d4f9c2239cc1c08e5a989311ac6244c47988e353a6dac4a90741311e1138c46911713944454c47854a08a46234d89822e04640bd4d01822e34026bec077128521ee0fe81f910f5065e2708196933b1234247848b13390046008800f01512696246848f09122692680c11902ed25a628e83208e7b147468042b7856a0acc15b896881f71cf407d4d7180f201d44a24d5784b6035267cc6390a4219c266fc5290ab931ce19f84ed061931a602e8a2c941f283c6344bed87be) (ReplayFast.packedGroup 6 0xc0b886c90d8e1b142b68671025e100c032870f2056450c18a8de706ee173a02bc69f000605c46ce86c70d8a3db42a685a71be100ae027800302de1b24363852d069a1e8c18385251eda418c2a6802b0e4a425c04886ab00ae3802048c6c90d8a42e42b085ed103e2e3c0b38ddd012237d25c7c6c90d8a361c0488d7e903f18442fc8d8a8057000c3d18f6d0a9a1b243638525060e418c1a6852d009e05bc6b98da31b4e17ec0159084901300cc3ef902b190e0ddc05b80b119661a6c67147a38f46000c0b78b8f1012363c1a6804f0c1e4502404c5050066013c36386c50a46095440f870f0d3e40ac338840310112e3e1a6852d009e419c3d5871500ca00bc68747a3869a14b402790b50f452486363854d0d25230e1a287fc906b1b2436285ed0c22181464080911911206e2a584310d252026282835321cd1fd60da85ce865f35fc404832f0fe9136e26d88c48feb37746e083c519dd136e02182a9052e136a3edc5010a0637e46ef83571b9d1f2680e91468f673db42a883571be9136e26d883503791dee6428d831b8a45c43bd87b3016233ca3d9c0bd077637523bdcd631b061dce87d8dea8d0b186434247598d921b1c18489208eab00fc0d7869a8e4b0d34027877a8667189434241d78d921204155847708e236f46d583091a4d015e29286c70d8a105c871867106c61a7c6f18d230c1a00bc84f8560805b1aac85390e880571b1434f86a31b4a105c6304003853e0a94134833302ea000c63a8d551b3a0134297802b1b4e015c0eb8d950d0e1414363900d0abe17b434f8685203200b46d046878fca09c412a41d798ea05d46ce8057009a1b2424082ab08ee11c408b83070a4a349c6cb877b1eda15146d18477022e0c1c23886c909020aac2928d271b2e010c63a81751b3a015c29786c70d8a075c6d28687025e06c42b68da10d3e42e20ebc52f0a06075c2ae8d9b0bde20d46d04687918a0a5c36282a50d6e105c615405786a60d346ca8d970a963db2015c00318ea35540268d2b066605d46ce8297054a42a43ac82710056015c1a083531b2a231429cd10321c5015e3fb8d0a80570ccc0ba80031b3a355469590a90faa1f742978c75036200ac6d08355214500ae1998175000636746aa8d2b21521f543ee8755205614bc63a81b1035e3684659802b1b2a015c1a0834d21c6365c20b86871b4a368c3518ba080af14046aa8d2b21521f543ee867d0a5e1f242ae8687005b17bc6d1402b805a1404392400787023cb2001c33302ea1b243638117000619f402b80071ac6013487487550eb209c43b98db305fe00cc032917106a20c246ea878104621ecc29c8133005613f229cc539022a454c0a38ded09fe147c31b8de721e6162c1d98dea8f6700fc66280ab076a33ca3c0c6a90fb51dce0ba8d630cfa1b1c36285251eda00ac46282310fb61a7c2d3c6a51bda105c338402b82ea06bc66280ab017233cc6ea83b507761542003c3330006015c152829f04d21aac01585a70d0a001c6928d6704be14042f7878117560d041a98d5908a2438a003c5a70d0a174c355852b00ae19f402690e90eb21f5413887dd17421f6c118800704aa36da003c68502ea3db42a888c5035e3324003835501561d5e6ec86b9876a33da2d3c6ab0a56015c2f682130b4e15842ad835506a60d3426985010d1a097487487570f8a1a0a346cd611ab235741ab8d668b4f1aac3ee87e30fca1f541d8827121d23494025825f04fe095411888c51ab100ae001852b0666015c152829f04d21ae401582130b4e34946b5804b0c3e18646b08d6706aa14042ae87e504e21a322d3c6b90d5614ac02690e910e61f541a08353069a1f742ad84ff0b4e08c43ed45a78d921b1c08b85a7118a1dcc2a38db880571ae434287b30a0234dc0158d668f671aac295855b0fba1f543c0835521d21ecc6b547818d561e043ebc04d0fe91e06692825f175611645c746b98d5614ac2f686850d72359c6928d6b0a02180c02587b30abe1f743f28f2704e21f1c12a87808f670d4c1a687818d0e357235cc5ed0d0a1aac295804d0f021f543ee802b1a7234dc85c860306a60d343438d2e8d0b1b243628684805701343c087d50fba1d6413886ab0a561f6c11886b90fea019400390b909fe00ac0a381b1035e332235cc6ab0fb608c402687810eb209c412a834106aa0d342d386871b72438c20b8d1f212237f2343c5471eda45da2d3c67d08ee11f421a8dab21c6100c20b868680af05d46428c6d18ce14bc35585a700ae1c4c646854718fa108c35c4057a1521f543ee80570d5614bc439855b068214142818c791922105c87147138d921b142f685ef19121a160d886848b4f42a43ea87dd0a5e1b2436381171eda31e42828e392112156c1a78c7d19020c2427e851f191217bc198c3b31919000e1998175054a0a7c13486c700060cc40b58c9486631b1c1988d6f02d7152c0b54331809a036c2a58df11a7a42943ac827104aa36f42d3834121c6105c3eb425586a6206a06dc04d06121b2436381171eda13f427f852304aa0cc40b58d3d1c021ac406d43318d8e0cc212ac6c704aa0cc60b58df084ab1b1c1a98dbd02d710c434e4003866605d4152829f04d21b1c0b58f6d00062d2446491710d3a45cc20e86b902ab0d341a98daa800738bc3638255000632146368c9518f2096c34a85050d3e)) (q (ReplayFast.packedGroup 6 0x16e45d04139800636bc09c8dbb02d6356481488df04ae0ecc20e84311b7236f429481670c6e43820b5c52f076636e40b387dd0faa2b1c1fd41678ab62e842fd81579b6e0ccc6bb413986120cac36486c7022e148c19684fd03ae36546ac83b30a4e00b42fb8db880cf002c184832b0682000c364848105560a5c23b829f08e20a9408b84ff0a020cb4693868d00ce36bc0eb8db7066609ac6ca82fd1aee097417b8a4280cf438c20b87da80af002c04883410006321463c8a271fce3bac87180570a02140c2aa8557191232442df8669151d015e08b800b18f214941968c6d1eda151c6468477061211c436484810556349c64a80031fce08c41a08091190a019c64080570fde0ec463a86ab04ba09fa033c34121c6100c7b6852700063f9c11885f9082e324435186370caa20043ef855a80af3db42a38c8d1dd60ddc0018a27032214940488c8505520a5c1ab8721037a322438991148017045c36386c90612002c27e8547065a015c1a7835300060aa414f8c8118da32341da81ef18be072c5184051991a31b4154829f03ce019c638400b80ae0d3c1a983411902148c28f850505fe0a7c15283b50016011c0308c6718da32246488c5f0a5e0ecc646858b0396014464a800584d20012028c1150c6e098c26f875b02ad002e270833f083a0ecc1da85230a3e141417f8c891922317c646843118ce325402886a30c6e002c12f8c7480af015c048c1170a321d62033c1c71445015e1a0802b9b3a000c14f82a51a6616dc6b1826904b62942002c6c702d5000e154829f054a000c0b8816f000a0d04015854f11be3db40338091190a0d4402b8dd481230d0446f82a9053e0a941a9834f00ae3202033c34111be0aa414f82a518f236cc1aa8daf00af40ec218819a80570014015800302e231f46e2835506a6370402b8daa800b059c01580671b82000c0b78d7b02e2371404886c90d8a02dc65d80050bda18146e4851f0732171a002c0670056000c0b7809102e237146cb83150272001463584cf0ac21f9413884db8b2e34ba267c6c70d8a1a7c358856d1b9d0016033802b0122000c0b78d7b016e32ec01f80b119d60c540b88dc50a0a00cc0a390830d3608c407483771a223cb43ce87a120661c54068800504a904e6033802b0122000c0b78d7b016e32ec01f80b119d60c540b88dc50a0a365c01985230266373c34d86b106ee3cbc2b04067862a059c048800302de05c4152847d022e0c24030832d0a3e148c0998139099e360c05b80b1198a019c67944cf8612136c29580b70162169c2d084cf1b35169e152847d19a233f4033c06721b5168635885610fbe1f9481582710ffa33fc2cbc04b04a914ae6b98d8f1a521ac402586870ac1136e2958d8709b635fa295c0b10c0a1d5a26dc5ef0766362a267c8090fd60ecc6d14315862a059c048802b000605bc6d58daf1aee02c41fdc3b519cd0c560b3802b0006045c292832d00ae37020b3c0910056000c0b7811702ce148c26741678122000c0b78171022e059c18a83fb0a9e0cb47b684ff026e180c2ae87df2056135c18943fb812200ac001816f07f5135e01990ce862b0244015800302de045c18a8525099f0cb41fdc0bd1af50c56048800302de0c5428f835b817a361a18ac31502ce0244015800302de1b243628117065a365c6bd8dcf1b56184484b803317221f7c65d902b1dc60ddc3fa8dc8865b1b2436383091f1d0c56015800302e21b2436381171b8a379c184854f0659059e048802b000605bc0b886c90d8e045c2938f6d02ce0c546e28de706120cb628f84fc862b000c0b8816f005602442938f6d022e059c29580bd0056000c0b786c909020aac23b8471022e35ec6c98d870612147c693416782ce182c3018d8282cf12041e984710b260e8429386c90d8e0c4c1bd8167198e13f4184835a862702f46bb416789020f4c23885930742133c26b803306f63cb43cd902b0fda1f7c2d081370a56158434f81671b9e3804218892082cf192c5b54137817a360a048c02b000605bc0b886c909021b1c2388117190a31d46388c7d0612153c0308f6d09fa31e427f851f0a4604cc09b8c891922181435885610fbe1f7437d902b0fe6024464683b319020e841bd831302ce1b5c2d041678d8a059c8888c1e82cf19442cb8aaa812331c46428c890c0a31e424084710d8a174c294858b0122320431683a106f62d9c60d8651062502461da90d918bd016601b8c8680570244001817100563214296816f18e2059c63c8505149200ac6338091000605c40158c8500b220620b3c00306561b2424086c708ee0c1c2929063078e015e001816f052e0a941b180568123000c0b8802b190a0cac0b78297054a0d041a28f3518f2320402bc09121c500ae195800302de05c414b82a50056015c1a0834b22e2438c6ea8091882e093c26d4057800605c4015804f00ae1eac38a8065005e346202bc0571eda149c87e405780ae000c0b781710056360c6ce804f1b6600cc032870d0e223c9c1d8809107f637aa048c04f0d8e1524833832d0a6e10746f886d10d39015e00181710056013c34f80570a4e14dc7b68df11b662484019841d0f4e019202bc69f000605c40158d9d009e015c29185251bda36cc352803302cd015e34f800302e200ac6ce804f00ae36cc01980911bda1a940b3cdf11242107441440918066) (q (ReplayFast.packedGroup 6 0x418c84e432f8a46002c00186c90d8a0cbc3f385cf03620d0466980bb1b250d06363906112421a4c6c18d630a8a1dca197cde720c2030a18ac4030a5a183482342898a5a180c8064255800637e43f38cd08143146400180a10fce33641ad8c8884a729dc4348a7109fa19242b58a74806f1b143668a6c800f00dc003423585fa07be17b805914a6114c52f40a18006316c66480a1017a32aa0b7cda5000621a436486c7053e0a9408b851909fa150c29f826b1ada380412e8a4680ab000468a8055027305c40018a7880ab000c1bd837d1a3a1f9c64e400180aa000400181390d5a2a5a09cc0010d3e0154281852d0016157c3ee8f270272013c40c413980ae114c02a80010c8a000c14b829f0d8a016417e8333200a1b5c1f58a9080b319ec5304055827200046ce8db30c8a000c14b8471054a11f4127841b1a3208fc87f4001800204e46f6852300aa379c0018db3090211c402c8d8319b233141d48157870229e202cc1f100b10156001833300b1000602a8003052e0a7c000850522aa055c6de8d9503e21adc17e86b305ee297a000c16f0fbe1f743f2902b1e4e09c40008dbb192214b45a240019e4e015400580011a1e31e402787f683373c9c36486c710ca13f42a68f4d1ab10006291800b0d8e1b140cd867108060c64000881883371adc0cd8c9482df14b400580030d8a15740b7855e8337013c12a416f8dba2a620a0ca6d14ca194451a40599b06367414b829f05fa05ba02ac0550016000c1f58a6e80ab050409c800300aa36cc6f580591bce07bc6c1819b1ac608d46b1867d053e0a946ce826b04ba293211acc850066142400582350b323cb43cb87d521d2367211ac0030d8a2a620f7c139000607bc6b1828319e602c464241ef83e204e419581490ef5016600580030d921b143f3851f0b8e33141bb803703de016479641ef8016367435484d51a65016600587971e4e1f1c6994055828214dc00580030d921b1435380551b72141402c8df50fce147c19985c7199a362c1bb80370c1e434479640598a0a1a9c29b800b0c0215643ee8f270f8e34e202ac6a70a6e002c1dd80550f4a1ea481587e500b207bc30785590a02094a0f7c3bb00aa1ea43f286a70a6e002c0ab914703dd016600580030d921b143f3851f0666171c11a83770c1e32ac02c8d7680ab002c40c804f00aa317a129ccf71b6e015428290c6846b002c36486c50a3e171c1f28bfa83df002c00186c90d8a055c0f78d7719c2015440c87a50f5240ac3f285590c02361c3f3851f0b8e32ac1bb805883df002c199819b19ba359c02a8601218d066e36481db1db1055e282850102ad05060cd85f7033607bc0a08c5283df002c0eac45917f5066e09c800b1b3a1aa40cd83331bce17c45fd845918a5066e6ce8297053e360c17e85fd05ee2f820a0c67d22f104e61b48057800629bc005c003053e0a941a0800b027214640a08eeb06ca2d240ea81ef02aa015c2a188c9033632341298c89046a324435d826b15ea31d2129c6c90d8a18842e3419b8682050477581d50272002c0f78057000614640aa836516921b2436283471b72066c6dd82530b8e36dc11ac5f10469094e2f68621046a36da0cdc34102823bac0ea813903de000c14b829f1302189c17e819a846b1b1435086cd18aa159462b41ef83de0d2c1a38dae83df32041a18c7880af0d040a08eeb03aa04e400185192136045c36386c909fa0a5c14f86c504a6015c17e819b18e231d436b82f711c907561a081411dd6002c09c80030a321b2436386c5022e31f46d583511b8207542a184fd2136015c4a08dcf0d9a37220eac34102823bac00581390006146463e8dab06a237040aa8dcd1192075419986271b9217c454941d59b9a0aa414f81e7072235ea0cdc3471aee36540b7c2f714c1055629e8a4e828304e4005834102de438c001851906ca05c4266819b0d761a7c5a486c909021b1c14b8471054a045c12781d50512005c0aa83a909fa0e4c0a085270a7a232446781ef068e32dc05b8d7683df318c6338c91018a1cba0cdc47708fa10d422d41718006120423883a30fce0e820b7c1390a320d04001816f0b0e161429e81550fce35340d78171226218ba0b8c13900060d040b7858702aa35340d785190b0a14f429f854300160a7c15288c9169209ac21e8af515f10556001848108e2055451383a30c420ea20b7c139000611c423e816f1fce41520b7c297054a08d20aac2a909020a5c23885bf074e189c0de41398272002c1a08003052e0a948b885391fcd04e60058341000604e47f390e302720a5c15291028273055463e834518f1019e0b58eea80af18842c1400b80ae002c048830900061b2424082ab08ee11c408b80671b6614947f3832d1a4e358c09c8df082d7000c2408471137244f41d3413984621e046ce406780160d041aa8067027205ac87186a708ee0c2408b84710d92120415585251a4e105c3568e0082d71a7c3638167103636f20b3c6ab1b2904e604883090656000c3648481055611dc23881170272289c2928fe71eda3bac8718191065a349c11885270a8e0ddc201816702d637746ff87b3082e37f431b865510021f7c855416b9eda149c20f804d1dd60ddc0018a2703221f7c3ee86fb0faa2b1c0b5858b0bde16920b5c32b000605ac6ec89b9065d05ae1ab86b882cf1a346b5858b0bde) (ReplayFast.packedGroup 6 0xec09e8c5b0bda14a45c8413d8612001c1e9817100061b2436381170fce147c01d84fd0bda149c2a38b911999036e18486c90d8e045c6db8db90a3e151c27e40d99eca07641e6402d805a164c184800707a605c400580030d921b1c08b8c85191a31e4301854706f613f42918c9101b2036c85887df20561ff463140db990a14bc63680611eca18cc53940d98d6231d2016c0070be6321463c8529005a31c406c8b9118b5036600385d307a605c43aa83cc805b001c63c837b0be6174c2c983d302e2000c0f8862d14e500ae0488c7c800f001c01680010056371428c816f0002002c00181171b2e1b24363836906ca05546e88dcd0d5217c447a8bff17f6159427e402b800e00b4048835d0055001e003802d01b200041988c7c81b3001c01680d901b600046cb8dcd0016000c14b829f0d8a04f430f8d7b05fa1acc0f7413d80062a4a06dc60102dd0366003802d02de14041d9835d0aa6002c001829f054a368c06c85b704d234e46b58a4504be036a06cc54f0a9635ac3eb8dfe800f00b40a0813d02de00046d58d7b0a5217bc280800b00060a5c152900d0fbe40ac0038cbb035e036409f4141805a066c0f8852902de17bc280800b00060aa414f825318f215743ee87d504e205046ac4271838e0eaa129c00b0fd61f743f9802d033614a40b785ef0b16000c12985d70386071c65a8c6c84a7000c005802d02de17bc3f5819b01621f743f985290b1607c4154829f0bae0ed481d81c7196a33720cdc001001636ac3f587e504e2136c63e416f800204f46e483331af6000c3f38cbb016e31f20a1c5971a6d050681d8cb4827b002c001835d14dd00b600080030d920aa4363829f0d8a045c0b88dc1061205040168dd90a3e171c01b910f065a35fc2a38d6103ce0e446ee402d828206446d780011b8202446ea850505fe0c2400580030d921204155847708e2045c2c9802d1bbe050c0b78ddd0b1617bc29483970fbe1f7437d902b0b46001c65f81af0c5a21bc37c86370c8e378c51d813d1a4d05be0008dc1012237540168ddf028605046d7850500161b242a3816f0bda18142f58d7f035e076c65f8d610f92001a0b7c0011b8202446ea802d1bbe050c6d7800b0ac21f7c81587fd1a2900b60008dc1012237541848daf0d92120436382ab08ee11c408b8523065a349c27e85270a8e37742f78de31ac214146cd802d190105066d780011b8202446ea850502e2002c00186c5022e050465f81571bb20e04003902b0fbe05bc6ef8523065a29dc50b8d610b3631720b7cdaf07021b343628a7682af1b243628fec82871ac46cd4141800600fc0a1813f052e0a9466d40a19ac61acc6aa403b8d921b143bb40378d921b1428f81b10b9d0006000803702e20cac00580030d921b1408b803b1b6e147c2e38a6f02de0daa01dc001006e36bc0b8800b00061b2436386c5022e164c01d8db30a5a1404301855d0fba055c4328a6d14c629a42cf837f142a32dc0d7862d0282066c8318dbd014235620a0c00b000611c4362847d0a4604f420d81411b75055e01d800106560daa050cf270faa0c0408a8f5920ca1a0437c8a990b2a29e202ac53d213900ee08b80030016000401b851902de36bc0b88a7906fe32dc66c8d770c162a4a01bc00102e2000c050823502ae1464050850900aa00ec00081710016000c08b803704a6100c18c87a10e2a433464042538d8e1b1435d8670806f1b2436384710d8a11f420d8ddf006e10141298a8110d6166427e856714f9055e0508055007600040b8800b000611c4362847d02ae148c20d83150a5a0a246ef8405150229c42cc90468513433c80e8288862b37546f6837b080a29c20abc0a1000205c400181571baa08d61bd8a7882af08d4050800102e2000c0ab837b0c0629ca0abc0a1000205c4001831519b2055c65f43158a5a08d405080550002002c00186c7052e0a7c3628d7f0c0a29a48238403080a377c338845304ab0bf402c42358142164c02a803b0002002c00185ed04aa08d466c863284ab028400081710656002c0018dd506f60dac53142358a1214b42ae87df2056433c0038cbe8143015400081710016000c36486c7052e0a7c36281170142376428f85cf0b8e06c42f68d7f02de37542969047080610146ef86710d3e08d46cd416f8d921b1c537856710f213f2050c055000205c40058003062a0cbc1ab816f04aa1014532886b06b6379c664803f01410d6e00186c90d8e1b1408b87e70a3e331427e85670b8d05be001837d14e210140b78dec86af00040b88315065e0154001852d06ae0df45c88a710c2217e42028d8f1bfa1a146fc435780aa00040b88315065e154c195800b00060954202836b14c90cbe00580030d8e0a5c14f86c50a4619c434f86bb065e1c9c1ab8da11992336411a8d8686af002c00186c9052e0a7c36287e70b9e32cc0d8823519550cbe00580030d920a5c14f86c51bce36742e781b1046a360a18ac055000205c4195800b00061b2424086c708ee11c423e81170836148c18a8357065e0d6c531844d14e90d6e23b848106560f1c08b84770d8e1204364800300160cac2918357065e0e4c226844906b50e4e0018a9686b721945338c8b20990d5e21c843710ca298c53384fd07b229a42f083c6865f1a7c291832b00060cbc543867d0d921b1c14f82a50cfe21e4528826b0683)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac47a8879065e029c30f861b09de0c2400f83070bca000c0be88a5208207d487582c711210cbe053861f10f223d430d84ef0612007c183832f000605f4455904103ea43ac1638896827b029c1f4813c865f139c00b86cb063221e40e782c703c70b140a3817e83870b1c7ab413d814e04f40e1893b08b20ccc053813d10ea029c09e88f5065e070c49d81e3060e12344228447123a12cc26182670f9a185439990ae8667029c09e81c31276078c2bc833104ce23d2050c0a112310cc60e1845912750cbe053813d02160c664a086e711d5078e05383d3027a078422c83df11e9078649d81c38dbe250206cc0d9125a22442ce890681b712d426140a7814e24ca043c08706120c2c1e484b90631029e05384ef09ea17ac19881c309ce0c24185832f0972127c02a83c90b2607840ee8009200e1b142e4819101b6184c0008309060e35ec6a08d7710fe354a06dc00106120c1c6b091751b5e370407f853b007a144455740a7814e078c22b80db1281078e0538066827f108c7a440a789ea13bc05384b9124e11ac2f5809109ea139c17482cb228a3b6c2e540a789de13d42f5833106160c241e486c503ba04e480384a103c604fc053820502210cc6266832f865e019c16584ef09ea17ac17482fd041621e2197c091124d0cb615f87e8865712d442c408786160c1c25580870745029e184830b097e029c1e4431d8e1203f218cc30b060e019c2548d9f20b60e8a18ac3e307b6240a189c2c505f90aa689790b68517123c244883a85130f8c5f4426786120c1c1338fb7068a09c61a68e5a84cf0c241838fad009e3f1212ac4c304a71ec43e7423585aa075c2de828b15bd07be7fa8cd6834f069c26141e7891e122c41c41d98b7644920ebc2d50b7a1b4a0e3c2d51f31066e6cf87d2827b12a409e40f585ae12b400b8025011a03d20b8d0b70f76102a0b7c79110bd05ae25281678b7a45120abc5bd18c9055616b80f482a712a43e141439d6e382c1a38eb88283088c13b867f04cd04fe36280e1095a401a09ec30b060e453a09cc01f002e41bc09440db81b624ea09bc851013e228a06dc6dd1265036606c89030b3e223206cc5990b36221a050c8bf108a0334704409192661bbc4754067924e018649986e31281015e03b890c80ab127c8b5405189723432027c3531ae9013611282cd221100ee104911e806f0b147ab40338972401a015c0771e49002e39a87b70811001e27084eb0b95000e6988e4c8003000c0008fe7052e0a9400383630a71001e003802b0016377a015c0010a4a000c3638297053e1b1420b867121c63cc4229816b04a9002e00080031fce0a5c1528645049d001e00380011eda149418380030d9212041558477053e11c415281170056002c63e8c75065a349c2a38c6d04d6325412e8050801700ac01b4007800e0004001800b227a26e464480b91991002e19583d30d92000418386c70a4a0d040008f6d0a4a002c01b8c71106a17fc642853d1919002e0008f6d001600dc19583d300aa3212005c00b006600dc6388c6d21f6323201bc007000602f405c8d870fce32aa019c033006e02f46a940378002013c7b68545001602f46c988731ae500ce0008f6d0a8a002c6368c9500b621cc63a402d87b63062015c00107a605ac798844f00cd001e00180070c0e2a4a003c00100ae164c1e98007089a3cc40b5845e800f000402b800700063f9c24082ab052e11dc23886c500560c74623402b80023fc402b40078002111421e90e28003000c00383d3005a00cc65a806101b2000c000800707a605c411a8007062600aa019c001005a02440158007001600cc09b86030a0200dc6bb8d5902a601346738811078a36e201bc0070002002c015802d012200cc09b860309ae40ac3ef8c5d082a354a019c033005a0244015800707a605c405980b919e61d546624033800200ac00383d302e200cc01b837f196e1d540598ce6806f001c1e981388067002c0158001000e180c26b902b0fbe3174016809101421582000c02b000e0f4c0b88033000236dc1be8cc9017a361c3aa80b319ed0006019802d01220c24015800707a605c400580030d8e045c3f3851f006e00ec0ab910f065a151c000837d198a33346558ca50a0a11fa000c117005a147c196800707a605c401b8091005600040058db301b6075c6bb8d5902ce01343ff4033805a001c1e9817100060aa414f8117006636dc06d851f006e174c1968d7703ce35640e38a28806704fc0168091061200ac00383d302e200cc6f3803706b602dc6c14033805600cc016800707a605c400585051dc61e8481587150fbe050401d813d0bda337a0a0c143005504fe00383d302e2002c0018a62805b001c1e981710002002c0018dab005a0dac09f8dc90fce32ec1be8a62827f00046d5802d000e0f4c1b581710016000c1bd8a62805b00ac0008dab0066001c1e981710016045c28c802d1b9214241bd8f2d0f361fb40a0819102aa04fc6e641558be644520a0c0011b56001c0168dc906f600ac019800b0a123cb43cb87d50a32000c36486c7022e447400b84fd0a7e150c6e88d5d21d2365a09fc6c90d8e14f448684fc805b00040488dab0a32001c1e981710016000c36486c7022e1f9c01d8cbb06fa243427e856717dd00ae0168001005500b60008c7d000e0f4c0b88003005a32146448c790fce) (ReplayFast.packedGroup 6 0xbae17582cb2029012616380150236045c01182150092403a19ec10910a9048e11181228667005401180891b3e41e2198c0751d0d0cbe47382751199055e10481568657038436282d720290ca611d8f471dbd0c661478268862f11bc2c8423984ea08e2098c13102ed0c566728e111c06388405b8e88861701e403b896a80330064007808a839312ec19a81c886131afc249878882ab12b40aa43078622124420742a78f060a020d0c1a119450a2e25a8dc684b301d412c871c84cf0fd42618b610815093616886d482e31254066817084870b544b2828d205a16cc04842358b1a151c04840fb896a03ec261418b80820e7c19485210db5005e00b818a840b005c1c641e7802e0f0a0f2c0170485078e00b865a83c3005c2ee419b802e322a0c4c0170679051600b872c8273005c2fa4137802e443a094c0170bbd03d600b8c9881cf005c8b640e5802e45a206cc0170b5902a600b91668143005c3a54091802e13f2014c0170051021e2bf85850c4e05da033c4e10d25018600b82ed030e08946a480e501ce0a9c83b802918d20792028c2a10526092a019c01706c204a200fcbc70dda308200bc051124e005c0f3845100a2249c019801703ce111c00f403380a2249c00b831901220b5c6fd8c8301e9007e493824d051600cc42282b500c21f3439984cb003e2432030c4c3003e0f6c48640578f6e1eba019c01711d5007e00b809103360c6200bc1070142005c10380a8802f22ac27784f509f2139c18b8051124e005c050801f07a6021c18a401f802e042c0288927003e2144172832b026e03f47fa87cb107e009624784c2803f0144493832b10b207ec028892707c6005c05082e5013e03f43a1871b017e01844228d9f00ad005e0508215058e009400f810b0b7a44a400b82351ee20d6a00bc01f225202842de80330b8a042c10a82c709ce005c2d48579028a062200fc051124e028410a82c709de007c0f090eb0152410403388788153028416390eb006613bc1748187039e357a053c21721d5028643c810b03c603641e98051124e00cc27a84ef09ce0c2418584f9040a085c05380a908b206cc08383f305160c5c25483d10f8612c405040a9840a085c0288139124d029e028892703c2081406c80a7042e416c0f1805100660c2400f8307004a11641f9915d1a36041c054424d89662472102c1e300a213bc00f820505ce4104126826700cf1f84033426780a20784493424d803e13bc0f1820505ce4104028892705d60a3c06c824d027213bc27a84f909ce0c5c01983091a3640b4310817c849b007c27781e3040a0b9c82084f509f2139c1758317051e00cc1848d1b0daa1aec0be4205840a093402884e7002e0bf416281472226019a126c051124e0bf416581e083c7078c0288927039e0b2c033857903c1078e10584e7002e078c0e7413992761ba449940d980660c1c06c83090216416c87c40d980a2249c1a0824d01b204e41848fc7060e3ee41a08e73068e0cba09cc1390682014401984f509de139c184801709f2173c2e5871f0596099c2bc90eb0d2a0bf4198833305d6051c3ca845b062e11ea199c4f509ce172c27785cf059604e438f826721d6007c198904102ed099e1a0813909ea139c2e782cb006613bc184909b18921b5209cc34109ea139c19985cb0272085c1338864866703641a08309060e3f1c7dc8fd5068a0cbe4768883002e0094046908081b30d04019859301b218a4133835c81b3164c019832f0c5e164c019830906660362197c593068213bc273832f01b20d8c2bf432f8b260d0427784e7042e161419783638d7644b2197c217065d0d7644188ed0b3a23ba1a0c4f509ce0d042e5805100660c24199806686830c24183834106d50cce62491448663083c01984f509ce18bc7ab82cb0b9d04e60198630814f13d427386250b9101561a483551cb1014601984cd00a100ce09c8927021a04e449380a706160c1c01983f1093e01541d185bf20b50cbe43488750b3e2172019c139124e005c012808b065e00cc486807710890cbe09c892708aa24341eb88f48067133465e8cbf099200ca126c3db07be23b209ec665049904e6053813d121a04e400b8025066618641ae833101d201dc045832e8663042c422432f814e04f409c83330c32185448683db06120c1c7608ebf1d5a3b141a288f50662029c19985bd112e07d4197435d921a0f6c00b8025063223ac2de8897011a07f403c8eac866704f448683db0272005c01283330632079c892879f0d82211404588bf123201dc0668e8c8667029c09e890d002e00940858845011601dc1998897042a0b1c1adc1bd06af0a6c17e4333860e04e4053813d121a0f6c75f8ec70b3e25048a284a512320c4447a83330c660d062bd88788667029c18483070c3a0daa197c5e5115504e605385e5014e0cbc18c861703ce1e7c30f861b07a604f41f583b7077604e20f3c34111d504e618c86c50272401c252912503ce1304199845b15be08d4369828f01260d0446a884d1102226c8af866a86831bb449d433391ea0ccc223909306810cce00f84ef20820cca1a0d1050143130c3e6873301410cce184830702fa218c001432f814e187c30b861b027a13bc184801f002e0c1c012832f02160b2c19983eb01160bf414d82e7037a41040be886110ca21740fa800286671794053432f814e)) (q (ReplayFast.packedGroup 6 0xc1418181030986212c3e580df0f150e8e085893f08a600ac0818081109e037c25b84510745106e015848d092e23ea207c02b081e243c24888fa881f122424588f6874700ac487840f11690c0623b847f09660c041d1841b01be0c0c182848d0d7e1e243e6810b0dce130c1ef844f11a1106e23f810b08e2238a1d1c3a30216106c23f430188fe0c041d1810b0837040c373884a8747040c429430188fe24fc06f84b30d7e123420d830101ae19f41d186e70216235c20788ae8747037c18183050d7e1234234874702161b9c460828b074511fe015892488fb07f4024440f8d7e0bfc18283030926194420744778056076407c8a210c8a076417f83050966042c23e845108ee122420387b50f9a11fc46e83e3098511fe0ec86ef126111f623e86ef0dda24a223ec8dd0dd2238223bc8d70dde1b9c48881d9122911c6373893e88b724c4374893883170b5c256818b02a9095603682550709114e01588db0dc2247a015c10f0055015e17f83050606015a1d1d121113100ae01588e886030c1418083a280af12441c280570811113617f830300ee12641c24425820e215a20dc3050602106a015c02b1216112c226842508aa10e4370893e889b1134498408394420b5c041444d8dd61092224c659025110e61b783f1093e16ec3788db5080210a60208ffa884b115c49c402b80560434421402b88aa00ac47943a387461092015c3d700550c8e1918321001e4372213c32112d2148420044218c9a05c220fc5930c51106e1d187bd084d10563d8838a80570bfc1818823093200aa207cf450f81102e10981330ae205fa1e6cd3f079a0fee37386ed18ad0f3669f8be70dbe2f92115c187052208ac0dc82e1007e00a21e1cbed18290ede03b8dc7013e07ec38441f3844a07ca1d4c187041204a440a907c82330b1c08c43a386060c143c443a187ce3d720e0c2ed03810e5602f8d46848b09145bb8c290ca2312a1c9c6210b110e4625a89f886fb126440b436997f21b8c60043458532405a11ac4b907ce10820a7c1c500a6053a00ac0150469090e00a824280c300540304341802a1d6200bc015002d0cf600a85e6840b00541024115802a04520f2c01503c9078e00a81e283c300540f0419b802a066a0a2c0150289087600a821c826f005409b4129802a04a207ac01501e9039e00a80e681cb005407240d9802a0362054c0150151028600a80a0812300540484029802a00a2069c63d0da900e601c80d2802b00541a243338c464492197c2d10ced01261588048865701ec6d48ac2802b005449e832b065e03e4371892e86570cac10b8876865f043c195c0150656248c1c988e686570da4473415b82663eaa052c15b014a07a218dcc23099626da17dc39511bd034e06280d285d71a2c116826c85cf1254066840a85c3082480942858a2a144c200426985c60e42027c34f009d08ce04a8e10837f08540df41e780023b9208ac4e103cd03c615f80f0801b0454006421d8d8a36b20f1c2ed03c5005e0cd801684370a1411941bf85aa3d4a0c4c4f10311055e1608c8e823b144c3a7411b85ce19ca08cc21705f9045e3748a9281e703cc2478489022e3e244aa82d7190629f4377810b14ad045e079848f022e198c0d98a21221a254489586ef12b1045e079848f022e04644ad82d70216320c52f86ef151d0466079848f0dda1ba408c89592252254208cc2d70216320c52e4117891e122c4a98a7502161bb452a40f3891a2a62044c1f50745012616f882719ad008e16a8156803b09d444e401584d21b1400a801d00460b54044832b202a038c6578341009207c41d08211040e367c18d83a910ce211c418808d80ee0e8a044c0f300460b54134811b022e04642de81bf224a0cca013c1f90745008e00a8023004e0224195808d01e70bec1a2408d802a008c013808d011203cc64182690233047407c402784d2009c10d811905c21bc407c8833043a3404377887085c3009c10d826911b21bc408e411984d2046410dc3450436082c43b421b868a0bec36282cb202a009c1a2912904360bac17082cb09521b5462c8d8907ca13c43f840278d8a13dc2748345004e0b2c17582fb202a11cc8a285cb0c4a083c1708c58804f009c134811982aa0442013c10310ee009c1a2833d03e20464106811d86fa239a08cc9091126239c08c811d079a210445d889d0fb20cba013c34503e209a400a801d004e008c040888911f222cc1d0815511b2046408e8111107a21b41db889d04ea1f6446343b7823a0b6c16e88c7194e22821d0c26901f2085c4364361896a19aa1aec2bb099509a6086810f04d2239a19ec2d106b90cc603c915084d3115c08c811d07860a3c168833104d20e844658275116d0cc61e183b71fba0424199836110ee0834170833d1082224c453809f06610d861db8fdd051e0d841998d0110b63a9a1e6c2dd114d0f0e25084570daa13a427d811d022e112c1e143b788ae0eda1e1c24b0ced0bae07186c505d50ede49786eb126d0eae03683a287530f6c1f188fe87470a2c04f8708874309ec13c88ac86c307c41b0439f8ece32e21ccc3f502e10d861b0887a8727115c1c9439785b6414465c4393927a1b8449b439181ae10a21c6c4a919950df6377892e86d31b9c49e43618232046c71f435d823a045c12543459a0221da1a0c11b023a0b1c8078f670559) (ReplayFast.packedGroup 6 0x4042077c98913be2c1c24780ef070f1a2414541e186de3b840f0437789ea0e1c08884f5070e0ddc5eb86ed03d630444d58add18820f6c0fe837d012a20cc20f8b33113a0cac2c9879f16ea09d48498ba286ef2f5c37684f5070e07ac1bb811089ef079c0f4437783ae19140e384a505e20ddc60889ab1882309c1ed8077104616a439b8b750e3608e405f84ef17451356897835c870f07ac5eb86ed020644942c984ad038e13542f28c1115ba44140a889fd18820f6c0fe807922b2039c613831d04a613dc5fb425389160c442618253070d135625681c709a913de1f58e6489eb128c07c42378ebe0ac416e8183046e3302278c4ad0cca430c812815489df025484944e780da0552255c5c30b660242251cbd70dde30f223bcb311352303404689fa83d707ac621438385da44ea0f5c1eb021e0e0c23b8bd68707115c0f5437797ae07e459941eb98760ddc0f584ab0946139c1c1810b020e441417481f11eae0a4c4fe89ab15ba1c743988a871fea34245d182e30bca1c5c07e44e7966607d456e44a3987612ac3218a8709560e0c2738107207e2ccc4d589fd05161cfc3998e850e46128c60844e9945607ec54244e7821612aa271c2bb01dd02361ed808c83d707ac62144df8f7e208a26bc4b50a1a0a2a0f5c1eb021e07ac5eb845708ed12ae1d18c3a875743b41e541eb98761b9c1d58bd7187612ac26b810b06ee07ac1ef83d3041e2fdc2f28d4283d7083c1748f57052626ac56e807503d6109226bc1c309570e0c07c43ab89ae12ac5eb83ab06ee30ea1d5cc3b020e0eac26f8b3313fa2b7426c828a89bf042c4d543ab858e16fc10a833705fa2fdc59989fd05360f7c1d581bc89b7371c26cc6890e39135e5eb8107021630ec60883db13fa26ac5998077013e109226ac9fd166630441b08adc899f133c03c807712c5133e5668075132d12c637180f889570e2c61d449787c6302a248c6c72089054616f89fc805700ac0a8448180561bfa006c02b001911fe01586fc88ef1b8462044698b7e387222fc41120a50cde10a833688b7182484a904288a70b1c12a444d89261944651415783ea060c0ab44259fde1c8a010c0210619107e16e8b32840f081c824441587c60f6c60644098ba6107a189c21506250e8e3738bd68717310c1c1c6e318790dde36f8c40866f16fc22f422b826e08aa182c4ad02cd02162de84bf0d8a038c77484a90de20dbc1f48db51dc2148420980850336005c3cc833709b10c0e0eb85bd1dae197c0cd80170ace18a217fc5771a8d095610a90ea81b70b546cf832112d2148436940578a420c82015c383127200ac1bb805707160e8c894890b060644b48a284a5122e114c45e865f033500ae1d1838b06ee44a4015847f091e0bfc182890b060644b48a28645094a245c12a8407042a041c3da862f10ae1f341e980da860700ac23f848f05fe0c0c2c985bd08290e8e1c1845b08fd0956015847f091e0bfc182890b122e225420387bb1585015e1bb805709c613841c582cb07460814054891704aa22f202bc4e309c20e2c1c1842505960814226891300ae44b405482551171015e271842509c20e2c16582050706113448984090056170c28f85c10a36223c482807b00ae033412888b8889b11fc3748930884b109423f440988fe11342048425884a1b7c374892a884b0e0c23f89350dc624a2204c44d07160e0c23f82cb084a24a41ec840912091096226847f0dd20f6c212444d88fe0f6c226437786ee24fa226c377089a24fa1bbc38306ed113627184e1071600ac18282cb22520e8c1028645015223dc0b888b0884b0e2c1c1847f1252240436f892b0596102625485c120590e8e2da912c87170e0c23f88e90dda24e21c1c469070624fc35f802b08fe123c06e830506060e8c44a8cb907161cc21d1c02b08fe123c06e83050606041c3218857074622a21c5c4250f150e0e234802b08fe123c16581b307061cdc39a87b10f6e245c1c5844d121612a43e186d5117a1914204444d805611fc1ec844c870711a40d9891708d200ac23f848f05fe0c0c85b88bd0f3e1f0c2c984a912162b0c44a85bd12620f641c187ad0f9a00ac23f848f0986109625a842488d311a44744471845a340a234c47f08e211fc377838b926211441c5425588fe00ac85b80cd0e6a1edc12a438b80560c1448b8477112a0e2c48584a90b761f0c234840088ef00ac18281d70b5211a6322817111790e2e015847f091e0bfc181807b15861cdc39a87b10f6e0e2c12a8593019a1e7c45e4415912a01ec56184150e6d114e0158305084110d61b7865c88370a4c6b4440f8b1e40b2206c22304ee1dd2204c02b05fe0c14066840c87cb0f9467a43019cb63c040588f8684ab0bfc1828489081104160b68434805700ac49283011272210c18083770dda1ba449f88e9126204148948857121612d412a437788fe1b7c49c43018602210c1bb893f0056249408586e711d10e8e25a856305150dde1bb82d700560bfc18291251442173432289251216245c24485bb080e24c43da87cd074623a41f1810501b6215a1d1c02b0dde24921bbc37700560bfc1828303224a45645108593081e191448b84070f721ec41c1892507aa246c22188f28603210c23f830112160c0425983a304ab0f6c24582ff060609540aa43a3927e042c1d184b308361afc37388d307b6))) (q (q (ReplayFast.packedGroup 6 0x230c707408b8076130422380f304560b1c8758339081612ec085903f053e09f40be8177026215a400b83fd036a18842d6808b06ea12141e98487045643d401d810b058e43ac083844705ea10f41e084b509ae130c3e587cd1fea1ccc20785a70ac62bca1e0ca0b204e27544ed840d13f106d631781b506290ce622283f30b2a0f2a19acdcb0b310c0626b912301f50a2654b86df1531079e19c858483532d8c5c98993081a2fca0a7ca070dd2282a079c4450076111c079814f0352041c0f3853d0b0a16840858f6a83cf00ec079814f04fa0f041dd84bb03ce178431985bd026e1b1c1fe84850982042c21e84ae83cf00ec22380f3029e045c0d4c2c721d63c34083801105fa042c14d9071037a05f42c6853d0e51053e079803b020e00441088215078a0eec22384450512161c83d832504e229ba079c0f3045609f401d82c709760bf4085829b053e152430d86151e1e06f428c803f0032066c04581e707fa0dd424283c9090e0cd40d484770bda00ec083844705ea06442cd8301087a10c42c786a91ea23c247cb814f1ef5163e2c78a0b09ae2cac1888b208b1f2c5c26b89e88a9303cc29e844720f611142bf40f380760b1c11590eb0b5e152401d8107045616cc1e980f30b1d16ce01d81070c6616f4085899d088a31142c745af888e045c2a4c22b007615242f0810b02fa410400c85ad0c2e0c522a4c03b021608ac83d90bb02fa152409c9041003216b616381bd053640fa156c0771d7d08ae223803b0422085408bc117152d058e81686d3094a458a019c163045600cc156427d801209f42c98ffe845708b40b2822a8b4f30245b8835d134d169632689f687f31b1425283f88b47122c2448c068b43144c6f9459d81623c1a2cdcef91f0602c472a4599a0e641042a4847a829f071412d8753029d165e1f183db183916567888594866b0cd458045958a2215040be451182fa14440bb458f937a135c5184583983a2dfc5038b3f13660a2c344835c86d313041b48bfa8a5f14bc618457b95261b8c54c456b820e00ea2abc31113d514be3718c368a1712342458b228a0f0f8c1ed8b1e80771304223803b1b3e0f3201dc5070ad600ec2ab81c71dae075c32f819b002e0ce468d846b0b7a14bc29f850b0426298201dc557088e141c2b381c708e6075c32f8ed70b7a15ec376819b002e00ec19c8b41003e26d468d81f907b6208c03b80951fdd15ee6fd85668a0f141c2b58557038e12940eb86450b7a4494223801f07b626445e88b5902e2118c2b145078ad6155c2de912505aa15ec10485e500460b84315803f153a141a2bdc6ed0ad6155c0e384a503ae19142de9125088e007c4da8c350a3e2e0c5a083db047201dc39b81f9004e2ebc38d8a0b1ec2424a2b6c2bd0576263a2b5c4470acf13041e64563891e0aa229dcb6b13aa2bcc29d897e8abf424c5d8455d8aba1bbc3738c548abb2f843718be68aaf155c223855997c21ba45f245578dda1bbc2238c528aab0e2423284c28a8b0f6c897453b83f2023227bc99117ce3b3c391413b825200ee1048187059a00ec0dc8d990c56006409d84f68a7312ec00b819b0672141229bc2131ff914be76b81d7038e197c236889f002d14b61668ce88a5708040fc8a2e85b70b6c4ed452983f225ca207c94f051625e210ec40f0439149e246848f131d14965e88b59216e2642291cb85186e42dc4db451f970630d485b89b48377438c0dd45118a3215fa286c1f91651141e83881e88a0b0dbc1f483c68a0716f43604501877a10ba091c275024513f67658e7701563c2227dc0ab1d910bfe17f89f4805b0f8c01644f9840207e459e44e9825e084c7f944cf899e2d545f186511799133e8458b570c922d4224bc6651dd109c67db804f04e23eb223bc3df07b62fba20ac3db004d0ea61f18b6685c316f4170432b89120caa1c3cc1f17fa0c44619432b8916302217fc6510c922742119ca070dc6283209eca0b0dbe2832077ca87027a07ac03580ef02ce129410a85bd03460b2c875903f053606e409789ab1882309c5d1840d16e904f60f580ef03ae01ac10a85bd059616a4146865905fa0a6c83e857903361712077c15103d601ac1658ef300d6068c0f58d9f044e26ac88289fd01de06cc23b8c25166207c4274828b0e7e1ccc85b8b73025e04f2077cd9f098203bc60883b71665089e083806a8347042c035415198821ba461e40ef892e105461c406b83d603bc25083a91fba01ac2dd81d902a210020c4c1590b5d05461f88d5b0972141c0f0876f219501ae0f580ef07523f741c3808f09420fb417f845708aa112c03584f917ad01ae119815118222b744d5889d00d640b4168818880d7304426789ab15ba22742c985ab12d201ac0c4cc4104f62dd2035c9ab10461cdc3b18add0346047c168825101522b74195806b1356208c39b87630346047c022824b044e0622195c9ab06562cca119c9df09f6027c1198b07041a296227dcbbf157226245d9849907ae205a27cc1fd15b913d62d880f4875330f45eb80ef08ae0ea220fc2d50b990ea63758c40870f0434077437780360cfa17fc10901dd0abe16a85bd03ae0a3432c83a881df30ec27a837703d6320c14a82af095216ec20081d91b3e0fa428390cb00da43bc020908303c212fc07785e51c3a0f2c314820d05fe43b2077c0ef135627f4599848f070e) (ReplayFast.packedGroup 6 0x66c1ed9035004a02542328533070a0fac1888bba8493041c016901f01d213dc5f083e303f6157412487950f3e12a45e88593178e3b3c2f08ac10076459412985e689ef00b480f848f01d217bc01d85a922ca17c45e3854509ed17c61f485bf0a6e29822f7d01f091e2b0438e87330f9a111c8b284c307be179e22c8bba8b473c3428244df85a212a46cf8c830f860db2230c1f50bc10fee1ef84c28607164c12c427984f22d1a159c6ef16fd09263e1855c83932b7433f8ab4805b00b423086ed168100b6230802d010f1bb45c1402d87f60b4423082f5010e03bc25984970f2a040c12486ed0b461bbc25982f5039200b42f789b084930bd4168849702060c0c2aa801f08ee137c012408787f6118417a856d05ea0b4424b81030dda0acc0fc81e70aaa007c0c185e107b609242c98267023e08ac369902d012a197c849819b0b1e346c2998f1107d605ec2a08086892f320c2b643fb87f611862f3849708c113c63778b3e892f1bbc07784970be2123c2598d9f0be62daa24bc0ef0b5213c424b89b3091e12cc60e85f387b617be89788228bcf11842f38af3020625e417a844700d612cc0a984590f2a1e7c5898593154e2c9458c8b2d00ea094a2f3c4610bce17bc2f8c10312fd17be23085e705ea111c03584b3091e2ac438e87330f9a130c1ef85eb88b22d8a2f3c2f502061f0c3ca879f0952164c2f5844700d612cc4d3899f0bce11641ed807904a6264a2f5c1030f8612a43cf85930f2a07e417a844700d612cc2f085e795a62b5c22c83db0616094c56445e183060962230c6ef08c1177e4db871d15d917763738b4288c311843738c550dce040c07784b305ea166424782b50bba308c2a2831a8bbb16fc17a84c107d214dc02c45cb8dce2e12230c2f50dce169c08185990e3a1ccc3e6844703d612cc01283df08b230020d0c2bd0d7e20740d0431985220c6211bcd170d32172a075c733223203ac23082368baf1d14843416785ae12b489a8166843f3fac383821e8bab458c86a4185971a035c5fa40c98af245ba006c2c30d7e088c0648647047e193c3808265030a00322e7d10116f51726322839888430fd421041979abe065c2e3c5650c5505c632881708b8b197c07245c392d210643194247848e1cfa124c07b20722b0a034c0691dc106ae124907c82b70b542e1815a80a306ac02845c1981e1ba460645b9873230d22dbc3db09ad0e8e1d18bd48b670c0c5dd42478e66207412345af83fe2afa155c21b198107ce33281f2828b2dbc0d98b7c80c305141558060856f0b7c4f841c9856e07222d6c20d1029169e56086e715d9148628e85212259168656086ef15d116664c886e7136d165610685e30ccd163e53086ed152d079e0f38ac086b713041ad43898d124582045c08b071100ce00080328b1b27943778a068b0727943738a0c8adb156437686ef18a515ae50586ed13c915564c886ed136915261658f568a732d0c28fc6e3167d13ae5a086e9167d12c65a086df16850db657486e915d5022e1b6808a86b72bb41ad8ae888f726cc37489b488e32dfc3748b82849f30743718c22848f0b0c391806d049e091c0de40f381e6314c3718c56881f2ec436f8bae88172bac36f8aec87e72e0c36f8b84878b26d436f89b68787037439c9160857f03748b082bf0e710f064ce81b313290e4e03c8d7c86fb2714561894e86eb0cb4503430387d60c0a133c1fd06f906d62598266832b06540da40ad842602b20c4c2ed03110b6e16f82da85c30b5417042af8b520aba1adc5ed096103be01d80ee86771a2c238411589d60452133c48904cd00ae29a802a84b30afc12c4061859a018219cc5310ba90cd6337897a856f1bb43778c1881530b4405486d4853b122c2448c04845f0c44780422b85a219b43694211833614ca101c48b0e321c6c3d687cf0aa9079e3768aea83932f0c3748bc4836b06d458581ff153506d60fd81f5157906a68608b10832b08040fc81fd1541059e0a3803f02a9022e25d83f9104101fe15b856d211900ce0c38032807700ec321807f0116367c223828882c345245ff40f38dd21b7c62a40ad8b7e2cd203fc445011600ec0858d9f06de0b1c10882fd053a12ec14f8ff7134a0b6414d807f020e02548758447015a16fc274813d096a03f47fa87cb09860f7c0d48bfe815b022c01d810b1b3e0dbc163821105fa0a7425d829f1fee26940838447015901fe0458d9f0076111c2b581c906de12ec163821102160bf414d829d053e06547fb89a5015a16fc1f487050c6613a433a807f0ae2174419d80290a7210c411740ad827a0da41ef81b509ae2d02045c03b021608ac0838447011602b40798f6b02ce0a22079c0f3007602b4222808b088e058414441b58dbe135c5a14167858e16f41ad416182ce075c2e28d1b0a2a079a056c08b088e045a045c08b0076042c08384c1207e0b6414d822b088e0b1c04a8f6b201206f405684450b7a267409e84b501fa3fd43e584c307b60f7c5f586df078504c603b84e2815b02540568a0b096a03f439f8733087a147a056c6e90b05022e01d810b020e130481f82d9058e08ac87580f3088e0bd40c883390bda1114205808b1b960cd41e58d1b001e00640b083d302ce0c9423d85ad133a04f48728393096a135c2618b190f96000c7fa820301fa1dc405880ad2056384c7068e051c2e)) (q (ReplayFast.packedGroup 6 0x1f2c1fd865b1326035c39980df0576138c704806d00e601bc0de859306360aec40e800c871304f41e2840f0516050439f873306ba30820dbc409133a04c410b82f50c260e242bc85610c26060c0fa82b9011e267432a894f0726276c06e9161195206da2b0c99d07121a7c0fa808f0bda095c22381eb0bba253c1c991611d4e3abc39982810f9a0ec41fd87e30ac10e2609e83c507120a2a098c1070812042c4de828b0e7e1ccc4ce895f026229e232dc99d130a04c45cb465586c214ca309c9c505161cfc39990f10a6517761678361133d102608581070caa44a431b840912f2102432a848f0cb62cb42ee82a888131954894865b134a184c4a78db10e7e3fd43e583fb08120cdc4c94409903a44a44db896b134e264c22681f50bae15dc1f784088c2744a44d286130cba0b3c506817113f1197656b817115d9184e16382150c260cdc2df829b037a01b427187310e663fd43e6828b13d60fee25983fa8cb7114432ad129078a12c432a810702791956145873f0e6642dc278848f089e0b440b0464f8732191e223806a8c7b116423b4637888e07aa2ebc28b013e0b942eb462d9fde138a1e1c18307850aa625982a889ab0f6c26a462787c60f6c4f7461fa16e2b2a309c2c7042a0bf2308c20920350636158818c8c1f01b4129460b96fe1b8c5c245259322123c259912f0a49181e14891168c0b09b4137829102be0792006c00d0d9d180e00790408c0311644c945ff97ca19fc5c545fb87ea002e066800b1e55172e2e58b588bf3130402c45f5898211441e645f388b20cb20b8c3f502e113de4da867f130911d627b89c8860f03343268306866b122c4ce833513290f7624483fa83570a840d541a9a17e06a210ec47504390ede1ee83b68adb15b481b45e785be179a2f8c07b15e1054611881508a7700b429d4105897604122f7c2d50e750876237821c81a71b1c0694521891e122c4b04463a252148419042e788c60b9a2f4cdf700d515f62be817e8bcf0b9458845e187d21b0a180c3e9095216ec64184010c521e1c66a82930cb20c0227ac4a90d6e1e1c27a84008b830f6c569455987b6267a2abc18301e115367d381991f05136e85b88491561136616e897888cb05a408843e587ca2692167c4d91b6102a625691250b5602a20f1c2cf01c2089417681e321590f96085896684d309a45c44393872635c44df43d988220e6a092ced10b09034631286d280e30344038812487532f443738c36870b253c8b089c486fb0dbc1f2432d97761b9c6004303875200920f1c5e903c50a660fe8a1a84ab0b140e741f78a9a43520a8c0ef02a20a6412a807b005a07ac0859129220a27f46e3873f0e6607dc38e8adc83ef258c1b0899682a303bc03d802d04aa0a64181815103ee0d8456d41f7821612d41ec8361076e258a0a8c07b04aa0a640f5810b02a2265c6068acd0b8207dc3cf85930bc105460a9815086070b144fd81a303d6251c0fd80ef13820cb42f08dd713d90a6612a8299005a01ec181848b0b6d0c0e181844702790c0e3ca810b0076122c185837d13f20f6c39b87330f621f342618465088a155c1c242998532095403d83030076156401d810b2252111c25a83c509b6102a2b3cc1d0dd23082181c03b060615660858533933e12d46e3873f0e661c745694303807612d408583031b8e0d6c39f87330e3a147e4db86e313650c0e16284df02a61b640c181f5060611ea278cc370dbe30d21d1c1f5210d0a6612a802d05310c062b2861d0c460dc40484299888e27c414c814e81b318bc318856501b10a66894813c84ab01ac223829904aa01ec00f803b06c2079a14cc02d05321bb45054299805a279212ac29904aa054c18086e718850c060a983a284ab0a6412a83010dda1b9c3a88c3e86030a6412a8bd30dbe1d445ea429984aa111c14c42d187be135a14cc7510acd09562b684470945091e2478489134501ee5798255005a0b44162807b060216a42298215062603bc0858299053611442998b4313922bfc4bc824719ad0c0628f84f1091e27245a18153088e2c9459981f307b62bfc06b830089e313c45a1407b954e01ec4e48559096a123465c87330f9a179a2acc10b12f101ee4e4855900f62a9424791610e661f3425a85e7898617761ef85b388b22c6203dc559096a1e7c0d981530b26116403d4559821625dc278c16912f1125e17180d701f50f5606b848901f50b4616886e716210b4612a82d1092e16a41ea42d184aa114412a802d0ab2272424b84b505a2199436a879f0952164c22c807b12f10f562788b1080f72a9c5968b25163201ec129c3d504a5156612a8169092f17745874255805a15144e484b1021612d416284eb0f2a44a42998b2504aa0f6c26187cb0f9a3fd4399849684ab14cc25a897907b6130c3e6873315862a9c12a80ef15fe0b8c06b826901f60f6c58d4497892e09540778cd715f915165a086ed162114ce247848912dd08ae2ee8b10805b08ac01684f7820e2c4224bc9750e3a2a8a1d4c7bf0e3908ae115802d020e2d62124c3db075101161288045082e3cca115c02d0492041c2ac901f091e1304115803b01de45941e68d9f0cde075c00f8bd10c8a0f6c1fa84c30f9a1ed420383110b6508ae80f848f09822b040d4871d00ea178439b87330b261ec43e683cd05a2125c3ca86d3205a08ac00f8bd10cbe) (q (ReplayFast.packedGroup 6 0x3d0c257815d02b2222c1dc83af0d3a1af43c98678803b023400582e91eae01fc1488293003a07ac7b4820f05d2179425d87f9032e40a4282401d811a002c107801d015a042c03f800d134a11dc06c87cd0e660e244af40d98966130a056c08d0016083c7ab829305d217941f48d650ff203647a1856505d63512046c289001a13c4005820f0216041c1e2813d216e12d42f28ea90e6605843e683dc80df2e2c3738bb0801b17d4085800b001a0ac403780ef04120bd42cc848f09820f34373808d02420c6a037c00d0dce0bd42ef87330f9a166424784c1079a113c19683fb00dd0036006807f0b32149c26083cd01de002c10480ad178e0d74090c7330f9a0fec00e832c815b002c046c20908d101fe321800a80df10ec0f5400d801a10f40f5401d8aee1794637400d801a11441e2400d88a2123c20591610e661f341fd844f02c1002e006800b01de00742a2822b1bf6140c20781d6803b002c07784b3001a01bc376801d03ae16f40e38d9f0c8a449424384a500fe02344d38559133e0fd426187cd0f6a101c1888600811b07e41cc8c0907b60d7403b808d0e6618b44fc8791012a03c48498b9e80ff16e42aa401d80de002c006801d015a0ea4244876100fe0c12056c2d30b02040c68983050b0601b420a401d80de1b9c00580ef001a08c42cc848f0242007429185f90e6602b43e683fb065904862cc848f03f20ac4373830506360f6c03b808d0e6618b42c18791012a03c42af401d891e0072037c00b01de003403781d70b7a071c3229125094a02664c8839917a101be005800d00de17d44b38761178e01fe1ed84d7013101be006800b01de12cc2cc852700de13545e3406f80160034293859901de2f9c0b883a9003b002c2df80ef001a052c1be806d065a01bc271400b801a00740058aa7045601fc4bc915903b24494073818b165a2c942c980790c8e12cc1299059163101fe005800d154e007403f8447164a01ac1ed809c81e309d40c6409d89660c0a03fc00d001608ac00e838d225619143278b2c80170074005800d00fe169c0ec91590656170408184d7138901fe0c181f50016007403f809d22b20764892859301e2040c8ac89f113f201e40a687650f1a379408fc45913d503c625a828b06c23fd460487cb07ba11645f7409d8016003404c801d001a12d41458ff50f9611441d483dd0be501fe005807f013a03a4813409da24a164c0c181f505720a2c39f875f09ce069204cc1030b0501fe00580e9001a01fc5e38361204d01fe0068be7001603a400e9027091a060c0fa800d01be179c14585d70e7e3fd42e981a10f96111c2c9806b07f61d74196406589520782005c00d035201fc0058ac112d60ac416e848f00ca2b4c2e0835d00ee02343168733138a02543c882f9212609d455a4065801a00741c6912b0c8a193c56b400b801a06a400e811f011e002c4c88559133e1364245807906c2253c0328985044609d48648791195a32c46604065888e424c11380950966069a005c11f011e060c15c807f0d9600340d4801d0d3e17b4247916100ea118439b87330b261d8c3c886c1033e002c16e90df01e208ec64d400b80ea060c15c848f22c21cdc3b1819f0242044c38d8bc70de62f441ed882d105e18b4060871501320274032847f06220fdc005411f80fe00340d4801d071a1e1c32c811f04b2077c4a74259803a00340d4807f023e0e3432c86450f0e44ac12c81df8bc2066c0ef425993f20e642f0819b0bd1047e1c6865919060a4c3c3912b0b7612d414585d70e7e3fd42e987330f96449c38e8091134e15941ee862907de264a03fc00d0352007411884c10b4e01fc2cc8183091e458403a87310e6e3fd43b1828b033e160c08f805904b20c140ab8be705ba227413a83db04ce13bc5d84305978e1b9c61142598af2123c00683e904b20f7c2f94259897e18b404a90931d9a19d200ec00d0a8a00340f384c1079a00740ec801f06c2040c2b541e1897e06de2f081e0803b00340f3855500ea060c0fa848f22c21cc47fa828b04b2164c0db801f07b618b404a84c1079a15ac849830508122f945d782dd003910263768b8b081a2f42182c4a5205a0a3c86941b789820f34641829509520e342f081e1097e15aa006c00d036e10240b5830503ae03bc207c64512f20e645964409821606dc4bc81b7020e272425a8409154e2c941c9c3db060506de0068409036e05ac18281d70c8a03bc25989950726041c1ed912f06ba0d5e26b894e836f00340db84090216023c16580a7042e041c17e82d908a606cc1e08357133e0f6c20784d71285103e1b0894e86af0e241ab840e88a7023c229899f12d607d41b080791d4e276c13b894c88a7123c1ab8ad306ba103e3988ff5051627121abc1f5030601d47538ca901e106de00682cb046206dc10a83570bdd0e4e4cf839918110e261ae871d0c3d06de0858409020e26f414580730e7e07d4399895f06ba285a098c4f7135501ce03981310916267a098c0730b6e267a039c08d0a650036085800d0812041c4e4897900e603bc2298aff19ae1cfc399835d164901ce0068979096218dc0068aa70812142c25891610e661f341fd85b2801b042c0838409133a04c410b81b7058e03bc81f80a705360b641c48459001a253c4f889eb06ba01be3df83fa801b03bc4ce828b0e7e1d047fa87330ef2) (ReplayFast.packedGroup 6 0x1ec24384d707b62daa067c10b019601fc005897f0e3a1cc47fa828b0a9201ea065c00b156101fe17a800b00fe0b14065803702a200b409e845107ca033c18982150536042c4a780fb023e0fec3e687330e46283207dc06d00ee06f42df89f0819f002c03f8037005a032c08589c5001601fc01b802d0196253c17a813d08a20f940a8871d0e661f341fd811e8197042c07d807f058a002c7ab80cb00f603f400e80fd0c7a033a07ec07f019e0c4c14d800b058a3d5c03d828b1fea1f2c0a882f508a20f941fd83370b7e13a453740fb80fe033c00582c51eae01ec1458ff50f96054417a845107ca0fec06584591591033e065800b00fe0b147ab807b05163fd43e581510816042c1e2848f07f605846c282888197002c03f82c51eae01ec14587430ed6027c172815103ea060c16781cd0292042c1e2895f042e1f8203fc07f015b041c049c00b13a901fe00583f301262ac40778643021601ec4bf828b091e3fd43e5807e8127002c049810b12fd024e25a800b07e6123c38e87310e663fd43e6828b00f60ba41078f5705220a4c2f28f43012a03f41718b4d1ed207ac03fc3fb0bd500761458ff50f9612d426b8025066a1482005c00b003a157404986ef00fe168401d84a3096613042b6841f17a2367c5e383db0ac6264425682432016130c3e58ff5204e135c66b8b11022a2e2a049c01d001601fc2d0803b094612cc2ae8d9f098215b420f829d01960fd460e83db0ac6130c4d987cd14421ed432284070622075203fc00b003a01fc2c68103015a1bbc00e83e3001601fc2c684c10ada08c44c8848f0e3a1fec39980950f9a024c29286468127007400584c10ada15742e68459051e2eec04983fb094502b6005801d00fe1634056871d0e661e44067800b003a01fc2c68be103fa03c45d682ef01f630741ed870b04cd03ee00584c1003a15b42ae87870952114430280cb01ea1a442d884a30b921002056c103136501fe00584c1003a15b42ae84b502961bbc1f1807f05ae288489285cd0a36164c0a780fb178e01e422c80ac81f7002c260801d0ada15742e68bd1091216c40f2812117160b8c00584c1003a15b422380fb01ae128a0a7c14b003a1bbc530414d8a8609ba0a5c00b098200742b680cf0aba01fc16b85cd019644942c984b517c2052c60e807904a607520a5d1251442146c16b85b103ca04845d6847d0c8d04860af811981ea09ba067c00b1525032e0058c3080ff03dc2608111003b042c065801d059601fc0e7895e81970074165807f039e032c0d981070c86046406789c507121ccc3e684b5091e170426140cf8196007416581cf0232002c09083e3013a033a090cc1d07b602742238c3c8233007416584a90daa19140d98a830732033e2238a868197007416581cf0016045a060c48906ae25e203fc07f003a002c23d81b3134e122408389b312f2253c1f184d680ff007417a800b00fe06cc08380c10196033c85b87330f9a123c08c8627138a00ec88284c2823342dc3988ff5091e0a2c2838aa7055203ba067c391165a30241ae87311fea371c4fc40cb8016032c23a837513e1032e38e87311fea002c25a828b0a0e0c0a060c01d00fe06cc1658d9f09521b5432280c115ae0e642238adc8183007416584a90daa191436c859300fe06cc230871d0e6a1ccc3db87cd165a0e6406082e707b9030658c8443166501fe00e82cb001613ac03f856706ba1cc47fa828b0137041c0a7407f80161b646cf859308c20db200ec10b0016147c0838233096a0074321835b00fe0e4c127407f801603cc00e864306b61c7439987cd046612d403f852f01330f7404bc45906d101fe00580f30c860d6c38e87330f9a123c118843d07160fec1b4843506fa11e42bd820b0af900760058233096a123c29c8dc70e7e3fd439987cb06ba1c7427190b7049e0d6c036852f01de0fec21a8368801b17942dd84a919aa0c042f083e9041a432c1d5862880170034005807f055e007404c915903b24494081859308b2111c8828ad315ae2b243078154803b002c006807f003a02648ac81d91442449407381030c8a164c2f184e708b2111c0358119220a07f423b8121029606d41298203019e032c47889eb017e030404d80970901052e0fe89f905be012418e8b9f012a455c541412183fa0adc4f8831d012a165453c4119a2be02b65e88bc704a62eea04cc00b003a02362608260811703d464f407f803a003403f81e701de075c2de81c70c8a4494252855501320e643768c3480ff0074006800b0462064403f801f00f20234106827d015a12b416b8a21224a059c081851b0b2616ac08c91630cee02840c4801d0296122c1ed800d0462130c3e687ad011604820a5c4b50ad5048624583db00d6441426187cb1fea15ac66b8b8b0dda2eba08cd1250b560b5c106820502ba15a40bc40ad803a01fc005801f07b6155418184b5106615aa046c01d0b1d01fe00e800d0016163c1068cd4803b002c2a4800d898200741e68459001a00741d484c1079a002c196807f011a02b42bc85e5020635942d68583060a164c25a825307ba01e43e585a71fea03bc1ff80d999ae01ba056c01d0bf10236005801d0982083402c407f87be16642b184b51066160a00ec08d0c6e0074005820f011a073c164829505260ba408c8579001a08c4260841d0bca35943fc85ad0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x2740058b3b15ca325c86f409d80162f2458489e1176a2f0404f83d7045d026e2cd80b5017a387a046c10b0119026604c8a810c9628da04cc6490c9a28fa046c0810346111c046409780162fe2046c10d0119024e17f8a08811b0f3425680238016008a040c00b011a0434040408d821a0032044cc5717ca1b94629408795321b84530407f8dc21b745f0407d97ce1bac62a407b8c82178c3494059840207f4573401f89721212006c06f0216002c024807d001a31fc0058ba908fa2b92006c00b01f20124006807d00f61b2c00f8103041235445018ba90b9e035c1118cd70e8201643bc857904ca05240be407d8016007c03d800d01f21b2c684805880f7003401bc6cb07990036005800d0092313c081800b095a280c01b8ba908fa008c572403780160094510912501ce19842d5803680ef056486b4023838e03e2006c1030016007c0068c4d17ba280c07c8ae504f623f425b814110be2ea43c78ff519da02542f2915715190036005801f01c20b4c0c38c4d189e280c07c8a210b7a082401182e1028241f4099807d001a2ea200fc10d003d01ce3708b82803f002c00f907e80df002c5bd402d8016020200fc103003d009e3708c34803f04340058a0300de1144086800b1676002c00f82df096e037c037802d057a1b2c01281f9006636c439f881d185a19ec1fa8309089a002c2c9875f013e037c35f807315ca055c0138c1700da07b2039c00b0b261d8429b8c1707a60de418e406f821a00b4365801f05ea0f32030c00b0cad01260058bdc805b0434016803b80162cea016c10d005900ce0fc82dd1a0e36c2016c00b189e00b400f800b1406002c0fc82d7095a0b741588db100921cfc7fa8c83144244940e3875f0f1e164c28d85ab05f209ec01980e7175200de0908a8c8067002c609833115c100b60868024804f1d7c1554025801603e200fc00b021a042c5ee401d86de441a006c18705da12440948209030e0bb4248861102ca00cc09b81b8801700dc00e800b001a007c2c6401d803a00dc046802c803b040c01280270ea2003401b803b0dda282c4f885a902d2111c1ed89c5003a253a016c025004e1e543a8800d001600b40a884b300c21bb450589f113f216a40b483db01820c0c4e24061801600b401dc00d006e2792013c00b003e00340494025801600dc0068583003f20cc016400d806e002c26080f7001a15742b6801f08ca0aca00fc00b001a00dc5ac84c10ada15740b4880e803b0274035400d803a0f4c1ed801f001a00943a8863c804b00741ed801f07be00dc2f9400d803e00dc00585cb16d607646cf85bb071a1e1c00686590336376a00fc037001613041e6806f0ea2007a00ec0f7006e1304012801d08ca009400e8751006e002c00f848b004e079c0eb85bd038e3b5c32f912508e6135c09d807a804f00dc012801d0ea2007c3ca84b500160d8403c807b0076449405485930bc6009c37682df03fa30d418e8253012a3d6c5ff4027804a00ec8928593003a1d443ca818b015200dc00f8079096a2f4412990591775007601284b5006e002c037801d055e032c013803b224a45642c98b6b16e201e412985ea804f002c01b806f004a007415781d900190076005802500f6018401381911bf60072013c00b00f601840128073004e139c29d406f810e2d62030c28b0e7e1ccc01281d91b3e033a012c03709820f3431b806f006e0094182848b0016172c26083cd096a01fc26185a70f9608247fa806101b101be01b8025060a122c0058076804b00dc00585cb09820f3401280890b4e03bc6bc845104122694030849700dd0226012803709820f3431b807f806e002c2e584c1079a12d4181807f0b320b7c0f1845100de0f541d4407f806e002c2e584c1079a12d4181859903c6114403783e5092d009601b800b0b9612d403d828b1fea1f2c03f85a71af200942cc407f806e002c2e5815100f60b3c0448dc30b3101de26b807a80e700dc0058b4f06c22aa201dced3006f01fc039809902a6025c083879f0b261e5417a8037007644144f8902713f201dc129811e806f00dc03f80730132026c12a80ac8137025c04c807f020e01cc0a98169006e189c3e1848702a212cc26187cd0e660e1204cc097006e026a04bc07f00e600dc04b809904aa081c056c1f3088e1174114879f02a6001c332869d08b2221435e409980e601fc04b87c3090e054c01b800b00f6165c26b4097896a01cc03f8795006e002c085847b01320db426f86430b2e159c03d83b7012d026601b8073021611ec005871d0e623fd4145807b04aa045a04bc24709ad01fe01b807f020e08ca03fc07300fe00dc07982f508a20f94005820700f60b4404b407f806e12d4079835b08a2042c297851f10921ccc3e6809880e702b401b800b00e60b2c03f80fb1b3e0924085800b0782135c779807a81f701fc005810b12fe03ec1f18ab1013a111c5ba40fb806e01fc08580cf0e661f34039800b0d3e12d40a283dd08b22d7a067c00b12fe1c74558407f806e002c2384073806e002c305403780fe44a403980cf001600dc016810b02a212cc4f883db129e0c0c4e281bf025e26f2067c0ad00e701fc89480cf0f2a00dc0858995001601ec16580731dae075c2de81c7042a197c17e829b1b32135c1e9821080e7265403981f50b6e2b4a067c07f2252002c06781c3038e) (ReplayFast.packedGroup 6 0x3ec1cb80d901ae00ec178802481af060c024839701b200940fc80f10f221ccc39184a7039902c634f807f004a17b400186cb020e0f3203fc18301c208c4016806f028207b4206843d040d019685b88250899009e03980270ca2315a013cc3300ca009c26740739702019403984ce80cb043c122406380c6070c15a816880c70ac415d81888007000c0ab4061821601b202ac73305d1000e09080250006005c08180e300aa0e32015c03b01ba036200bc0250242000c89480ea80070194090802501d60bd410b810b0a9200ac34f8579002e11440478079088e116423187e11e22000c03f814304b220bc3c182810016018406b8e071d363a6474e80630a1d01860d081f50511002e0a281f50409000e001800b1d2d00ae012812100ca03ac01682cb042e0bf416c8549021600ac047807900c21a5c0588ea7195204a407c86af1d6610f43e840f982c209840dc81910932155a058c0eb042e042c030869700f2023c016827d0a9204cc058406180f2023c016827d0a9203e40998ebd00c202c62a48e0b017a02c475d8e8707d60ebc1da807f07f2118c0a14133825207d40d381cf04ee064207cc079011e03e4753402b804a048403280eb005a0b2c10b82fd05361524085816b0b7a06fc0eb81bd02c604cc3e88677003241d482086350056067c77882e701c1067e0168129033e027c0f181e104ee077a0cfceed033e3bd2015d0411e6200b407c802a833f097435482428253094c09e82770be100ae012802b016238f40e2803a8057085c77b8eff1df63bbc284817d0136186c77e802b04c63b52032c0250242041c042806b01020bec0c1802d020e04a4103849500ca067c01688330455067e016801700de0bfc11840178426005a094c107053a00b425281c708a20c040cf81cf015a22740944301894a041c0e381290462208c17fc7330f2203c4419809c85f7041c024419f838607f40e740c180a61f5416240838182020a03cc30b00f2067a174c18309b6081a173c09f007503ae01682e481bb0374158807501d503b601680ec85cb01b408842e182fe43dc0bb409981320b7454a406789ca019a16ec6cb013229fc3288a3c803f127c1b7801e82f30214035407980f201d40bc42d788323b72169c6c500f90b1629a8a6a857301d44c342b7856e0ae45dc428d977630043708bfe84eb07ec1008b0484e33e747d083471ca9075625091630da9039e02482dd007502262f881f9038501fe03f81f501110216220802d0206041c2238441088a10f441983cd012e009404282710312074c0ea821103860aec07384ca84e3060c115c0ad045502163628103097a038c1b783e9010a12a421785e10791091e5b48275172908ae15a803b00de081c0fc82dd15ed07360c18823025103b60e18189048e084420681d280cb0ad441180ed039a03341154055810a019200bc5bd051a075c32c80170336171a027c2c504e2013c02a42d188620d6466742cf8cfe2942164c42f18e50b1613882c506a20d0c73342c59cba0d2c7d7424d8942093215ec5ff17ad0ae63758bfe856f1bac5dd41bb92d206ea107c03b041e0092065c49f2195024e065809285670fc4319421f948e29c44dd821f14e90abe1528001049502b6024802d015a047a0f3c5170a3a18ca005c00b03cd0aae2288206830b14c40c2868309ba134c4028338830b14c440687c50e561f8c19c84d10ab5002e0058184848b002c12242a98016330a14ec00b17b50a2e0058a9e8513002c4e3426780162ce2132c00b189509860058c1284b3002c37b425580161bd2129c00b15f5093e00589828493002c5a5424780162e1a121c00b174908ce0058ba68463002c5d4422f80162fc2115c00b180508a600589f2844f002c5cc421180162f22105c00b164d08260058c28840f002c616420580162b62101c00b17e907b60058c3a83cf002c4f341e5801625220f1c00b13b1078600589ce83bf002c4ff41d580162f020e9c00b17b1073e0058aac839b002c5b241c380162d4a0dcc00b16ed06d60058b78834f002c55941a580162b8a0d0c00b1385067e0058ace832f002c56a419180162b820c6c00b1471062e0058a8a8313002c4c54183801626ba0bcc00b133105a6005897c82cf002c4d04161801626b20abc00b151905560058a7a82a7002c4ab415180162a220a7c00b1639052e0058970828b002c597413d80162cda09dc00b140104a60058c168243002c627411f8016313208bc00b16b902260058b1480ff002c562407d811201fc03e41158d8e1b2404841058a22161a07ec28f221503ee0058c4f135e2ea45bd8123185903e60058c4d175209dc5bd40f39dd60bec87140ef877e10ba073c7bb060d03860058a0281b3002c57240cf8016173a036c0810346111c03640cb8196273432489d28197192c2d2406d821a01b202cc0590b5e2f7a060c00b143102a67228f8301723a9a050c0b31de1027600581d28107002c52d406d879a002c05480250102068c222843d0206023407086c5095a0b5c0aa8083144244940ec83330e06458c30a80e50c42028484d83fd00da07042ed8097013a041404d409d9c8a3e041a88f8280db002c2c9806d013902a61e6800b004a02040d18445087a040c046815502ce020c89281d9151a002c2c9806d02fe0834312809d9b2202a404e8c4d015b002c13d8b7a8153)) (q (ReplayFast.packedGroup 6 0x3ec04a821f033e022c7de405b8d2e13340f881c701e2178c3a8863105ae023c18a8e19012e3b2a004c1f12136002474f81c680131a5c03581f1030e3a7c004814500b60524027833f00be006407d873d09f9016e6cf85d1059a038a004c0091b3e01f2004c59300120524139804f05aa12ac19f865f01a6003c00c808c80a307c40d08a0f05e63f742e88c61059a426c319805b026e014413e8d3481bb115c220844b01ca0734166822501da03740d08fdd185604941378cb5009d07368b185d12136435406d826f11be013a072c1f1038e283c17680ed22c6174484d90d50c6609b411680e481db0bb489081f71459005e016806d010603b4100801680f712e403d900120d901ee25c867520d2417a03bc077229a01ec43e40838212020a0e5c4f9161a07ec5ef41c9931a07ec4b641a18a560682041c107010607e402440838076020c0848024837b06f45d641c7838e07fc1008a12838f0a6452e40838212020a07dc2cf152d03d633f80fb1761033e15e81fd01e9020e0838083005a01846508231019e01ba0c9c193057d020e1788082838b295c1008a7c8387162c02985350396201a092cb6d09da04920dfce7b1fae05947e741bd8cfe314a0ddc0af0172386a0dbc76722c106ce10b810f02ad06ae6108c570b3e2baa0d3c2c3058225aa0d0ca5d03f62892046c29b051e023200ac3530029067e1eb801483370f8400a418f86a200520b5c34f0029059e1a6801482cb0d2c00a4163869200520afc3470029054e1a18014829f0d5400a40a186ce0282019c1d9006505267f481ba828b0a440d5414389060872029c053058904e614b82ae826709340164115822a0cf2094cc210dc2308a08ccb410dc22d0a08bcf1f02863a32088c4930936059a079d0e3009d02fe816832f080102862258418808714a44c640018002010c525835901e5026e04d859b01423912054c0a9017e36fa04bc30b002a0e54087809703fa0ae204bc10f156e0bdc04b409da0d602747e18e868203153c2a1804e81fb025c00a40fb81f230d43288b8281f319243258b7081eb072457540f1857a07f40e48a1c81a339847dd80bd1f1502fe05e80b71d7500de01b8002813b02cc0578e0a812f09c48ad8e5106963e6a048c1e70f31013e1b5804f0029022e1888015812e110400a405b8b7e0aca019cfdd07e216ec6ad838d094212e40db4015812e042402d808b002a0adc5fd401597ee016c5dd89eb011600544c9809117fe00cc5c98141013900ce02d8bbb13d6022c5fb8015132602445378bff006609ec04ecb630ea20a32019cbbb056a0b7c04b80331632083404e8ff50f1e217c1468fdd159102761108cf081230ad416f8bef01f203c42658bfb0e623fd42f28cd719e22e4c04a915714dd022e22b809680b7043c04b4015821a025a006c6cb0bda003422b8002801b115c00a800d0b6a16ac07a82870c461af43228625036616ec0f9805b088e11644b4826f11be013c4c98117045e0e64101405b8216005600a81f300d90056088800d0b5616d4177811905d603940af8156801b00347ee80150426055a02ac18d02a60e640aa400d813a0054006805522521e1c6418291051e0a4c1b8808b0121015600a81f1224a1b040f98257001a1a7c2f6808f00b618a41e980fd00aa198407a80bf205a121c250807901a2083c08381011d1e3a440c28e9481a3449405f902d094203f404e80550cc20244006805b0c520054068812901f605941da8344825303d455d821881a3024404582ef022102fe07e809d00aa1984048801505220a3c165808b81ea022c135815f04310156006805b0c520f4c892801503e21b040f980d1217a1004235846f08b201e4223913307a2025405f80550e3103f6006805b0c52005407e80d108020a4c18b40fd801a03f4237859105420a6c35b826c820301bc0c180cd0c5a027c11440fd801a106c816405b813a0054006856f0aca15e4048836300b5027632c833b08da100202dc21905da063c2c8846f080240b435a829104d90056006862b0af2055c00683ed0c5d003622b800d0af2055a006c00d002a04cc89640158d9617b422b8003002a320c27a8606802b04a40068633002a084c10684570d9617b400181f1224a07cc2e9813301ce111c03584590d821004369846b090e0a44147913302221f640808149012a025c027830f00b602740e8828a813b0e8c2f8820b029617ec0a7405b80aa1da200ac6cb0bda115c001800d224a04a43198015043203f40ed86d3052231da00ac6cb0bda115c001800d224a075c0e386b708d60444177826f05060402006c6cb0bda115c0018619050e16d42d580f50b7a16ec0f98129088e01ac35e800d0cb203f40478079002a04e404e8eab1d6a3abc7518ead1d4e016c1a4887282870e041bf8f16825304a4099c6590cc2066a094c617224a1b2c2f6912d217a000c1dd9093022103f6330844881f7159434785e302ca154207cc5ed01f2115c01240f997fe1bac5fd40f19632208c39987910e623fd415a82df05ea07e46d882f900d6110405640e3a1960376871824a80ef0bb403b40d782d2093c0f2814102c101fe03f8024811b3f4c07e407f82160b1c10a90eb0462041c163821521d601fc08f802d00de023408380e1088e07b45ad82aa811b02340c140cf804a17b400186cb005a060c0838049019e) (q (ReplayFast.packedGroup 6 0x14542ba85730d5e1aa403d8fe10862019a071c44b070d03767c38f9501ba1abc366823d0e9a0e1c40184030ca5037606e80e303323e1a076cfbb1d920e04072c19d15a5035e06b8e4081c7037409391371f39034e0698f8681bb00f41af854d035a3e540cc8fda81b73e440af8e4e81a303447dc40d79ee6057c7ba4039880a00e2069ce4b02be3e32068cfc702be39ca067c571004903260cd80c8819b15d40cd85710aea144c28b802507a6032c064c19f183902fe05f815302ca397a05fcfb1031e39a2052cbbd092a261a04dce2b02c6389a04cc09b0132063c0b58e5681373e7472a80151f490266728814f1f3d025e7a4818f1e79024e0af8f3e80f701ec7e48e7502be3eea046cfd5031e39e2044c16b002a39ca041ce8304a231842c2408181fe00c401e8e5a80f701ec7d981651cc101ee0c7809a80ef06f461e40658366009202ec6391015016611d877e80ab016417a869f0bda3a9c02a800304b2095c153882e80b3042c0c14055805a01bc08380e100fe036439187370ec6126c085807f034e3a9c2f6869f05ea32a410d8255105620bc3f9878305020b8c1e1803b0bb217947584051809207f406c401781de0e52005c087152d001e0038455088a00240c1800708aa00b4037800708aa116422784450012002c035808300a2009402a8151041236040b8801680ab10840aa89f91b0205041134051805a022402681f9029604f4210820a809b06240e984210421002e00384450012113c22c845500fe0144005802d007607d4026405180a20152026c197032201344b54055800e115422280250a9207aa028c007088a002404181f108aa00b422c844f00fe00940288d81050e062c16e805480a317b40288002809b10840e74007807e0094026843d088e00fc016800700fe07c402c810b050e09142e8806501b207d401d8183040e01740374065834a07d41338549024101760f88075019a019474985931c3a023a02cc5ed009a10f4223803f000e01fc04180030216014608886bf005a02c40b08191041206e40ef824300ca0aa41118192809b001c01f81f1009a014436582cb004a17b4875800280a3009403f80d900fe01440f58009005a020c0fa803b00b2035c65c87311fea017466b80b103bd0176058824280b307c403b815680a307ac016808303e209940da81a5027605040fa8233004a099c03b818a809b002401f802d000e01fc04181f108a200942f6800d03d601340fa80510316000c064826680a300b40888051031a07842f881690fc245840ac873103de0922028c18319721cc47fa817102aa27e410587e119ae0564113404d839e065c0d2817112d500fe0878006801302040d1400780a2043422b8441089600240f88007009a133404685690126029402e817700b2025c8778d4b007e01ea04bd043012d01660f88569014a04340418fdd21ea016202ec1f12082017418a801921de3f742df852d013102968718bcf0c0605da049c1f10012014404684c5099a013400384570882112c34b8093019e029405f80a121c62f3c0bb80410b460c52052cd470bca029205fc0a9017a02d673181531cdd02a67de8fcb02be39da04bc697099a07c4047831501520bdc04b82bd2079024e0038051001207c404685690ae21334026810d08ae110422580831fba024c2df81370642016409782cd1bd1016603585d1013202541ca80588127014400381f1099a428202cc0b5099e024c01382db19e21cfc39980f90a450136028800903e20234004800700a207c402c81a903e2020c0048051000e013402c844108ae112c7ee85d1099a02641ca8011179e02d426781f9023102d60f880d1013602f40af8fc8813739b40a98e74813317440f8809b05ee133c04c8e75016a389204cc0bd0b39016622b844100ed0136220845703e2013403b81a880871714099400780a2115c00481f1000e010c06e8195025e31ac08e82e0808700240038051088201ac08684570896020c0f880d300861334741857f05c214f42a1812f032a01640f48d4b01520bdc35480991c3217f47ef40439a2e1622003c051001207c4046805108ae001c2bf84c9050a01f2003c1f10012014422b844b021a1104035804301ba036c004815d03e214f40f484e109da014422b810d08960b844628d4b2086132400380bf00f903760ac916f020a14fc29e81c08087072c021820103f609d40e4842115dd010e5bf8043084214345e540db80a21104035810d08ae112c04180db04022dfc06e89f9185e05045cd40dd81ba2eac4d88b5b140903762108bad0282252a06dc051088201ac08684570896020c04c80db03f609d457781c90842072a06dc05108ae112c00480d300fa056c16a81d50afd034e028800903e2023204cc9e3179609a45ef408d8882112c266805b82fa05fc46f80f28013016c028810d0896002426684c904a2438c0f88a6105ee026c05490230fce432a02dc051021a115c220844b1482016c0358099011a034c7ee8a8307322574370895a81a7026410081c50732256204cca570732254202dc09900b6034c52b864d14bd034e100808d1fba07143268a8e811b07f450f405b946608040fe8b7f1fba2842004c00900a3020c0754009810607c4225844108ae043403584cd0992037434b80510012458c630805b1fba036c6cf8587038a013c080854703d2) (ReplayFast.packedGroup 6 0xe634f804f01fa1abc354803900f640c405440438086039a037c06f020e0e6c84a80890026003c16440418082026c719404180823d040a78f3e800b0a9414f8004805b00b479d80931c6900b60168165031e3ce201fc03f013e3e840a78fa2813f059c0b28fa4813738dc0b18e34811b026c0468f1b02ca3c7204bc065078d023604d8103029e3c6202ac0551fb239f40b28fd081130e3c4b440798bee061200ac0f1012e00540a78f3a805b00b471840118bca0042020c16502ce3d2201fce551ca6058c72b401d803a034a01ac37f01c9007600e8153031e392200ece4702ca3e1200bc01d002e00dc01f80b108322f3c02080ce803b00dc00b801d1cd239cc0b18e78803b00740a781651f9900767ea81671f8d005e01b8017003a02240464017806e007401a8075002d00d6644818f1bb1005e01a801d002e01e47118e73061e014c0568d47007a00640578e1480a3067c0284079815a007401a8017031e3c1418780531a8e00f400c80ab1d8d014e03780792195007601a809f00a6007403c80cb06de0194037845f085e041a00ec09f003a014e6f38db70a2e0d0200ec09f006a028c1d680b501a200d40538eeb076a0ecc46f801d00a502d6051807f013e3efc2a0806d0045028e08280a3077e3c0c05a80b31f71028e08280b51f72027c7df80a3072a02cc78140a3806a01d421740539ede3c2c7f18f7d1fca3c8c0298ff9014502d604f8e5f1cf2145c05a8321064a003c05f8d46816b145c6448035019e007c02084110f31027e05a809f1cbd029e02b8065075a104a04fcc890aa600d404f80bf0862029c06180c100ae3a0401b80750d4639cc280860d0c52314a060c09f0856322401a801e813f322401a810911be390c64480351dd60c8c71d8e2d013e105c208806502da3a042428e2301460ef43a480c11cfd02d605a814f006a041401b8dd9021610ac00f410b806a041401b8dd90213041c208801e820f033c00f80410f32139427083770619041605880ad064502d60a780371f71026e04d8e2880ab0154737814f1f9502a605480b5031e05947da410382ce058c7144101815a01b434940f98a7a008a07bc6bb0ba103ce07f837b1dce3d540e18f5e81e338d4718816b1c6d03ae5ca80eb178903be05e824681d7266c6038c1f02462da205ec27b04f102ee4e589f913ba275c11c89448003084c0be800102fd02e607f81bb1d4102de05c80bb1d9202dc73a40bb817a02ec70b40b99d663e5405c8e4e81d33a2c78380b91c4900366308bb68007003400140cb8196000a073d02f000502860508002806700cc00140e3a006000a00fc01f0005038622d800281bf10e400140dd846a000a06dc3a10005036685e800281a3131c00140cf8c12000a066cfdd000502fe21b80028163112c00140ad8882000a053c43f0005027e24e8002812b11540014085821e000a040c109000501fe1f6800280f30f9c00140758992000a037c49f000501b622b800280cb1314001406387b2425202dc05b00c639dc0b58e7c80c700540c78fd880c3000c1b7849f00260c7c0318c93192a0182031c00306de127c0318def1be20182031c00306de0f9c24f814f1bc2378c030c2c9003d016e7e08e63029e3ef202ac16302ce39da026c00307ce12e433a81dd046900ee0cf8d4e806f13340014025a086000a011c587007215fa00ecd47001e423a001c157004a008c0d98003003a15e4223845908a2016a00ec03700c2111400e403780aa01840268023004a00dc0d981eb01b2046c05381830526018c01d839f0241018e2f2838280ab01540704061807a02c408f4055820e008a001c023020e009400180e0809b00940318022806f01fc011402d82a638ca011c02d009a00942f682e5004600da026c02508a20132028c129178d0076028801d059643ac0328050803b00b4003805100fe10f422385d1048a00940d9810b21d6363c6c681830c0e036403a8431085a3acc06d808f1f160e7400e4051810a03aa024c587007200ac0a6857e8057161c01c8588801b3f740068ad080070fb4001803d0305000e1f683e9009200ac00186bf00fe00b400380df07a603a41618079011e10943918055012a027c398806f007617947a1818100a20aa405887850446090a028cf43052643aa001c5ed00060a1c090402b87da00aa024c3ed036600ae07b80ea8047041c03683cd00c2129401180250f2a02b402480d900a2040c0c181571942039c015816e80db1144030402b805601ba030c0610049018e0d9828680c3041c026c02d00da03ac040806f00c201340bc4061805a001c036806300c2020403780ad01ce060c17c87910e6642dc1034081805a081c037800d005a01b40c1844700d605c40904061906603aa01fc0bf01a100f6086802d00c100e62b88025099a00e40678575007d00e628c80cd01fe145c28985150ae200f401c8024807b3e9c7dc8fdb1f2600f435781731eee355c7a540398a2e145428c80cd01fe02047d48f9d1e6e00e478a40818a26145c0658515217a146406680ff0aea15cc27f80dd02e6020407181ad01de04aa071c5130a2e145485e8519019a03fc2b980e31f761b3411e86af04a22e02071c74d0a32033407f851501c608f4077c23b1e41038e1d885130a2e032c28a90bd019a15d42b980ef01c61b347bc8f4f04b609fa077c0cd0a2e)))) (q (q (ReplayFast.packedGroup 5 0x4041de81430c52222c109800a800700a400080ad004a150401e808500ea002402f8047001e237c00680b100da17b418a809d0c46187400b8035019a000c0528043205a452c83083190076067c01c80f31d960164752403b81de2f1201ac3150c46005c036803500763a0c2c28467035500ee18a862300da03dc0758027033e00ec27d80e8806b01b4137831900ce41841b290ad004e00d201ec0ad1a8e0cfc2a5802900b602b46a3833f0a9600a446f800d00da00541378069013100a605688df016201b4000832321c60384378800f03d6351c1688061003305ec13780fa800301b4058800d007a00a4007801921de16fc0288053179e000454b4051807a00a400c90ef0b7e003c058800d00a201b4041807b004e094487181af000e0072041c06d218a1744630804f0a5a426a03dc07b179e023a014c0ad0162003401e805100da00a4041881321c610a431482512002024e013808f837e023c0b381631ce9023e736814f1f91020e036804f002a026446f833f0a96016c137806984be2eba014c0ad0162003401e805100ea019403690211a8e021c0038e83003a44e404182510c8a00b407e80b100da01ec8188671213202a431d80c704be023c41b80690051023e03681350c0e2eba043c06d01ee009c03d4051819a037c0474039833e045a01ac0b701d205d431182130172005c07680350166385a006c69f012a01d405680b1006e003404988df013600e42a08d47001e02940048019072a0214035808704de028c028809f0d523ea2052c0cd050a010c20081470b0a188c0bb40a38d3e028c1288e830b0a05d418a40a38d3e133c07a809d09fa067c05e4087815a00240068095016200dc04980391a8e00641ca809b020a021403a869f00ce0c9c1b291330daa021c357809c810f1a7c05b81750c46084c05c801700a203b201cc09b001a025405680b1006e024c46f808500ea019434f80390a96019c19391330d2644fc36a84f3022a0ef4314863106e606c4043409b801a025405680b1006e024c04080850012026c056869f223600e604a81050071026e322809311be01ac6a383950a821454007801921364184137809b0d52027204dc69f013e026c04e409f80a213f204dc0cd0086051c0bb84fd041a067c05e8ad301762c0c4c380a5036d024e019804f01fa1abc354807b20c202a2019c05708320222006c0750102021401b80ad0012025405880330126036c06e800d00223fec5e780888127237c019809321c6021c6a3800f179d021e0bd80868127417406585bf21de0cfc6a3854b00730264354805a801b1a7c02780fd00721abc006807a811300fc35986af037d) (ReplayFast.packedGroup 4 0x12401180f9000a150c03b82bd0336004400bc0dd0141004607e802d01ae1bac12d8bae801b00440588095009e0c84056806d001a3f6468b8969002e438c07f8fe91d8a067473884ff04ae023402b8fd7048200c4096874d07623e94019827e801b3f1404280ad00190046056806d1baa374c00f80dd002218fc7bf40119f8a02b40428fd9001b04fc035400b8866006c3b640098baa1b52002c5410045000e11f80728003025403f8003016200040038081000a0c5400e80910b86004406e400580ea0194056800500060034058806d0012188c30e800b0a0a0f2c0508f29010e0c6413782251855002e81680d920c2181a004c075000600340588001009e0024005400f865203fa004c36f074e186404b4005815a00240038003001a02c4036800100ea0014871800b001e2f3c28b86f1004a04e40228251049619c414a863b003d009600680b100da000407b802718a202da007c697007e01540348040801701b421380a100ae3c4c04940058d2e00b402780fd003a02a412f862302622e741d2800b1729000e00680b100da00040568029001201d400180050132005434b805b0262097c5ce800b20ba2e52005c19f01160ab2002c03d00be000405680b10036019403a808518b20c54001802911be01b41378319000a152c3b68025090a)) (q (ReplayFast.packedGroup 3 0x1403a80b1015a01b40428001001201f2002c037012a0004042806d05a602c40568007001a03e400280170151003601b806500b60154191806f1bde37840a78c92800f0214056806b012a02c40088007001a02b404a806d006e004400388df04de005404c825f079d003646f806d21c60062003c011010a02b4035803700ca020404a800100da0b4c058803f009e010404686a921c6108c12f80c5000e00340078e671ec6012c01781130476035413f808f0efa10a467d904f08fe01c4761400f8192053c03c8c7b1c9239ac33a801f009a42ec010400d8162025402790e3001e0032008c037012a0004042806d015a) (q (ReplayFast.packedGroup 2 0x1e2a5902d01b244cc8254003812a00040368005005600dc0328075010a0b4c05880ad009e001c001800d0012109a006c0d901ce0172004c0630736004c3b64003809e438c046800319f20942001c003007d001e0588095006e000403680050056013c87182a3052a092c00340038ba2023c0448002800f) (ReplayFast.packedGroup 1 0x201b40568095010a0b4c03a8005000602c4005807d0a96001c86a80e3052a0b54899801f046d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32299 : (runProg 6 (evenMask 217) (s32299,get4 s32299 0) p32299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h63 h64 h76 h80 h103 h108 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1221 8),Z5305,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2133,(R (R Z5788 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u64 Z2851 64),Z6704,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z290,Z4328,Z290,Z290⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5401 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2325 109),(R Z6000 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3015,(R Z6875 u68 68),Z3015,Z3015⟩⟩,⟨⟨(R Z776 u75 75),Z4607,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6178 u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨Z1042,Z5128,Z1042,Z1042⟩,⟨Z1943,Z5650,Z1943,Z1943⟩,⟨Z2676,Z6470,Z2676,Z2676⟩,⟨Z3586,(R Z7633 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R Z5327 u20 20),Z1254,Z1254⟩,⟨Z2208,(R (R Z5815 u63 63) u127 127),Z2208,Z2208⟩,⟨Z2878,(R Z6740 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z314,Z4402,Z314,Z314⟩,⟨(R u93 Z1493 93),Z5427,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6046,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3053 64),Z6956,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z900,(R (R Z4705 u63 63) u127 127),Z900,Z900⟩,⟨Z1759,Z5556,Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6224 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3413,(R Z7269 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z1117,Z5173,Z1117,Z1117⟩,⟨Z1971,Z5696,Z1971,Z1971⟩,⟨Z2755,(R Z6516 u92 92),Z2755,Z2755⟩,⟨Z3641,(R Z7697 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4186 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1327,Z1327⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5861 u63 63) u127 127),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2934 113),(R Z6810 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4471,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6078,Z2435,Z2435⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7001,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z931,(R (R Z4732 u63 63) u127 127),Z931,Z931⟩,⟨Z1818,(R (R Z5585 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6356,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7364 u75 75),Z3463,Z3463⟩⟩,⟨⟨Z1147,Z5216,Z1147,Z1147⟩,⟨(R u103 Z2019 103),Z5720,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2777,Z6572,Z2777,Z2777⟩,⟨Z3733,Z7757,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4260 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1374,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1374,Z1374⟩,⟨(R u45 Z2300 45),(R (R Z5962 u68 68) u74 74),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R Z6845 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4543,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6124,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3277 64),(R Z7064 u75 75),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z972,Z5093,Z972,Z972⟩,⟨(R u108 Z1852 108),Z5614,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2653 u20 20),Z6420,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3530,Z7531,Z3530,Z3530⟩⟩,⟨⟨Z1193,Z5263,Z1193,Z1193⟩,⟨(R u8 Z2049 8),(R (R Z5749 u63 63) u127 127),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2819 103),Z6622,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3795,Z7815,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3850,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1231,Z5310,Z1231,Z1231⟩,⟨(R Z2158 u44 44),(R (R Z5801 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z2855 64),(R Z6719 u68 68),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4350,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1474 29),(R Z5409 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R Z6012 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3024 u63 63),Z6893,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4618 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6187 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,Z7150,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z5659,Z1948,Z1948⟩,⟨Z2680,Z6478,Z2680,Z2680⟩,⟨Z3594,Z7646,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1287 93),(R Z5331 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2212 u44 44),Z5844,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2887 u128 128),(R (R Z6756 u68 68) u74 74),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4419 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1497 93),Z5432,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6055,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3059 64),Z6972,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4711,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z5568,Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z6248 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3422,(R Z7312 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z1122,Z5179,Z1122,Z1122⟩,⟨Z1975,(R (R Z5701 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2760,Z6534,Z2760,Z2760⟩,⟨Z3649,(R Z7709 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4194,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1342,(R Z5356 u20 20),Z1342,Z1342⟩,⟨(R u108 Z2280 108),(R (R Z5865 u63 63) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2958,(R Z6820 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z465,Z4500,Z465,Z465⟩,⟨(R u93 Z1529 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6084,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7013,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6372,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R Z7371 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1158,(R (R Z5234 u63 63) u127 127),Z1158,Z1158⟩,⟨(R u103 Z2025 103),Z5733,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2782,Z6584,Z2782,Z2782⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4280 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z5378 u20 20),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2312 45),(R Z5974 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R Z6851 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z671,(R (R Z4551 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6134,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3281 64),Z7087,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z985,Z5100,Z985,Z985⟩,⟨(R u108 Z1861 108),Z5622,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2661,Z6434,Z2661,Z2661⟩,⟨Z3538,Z7542,Z3538,Z3538⟩⟩,⟨⟨Z1197,Z5274,Z1197,Z1197⟩,⟨(R u103 Z2059 103),Z5757,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),Z6658,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3810,Z7844,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1238,(R Z5314 u20 20),Z1238,Z1238⟩,⟨(R u108 Z2164 108),(R (R Z5806 u63 63) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2859,(R Z6723 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z298,Z4364,Z298,Z298⟩,⟨(R u93 Z1485 93),(R Z5413 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z6020 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3035,(R Z6913 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4659,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1723,(R (R Z5541 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R Z6200 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3355,(R Z7207 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z1095,(R (R Z5147 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨Z2731,Z6486,Z2731,Z2731⟩,⟨Z3615,Z7657,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4126 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1307,Z1307⟩,⟨(R u108 Z2223 108),(R (R Z5849 u63 63) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2891 u128 128),(R (R Z6769 u68 68) u75 75),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),Z4435,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1501 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z6059 u92 92),Z2382,Z2382⟩,⟨Z3067,Z6978,Z3067,Z3067⟩⟩,⟨⟨Z921,(R (R Z4719 u63 63) u127 127),Z921,Z921⟩,⟨Z1789,Z5573,Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6262 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3451,(R Z7334 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1134,Z5187,Z1134,Z1134⟩,⟨(R u103 Z2008 103),(R (R Z5707 u63 63) u127 127),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2768,Z6546,Z2768,Z2768⟩,⟨Z3675,Z7736,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4240,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R (R Z5362 u20 20) u63 63) u127 127),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5869,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2965,(R (R Z6829 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z480 u12 12),Z4515,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1533 93),Z5478,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6092,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3201,(R Z7055 u75 75),Z3201,Z3201⟩⟩,⟨⟨(R Z958 u20 20),(R Z5077 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨Z2626,Z6402,Z2626,Z2626⟩,⟨Z3496,(R Z7375 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1171,Z5244,Z1171,Z1171⟩,⟨(R u103 Z2029 103),(R (R Z5737 u63 63) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2786,Z6596,Z2786,Z2786⟩,⟨Z3763,Z7785,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z255,(R Z4298 u20 20),Z255,Z255⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z5383 u20 20),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2316 109),(R Z5984 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R Z6857 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z696,(R (R Z4585 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1593 93),Z5516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R Z3285 u63 63) 64),(R Z7107 u92 92),(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩,⟨⟨Z1019,Z5110,Z1019,Z1019⟩,⟨(R u109 Z1905 109),(R (R Z5637 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2667,(R Z6450 u92 92),Z2667,Z2667⟩,⟨Z3546,Z7559,Z3546,Z3546⟩⟩,⟨⟨Z1201,(R (R Z5284 u63 63) u127 127),Z1201,Z1201⟩,⟨Z2070,Z5769,Z2070,Z2070⟩,⟨(R u64 Z2842 64),Z6668,(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1248 u72 72),(R Z5322 u20 20),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2179,Z5811,Z2179,Z2179⟩,⟨Z2870,(R Z6729 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u8 Z303 8),Z4379,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1489 93),(R (R (R Z5417 u20 20) u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z6034 u74 74),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3049,(R Z6922 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4672 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R (R Z5550 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z6212 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R Z7257 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1108,Z5160,Z1108,Z1108⟩,⟨Z1966,Z5688,Z1966,Z1966⟩,⟨Z2748,(R Z6502 u92 92),Z2748,Z2748⟩,⟨Z3633,Z7680,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1316,(R Z5347 u20 20),Z1316,Z1316⟩,⟨(R u108 Z2270 108),Z5853,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2921 113),(R Z6798 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4459,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6066,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u108 Z3086 108),(R Z6983 u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z925,(R (R Z4727 u63 63) u127 127),Z925,Z925⟩,⟨(R u103 Z1808 103),Z5579,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),(R Z6280 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,(R Z7353 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z1143,(R Z5198 u20 20),Z1143,Z1143⟩,⟨(R u103 Z2012 103),Z5714,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,Z6556,Z2773,Z2773⟩,⟨Z3712,Z7743,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4252 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1362,(R Z5367 u20 20),Z1362,Z1362⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5954 u68 68),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2973,(R Z6839 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R Z533 u12 12),Z4534,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6114,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3208 u128 128),(R Z7059 u75 75),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z967,(R Z5084 u20 20),Z967,Z967⟩,⟨(R u108 Z1846 108),(R (R Z5607 u63 63) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2649,Z6412,Z2649,Z2649⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩,⟨⟨Z1180,Z5253,Z1180,Z1180⟩,⟨Z2044,Z5744,Z2044,Z2044⟩,⟨(R (R Z2811 u39 39) u63 63),Z6612,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩,⟨Z3773,Z7806,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R (R Z4312 u20 20) u63 63) u127 127),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1420,(R (R (R Z5389 u20 20) u63 63) u127 127),Z1420,Z1420⟩,⟨(R u109 Z2321 109),(R Z5992 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,(R Z6869 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R Z745 u16 16),Z4602,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),Z5526,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z6154,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,(R Z7120 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z1038 u68 68),(R (R Z5114 u63 63) u127 127),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1934,Z5645,Z1934,Z1934⟩,⟨Z2672,Z6458,Z2672,Z2672⟩,⟨Z3575,Z7609,Z3575,Z3575⟩⟩,⟨⟨(R u8 Z1209 8),(R (R Z5297 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2110 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,Z6680,Z2846,Z2846⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1223 u20 20),(R (R Z5306 u63 63) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨Z2852,(R Z6713 u68 68),Z2852,Z2852⟩⟩,⟨⟨Z291,Z4332,Z291,Z291⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z5402 u20 20) u63 63) u127 127),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2326 109),(R Z6006 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3021 u63 63),(R Z6876 u68 68),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4608,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6182 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7132,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1044 29),Z5133,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,(R (R Z5651 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2677,Z6472,Z2677,Z2677⟩,⟨Z3587,(R Z7635 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),(R Z5328 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,(R (R Z5816 u63 63) u127 127),Z2209,Z2209⟩,⟨Z2879,(R Z6743 u68 68),Z2879,Z2879⟩⟩,⟨⟨(R u103 Z342 103),Z4408,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1494 93),Z5428,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6050,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,Z6959,Z3054,Z3054⟩⟩,⟨⟨Z901,(R (R Z4706 u63 63) u127 127),Z901,Z901⟩,⟨Z1760,Z5557,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R Z6228 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,(R Z7278 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z1118,Z5174,Z1118,Z1118⟩,⟨Z1972,(R (R Z5697 u63 63) u127 127),Z1972,Z1972⟩,⟨Z2756,(R Z6520 u92 92),Z2756,Z2756⟩,⟨Z3642,(R Z7699 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4187 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R Z5352 u20 20),Z1329,Z1329⟩,⟨(R u108 Z2276 108),(R (R Z5862 u63 63) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2942,(R Z6813 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z406,Z4472,Z406,Z406⟩,⟨(R u29 Z1510 29),Z5464,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6079,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7003,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z932,Z5058,Z932,Z932⟩,⟨Z1819,(R (R Z5586 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6362,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z7365 u75 75),Z3464,Z3464⟩⟩,⟨⟨Z1148,Z5217,Z1148,Z1148⟩,⟨(R u103 Z2021 103),Z5721,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2778,Z6578,Z2778,Z2778⟩,⟨Z3735,Z7761,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4272 u20 20),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1380,(R Z5373 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R (R Z5964 u68 68) u74 74),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,(R Z6846 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4547,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6128 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3278 64),(R Z7065 u75 75),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z979,Z5096,Z979,Z979⟩,⟨(R u108 Z1855 108),(R (R Z5616 u63 63) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2654 u20 20),Z6428,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3531,Z7533,Z3531,Z3531⟩⟩,⟨⟨Z1194,Z5264,Z1194,Z1194⟩,⟨(R u8 Z2050 8),Z5750,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2820,Z6624,Z2820,Z2820⟩,⟨Z3797,Z7833,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3852,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1232,(R (R Z5311 u63 63) u127 127),Z1232,Z1232⟩,⟨(R Z2159 u44 44),Z5802,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2856,(R (R Z6720 u68 68) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z295 u72 72),Z4354,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1477 29),(R Z5410 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z6014 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3029,Z6898,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R Z4619 u63 63) u127 127),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6192 u74 74) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z7158,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R (R Z5662 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6480,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3595,Z7649,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3887,Z35,Z35⟩,⟨(R u93 Z1292 93),(R Z5334 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2217 108),Z5845,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2888 u128 128),(R (R Z6758 u68 68) u74 74),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4420 u63 63) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6056,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3061,Z6973,Z3061,Z3061⟩⟩,⟨⟨(R Z907 u20 20),Z4715,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5569,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,(R Z7323 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z1128,(R (R Z5182 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1976,Z5702,Z1976,Z1976⟩,⟨Z2762,Z6536,Z2762,Z2762⟩,⟨Z3651,(R Z7725 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4211,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5358 u20 20),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5866,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2959,(R Z6821 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z469,Z4502,Z469,Z469⟩,⟨(R u93 Z1530 93),Z5474,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),Z6086,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3158,Z7014,Z3158,Z3158⟩⟩,⟨⟨Z953,Z5069,Z953,Z953⟩,⟨Z1825,Z5593,Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R Z7372 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1167,Z5238,Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z5734,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2783,Z6586,Z2783,Z2783⟩,⟨Z3758,Z7774,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z244,(R Z4288 u20 20),Z244,Z244⟩,⟨(R Z1408 u92 92),(R Z5379 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5978 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,(R Z6852 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4552 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5507 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6136,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3282 64),Z7089,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z986,(R (R Z5101 u63 63) u127 127),Z986,Z986⟩,⟨(R Z1867 u68 68),(R (R Z5624 u63 63) u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2662,Z6436,Z2662,Z2662⟩,⟨Z3540,Z7543,Z3540,Z3540⟩⟩,⟨⟨Z1198,(R (R Z5276 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u103 Z2062 103),Z5758,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2835 u127 127),Z6660,(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3811,Z7846,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1240,(R Z5316 u20 20),Z1240,Z1240⟩,⟨Z2170,Z5808,Z2170,Z2170⟩,⟨(R u64 Z2860 64),(R Z6725 u68 68),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4366 u63 63) u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1486 93),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z6022 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3046 u127 127),(R Z6914 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4663,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5542,Z1733,Z1733⟩,⟨(R u113 Z2549 113),(R Z6202 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R (R Z7227 u74 74) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1099,(R (R Z5156 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1961,(R (R Z5671 u63 63) u127 127),Z1961,Z1961⟩,⟨Z2734,Z6488,Z2734,Z2734⟩,⟨Z3617,Z7662,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1309,(R Z5341 u20 20),Z1309,Z1309⟩,⟨Z2229,Z5850,Z2229,Z2229⟩,⟨(R Z2892 u128 128),(R (R Z6770 u68 68) u75 75),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u8 Z360 8),Z4450,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6060 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3070 64),Z6979,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z922,(R (R Z4720 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1791 u39 39),(R (R Z5576 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6272 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3452,(R Z7335 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z1137,(R (R Z5189 u63 63) u127 127),Z1137,Z1137⟩,⟨(R u103 Z2009 103),Z5711,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2769,Z6548,Z2769,Z2769⟩,⟨Z3677,Z7738,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4247,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1358 u74 74),(R Z5363 u20 20),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2285 108),(R (R Z5870 u63 63) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2969,(R (R Z6830 u68 68) u92 92),Z2969,Z2969⟩⟩,⟨⟨(R Z483 u12 12),Z4519,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6096,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3205 u128 128),(R Z7056 u75 75),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(R Z5079 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨Z2628,Z6404,Z2628,Z2628⟩,⟨Z3498,(R Z7390 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z1172,Z5245,Z1172,Z1172⟩,⟨Z2030,Z5740,Z2030,Z2030⟩,⟨Z2787,Z6606,Z2787,Z2787⟩,⟨Z3764,Z7789,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),(R Z4302 u20 20),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1412 u75 75),(R Z5386 u20 20),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2317 109),(R (R Z5986 u68 68) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R Z6858 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4587 u63 63) u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1604 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),Z6148,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7110,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩,⟨⟨Z1022,Z5111,Z1022,Z1022⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5639,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2669,(R Z6452 u92 92),Z2669,Z2669⟩,⟨Z3564,Z7589,Z3564,Z3564⟩⟩,⟨⟨Z1203,Z5293,Z1203,Z1203⟩,⟨(R Z2082 u72 72),(R (R Z5773 u63 63) u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2843,Z6674,Z2843,Z2843⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1250 u72 72),(R Z5323 u20 20),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2187 u74 74),Z5812,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2872,(R Z6734 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z305 8),Z4380,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1490 93),Z5420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),(R Z6035 u74 74),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3050 u127 127),(R Z6923 u75 75),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4691 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5552,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z6214 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3395,(R Z7259 u74 74),Z3395,Z3395⟩⟩,⟨⟨Z1111,Z5162,Z1111,Z1111⟩,⟨Z1967,Z5689,Z1967,Z1967⟩,⟨Z2749,(R Z6504 u92 92),Z2749,Z2749⟩,⟨Z3635,(R Z7688 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4164,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R Z5348 u20 20),Z1321,Z1321⟩,⟨(R u108 Z2271 108),(R (R Z5856 u63 63) u127 127),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2927 113),(R Z6801 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4466 u63 63) u127 127),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1506 29),Z5459,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6068,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u108 Z3092 108),(R Z6984 u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z926,(R (R Z4728 u63 63) u127 127),Z926,Z926⟩,⟨(R u103 Z1809 103),(R (R Z5580 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),(R Z6284 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3458,(R Z7354 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z1144,(R Z5199 u20 20),Z1144,Z1144⟩,⟨(R u103 Z2013 103),(R (R Z5716 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2774,Z6560,Z2774,Z2774⟩,⟨Z3715,Z7745,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4254 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1368,(R Z5368 u20 20),Z1368,Z1368⟩,⟨(R u108 Z2289 108),(R Z5956 u68 68),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2976,(R Z6840 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R Z536 u12 12),Z4535,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),Z5495,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),Z6118,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3209,(R Z7060 u75 75),Z3209,Z3209⟩⟩,⟨⟨Z968,(R Z5085 u20 20),Z968,Z968⟩,⟨Z1847,Z5611,Z1847,Z1847⟩,⟨(R Z2650 u20 20),Z6414,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3506,(R Z7514 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z1181,(R (R Z5257 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u8 Z2045 8),Z5745,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R (R Z2812 u39 39) u63 63),Z6614,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩,⟨Z3774,Z7809,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z267,Z4314,Z267,Z267⟩,⟨Z1426,(R Z5398 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R Z5994 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,(R Z6871 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R Z747 u16 16),Z4603,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1640 80),Z5527,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2519 113),Z6156,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z7123 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5118,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1936,(R (R Z5646 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2673,Z6460,Z2673,Z2673⟩,⟨Z3581,Z7610,Z3581,Z3581⟩⟩,⟨⟨(R u8 Z1211 8),Z5299,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2116 109),(R (R Z5785 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,Z6682,Z2847,Z2847⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3848,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1228,Z5307,Z1228,Z1228⟩,⟨Z2156,Z5798,Z2156,Z2156⟩,⟨Z2853,(R (R Z6714 u68 68) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z292,Z4334,Z292,Z292⟩,⟨(R u29 Z1469 29),(R Z5404 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),(R Z6008 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3022 u63 63),Z6889,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u80 Z806 80),Z4611,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6184 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z7147,Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5137 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1946,(R (R Z5652 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2678,Z6474,Z2678,Z2678⟩,⟨Z3589,Z7643,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R Z5329 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2210 u44 44),Z5839,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2882,(R Z6745 u68 68),Z2882,Z2882⟩⟩,⟨⟨(R u103 Z345 103),Z4416,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),Z5429,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6052,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,Z6963,Z3056,Z3056⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4707 u63 63) u127 127),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1761,(R (R Z5558 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z6244 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,(R Z7285 u74 74),Z3418,Z3418⟩⟩,⟨⟨Z1119,Z5176,Z1119,Z1119⟩,⟨Z1973,Z5699,Z1973,Z1973⟩,⟨Z2757,(R Z6524 u92 92),Z2757,Z2757⟩,⟨Z3644,(R Z7706 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4188 u63 63) u127 127),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1330,(R Z5353 u20 20),Z1330,Z1330⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5863,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2946,(R (R Z6818 u68 68) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4476,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1527 93),Z5468,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6080,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7010,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z933,Z5064,Z933,Z933⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6366,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R Z7366 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z1154,(R (R Z5221 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u103 Z2022 103),Z5722,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z6580,Z2780,Z2780⟩,⟨Z3737,Z7770,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4276 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1381,(R Z5375 u20 20),Z1381,Z1381⟩,⟨(R u45 Z2303 45),(R (R Z5966 u68 68) u75 75),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,(R Z6848 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4548,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z6130,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3279 64),(R Z7066 u75 75),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z980,Z5097,Z980,Z980⟩,⟨Z1856,Z5620,Z1856,Z1856⟩,⟨Z2659,Z6430,Z2659,Z2659⟩,⟨Z3533,Z7540,Z3533,Z3533⟩⟩,⟨⟨Z1195,(R (R Z5267 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u103 Z2057 103),(R (R Z5751 u63 63) u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2823 103),Z6654,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3799,Z7834,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3853,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1234,(R (R Z5312 u63 63) u127 127),Z1234,Z1234⟩,⟨Z2161,Z5803,Z2161,Z2161⟩,⟨(R u64 Z2857 64),(R Z6721 u68 68),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4356,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1483 29),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z6016 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z6909 u74 74),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4620 u63 63) u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6194 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z1082 93),Z5144,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,Z5667,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6482,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3613,Z7652,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3888,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R Z5335 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2218 108),(R (R Z5846 u63 63) u127 127),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2889,(R (R Z6759 u68 68) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R u8 Z356 8),Z4422,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),(R Z6057 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3063 64),Z6974,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z908,Z4716,Z908,Z908⟩,⟨(R Z1787 u39 39),(R (R Z5571 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6256 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3428,(R Z7324 u75 75),Z3428,Z3428⟩⟩,⟨⟨Z1132,Z5184,Z1132,Z1132⟩,⟨(R u103 Z2004 103),(R (R Z5704 u63 63) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2763,Z6538,Z2763,Z2763⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),(R Z5359 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2282 108),(R (R Z5867 u63 63) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2962,(R Z6823 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z478,(R (R Z4510 u63 63) u127 127),Z478,Z478⟩,⟨(R u93 Z1531 93),Z5475,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6088,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u64 Z3169 64),Z7029,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z954,Z5070,Z954,Z954⟩,⟨Z1828,(R (R Z5597 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6382,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R Z7373 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z1169,Z5240,Z1169,Z1169⟩,⟨(R u103 Z2027 103),Z5735,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2784,Z6588,Z2784,Z2784⟩,⟨Z3759,Z7782,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,(R Z4294 u20 20),Z247,Z247⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z5380 u20 20),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2314 109),(R Z5980 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z6853 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R Z694 u16 16),Z4556,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6138,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3283 64),Z7095,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z988,Z5104,Z988,Z988⟩,⟨Z1871,Z5633,Z1871,Z1871⟩,⟨Z2663,Z6440,Z2663,Z2663⟩,⟨Z3542,Z7544,Z3542,Z3542⟩⟩,⟨⟨Z1199,Z5279,Z1199,Z1199⟩,⟨(R u103 Z2064 103),Z5759,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,Z6664,Z2840,Z2840⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,(R Z5317 u20 20),Z1242,Z1242⟩,⟨(R u108 Z2174 108),Z5809,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2867,(R Z6726 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z300,(R (R Z4367 u63 63) u127 127),Z300,Z300⟩,⟨(R u93 Z1487 93),(R Z5415 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z6024 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3047 u127 127),(R Z6915 u74 74),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4667,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5546,Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R Z6204 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R (R Z7240 u74 74) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z1102,Z5158,Z1102,Z1102⟩,⟨Z1962,Z5677,Z1962,Z1962⟩,⟨Z2742,(R Z6496 u92 92),Z2742,Z2742⟩,⟨Z3620,Z7664,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1310,(R Z5342 u20 20),Z1310,Z1310⟩,⟨(R Z2241 u75 75),(R (R Z5851 u63 63) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2893,(R (R Z6771 u68 68) u75 75),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z363 8),Z4451,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1503 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6062,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3080,Z6980,Z3080,Z3080⟩⟩,⟨⟨Z923,Z4723,Z923,Z923⟩,⟨(R u103 Z1796 103),Z5577,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6274 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,(R (R Z7344 u75 75) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z1140,(R (R Z5191 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u103 Z2010 103),Z5712,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2771,Z6550,Z2771,Z2771⟩,⟨Z3708,Z7739,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4250 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5364 u20 20),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5871 u63 63) u127 127),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2970,(R (R Z6831 u68 68) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R Z485 u12 12),Z4520,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1535 93),Z5489,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R Z6106 u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3206 u128 128),(R (R Z7057 u75 75) u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z960 u20 20),(R Z5081 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5605,Z1837,Z1837⟩,⟨Z2640,(R Z6408 u92 92),Z2640,Z2640⟩,⟨Z3500,Z7491,Z3500,Z3500⟩⟩,⟨⟨Z1173,(R (R Z5246 u63 63) u127 127),Z1173,Z1173⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨(R (R Z2808 u39 39) u63 63),Z6608,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩,⟨Z3765,Z7803,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4308 u20 20),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1414,(R Z5387 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R (R Z5988 u68 68) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,(R Z6860 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4588 u63 63) u127 127),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6150,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7116,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨Z1028,Z5112,Z1028,Z1028⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5642 u63 63) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2670,Z6454,Z2670,Z2670⟩,⟨Z3566,Z7597,Z3566,Z3566⟩⟩,⟨⟨(R u8 Z1204 8),Z5295,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2084 45),Z5774,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,Z6676,Z2844,Z2844⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1251 u72 72),(R Z5324 u20 20),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2189,(R (R Z5813 u63 63) u127 127),Z2189,Z2189⟩,⟨Z2873,(R Z6736 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z306 8),Z4382,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1491 93),Z5422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z6036 u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3051 u127 127),(R Z6926 u75 75),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4692 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5554,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z6216 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,(R Z7266 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1114,Z5163,Z1114,Z1114⟩,⟨Z1968,Z5690,Z1968,Z1968⟩,⟨Z2750,(R Z6512 u92 92),Z2750,Z2750⟩,⟨Z3637,(R Z7689 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,(R Z5349 u20 20),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5859 u63 63) u127 127),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2928 113),(R (R Z6807 u68 68) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4467 u63 63) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1507 29),Z5460,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6070,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6990 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z927,(R (R Z4730 u63 63) u127 127),Z927,Z927⟩,⟨(R u103 Z1810 103),Z5581,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2602 113),(R Z6288 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z7356 u75 75),Z3460,Z3460⟩⟩,⟨⟨Z1145,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1145,Z1145⟩,⟨(R u103 Z2015 103),Z5718,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2775,Z6564,Z2775,Z2775⟩,⟨Z3718,Z7746,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4256 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,(R Z5369 u20 20),Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R Z5958 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,(R Z6842 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4539,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),Z6120,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3275 64),(R Z7062 u75 75),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z969,(R Z5086 u20 20),Z969,Z969⟩,⟨(R u108 Z1849 108),Z5612,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2651 u20 20),Z6416,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3527,Z7523,Z3527,Z3527⟩⟩,⟨⟨Z1184,Z5259,Z1184,Z1184⟩,⟨(R u8 Z2046 8),(R (R Z5746 u63 63) u127 127),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2816 103),Z6616,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3793,Z7810,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z281,Z4316,Z281,Z281⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5399 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R Z5996 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z6872 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5529,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z6160,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,(R Z7124 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z5122,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1937,Z5647,Z1937,Z1937⟩,⟨Z2674,Z6462,Z2674,Z2674⟩,⟨Z3582,Z7618,Z3582,Z3582⟩⟩,⟨⟨(R u8 Z1215 8),(R (R Z5302 u63 63) u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2121 109),Z5786,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),Z6692,(R u64 Z2849 64),(R u64 Z2849 64)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3849,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1229,(R (R Z5309 u63 63) u127 127),Z1229,Z1229⟩,⟨(R Z2157 u44 44),Z5799,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2854 64),(R (R Z6715 u68 68) u75 75),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z293,Z4336,Z293,Z293⟩,⟨(R u29 Z1470 29),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6010 u68 68),Z2329,Z2329⟩,⟨Z3023,(R Z6890 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4616,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6186 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,Z7149,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1070 93),Z5139,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,Z5658,Z1947,Z1947⟩,⟨Z2679,Z6476,Z2679,Z2679⟩,⟨Z3591,Z7644,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R Z5330 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2211 u44 44),(R (R Z5842 u63 63) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2885,(R (R Z6755 u68 68) u74 74),Z2885,Z2885⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4418 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1496 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6054,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3057 64),(R Z6971 u92 92),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4708 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1762,Z5567,Z1762,Z1762⟩,⟨Z2575,(R Z6246 u75 75),Z2575,Z2575⟩,⟨Z3420,(R Z7311 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z1121,(R (R Z5177 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨Z2758,(R Z6528 u92 92),Z2758,Z2758⟩,⟨Z3647,(R Z7707 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R Z4190 u20 20),Z88,Z88⟩,⟨Z1332,(R Z5354 u20 20),Z1332,Z1332⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5864,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2953,(R Z6819 u68 68),Z2953,Z2953⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4494,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1528 93),Z5469,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2472 108),Z6082,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7011,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z934,Z5067,Z934,Z934⟩,⟨Z1822,Z5589,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6370,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R Z7368 u75 75),Z3467,Z3467⟩⟩,⟨⟨Z1155,Z5230,Z1155,Z1155⟩,⟨(R u103 Z2024 103),(R (R Z5724 u63 63) u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2781,Z6582,Z2781,Z2781⟩,⟨Z3741,Z7771,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4278 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z5377 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2304 45),(R (R Z5968 u68 68) u75 75),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,(R Z6850 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4550 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5503,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z6132,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3280 64),Z7085,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z983,Z5099,Z983,Z983⟩,⟨(R u108 Z1858 108),Z5621,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2660,Z6432,Z2660,Z2660⟩,⟨Z3536,Z7541,Z3536,Z3536⟩⟩,⟨⟨Z1196,Z5272,Z1196,Z1196⟩,⟨(R u103 Z2058 103),(R (R Z5752 u63 63) u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2829 103),Z6656,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3800,Z7835,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,(R Z5313 u20 20),Z1236,Z1236⟩,⟨(R Z2162 u44 44),Z5804,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z2858 64),(R Z6722 u68 68),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z297 u72 72),Z4359,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1484 93),(R Z5412 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R Z6018 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3034,(R Z6911 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4655,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z6196 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R (R Z7180 u74 74) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z1083 93),Z5146,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,Z5668,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6484,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3614,Z7654,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3892,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1299 93),(R Z5336 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2220 108),Z5847,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2890 u128 128),(R (R Z6766 u68 68) u75 75),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z357 8),Z4427,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨Z2381,(R Z6058 u92 92),Z2381,Z2381⟩,⟨(R u64 Z3065 64),Z6976,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z920,(R (R Z4718 u63 63) u127 127),Z920,Z920⟩,⟨(R Z1788 u39 39),Z5572,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6260 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3430,(R Z7333 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z1133,(R (R Z5186 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u103 Z2007 103),(R (R Z5706 u63 63) u127 127),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2764,Z6540,Z2764,Z2764⟩,⟨Z3674,Z7735,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4235,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5360 u20 20),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R (R Z5868 u63 63) u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2964,(R Z6826 u68 68),Z2964,Z2964⟩⟩,⟨⟨Z479,(R (R Z4512 u63 63) u127 127),Z479,Z479⟩,⟨(R u93 Z1532 93),Z5476,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6090,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3183,(R Z7054 u75 75),Z3183,Z3183⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5072 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,Z5599,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6386,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R Z7374 u75 75),Z3495,Z3495⟩⟩,⟨⟨Z1170,Z5242,Z1170,Z1170⟩,⟨(R u103 Z2028 103),Z5736,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2785,Z6592,Z2785,Z2785⟩,⟨Z3761,Z7784,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),(R Z4297 u20 20),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R (R Z5381 u20 20) u63 63) u127 127),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2315 109),(R Z5982 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,(R Z6854 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R Z695 u16 16),Z4576,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5510,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6140,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3284 64),(R Z7096 u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1016,Z5108,Z1016,Z1016⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5634,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2665,Z6444,Z2665,Z2665⟩,⟨Z3545,Z7552,Z3545,Z3545⟩⟩,⟨⟨Z1200,Z5281,Z1200,Z1200⟩,⟨Z2068,(R (R Z5760 u63 63) u127 127),Z2068,Z2068⟩,⟨Z2841,Z6666,Z2841,Z2841⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,(R Z5318 u20 20),Z1245,Z1245⟩,⟨(R u108 Z2176 108),(R (R Z5810 u63 63) u127 127),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2869,(R Z6728 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4368 u63 63) u127 127),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1488 93),(R (R (R Z5416 u20 20) u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6030,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3048 u127 127),(R Z6920 u75 75),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4671 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5548,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z6210 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R Z7249 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z1107,Z5159,Z1107,Z1107⟩,⟨Z1963,(R (R Z5679 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2743,(R Z6500 u92 92),Z2743,Z2743⟩,⟨Z3632,Z7665,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4138,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1315,(R Z5345 u20 20),Z1315,Z1315⟩,⟨(R u108 Z2269 108),(R (R Z5852 u63 63) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2895 49),(R (R Z6773 u68 68) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4458,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1504 29),Z5455,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6064,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u108 Z3081 108),(R Z6982 u92 92),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z924,(R (R Z4726 u63 63) u127 127),Z924,Z924⟩,⟨(R u103 Z1797 103),Z5578,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z6276 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3455,(R (R Z7345 u75 75) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z1142,(R (R Z5192 u63 63) u127 127),Z1142,Z1142⟩,⟨(R u103 Z2011 103),Z5713,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2772,Z6552,Z2772,Z2772⟩,⟨Z3710,Z7742,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4251 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,(R Z5366 u20 20),Z1360,Z1360⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5872 u63 63) u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2972,(R (R Z6833 u68 68) u92 92),Z2972,Z2972⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨(R u93 Z1536 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),(R Z6108 u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3207 u128 128),(R Z7058 u75 75),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z962,(R Z5083 u20 20),Z962,Z962⟩,⟨Z1845,Z5606,Z1845,Z1845⟩,⟨Z2642,Z6410,Z2642,Z2642⟩,⟨Z3503,Z7493,Z3503,Z3503⟩⟩,⟨⟨Z1179,Z5249,Z1179,Z1179⟩,⟨(R u8 Z2043 8),(R (R Z5742 u63 63) u127 127),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2810 u39 39),Z6610,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3767,Z7805,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R (R Z4310 u20 20) u63 63) u127 127),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1417,(R Z5388 u20 20),Z1417,Z1417⟩,⟨(R u109 Z2320 109),(R Z5990 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R Z6861 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z724,Z4595,Z724,Z724⟩,⟨(R u64 Z1624 64),Z5523,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3290 64),(R Z7118 u92 92),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5113,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,⟨Z2671,Z6456,Z2671,Z2671⟩,⟨Z3569,Z7607,Z3569,Z3569⟩⟩,⟨⟨Z1205,Z5296,Z1205,Z1205⟩,⟨(R u45 Z2090 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2845 64),Z6678,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1252 u72 72),(R (R (R Z5326 u20 20) u63 63) u127 127),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2205,Z5814,Z2205,Z2205⟩,⟨Z2876,(R (R Z6737 u68 68) u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z308 8),Z4384,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1492 93),Z5426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R Z6038 u75 75),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,Z6951,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4699,Z883,Z883⟩,⟨Z1756,Z5555,Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R Z6220 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R Z7267 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z1116,(R (R Z5164 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1969,(R (R Z5692 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2754,(R Z6514 u92 92),Z2754,Z2754⟩,⟨Z3639,(R Z7691 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4176,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,(R Z5350 u20 20),Z1323,Z1323⟩,⟨(R u108 Z2274 108),Z5860,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2933 113),(R Z6809 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4468 u63 63) u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1508 29),Z5461,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6072,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6993,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z930,(R (R Z4731 u63 63) u127 127),Z930,Z930⟩,⟨Z1815,(R (R Z5583 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6354,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R Z7362 u75 75),Z3462,Z3462⟩⟩,⟨⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z5719,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2776,Z6570,Z2776,Z2776⟩,⟨Z3719,Z7754,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4258 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,(R Z5370 u20 20),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R Z5960 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R Z6843 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4540,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5499,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6122,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3276 64),(R Z7063 u75 75),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z971,(R (R (R Z5087 u20 20) u63 63) u127 127),Z971,Z971⟩,⟨Z1850,Z5613,Z1850,Z1850⟩,⟨(R Z2652 u20 20),Z6418,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3528,Z7527,Z3528,Z3528⟩⟩,⟨⟨Z1191,Z5262,Z1191,Z1191⟩,⟨(R u8 Z2048 8),Z5747,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2817,Z6620,Z2817,Z2817⟩,⟨Z3794,Z7813,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z283,Z4318,Z283,Z283⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5400 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2324 109),(R Z5998 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,(R Z6874 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z759 80),Z4606,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,(R (R Z6172 u74 74) u75 75),Z2522,Z2522⟩,⟨Z3324,(R Z7126 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R (R Z5126 u63 63) u127 127),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1940,(R (R Z5649 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2675,Z6464,Z2675,Z2675⟩,⟨Z3585,Z7625,Z3585,Z3585⟩⟩,⟨⟨(R u8 Z1217 8),Z5304,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2128 109),(R (R Z5787 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2850,Z6696,Z2850,Z2850⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32299 ok32299)
