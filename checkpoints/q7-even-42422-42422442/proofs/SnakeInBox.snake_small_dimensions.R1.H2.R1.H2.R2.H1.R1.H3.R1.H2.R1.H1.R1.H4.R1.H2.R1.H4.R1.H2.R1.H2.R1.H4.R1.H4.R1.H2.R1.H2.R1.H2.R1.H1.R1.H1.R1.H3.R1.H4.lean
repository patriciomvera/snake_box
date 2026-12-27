import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798700558169410289718) (lf 8707908112678497615880) (lf 57349)) (node (lf 48929945329673) (lf 783715955829489692) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418967) (lf 7896026202248525037592) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210438467608) (lf 9371900848231422787630) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 11208417415) (lf 3244303) (lf 6789140487533087719438) (lf 11208417415)) (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 8264952078723155656732) (lf 2105529) (lf 2105529)) (node (lf 1843297) (lf 116561655005256) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3440955) (lf 130853024677926) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 7379382255796850196496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 109961766567966) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 972862741059141644) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840616371656237074) (lf 3260777) (lf 8560172045895129923620) (lf 83418980840616371656237074)) (node (lf 1080959579624636560) (lf 8855256889685120040976) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 1744981) (lf 139649252048936) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 1044936279022436408) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1335431) (lf 17181802716) (lf 108861046964236) (lf 1335431)) (node (lf 119309428007061) (lf 1144000075715338268) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 8265105198911463276568) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 109963242962996) (lf 761931) (lf 761931))) (node (node (lf 79791760605869320014209028) (lf 3424537) (lf 7231862348601457147924) (lf 79791760605869320014209028)) (node (lf 8412526040113556504708) (lf 1008906378532118582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 7896161312436369653788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 14362001484) (lf 843877) (lf 843877))) (node (node (lf 87420906365067) (lf 3293511) (lf 135253084520516) (lf 87420906365067)) (node (lf 90673421238057828838834188) (lf 85771570872336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175328511995280900106) (lf 123155906297886) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15503777959) (lf 882790749048438804) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822122132367603810436) (lf 3277173) (lf 9076770951952484466724) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 116557896908816) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 8264961094718503436332) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 140747891277904) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483200005) (lf 17249067233) (lf 9002749775282748817420) (lf 2483200005)) (node (lf 10478020865789331144716) (lf 1080953531370700830) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007679) (lf 7822131141761518780444) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 9371954894725486215220) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 6789140491931134230550) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 1597516) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 8264898036627138740254) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 123159664394326) (lf 1892547) (lf 1892547))) (node (node (lf 9346855575561) (lf 3375445) (lf 129756868477016) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 7822176171160722800656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 98967321215016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1049465172316979368) (lf 11141341222) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47832447049751) (lf 3539327) (lf 891820483728162884) (lf 47832447049751)) (node (lf 134702591025317) (lf 85772107743256) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 8265105209906579554348) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 91268592222216) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 82472901722126) (lf 1543577607)) (node (lf 10551960982613777399822) (lf 1080971124227833896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 8264916049926136627228) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 8265105215404137693238) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944059559941) (lf 3359023) (lf 101166076067876) (lf 15944059559941)) (node (lf 12416524455) (lf 15033172035) (lf 12416524455) (lf 12416524455)) (node (lf 48933166964745) (lf 8855220868584682405918) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 882790748243132424) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 3473755) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 1433773) (lf 7379481334988652527632) (lf 1433773) (lf 1433773)) (node (lf 53331750395921) (lf 1008898681950797864) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 16375832692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782210711) (lf 9663963152) (lf 1153040260453302352) (lf 118209782210711)) (node (lf 65424633159703) (lf 6641602569237720039448) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 8264961095818015064110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1108019665060905138) (lf 8560036922513145774088) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 286727) (lf 140204310323383) (lf 8559928838321111941132) (lf 286727)) (node (lf 10330573011789929414664) (lf 85767007789084) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 9371846792941266337816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 8855446057362144362542) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1122313) (lf 3440913) (lf 8560027918612425900046) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 1008901984982138926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 8264961085922410414108) (lf 581699) (lf 581699)) (node (lf 70925010280529) (lf 123158724870216) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 774704907479523466) (lf 3350935) (lf 12348686392) (lf 774704907479523466)) (node (lf 11611234443) (lf 8855121781696298680336) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1080950779504328734) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1107970729880502284) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 3244397) (lf 9076680879959936892964) (lf 99516071190675)) (node (lf 7717953587) (lf 7822320286348798918672) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 7895990184446622285868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194347) (lf 972885282054144068) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597579) (lf 115457138711704186634616894) (lf 129751768203276) (lf 1597579)) (node (lf 972878684850667668) (lf 819741998096760862) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 8855446045267516456984) (lf 12416639129) (lf 12416639129)) (node (lf 1007711) (lf 12080218164) (lf 1007711) (lf 1007711))) (node (node (lf 84122371432581) (lf 3473693) (lf 9002749779680795328532) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 1144014369366499382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 9371900838335818137628) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 16107044940) (lf 942183) (lf 942183))) (node (node (lf 96216999387271) (lf 3342667) (lf 127556637229126) (lf 96216999387271)) (node (lf 15906218155) (lf 6420178585559972954128) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710789) (lf 139648580960286) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 1098963531162615828) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 9076861023945032040484) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 8855446040869469945872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 7896107278036934131756) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084202601) (lf 1153040260453589080) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 10000343173) (lf 2105585) (lf 8781397853597086302220) (lf 10000343173)) (node (lf 85837127663780156267462668) (lf 10603749406) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 86871887822876) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 900819986133090358) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3211559) (lf 8560027923010472411158) (lf 1006739467)) (node (lf 57728185999399) (lf 963886874261880867) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 6420241643651337650206) (lf 15503909063) (lf 15503909063)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283))) (node (node (lf 1224988445433233416) (lf 3539285) (lf 129757942218856) (lf 1224988445433233416)) (node (lf 11745452175) (lf 9371702673355143708688) (lf 11745452175) (lf 11745452175)) (node (lf 16040845511) (lf 7896026211044618059816) (lf 16040845511) (lf 16040845511)) (node (lf 7449976939) (lf 13154345028) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 878288798419763216) (lf 1062957271447371844) (lf 87421443301523)) (node (lf 1098979476296319140) (lf 711652309108768792) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426780905495) (lf 8855446056262632734764) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 9127460872) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 9076473702282449567758) (lf 2617368583)) (node (lf 999886538786652302) (lf 878297596391964716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564847) (lf 6715398554930970476572) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 8855446061760190873654) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3375413) (lf 118758262374436) (lf 42334217707533)) (node (lf 128105521160359) (lf 16107462768) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120437257) (lf 810734799445983262) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1044920334828765192) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 9002758795676143108132) (lf 7748434236364146507923)) (node (lf 1433745) (lf 95667175669776) (lf 1433745) (lf 1433745)) (node (lf 62127843385361) (lf 8265096200508301541416) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177963) (lf 17180917787) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026205551489900690) (lf 1144021517400522768) (lf 1153051255569743952) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 94568200896536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 7896107279136445759534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724904574675183108148) (lf 7305793433487435923464) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144050111280365750) (lf 7969660049559096819724) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 1080953531236483100) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 1080947480969445400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 9372026949020989390894) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 22541666230281) (lf 3178773) (lf 90169885884436) (lf 22541666230281)) (node (lf 99517145063557) (lf 11678277678) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 8855337961075482624028) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 139651399532616) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 17043571204107) (lf 3227973) (lf 130854232637496) (lf 17043571204107)) (node (lf 15771984011) (lf 6346382602065745772560) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 8855392005370522796062) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577798375) (lf 738675560569667598) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339658901) (lf 3285391) (lf 8707755005684329529380) (lf 99516339658901)) (node (lf 12282388627) (lf 109960827043856) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 9371729710346070769708) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735727) (lf 1098986071620747332) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1089541) (lf 1153061708850118878) (lf 6125057699778824273932) (lf 1089541)) (node (lf 1269787) (lf 86866519416862) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 9372026936926361485336) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 8855392017465150701620) (lf 1810643) (lf 1810643))) (node (node (lf 110512261111941) (lf 3408159) (lf 101165136543766) (lf 110512261111941)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 9371909845535072895004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 117661971955796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 3457357) (lf 14496235600) (lf 10671480971)) (node (lf 15906218149) (lf 711647911062257680) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 94569274638376) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960348811304) (lf 882790749182656534) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47830433718291) (lf 3219847) (lf 8707691956389057855526) (lf 47830433718291)) (node (lf 93091568025198314593222676) (lf 9372026932528314974224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 963864884029259820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 5460866824533992112136) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 9445615748240659480588) (lf 11074117765)) (node (lf 120956816408716) (lf 774711505823563816) (lf 120956816408716) (lf 120956816408716)) (node (lf 104465551409306) (lf 8264898035527627112476) (lf 104465551409306) (lf 104465551409306)) (node (lf 6241755165) (lf 954863182198439990) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624254603) (lf 3326247) (lf 9076536757075279380502) (lf 13624254603)) (node (lf 57727112224777) (lf 1080981565829988387) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 7895981169550786134046) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 698134917183275016) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 3490135) (lf 130857722298476) (lf 79724190736521)) (node (lf 16040452263) (lf 7379472327789397770256) (lf 16040452263) (lf 16040452263)) (node (lf 122059348295822) (lf 900812289551695912) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040943819) (lf 1269840) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985504407) (lf 900827137522073616) (lf 8781623064364780814404) (lf 100615985504407)) (node (lf 1499191) (lf 86871619387416) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 9372026947921477763116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896979) (lf 134149546344456) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 9530114062) (lf 4765048839)) (node (lf 303139) (lf 963864884028997667) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 7895990175650529263644) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 9372026953419035902006) (lf 17114603743) (lf 17114603743))) (node (node (lf 81000833945388945089052676) (lf 3359031) (lf 134151425392676) (lf 81000833945388945089052676)) (node (lf 15637749925) (lf 17046683715) (lf 15637749925) (lf 15637749925)) (node (lf 57730333810761) (lf 9371756724247253647390) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 1153006725885853704) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509587) (lf 3490145) (lf 7969822192339821985828) (lf 46731190509587)) (node (lf 16174653609) (lf 7822230214356251344912) (lf 16174653609) (lf 16174653609)) (node (lf 12396716473473078722576) (lf 8855401018067335692328) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057823917) (lf 747687706351681572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 83567984533528) (lf 1253401) (lf 1253401)) (node (lf 135802102669491) (lf 8264925054926368129048) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348809) (lf 954858784151928878) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 891787498379329544) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 90169349013516) (lf 1335429)) (node (lf 119307280507017) (lf 10940022812) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 8265096191712208519192) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 100067638165556) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760533807327459983364) (lf 3211543) (lf 129752305074196) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 98961147322420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 1008892084881031196) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 14227767372) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603750411) (lf 3162439) (lf 13153992772) (lf 25840603750411)) (node (lf 11068316684945203691532) (lf 702640711807500304) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296242312) (lf 8855401012569777553438) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911047) (lf 1044920335231418382) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3482023) (lf 9445624768634053771300) (lf 99516339626117)) (node (lf 31339638579237) (lf 1080943082922934288) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 9371756731943835041836) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718439) (lf 972886381565771846) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630585349) (lf 1148553160883421374) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 1302683) (lf 963857187447791646) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 6420178592157042720796) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 117659824472116) (lf 1827019) (lf 1827019))) (node (node (lf 110512261243017) (lf 3522847) (lf 129752439291926) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 131952334995532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 131951865233436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 9371954912317672259668) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 3211601) (lf 16375513168) (lf 11745222791)) (node (lf 1433647) (lf 9371657637358869921808) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 7895990182247599030312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 1107970730551590934) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447000599) (lf 3408255) (lf 1044936275599687736) (lf 47832447000599)) (node (lf 99517816152213) (lf 702645109854011416) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1144008871808434220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577380161132323209296) (lf 78074452492296) (lf 13577380161132323209296) (lf 13577380161132323209296)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 1152998479011381260) (lf 13221798021)) (node (lf 52228882882575) (lf 900812289283219496) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 6420241642551826022428) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 12214435894) (lf 1810645) (lf 1810645))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 8707836062781040951318) (lf 7453250302387237781643)) (node (lf 11342766245) (lf 1080987066810892384) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852103) (lf 9371720695450234617886) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 10402988040) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724123619464) (lf 3342681) (lf 135256305746036) (lf 79724123619464)) (node (lf 131403384971407) (lf 8855211853688846254096) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 8855337967672552390696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722662989) (lf 15570526312) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 118209782161559) (lf 954842291477438480) (lf 8560262136579375169606) (lf 118209782161559)) (node (lf 65424767508503) (lf 8264898033328603856920) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 8264952088618760306734) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 6789140484234552836104) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 134149948997646) (lf 13355786375)) (node (lf 1351843) (lf 11543085091) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 9371729701549977747484) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 13422395464) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3178809) (lf 11140726822) (lf 95118293049483)) (node (lf 12416524425) (lf 6198790635077291409424) (lf 12416524425) (lf 12416524425)) (node (lf 99135754527527676485877768) (lf 100066161770526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 9396248588) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004465157) (lf 3195235) (lf 9002839860469435924516) (lf 29139004465157)) (node (lf 1384593) (lf 7379517363785671557136) (lf 1384593) (lf 1384593)) (node (lf 16309199059) (lf 123156577386536) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1071946881670430756) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 1144021517937393688) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 810731500911099928) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 11677564974) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975260759) (lf 1044909887320621064) (lf 69826975260759) (lf 69826975260759)))))) (node (node (node (node (node (lf 155653) (lf 140204310421719) (lf 78074720927756) (lf 155653)) (node (lf 48932092846101) (lf 810733699330375708) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015642742935) (lf 8264961083723387158552) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210304249880) (lf 8855401021365870575662) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13355901063) (lf 3326223) (lf 7231862345302922264590) (lf 13355901063)) (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 17181425848) (lf 98966515908636) (lf 17181425848) (lf 17181425848)) (node (lf 53332690018385) (lf 8265105225299742343240) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 3473723) (lf 135251071254566) (lf 6346382602072256233604)) (node (lf 1400875) (lf 684626313297985552) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 954849988058906654) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 1044920335097200652) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 8707745998485074772004) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 6715398563727063498796) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438291503) (lf 1071957876786708536) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597575) (lf 16376496348) (lf 9395896332) (lf 1597575)) (node (lf 119309428007049) (lf 1144021518205829148) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974313) (lf 8855401009271242670104) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007709) (lf 954862082686812212) (lf 1007709) (lf 1007709))) (node (node (lf 84122371432583) (lf 3375389) (lf 7305649324896429572116) (lf 84122371432583)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8265096193911231774748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1144031961552699468) (lf 876645) (lf 876645))) (node (node (lf 96216999387275) (lf 3342663) (lf 140750642741316) (lf 96216999387275)) (node (lf 11068532865973856010252) (lf 9371648630159615164432) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1925323) (lf 9371954882630858309662) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 972862741596012564) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957885309074) (lf 3309941) (lf 8781695104366632828964) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 9371900831738748370960) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 100067101294636) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 1044953871208480856) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630683653) (lf 2105599) (lf 9076536751577721241612) (lf 4630683653)) (node (lf 10478164980977407000588) (lf 1080950779504255006) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 417835) (lf 7895918118056491204636) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 131953475846196) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7379454317793767399558) (lf 3309861) (lf 7231862349700968775702) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 139648916504652) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 8855193846986918133790) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 131955757547606) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 3391829) (lf 130856380121176) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 8264898028930557345808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681671) (lf 7379517376979811090472) (lf 16040681671) (lf 16040681671)) (node (lf 1080992019110232232) (lf 12349300792) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 84022336846697872777953286) (lf 684626312694005776) (lf 7969885260326791331908) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 9371648634557661675544) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 8855401020266358947884) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 101164197019656) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 6051207674188580175886) (lf 2617319431)) (node (lf 105014031999119) (lf 11275624488) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 8855211860285916020764) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 8855401025763917086774) (lf 8523620447) (lf 8523620447))) (node (node (lf 24740152582149) (lf 3408175) (lf 107763145932836) (lf 24740152582149)) (node (lf 11342766217) (lf 15033983072) (lf 11342766217) (lf 11342766217)) (node (lf 57729259986953) (lf 95668115193886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 891797947497889800) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161191059) (lf 3490139) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 11745468561) (lf 783705505100316688) (lf 11745468561) (lf 11745468561)) (node (lf 62127843418129) (lf 1080956277062467624) (lf 62127843418129) (lf 62127843418129)) (node (lf 13429734148749316948012) (lf 16509747227) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782145159) (lf 10939924496) (lf 1062977062656868432) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 7822194189957278826520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 8855256906177794457646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548871) (lf 140204310192311) (lf 81373255860236) (lf 548871)) (node (lf 10330573028832560988180) (lf 107212853313564) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 954846689524023320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441666201) (lf 123156980039726) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 22541129293831) (lf 3457297) (lf 9002749776382260445198) (lf 22541129293831)) (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 100066027552796) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537232) (lf 9371954905720602493000) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 774704907278172292) (lf 3547567) (lf 118759604551736) (lf 774704907278172292)) (node (lf 15772000427) (lf 83572547584016) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 10603823134) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1107962482402443276) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3309933) (lf 9445615761434799013924) (lf 99516339626131)) (node (lf 12282405043) (lf 7896107262643771342864) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 8264925065921484406828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 972885279906660420) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1335443) (lf 115457138711704186097745982) (lf 130851279847436) (lf 1335443)) (node (lf 7969822186296669536392) (lf 900806791724818462) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 123155503644696) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 1144013269854945332) (lf 680011) (lf 680011))) (node (node (lf 110510650499205) (lf 3490077) (lf 9076536755975767752724) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 109964249628744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276696404162) (lf 8265105201110486532124) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 843843) (lf 1144046255204073548) (lf 843843) (lf 843843))) (node (node (lf 9731956871) (lf 3375437) (lf 129755660517446) (lf 9731956871)) (node (lf 130303739125925) (lf 6641539514444890226704) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 7822194198753371848744) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 1107970730417373204) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1237015) (lf 3277175) (lf 9445795905419894161444) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 123154966773776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 8265042159511796252716) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 1108013062084804712) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 2105569) (lf 828739302619283468) (lf 11074084997)) (node (lf 121506572181645) (lf 13087522846) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564827) (lf 9371657643955939688476) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 8265042165009354391606) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033287691) (lf 3227943) (lf 8707601875600417259542) (lf 5033287691)) (node (lf 57727112241161) (lf 1008922871206674499) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 6641602572536254922782) (lf 14430036103) (lf 14430036103)) (node (lf 1990851) (lf 9372026976508780085344) (lf 1990851) (lf 1990851))) (node (node (lf 1225023080250851340) (lf 3359063) (lf 130857453863016) (lf 1225023080250851340)) (node (lf 16040452267) (lf 6420241635954756255760) (lf 16040452267) (lf 16040452267)) (node (lf 14966907023) (lf 8264961092519480180776) (lf 14966907023) (lf 14966907023)) (node (lf 16040960235) (lf 13288128539) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 878296495001272336) (lf 1071964470836330564) (lf 100615582834835)) (node (lf 1098979476296319124) (lf 7895918115857467949080) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151174) (lf 123156845821996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 118756383326216) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764852231) (lf 3178761) (lf 90169483231246) (lf 4764852231)) (node (lf 999903581552459926) (lf 900827139401121836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564831) (lf 7379481341585722294300) (lf 1564831) (lf 1564831)) (node (lf 8523603999) (lf 123157516910646) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888517) (lf 3391797) (lf 127554355527716) (lf 24740957888517)) (node (lf 128104447402121) (lf 16107044931) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 8264952079822667284510) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1071941932593037320) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3408225) (lf 9445480653445977653284) (lf 1220629)) (node (lf 1974447) (lf 9371729694952907980816) (lf 1974447) (lf 1974447)) (node (lf 62128917192721) (lf 8855392010868080934952) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057873069) (lf 17181139072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026202252887867526) (lf 711652308504789016) (lf 1153056753127964752) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 9371720692151699734552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 8265042160611307880494) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 882780299124572168) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 1144050111280234678) (lf 8559955859918876213260) (lf 1106053)) (node (lf 101715094462613) (lf 1080949679992627228) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 10201169944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265118743802991411352) (lf 139649654702126) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 40133852274697) (lf 3195157) (lf 91269397528596) (lf 40133852274697)) (node (lf 99517413499013) (lf 13087653934) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 109961632350236) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450662480) (lf 963886874261880908) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 25839664226315) (lf 3260741) (lf 135252279214136) (lf 25839664226315)) (node (lf 8633859947400709554314) (lf 6420169578360718196752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 116558836432926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 882790748645785614) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525703317) (lf 3375473) (lf 8781541981979301953572) (lf 117108525703317)) (node (lf 16308953267) (lf 9371846788543219826704) (lf 16308953267) (lf 16308953267)) (node (lf 119311307530437) (lf 810742496027377708) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194287) (lf 1107993270875504708) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 872488965) (lf 1153061708850118846) (lf 6789140486433576091660) (lf 872488965)) (node (lf 237595) (lf 107212987531294) (lf 237595) (lf 237595)) (node (lf 12416524441) (lf 139648178307096) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 116560312827956) (lf 1810635) (lf 1810635))) (node (node (lf 92919001391241) (lf 3440927) (lf 108861718052886) (lf 92919001391241)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 8855446047466539712540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 9371909876321398472788) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 3490125) (lf 15570108496) (lf 11745222795)) (node (lf 15906218125) (lf 7822131135164449013776) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 9371720700947792756776) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 972862741730230294) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 17044108140551) (lf 3416479) (lf 1044926379995037734) (lf 17044108140551)) (node (lf 101716973740197) (lf 139647641436176) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1008900880974053420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084186193) (lf 76974940848136) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 1044912086343876620) (lf 13221601413)) (node (lf 990878240020267148) (lf 878296496611885096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 8855193845887406506012) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 963870381587398710) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3424553) (lf 9445471638550141501462) (lf 11476787339)) (node (lf 57728185999369) (lf 14362001475) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 8264916051025648255006) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 698136016694919176) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956877) (lf 3539287) (lf 135255768875116) (lf 9731956877)) (node (lf 16040583343) (lf 774698305845559312) (lf 16040583343) (lf 16040583343)) (node (lf 130855441318030) (lf 7822320299542938452008) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943787) (lf 14496235547) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171548823) (lf 89619861962768) (lf 972886377069412422) (lf 118208171548823)) (node (lf 31339772796967) (lf 6715371531134182948888) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 139649520484396) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896947) (lf 135249057988616) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 9597689991) (lf 3293449) (lf 118756785979406) (lf 9597689991)) (node (lf 319523) (lf 1008900885470511148) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 8264925057125391384604) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 139650191573046) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017446539126980612) (lf 3408183) (lf 135250937036836) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 17047249022) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 819741998700740638) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676901) (lf 698136016963354636) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3514795) (lf 8560118002699601379364) (lf 29139004497941)) (node (lf 1417361) (lf 8855247882485865283600) (lf 1417361) (lf 1417361)) (node (lf 5839167571) (lf 117659019165736) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 828752501791981604) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 1008913529116033048) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 8855220865286147522584) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 963865983540887598) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443416757) (lf 7969885227341442498568) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597573) (lf 17248985325) (lf 91268860657676) (lf 1597573)) (node (lf 119309428007063) (lf 10469531676) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772715033) (lf 8855392002071987912728) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008925627771322520) (lf 7822320306140008218676) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 79791760605864921497911300) (lf 3277079) (lf 135249863294996) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 12080021539) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412128261) (lf 1080949679992700956) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668572) (lf 1144030862041055308) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 25840603750407) (lf 3211591) (lf 118760409858116) (lf 25840603750407)) (node (lf 11068532865973856059428) (lf 7822122127965194256400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 117658348077086) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1098963530759962638) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3178869) (lf 8560262117887677497380) (lf 117108525670533)) (node (lf 29140480991253) (lf 9664299024) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 819749695282135084) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 1044943975603830854) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 6641539521041959993372) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 9371909858729212428340) (lf 1826971) (lf 1826971))) (node (node (lf 6198790635083801870468) (lf 3178789) (lf 135249997512726) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 131948912148547) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 9372026939125384740892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 131955623329876) (lf 1876131) (lf 1876131))) (node (node (lf 11745353871) (lf 3244369) (lf 16509747280) (lf 11745353871)) (node (lf 61027123585063) (lf 6420223621556246741008) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827885064449117683724) (lf 8264925063722461151272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080992019110461640) (lf 11006148635) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 30238650327059) (lf 3441023) (lf 1062950674377605176) (lf 30238650327059)) (node (lf 134702322573477) (lf 7822122132363240767512) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 8265096202707324796972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13577380161132188991568) (lf 81372987424776) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 8707836057283482812428) (lf 7231862348606289805445)) (node (lf 10551816850382935736334) (lf 900827139132686376) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 6715389547731715719196) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 8265096208204882935862) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3440941) (lf 8781623039076013375510) (lf 1155085)) (node (lf 101716168335525) (lf 1080987068958376032) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 783713201681711134) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 738675560167014408) (lf 7852630117) (lf 7852630117))) (node (node (lf 1204243) (lf 3359067) (lf 140753998184566) (lf 1204243)) (node (lf 131403384938639) (lf 94567664025616) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 109962437656616) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722466349) (lf 15838961772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171532435) (lf 963849490866397200) (lf 8707836089169320017990) (lf 118208171532435)) (node (lf 30239992635415) (lf 92369177608216) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 8855247898978539700270) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 135249460641806) (lf 10134610055)) (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 1564857) (lf 7379508363183486566428) (lf 1564857) (lf 1564857)) (node (lf 2089183) (lf 1144024264971223112) (lf 2089183) (lf 2089183))) (node (node (lf 86321394720901) (lf 3211577) (lf 118758396592166) (lf 86321394720901)) (node (lf 15637881001) (lf 6420151563962208682000) (lf 15637881001) (lf 15637881001)) (node (lf 119310502125765) (lf 900806791993557022) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 882790748511567884) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509573) (lf 3309923) (lf 9076626836764408348708) (lf 46731190509573)) (node (lf 1974441) (lf 819734302119346192) (lf 1974441) (lf 1974441)) (node (lf 16309215443) (lf 9371954888128416448552) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574827) (lf 828753601303609382) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48929945346057) (lf 711654507528044572) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669463) (lf 7896017195049270280216) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 7896161322331974303790) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975162455) (lf 8560262102494514708488) (lf 69826975162455) (lf 69826975162455)))))) (node (node (node (node (node (lf 548869) (lf 140204310421687) (lf 6124958620587021942796) (lf 548869)) (node (lf 48932092846089) (lf 819740898585133084) (lf 48932092846089) (lf 48932092846089)) (node (lf 135802505322663) (lf 100065759117336) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764553) (lf 117659421818926) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13356032135) (lf 3375377) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 29140078338053) (lf 95668450983982) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 819740899189112860) (lf 1597507) (lf 1597507)) (node (lf 70925010329681) (lf 8855401035659521736776) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 702640716170477700) (lf 3506491) (lf 140748629475366) (lf 702640716170477700)) (node (lf 3154485291) (lf 7822104113566684741648) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 963857187447865374) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 1098963530625744908) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840616371656237060) (lf 3342697) (lf 8781532974780047196196) (lf 83418980840616371656237060)) (node (lf 3691421747) (lf 9371765723749927010320) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 783720898263105580) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503521126143666995246) (lf 891820488761327684) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1204363) (lf 2089087) (lf 118756651761676) (lf 1204363)) (node (lf 828746454143238280) (lf 756694358199435294) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 117657945423896) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 1008905279020564532) (lf 778323) (lf 778323))) (node (node (lf 110511187370119) (lf 3391773) (lf 7969732111551181389844) (lf 110511187370119)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 8855392004271011168284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 15033172044) (lf 827459) (lf 827459))) (node (node (lf 9731956875) (lf 3457353) (lf 13288210502) (lf 9731956875)) (node (lf 11611234469) (lf 6198817656675055681552) (lf 11611234469) (lf 11611234469)) (node (lf 1663115) (lf 131951999451166) (lf 1663115) (lf 1663115)) (node (lf 62129454243881) (lf 1044920335634071572) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7822230218758660702340) (lf 3162487) (lf 9076843009546522525732) (lf 7822230218758660702340)) (node (lf 64325524299813) (lf 8855401004873196158992) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307415701) (lf 9371765739143089799212) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202605) (lf 1071975468972752984) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4630814725) (lf 17249067249) (lf 9445471633052583362572) (lf 4630814725)) (node (lf 10478164998020038606868) (lf 1080971123556745246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 9372026952319524274228) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399556) (lf 3326245) (lf 7305649325995941199894) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 139646433067075) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 92369580261406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 9372026971011221946454) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 3424597) (lf 135254426697816) (lf 44531361898505)) (node (lf 11142328850567594819598) (lf 8855193839290336739344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13624729743) (lf 819747496258879528) (lf 13624729743) (lf 13624729743)) (node (lf 1080992018976014504) (lf 13153894427) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 84023517546404981246148614) (lf 702640711203520528) (lf 972885277557784644) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 6420178589958019465240) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 117659287601196) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177961) (lf 107761266884616) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 6789077437138304417806) (lf 4764803079)) (node (lf 122606218043535) (lf 13087604776) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 94568469331996) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 117659958689846) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957921293) (lf 3457327) (lf 108862657576996) (lf 24740957921293)) (node (lf 15637749927) (lf 1144037461594194016) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852101) (lf 9371729702649489375262) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 85221278613512) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013723795) (lf 3539291) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 1433769) (lf 7822203192758487072784) (lf 1433769) (lf 1433769)) (node (lf 62128917192777) (lf 11274911784) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429720636300764741676) (lf 16510050422) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6715326495144419672198) (lf 9664225296) (lf 1071984262045827152) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 7895981166252251250712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 100067235512366) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1675403390463279188) (lf 8560117987306438590472) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 155659) (lf 135805189939383) (lf 6051198665889813790732) (lf 155659)) (node (lf 10330573028832560988168) (lf 963856087935901724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 963853888912982040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307448473) (lf 9371954891426951331886) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 40133315338247) (lf 3490065) (lf 9076536752677232869390) (lf 40133315338247)) (node (lf 88255274414891845003001860) (lf 1080959579020197934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9371765730346996776988) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 131954818023496) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907479523460) (lf 3178821) (lf 127555697705016) (lf 774704907479523460)) (node (lf 11745452171) (lf 9371630615761105649680) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 1144001175227039774) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 698139315632504846) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3162479) (lf 7969885242734605287460) (lf 117108525670547)) (node (lf 12148170899) (lf 8265042144118633463824) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8855220876281263800364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194343) (lf 1044942876092203076) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1597587) (lf 115457101795695841518534718) (lf 135249326424076) (lf 1597587)) (node (lf 972878684850667656) (lf 900806791725080606) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416622761) (lf 9371954879332323426328) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 7896161325630509187124) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92919001325701) (lf 3522845) (lf 9445705824631253565460) (lf 92919001325701)) (node (lf 88859811120685952352403462) (lf 963880277192015939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 8855401011470265925660) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 876611) (lf 17046683724) (lf 876611) (lf 876611))) (node (node (lf 10671497359) (lf 3391821) (lf 135253218738246) (lf 10671497359)) (node (lf 130303739125901) (lf 6715326490739862650896) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132727140421) (lf 7895981175048344272936) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 10403102742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17044108140563) (lf 3449251) (lf 828753596270444582) (lf 17044108140563)) (node (lf 93091568025198314593337364) (lf 9371954874934276915216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 109962706092076) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202577) (lf 1099009161364930670) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 13221568645) (lf 17248952545) (lf 8707691942095406694412) (lf 13221568645)) (node (lf 86321998758028) (lf 1144003926154002462) (lf 86321998758028) (lf 86321998758028)) (node (lf 1466539) (lf 756690504405811228) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 8855337975369133785142) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3260711) (lf 8781388851895389683734) (lf 9597722763)) (node (lf 31338833158153) (lf 14227767363) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 774706002426953758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 139653010145376) (lf 1990819) (lf 1990819))) (node (node (lf 1225023080250851336) (lf 3408215) (lf 135255500439656) (lf 1225023080250851336)) (node (lf 12819226791) (lf 6641602564839673528336) (lf 12819226791) (lf 12819226791)) (node (lf 16040648847) (lf 100066832859176) (lf 16040648847) (lf 16040648847)) (node (lf 15906726091) (lf 13288824902) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 783705503086960656) (lf 1153029265336959044) (lf 118207768879251)) (node (lf 1098977826827436180) (lf 8264852997332330070040) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103366625961301253300994070) (lf 9371954890327439704108) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 127552476479496) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617434119) (lf 3211529) (lf 91268994875406) (lf 2617434119)) (node (lf 999903581552459918) (lf 107213927055404) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2089151) (lf 783712102170083356) (lf 2089151) (lf 2089151)) (node (lf 15101321431) (lf 9371954895824997842998) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932933) (lf 3424565) (lf 129753378816036) (lf 42333143932933)) (node (lf 12416524453) (lf 16107724912) (lf 12416524453) (lf 12416524453)) (node (lf 48933166948361) (lf 8855247890182446678046) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1098963530357309448) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496403) (lf 3440993) (lf 7231952429390097743908) (lf 15944596496403)) (node (lf 16174669969) (lf 7379508356586416799760) (lf 16174669969) (lf 16174669969)) (node (lf 12396644407632368042000) (lf 116559507521576) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906726061) (lf 17180917883) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900678) (lf 756688304778575896) (lf 9445840970003470270552) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 783709903146827800) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 8855337970971087274030) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 7969876220142187741192) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138821) (lf 1112522164304265398) (lf 82472767504396) (lf 1138821)) (node (lf 119307280507029) (lf 1080971123422527516) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515577) (lf 1143997876692156440) (lf 1515577) (lf 1515577)) (node (lf 1008925627905638552) (lf 8264961099116549947444) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 40134926016521) (lf 3277077) (lf 101165002326036) (lf 40134926016521)) (node (lf 125906229502117) (lf 1144009971319816227) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 954848888547278876) (lf 1728707) (lf 1728707)) (node (lf 12987084341976316444752) (lf 1008922871206674508) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 17043571204103) (lf 3293509) (lf 140749837434936) (lf 17043571204103)) (node (lf 1417261) (lf 6641530507245635469328) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9371900839435329765406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 85221681266702) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190661) (lf 3408241) (lf 9002902910864219226148) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 954842291477512208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 8264952087519248678956) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718443) (lf 1153029265336860699) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1409359877) (lf 1153061708849987774) (lf 7231862344203410636812) (lf 1409359877)) (node (lf 253979) (lf 954849988058832926) (lf 253979) (lf 253979)) (node (lf 833265998702641304) (lf 6198817663272125448220) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810587) (lf 8265105214304626065460) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3473695) (lf 10066984982) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 116553870311491) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 123155772080156) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 8855446078252865290324) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911367) (lf 3539277) (lf 15838576720) (lf 96217938911367)) (node (lf 130303739076749) (lf 8855148803294062952464) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 7379481348182792060968) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 1044920335768289302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 30238650343447) (lf 3359103) (lf 1062940778772955174) (lf 30238650343447)) (node (lf 101716973740181) (lf 5829873772398985314328) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1080958476085723180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084153425) (lf 6051162634893771505672) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 1062926485121794060) (lf 11074183301)) (node (lf 1302559) (lf 783718705078321192) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 92369446043676) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 1008906378532192310) (lf 1843421) (lf 1843421))) (node (node (lf 13624270987) (lf 3457321) (lf 7231952421693516349462) (lf 13624270987)) (node (lf 10920724715757726105608) (lf 1144031961552699427) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 8855211861385427648542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 698139315229851656) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956873) (lf 3178841) (lf 135255903092846) (lf 9731956873)) (node (lf 16040452239) (lf 7822194185559232315408) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528078) (lf 7896107275837910876200) (lf 130856783528078) (lf 130856783528078)) (node (lf 1071986469458493610) (lf 14496784472) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834823) (lf 79169938022416) (lf 1044943972181082182) (lf 100615582834823)) (node (lf 31339772698647) (lf 7379454317788934766616) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 810743595539005486) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 140746616209416) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134560903) (lf 3326217) (lf 127552879132686) (lf 10134560903)) (node (lf 352291) (lf 1008913530458210348) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 8855220867485170778140) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 954873077803089992) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720907) (lf 3424567) (lf 140748495257636) (lf 86321394720907)) (node (lf 128105521160357) (lf 5756068777307456864272) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 8264961087021922041886) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 698139315498287116) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 3539297) (lf 8707691955289546227748) (lf 46731190542357)) (node (lf 1974445) (lf 98965710602256) (lf 1974445) (lf 1974445)) (node (lf 102158438002440724053245970) (lf 9371909852132142661672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906676909) (lf 882795697320525860) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301653) (lf 10201096216) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505339063) (lf 95667712540696) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1008901980485681198) (lf 53332287332425) (lf 53332287332425)) (node (lf 1103514964915290292) (lf 8560181037701221892104) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138823) (lf 17181868268) (lf 101164465455116) (lf 1138823)) (node (lf 101715094446217) (lf 13087506460) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339638497305) (lf 116558433779736) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 7896107282434980642868) (lf 778333) (lf 778333))) (node (node (lf 79791760605869319544422404) (lf 3326231) (lf 6125057704176870785044) (lf 79791760605869319544422404)) (node (lf 8412490009117514285188) (lf 12080144436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150469) (lf 10469605404) (lf 55530505150469) (lf 55530505150469)) (node (lf 140752589668568) (lf 1008923970718318668) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 9961376916589078724614) (lf 3227975) (lf 127556503011396) (lf 9961376916589078724614)) (node (lf 11068532857727317475340) (lf 8264843985735028801552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181279307) (lf 9371909846634584522782) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 698140415546802196) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136348821) (lf 3195253) (lf 8707836070477622345764) (lf 117110136348821)) (node (lf 64324987412517) (lf 1143993478645645328) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237829) (lf 7822239236948668891180) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114718383) (lf 1153030364848939078) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 2483134469) (lf 70927023743073) (lf 8707601870102859120652) (lf 2483134469)) (node (lf 1269899) (lf 1008893184392585246) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7379409283991684235292) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 8855446060660679245876) (lf 1728715) (lf 1728715))) (node (node (lf 7379382255801213173892) (lf 3195173) (lf 140747555733526) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 131954482479180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 139648446742556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 139652204838996) (lf 1925351) (lf 1925351))) (node (node (lf 6420178585566483398790) (lf 3293521) (lf 17180917840) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 7379454313390888255504) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 95668786282536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461608) (lf 11007123492) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 47830836371475) (lf 3473791) (lf 1071957873766563896) (lf 47830836371475)) (node (lf 134702322573461) (lf 7895909108658213191704) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 116559775957036) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 6789077433839769534472) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1105927) (lf 3318163) (lf 9445705820233207054348) (lf 1105927)) (node (lf 10551960965571011592206) (lf 1008898686447255592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 774704902915325980) (lf 4228309023) (lf 4228309023)) (node (lf 1810589) (lf 8855392018564662329398) (lf 1810589) (lf 1810589))) (node (node (lf 24740152582155) (lf 3457325) (lf 9445705825730765193238) (lf 24740152582155)) (node (lf 92919941079177) (lf 15033172003) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 7895990176750040891422) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 747682759421771784) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3391835) (lf 6789149506826970382372) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 9371720687753653223440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 9371846801737359360040) (lf 44535388905489) (lf 44535388905489)) (node (lf 59930162339885) (lf 15838699628) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985488007) (lf 1008895936393117712) (lf 9445705852119044259910) (lf 100615985488007)) (node (lf 65424633258023) (lf 9371702677753190219800) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 98967723868206) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 8781388844198808289288) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 140747018862606) (lf 11208351879)) (node (lf 1400995) (lf 11543273516) (lf 1400995) (lf 1400995)) (node (lf 17248542905) (lf 810733699934355484) (lf 17248542905) (lf 17248542905)) (node (lf 1826975) (lf 7896161336625625464904) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743109) (lf 3359035) (lf 127554489745446) (lf 95117487743109)) (node (lf 15637749897) (lf 6641512492847125954576) (lf 15637749897) (lf 15637749897)) (node (lf 128106595147973) (lf 7896107270340352737310) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 85221547048972) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 3178857) (lf 7305793448880598712356) (lf 46732801187861)) (node (lf 16174620817) (lf 7822239221555506102288) (lf 16174620817) (lf 16174620817)) (node (lf 14430134419) (lf 131952670539816) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574823) (lf 1044926383417786406) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48932092846103) (lf 878288799225069596) (lf 48932092846103) (lf 48932092846103)) (node (lf 100617327796375) (lf 8264952076524132401176) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 8265096203806836424750) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975031351) (lf 8707836055084459556872) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 90119) (lf 140204310323415) (lf 6789041407241773760524) (lf 90119)) (node (lf 10330428896601853558792) (lf 900827138327379996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 109961363914776) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 9371909855430677545006) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7305658333200028598407) (lf 3408145) (lf 7969732108252646506510) (lf 7305658333200028598407)) (node (lf 55528894341157) (lf 963865983540641827) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 7896026204447548293148) (lf 565315) (lf 565315)) (node (lf 70925010313297) (lf 117661166649416) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 774698310208405636) (lf 3522875) (lf 107764488110136) (lf 774698310208405636)) (node (lf 11745468587) (lf 7895891089861657165840) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1008893184392658974) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1107962482066153484) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657363) (lf 3195245) (lf 9002893903664964468772) (lf 86321931657363)) (node (lf 3557187603) (lf 900799095412162576) (lf 3557187603) (lf 3557187603)) (node (lf 64327403610133) (lf 7822203208151649861676) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735787) (lf 972885277557686299) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1335435) (lf 70927023792239) (lf 127552744914956) (lf 1335435)) (node (lf 972861642219094152) (lf 783715955963707422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 9371909843336049639448) (lf 12416639145) (lf 12416639145)) (node (lf 778315) (lf 1080962874132234292) (lf 778315) (lf 778315))) (node (node (lf 110512261111943) (lf 3440925) (lf 8560027921910960783380) (lf 110512261111943)) (node (lf 88858040197222780681601030) (lf 12214362166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 116558702215196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 1144037459110920268) (lf 827427) (lf 827427))) (node (node (lf 87420906365063) (lf 3293515) (lf 118760544075846) (lf 87420906365063)) (node (lf 11611234445) (lf 6346391609265000529936) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921925) (lf 9372026940224896368670) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 1071941933398343700) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957683957892) (lf 3211639) (lf 8781713118765142343716) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 117657408552976) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 900814488574951468) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1098997066737025112) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9463472261) (lf 17248952545) (lf 747674509326467084) (lf 9463472261)) (node (lf 10478164998020038606860) (lf 10940039198) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 8855148809891132719132) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 139650057355316) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3162407) (lf 7969732112650693017622) (lf 1138699)) (node (lf 31338833174537) (lf 139651063988300) (lf 31338833174537) (lf 31338833174537)) (node (lf 118210990497927) (lf 9371702681051725103134) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 139652339056726) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3473749) (lf 140751984918616) (lf 44531361882121)) (node (lf 11745452199) (lf 92368640737296) (lf 11745452199) (lf 11745452199)) (node (lf 16040681615) (lf 7822239234749645635624) (lf 16040681615) (lf 16040681615)) (node (lf 1925227) (lf 13154607172) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279848181766) (lf 734173610343907344) (lf 1044942872669454404) (lf 84023517546408279848181766)) (node (lf 828761849185206420) (lf 6641539518842936737816) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426781003799) (lf 9371909854331165917228) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248952553) (lf 108860778528776) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 8559964868217642598414) (lf 1543626759)) (node (lf 855771350710796430) (lf 1144006675268616232) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564855) (lf 9371720694350722990108) (lf 1564855) (lf 1564855)) (node (lf 8523604055) (lf 9371909859828724056118) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3506479) (lf 11006509092) (lf 42333143965709)) (node (lf 101716168335497) (lf 1144037459110920259) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 7379508364282998194206) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 972862740790706184) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161207443) (lf 3318163) (lf 8707610890496253411364) (lf 14161207443)) (node (lf 11745435793) (lf 8855220860888101011472) (lf 11745435793) (lf 11745435793)) (node (lf 53331750363153) (lf 7896161319033439420456) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148748914294828) (lf 16509788278) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7895918115861830975622) (lf 13087408144) (lf 1071986461069115472) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 8264916047727113371672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 900815588086579246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1675403390463279156) (lf 8707691939896383438856) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 548883) (lf 1144050111280365782) (lf 6789068428839538032652) (lf 548883)) (node (lf 10330573028832560971784) (lf 1008892084880957468) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 1008889885857775640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622395033) (lf 131953073193006) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 22541129293829) (lf 3522833) (lf 6051207677487115059220) (lf 22541129293829)) (node (lf 88255274414894044026257412) (lf 11677319203) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 900805692481929244) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695256) (lf 9372026963314640552008) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 1171471) (lf 3195205) (lf 129754720993336) (lf 1171471)) (node (lf 15772016811) (lf 5829873768000938803216) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 7896161313535881281566) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040927463) (lf 10403037198) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657349) (lf 3244399) (lf 8560181053094384680996) (lf 86321931657349)) (node (lf 16308936883) (lf 8855337954478412857360) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 95669054717996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114734831) (lf 1071964473856475204) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 7158066364012550996100) (lf 141304358953199) (lf 140746884644876) (lf 7158066364012550996100)) (node (lf 972878684850651272) (lf 89620801486878) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 131951596797976) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 8265096207105371308084) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3359007) (lf 90170020102166) (lf 110511187370117)) (node (lf 100616656707719) (lf 1080973874818842696) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026930679425286276) (lf 117658213859356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942147) (lf 8855401042256591503444) (lf 942147) (lf 942147))) (node (node (lf 11745239183) (lf 3440973) (lf 140750776959046) (lf 11745239183)) (node (lf 11611185293) (lf 7379409277394614468624) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 8264916056523206393896) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 738675561106538518) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238247673875) (lf 3187075) (lf 8560118003799113007142) (lf 30238247673875)) (node (lf 93091568025196665124454420) (lf 131951059927056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 954857684640301100) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186217) (lf 1108016360619688046) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 9445561705045130936332) (lf 10000375941)) (node (lf 120956816408724) (lf 1144021518340046878) (lf 120956816408724) (lf 120956816408724)) (node (lf 1466523) (lf 7822176177757792567324) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 109963377180726) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3309863) (lf 9002749780780306956310) (lf 11476770955)) (node (lf 57728185999397) (lf 1144030862041055299) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 7822194193255813709854) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 139654083887216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1225023080250834952) (lf 3424599) (lf 140753058660456) (lf 1225023080250834952)) (node (lf 11745419407) (lf 6715389541134645952528) (lf 11745419407) (lf 11745419407)) (node (lf 130856783528134) (lf 9371765736944066543656) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906726059) (lf 13288562758) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 878297594512916496) (lf 8560262135479863541828) (lf 87421443301511)) (node (lf 1098979476296204436) (lf 8855148807692109463576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 131952938975276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679219) (lf 129751499767816) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764917767) (lf 3227913) (lf 101164599672846) (lf 4764917767)) (node (lf 8191210140077751713934) (lf 954857684640227372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 7822203199355556839452) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 131953610063926) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3473717) (lf 130852890460196) (lf 42334217805837)) (node (lf 11342749833) (lf 17046986878) (lf 11342749833) (lf 11342749833)) (node (lf 57729259970569) (lf 98966650126366) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1107970729612066824) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465171) (lf 3473761) (lf 7305739405685070168100) (lf 29139004465171)) (node (lf 1417385) (lf 810727102864588816) (lf 1417385) (lf 1417385)) (node (lf 12396716465226405969936) (lf 8265105207707556298792) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177957) (lf 747687708499165220) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551422750854) (lf 900803493190197272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7895990173451506008088) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 109962840309806) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 8560172030501967134728) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204357) (lf 1144050110474928310) (lf 6051207673089068548108) (lf 1204357)) (node (lf 101715094462601) (lf 10469269532) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 7896161310237346398232) (lf 31339772813353) (lf 31339772813353)) (node (lf 977398781112287384) (lf 8855256909476329340980) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79790579942186610048679940) (lf 3162391) (lf 9932767252) (lf 79790579942186610048679940)) (node (lf 125905692565637) (lf 1144009973803499566) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 963856087936237596) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1080980466318344268) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 25840603766799) (lf 3342661) (lf 108864805060676) (lf 25840603766799)) (node (lf 59926403915789) (lf 7379400270195359711248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258696) (lf 8265105202209998159902) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577847527) (lf 972862741193359374) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136316053) (lf 3457393) (lf 9076689887159191650340) (lf 117110136316053)) (node (lf 1482805) (lf 1008885487811264528) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 98967589650476) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 1153029265337311300) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483101701) (lf 1153061708313116862) (lf 7305649320498383061004) (lf 2483101701)) (node (lf 1286299) (lf 963857187447529502) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 6346391615862070296604) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 8855401024664405458996) (lf 1827027) (lf 1827027))) (node (node (lf 110512261177481) (lf 3490079) (lf 118757322850326) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 123151745384515) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 9371954881531346681884) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990885) (lf 123159530176596) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 3178833) (lf 15972810832) (lf 10671480967)) (node (lf 1062944631225090188) (lf 86871082516496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 7822203205952626606120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 1098963531296833558) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830836387863) (lf 3383707) (lf 8707908129171172032550) (lf 47830836387863)) (node (lf 134702591025331) (lf 6420169582758764707864) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 11543347244) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323242064) (lf 5534662808028219293704) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 13221666949) (lf 3227907) (lf 1071933684510752780) (lf 13221666949)) (node (lf 34636696838159) (lf 878297596123529256) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 9371702679952213475356) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1080963973643862070) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624500363) (lf 3375405) (lf 8560262110191096102934) (lf 13624500363)) (node (lf 10920940896786378424328) (lf 1144031966183538774) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 40136939708425) (lf 94568603549726) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 698140414741495816) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940489) (lf 3277145) (lf 140753461313646) (lf 9731940489)) (node (lf 96218744414351) (lf 8264916043329066860560) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783495310) (lf 8265042157312772997160) (lf 130856783495310) (lf 130856783495310)) (node (lf 1941613) (lf 14496522328) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 107212048007184) (lf 1062958370958999622) (lf 118207768879239)) (node (lf 65424767508519) (lf 7895963151853741735960) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 7896017207143898185774) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 130851414065166) (lf 11208302727)) (node (lf 417827) (lf 1080971124496269356) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 95667980976156) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1080973869248512072) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743115) (lf 3473719) (lf 101166210285606) (lf 95117487743115)) (node (lf 128104447385737) (lf 5829855753602429288464) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 8855256897381701435422) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 10403020812) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 3162467) (lf 8781478931584518651940) (lf 46732801155093)) (node (lf 16174653585) (lf 9371756716550672252944) (lf 16174653585) (lf 16174653585)) (node (lf 14430150867) (lf 8855446054063609479208) (lf 14430150867) (lf 14430150867)) (node (lf 1080994218402152620) (lf 1044925283906158628) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346069) (lf 1143997876692082712) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 9371729699350954491928) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1080959575597350958) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 972852292208951304) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 17181868252) (lf 107761535320076) (lf 1204359)) (node (lf 119307280490633) (lf 1144003926019784732) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511025036863824265240) (lf 9371900836136794882072) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761939) (lf 8855337974269622157364) (lf 761939) (lf 761939))) (node (node (lf 79791760605869320014209030) (lf 3408153) (lf 6789140490831622602772) (lf 79791760605869320014209030)) (node (lf 8412526037914533249156) (lf 1144013269854871604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 1144000075715411996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652184) (lf 1080981565829988428) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9961448974183116652550) (lf 3260743) (lf 129755526299716) (lf 9961448974183116652550)) (node (lf 11068532865973856059404) (lf 8855139796094808195088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5167996939) (lf 8855446048566051340318) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 10403086356) (lf 16577781927) (lf 16577781927))) (node (node (lf 6641530511650192507012) (lf 3228021) (lf 8781623046772594769956) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 8855391997673941401616) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 7896026213243641315372) (lf 134705007239381) (lf 134705007239381)) (node (lf 9372026984762366017710) (lf 127553751547984) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 4630618117) (lf 17249067249) (lf 8781388846397831544844) (lf 4630618117)) (node (lf 1286173) (lf 1008913529518686238) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 711654508132024348) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 123157382692916) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3227941) (lf 6125057705276382412822) (lf 7379454313395251101828)) (node (lf 1384489) (lf 622659) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 756691603917439006) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 8855446079352376918102) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3342675) (lf 127557845188696) (lf 1187857)) (node (lf 11142112669538808283150) (lf 756683907336044560) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939107644646129676) (lf 8264952085320225423400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855486620552901755048) (lf 11006861348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 47830836371463) (lf 3506559) (lf 8707908139066776682552) (lf 47830836371463)) (node (lf 101716973625493) (lf 8264843990133075312664) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 9371900847131911159852) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175194349) (lf 90169080578056) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 81373390077966) (lf 1006706695)) (node (lf 10551960982613777399830) (lf 1080956280485314600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 7895981168451274506268) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 116560447045686) (lf 1826911) (lf 1826911))) (node (node (lf 42334217674763) (lf 3506477) (lf 91270471270436) (lf 42334217674763)) (node (lf 128104447402149) (lf 15033720928) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 8264925058224903012382) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 828747552714588168) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3440987) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 11745468585) (lf 6715398548333900709904) (lf 11745468585) (lf 11745468585)) (node (lf 62128917192781) (lf 954855485617045544) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429734148749317144652) (lf 15973179502) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 118208171532423) (lf 1080971122617221136) (lf 1044953867785797712) (lf 118208171532423)) (node (lf 65424633258007) (lf 6420241640352802766872) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 7896026214343152943150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 6789149491433807593480) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 6125057700878335901710) (lf 13355835527)) (node (lf 1466531) (lf 13087637548) (lf 1466531) (lf 1466531)) (node (lf 2105535) (lf 7896017197248293535772) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 8855392028460266979400) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3391803) (lf 129753513033766) (lf 95118293082253)) (node (lf 128105521160329) (lf 6715299469142098378768) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 8855337962174994251806) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 972854491231772684) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 7969876235535350530084) (lf 83418980732527781374738436)) (node (lf 1974417) (lf 8264961079325340647440) (lf 1974417) (lf 1974417)) (node (lf 8929188018558074372242) (lf 9372026945722454507560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 1071947981182058534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 756694358065217564) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 98966247473176) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691760790363645214744) (lf 116559910174766) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086116386390070) (lf 8781623031379431981064) (lf 13798732086116386390070) (lf 13798732086116386390070)))))))
set_option maxRecDepth 524288 in
private def p39361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc083531f8da61cba98ec72f26374a5c4be529d890e1b842c184a48bcf124427f929c8bcb179431b85e6a633181c98bc5770bc54c563ea86f50d9d4c4e2c284a4a61b121c03784d50b924c2c98681c4a623186c25f8614a53f1bd42d1929ea423123c908530f87c24bd24c2c909130a1caa986c89b123d4c2e38485c909754c26971806513064c1e04e887392ce21ca982c21900ea0302208c71d00f21332207c40f088e1042981c04702a24b32980c6e90e814a36138928ca5eb09cc97a52ff84e60f5c16482ab254e1cc297ec9a911014bee2ec84cca5f3005c00981e4a5ef004c0f352f58e0201b415548cd84e605740fa83d505560714466889b9322226a979c2ff0a1a030a978c2351032198c23288292402097a977c675097e177a918c08524614bb6337869aa47b11dc91e52eb8c5e11cc41a41ed808e02ec00e810683d307b400f81e89fa33f4497490eb059a4432974c2d105a643827e8cfcd1f860b3c7df4fbb9f763f441d38fbea5cf09e4028829891bb266446e52e58aae153c06a813ca5c71bfc39752e18df20a822cdc59b0c854b7e098802ea5bb03a482a42bd88e211d415e52db88de102296cc15f03cd4b5e35991bd8d6a1e7a8ddd1b9237a1e8c8dd520d8686206490652d581d23262965c9091309236696588d8851709c401e831705154b4e0ce83caa5a3033409e52cf8cea190a966c0cd020d205e91084510fba0e52409c8130d7e205a965c9b31371270638f82bc8d3f18bc319854e84d719f4135469d8d3e18bc34e490793821114485890691eb26b447a52c98e2e20bc40852c7891e1bd4259865b0b5e1a5209dc47502754b160668104a58715e43f0499d93622672960c27d061200ba95fc82f0f3d4a9603292a4a57b0f5c15552bb90d62146428891909714ae601086cea56f1c3425cc48909714ad62448071097526864c889a0a5670e2c22852b184f61c6c36752afa41e21aa956c2e70e3601dc15c52ab80e60c1a45ec8bd255326c443652a7a41e25f249ec96712794a9624484b901364a8e48c89af10d525164d68944a5431e7409e8550a53f123c284929d809a12c294dc70f0e794a6600888bb135e213a251c48709454a5e4d78918a52b09c4145529380ea02f2948c4870dae139c251528f8652114234bc66f0d2d1f5e3eb8642a51b0e7c36c804105194a2e36b84eb0e5d23e620f88c7135e23e2183c30701a604f2944c7f3103d4a1e0af81a0821b19fc23c88368213042400a810ca50b15840a5521388e2484a941c677101620d2940c23508ba06d412f527f8fde1fac3674541847209aa29dc53b0c42150293ec46d106d49ee2e7927990c622ca0d4c81f10421f5437786ce8347068c00b81a885e70034001853101e1031613c804b0dee0f04179829e8187031400980c2a4ef01d4061527580ae12b242ac86d10a7004442a8852a4e71a444159271a3fe25a2450c9ad1141496e23b8838811b09ec1fb82e90575022e4ab8870801301940a380092249002e36c828a8013051c03090b5028e019402f800920e209b489b40098922051c045808d00c6017c02e8009000241c487c834f04f61c84936923b057244cc1fb82d90df6442487386d900161cbc88c897f10aa22f4146828b073e0e8418b9097227244d402b85af24b549be23988328b53169c30a45998b3216a4321526d84f61c5417282b886af034c1ab813ca4d71f541fd8814a4d30e4c22852678716102a47dd25511f549964d7897ca4c747cc64e80e918c949860af81eaa4bf123c13c8059005d0eee1dd8450a4bb1bc4255525b8de212ca4d1d25b0e5d224e4d88892931b26bc4c6485d90ba268a92dd25512fd496637c8059095d495e4b38914a4ab26c445e52538b7a17fa928c7d51029493e0b08450918b01541e281a480171bec36b80090002002c39780e9130a0a2c430c8611189036611e80d8a49b0d341a38450a487039c0748c6292af26444ab486991721a444348974915f490c457524b8de61dda924c71f0575491e0b281e4a48b057c0f242518cae0942921c9b712d149060cd818d005d48fe3ee8814849f196c127426d8a9a449209dc67d047204ec136523d8cf61e7441b523b84f61c8415e4879935221e2005c6fb001548e636b86dd0f7548de11b8250a46b244c44ac991112948be917875e931326a44c452339362243a918c721057548be4c489a9122148b64b4894b936e252a915c88d12d548a64d988d892a325cc4a8486390c6253a912c2372449489e48a89671185489632e82508017002c00086d70946488e39789b5921e26c44bf474593261eda3a1c7430d661d124cbc7171021264e4da89b7132521964328996a44309f413f8450914b2194445814a911b26cc452486790ce2232475c9b311d5487e24984950c8548762b985cea4370e2c90cc30708a1485e0c88694a42b065c11752138472074413552118dea12c2907c9af118d25de42889770d61483641589bd11cb266447248e1936e2382905c15f005d482611c826ca40f15dc2da520585a61eea901c9b7115d48064df88b792e622da8ffc9b7136947f621f831ea3f7219c45551f98466039412391f7829647d645289b3110d47ce8f98db701ce2d6a8f9c0e501de2e6a8f8c6c50d6a197434a824f104606443fa424f846e064c1274695846e093a349c6950c3a1a4a8f7c5230a9d) (ReplayFast.packedGroup 6 0x222e4cc888a91db26b447648d3935a234a482c9b3120921664d98858925b26cc4964929936e24a2478c9b711e125764c889aa927726a449d4877936221da427c9af109d1ac64bd86b08c5b2594316495b92be18b249fc9610c5924a64ad862c924f258c316490592ba18b22bac93f0ae9148649485209207249c2904445920a1112480c901088923fe481844490b323fc222401190b2004242bc8570021213e427801090b7216c008485f90be00429b5c06b26d54cae110932aa5e7088c979534580e24d12208c49108214d962709364857b09ec15e52e184f24b82956c27b25590a2e36f828aa56f01c495b528d859e4a3293ac48f24e94976247925c86af01f41ab4251846e09420b4c23b02d10c4e13e8312857309ec15c42b784f60ada126c2370499094e11b8252854309e4150429f84f20a7a14dc27905350a7613c829c856b09ec15a44ad891e12b2259c48f0965133624884cc872b09fc1ca457f892a15fa14cc279053109a611c826884df08e413742678472099a257c48f095d12ae24784aa880f0204203525b8cf6496a9ddc71d27750236040808ca6d309f49b4537180fa4dc2941c473250548ee042923aa4b3123c92c54198e024f9aa0bc44d0892102aa0ac02f0d820ae293bc2e302aa49daa09c1c9005d50461718155017d503e17c940d82ae02ea9f3c4eb27cd502e32d81a4a8130b9c91842ab8e0209cc92482aaa80f01dc13d82e3069e0ae2a02c2f902aa02eaa01c155027950063d18728a7ff1e14351872aa7fb055499b53fb8192047a989c04326254fe60cf802502054c3e37e9249261d4fde31792658c661542463c6ff118e499497153f58de24dfa9f9c6730c31486e237921a915722ac222897312094fc61cb81a491a324244685381905e204a48cc2c92701231e1398489118e246415584bb07a216f40f543ed87da1142440c9a9110204729eac71727a94fbe953872ca7db01342849304a7d71d2c8f753e98e2e1d2c36753e780864a2c4da9312a5eb0b2497a53e585924af4924d2a70e5d101e13d840724914c6e98d872ca7c7214c48d530d87b24c329f0c63d0bd10fe613d83f90e3e0ada15dc27b05760ae41f6924ca6ab09ec9aa53df8b164f764b589439366250a989c4870dae4c4a9edc2e124614f0e031872f27864f329e4c489279116ae991880e8b3716ac2cd44a5890e12929ecc6d50e5d4f5e13982aaa70309cc3809380a6d31d3c9b449c186a2270299fc27326d60cf499f52bb8dfe4aea9eac82f101d4f4e0a0809a9383020413d840713814f4637f84b8a79f1a8c396523184f648c29e6c035040202729e5c133005d4f262e184ba929f18b44a789ad12bd48c61fb9230a78f034432153c58daa4b8a9aac71f26a94b2e43a92cb0e594f0e9658874a4b71e7492d53c1a55202729dfc15d03ee07129d8c21d27614bee04192fa8b2f165c32153bd8a96190a9ddc4910106177426648cd80da23324c3c2fd130d4d3e17e934e801b003408f52738cc649ca9dcc5f51839261e3e1873e8aaf26c44c345538aa618e42ab53b78dc216243f453b584aa079a43ec9af10f9263e4d4898ea767087c9d8c04901814d063759340a75f031c08f53ad8cf6487a9a0c5a5268123f64db88fd08894d5e3899356a75705740fb85850086060a9d4c34b08a14e9e10085870bfd4e9635e873ca7471f5440753a1a7164daa9cfd39901314e3e2e1938ea73b1b9c3a587bd0eed4e6e35084b8a73321d44848923096f122425b538f89120b1c9c741c7822e071a9c7c70d271e4e5e1ea9344a72b087c02480bc92ab24644d789550bfd4cee038933b26894e4e13d9230a723084406045bb8b4e186a2dbc5b70c6216ea9bcc07126f14cee99d88d092b321743f4489d82ba16140e285ff113a24244ac44b1891e12c29c7d32709754e3625c938b823e4bf448e53898dd24e1e388873ca6b318f431c85de921f243c4d8807126b14e16021858502ba12940e2890d112f26bc44b53838d4e1a849c0c3d505554dfe2478053095d4df61e185a70fe94dee1da8450a6f31c2499392bd84e64af21fac3f107ea4cba9bbc7dd08a14dd6375851084d709ac968537382ba071297dc7130922140497d5371869e49b29b7c6c10d8600ba9b6c3ef08a14c2e24483e126164d14993d32712414d5e3759356a6d71c1425c536986920ca40698312a6cf084c21a536580ca1c229b1c7d908a14d8617287c50e7910161ff840508a14d7e27e873e92f326c44bc86b0a6bb4a3c3bb491584f60aea42ec85d122926964d789a4a6b74aa404c535992364ada99ed33d01314af638592bc81431d2c3bb409f813e0004050535789fa1cea9aac3f905754d4e243803909494d461099260a683123c9a0534f8f861d0a9a6c88d11614d2e1878450a5534aa4487534980724a729a0c05726814d1e38a82e50f8e1cf29a2c2730e1a0aaa046c71501194d0e4b5868ca683141c25852c9905e1c3413984892592204c36285bd0f3e12ec19c933f92424c9c154533d90ea4cee4848923256d1c2624487090b8212ea99cc35124d94cde11182f901854cd623c867f0a814cce4c1872e930b261446852f587aa0e8c47c92f4a663004c01186f50b4612c2997c32708a14cb6919891aa657004c00f93298b4e0f0c0d2532792ce233a428c85112194c9638b882f25924c8e362879ea643)) (q (ReplayFast.packedGroup 6 0x2de487185311aa1418ea1e8e1a9aa3439c5c68553170e02cc05190e121d635449c782c921bd2de603c841126164c4c207938320c642048448b7920fd4e0e20789ad21c243ac5bc90de945704745158856a1a3434487284d121c5434603c930b2849215e97e88569cfb41ac87390d128821ccc9c1837d27ee467ca1c86e90b6243a487290e321e2512c2c18e7c90a300fc70d86ff10a1509e1718077271d4ab637f806b007e214470d50d1a55a08748738b8d21a21ccc9c1837d0aa62e2c87080b301464e3ca1390dea55b0df439990d104520df42a9943106a24ab2a24c93b12214346873873327060df403c8411262650a4a244b7987aa0b246a180b316f126b686490c12186434485f86d700d226b2a24d0e728620874a0dd41b21c150c685790e900ce43ac84890e32032437c485815d0076121c064827328794e0e9c18079261650c48bf84e723351cce83587330dd650e6a2089708e67428c1be94392892087c111929f0aa642bc8738b8d03e21ccc05980a3271e43ac84890e121e24bd486f4733879e2db48709091074643c2398c7330d421cc2a24d439289208748738b8d21460df45c580b30146154ca28938f21bd51468728489256e246ca27c06904e6424480c90af02ba00ec0648852a893439c5c694392146512403b944f01664e5aa27c37d17172e2ca26d0e5289743a42e190aea89350e4851837d288f437c8709427a88e509c99d90e4a88f0f5485752118b5e4842a1cc04d00f250e2a22ce870382393a215c0bf21be10ac85790f307c2393aa21c7c70e85510603c930aa87f1c3c2a950a3a14650b6026942c84df19fc137497192e2154a851d0e7214601e4a0750a3a1ce503c851837d21ce1044989943f04465082a1fc40f21c2437c9f98d4d284f0b2487550a3a1ce428c25a940ea62b19f413450a386fa439c17c82e3287e07c48629315231e509c8b0821f253e428c97a9194a87f0134a1cc4cd0d6612ba9f9c3d507ae43429ddc85b119d4e6e29884a297134e6c251437da8724fcc03a93bb26160df40248047009a2e2487353f380ea4eec985837d009a005c87393830432079c0f5847127e64822a1ec84f121950ee2989018a87301d41be9437802e4ca25c4c21901522e245c6d06b028640625c4cb8b27ee467c93285b3171a2e242f690e8a7770df400b8075265201d4a1b821704324eec870543780ea0df400b80ad265150d64da942aa8672204465543189e213948c0542fa8561b5c021897f24661292a16c6eb095d24f649e8982a8571b5c39654298e321332a13d17309b645baa12d0eb09ce438a1bec37d00ea438410b82f90181508687584f121d1507699393449c3714c4948437d80ea439c1be80c1260a08449dd930b0aa64fdca02919f12e2424487484150dd61ba487185b3079e43c42c283a31c354eee87490e721d64eec2a9938f09e2437c1648d5aa77743ac27893ba86fb0bf41be53c58076161429884a08da34f1495b437d86fa01d487386d1043202f4a0e9420a8471bc4257542180ea0b8c0ab906b2652439486f901900d6056c0af848904e64adc06490911236507e01d88528da30df403a90e70da243a4994815f2122080c60346d1a83a0afc0f88211016643a483590eb21ca424403586ff27ce12e487192970da225f4398856b1721507603a93bb899a4eec9898719283741ac4d9d0eb21be43cc4d990eea823057c994519f8c6e18f42a8437da1ce467c03a821906fa02f2a07d0eb09b643921bec219082a01d417e82e306fa0d9c83590eb21be4ca426d84e702be43948719091099a4a7c38c83cf21e243bc1d187ab067a376a8cfd19f21cd501687484d921c9467e15f807505fa0b8c98a93bb233e13c487553ff81ea00ba9f2c6732411488e298803f0dae488c9485315a62a463426d919aa78b248c46882a8a72f154c9c7c351270b1c6c15c5383a7064634268917ea707139426c917ca6c3194c976533f8cfa11e490451a1912a00424d9c0690f5626ca8cfd0872336458c8d08069233e4af2994c1e703d611c497fc67d2411467e3808069119e24848cf918d09b612e28cfd20f12fa232c4c78701099a1c6497f919ea62b13c426c918ea6271c84266530b8e261332984c11910a51b4637f84b9123e4a5c4ab897d0c064b8c2c086d10961499634b866f24c94bfe3d5833d27fd4b2638b92c8a3f31bbc9ae49b783ee4e1244ec1f711390aee17082ba93671c0497f49b189c64c224d7c45723f126b638093e48b571c5c2d549ab8e0a4cfa4d4c071271d266603e94109323011ca07498780e650124bdc221265125ce26f93c492e31c3c4c3496780da4e0a4b2c6e726c1258e247931492c301c4985495f80e24e5a005c27100150916119824484b708d412d4261846a0982147c271051d0a261388288851b09c414642478466091a124c233049109061198240848708cc121449f890e127a250c4870941129e24384a684bf08d412f425d846a0972156c27305590a9e13982a68977122425d42a984e60aa2416c819105920a640c8828897b122425e482b903220aa485c4eb262522e648588b8915b242c456488f9216223a493c973124d24ce4b98970921325cc499485f9212217a441c909110521d648488749207259c481485b92ce216a490c967124121ee4b3887a9263266449849259332249246ac99911a9) (q (ReplayFast.packedGroup 6 0xafc0d884cf21ce029c86490bf218201a43808167218a4adc99d8653252e0f449f9897d06e2430ca1587a10f6a0bca1b8c4cf0a12431c4b98731263e433c3da90cb1036434a179d2c921a5059e86490bf0e0201a417c8f2f017202dc05882bf099e140c27f90c7135a430c38e89b327ce4a2c1e8908f12fe48cc329842b0a86152480b811382260bcc321923f02cd0bce3ed881482cf092c0d0819f0b5a0f22089c02502c6190c1258104814f0be40d880a7017202dc05882bf099e0bcc0898aad06e23ddc8c7916522e601ac95b89ab1aa24cec49191a307a20f5c46881eb03d24694154802502ca059c38b8b8a86e30afc1b8916122be01ac70dc6ff09721b5c98e4371857e439c6a8837122de45b495b933b252e0f444be81eb285600943d8932122e90dc603482bf06e207ac1e88e1b27ad0dc603482bf004a08ec0b281671c364f5c15492bd07a20dc40f44e858cfe48221b8c33d057e439c1b892b7252e25f439787310daa1b5c3da918723123a0e8c2841123150dc619c919723261c5c1b84e1b919e483c490897d256e45f467ec6d70e5d2ab608982f305f206c405380b9016e02c415f84cf0a122ab47bb918f22ca45cc8cd806b26f24adc4d58d512676469449191a307a21c5c46881eb03d20aa4012816502ce2e2e19c8371a7ee19f432181070ea20dc499784790f3d2ab617c80a7017202dc05882bf099e439c556916f22ba1bfc95b933b252e0f444be81eb004a4c845c59174955b142415f84cf21ce2ab48b0916300d61bfc25c929712fa25cc398931f22d21ed48b3881b22d52ab66a88aac97171b4c3d8872c955b029c05c82bf099e439c51583d1155a07aa515c06905564f5c51586d5119e483c490897d256e1cc48ca87b510364662556c069016e02c415f84cf21ce00949908a2b07a20f5c87292b713564a5c4be8731263e1e843da91a9234e4b248d54a2b80d20aac9eb86d3119e464449092b682270bcc17c81b1014e02e405b80b1057e133c28184ff02264574a088881a2e61c048444113857e439c08990eb21be01a4380888122fe1b5c4d983d103d61cbc012815f12fe28ac852923300864a42440c069040622044d983d103d6057c3994881910242841e8926082270afc87390eb0226437a465c90b0b0a244c919895712fe180c2b58730822709cc0348701119645fc24386d713660f440f5802502b6057c85280431456128c486920f109e2c0c08982a8945714bc08383332339232e380806921c626cc9f383d103d6057c84848818556220436a918691031c0415593d70da6483c8c1897d0e621ed440d918a85e70be40d880a701720afc26790e705e62ab467e8881127a232c8b092ad22bd232e13986171196121c8be493da06e40c481a92b70dae4a5c4be92e2919703240348d510c2e45f401f893c9103133c15f80b9155a029c05b8509171628ac1018881206e40c4806815f11964cea440c1430192386c8b0909d00d61bfc25c92d9123a09544404e1b8c2e439267ed16f22ba185c8194b8ba31a458c30b9038955b463c8b28617207528ae5159037206201ac9bc86ff256e26ac99d9043252e40fc1e8871712fa07ac4b9931f0056410481e874b12c528ae0a18b0a8c2f01a40648143256e4cec48e83d125fa07a412a811c85e70be40d880a7017202dc873850309fe185a0b6c16d145645748b99419213d05b62439163214a40e48cd827300d200ec0a180c908562434488884f10f205b41794a2b8406427480690a713df1c0491149b38dae0aaa4c7d18122be40d4034870127ae050c0649432927b10ac486920f109e4f5c0ad88cb87a207aa42bc7b50d1215c449e87308c2f185ca088733a122438410190e88c2f2e34871943b160506c60d880770c2e1cca428d173206621448b64733a6264e5a30bc2e3036110ae01f8e1a88231f549ea437d8dc212920d8c1b128823a0a0d8d06b21be10ac30b81b10822030c09f837d02ae43946038067256e247497e87330c2e06dc7434733919604721bec37d215d10460d8861706fa0be415f90af21ca437c85190e08363185c215837d21ce01e4a1484110186030409f8031009a011c0249315215e019c399885719fa28b40d88a2b1197032480c485780ce43ac86f81ad036e40648718273155a0324831473380ce27bc86f901921de513c064833d10fe047a208c61700f250a420882f91366439a329d0c9217e4334034833d0f560aa4465920f131e25f49e787848c33215c08f461788563a145c587330c32185c329944325d93a1617e8b8a9aa31c04386918e9717439ca0780792616133435990e7284a013425747938e221d02399d0e7280a01e4985942088571e4c2158d510e660df45c58e83a69e154a5c5c0471716055c6f4c07705c602fa5c5c223288d1e4e835842b1aa21ccc1be815721ce154c93293151716434408b944d1bd23a0c3c9856b1d094e0e2388266a1a3513467e50a387aa4cea4d9c9b321c142268b6909f22e64f9c8b84e7d871a05a2215c37d1aa201e4a1493132616104439990e72836055c03c93130822011c2154d51a1ce428c8684ba585d601dc05f4b79970207045d24733a032439c1be87331cfa088c8688b8d16f2438c6a8853121ce087c8718b8d0aa64fdc8cf870f170e02cc98090910b7243c42c48e749aa3406487387331cfa2e341be822321a2) (ReplayFast.packedGroup 6 0x133c872849109fe1c8487790e305721bec36b83390e5225fc4be923310fa10ac485811f20324244063802f030e04122b6d0e70f5643ba2a4cc2f0be63b0a0e3c70f0dce1ef439e40b18a5e4a42055d4490add029e83590df0162029c055854882db1f0c94d415b8b0a1282055c1b10a1a43a487381b104e601a426792b7123e255c2ff81c7123621dc91984890a0a14342b6816d0156055c80c8617019200fc29880f110a6128411f815b0b0206822b6cb8d008e0dc400f8075215e51342b686010bfa07f40fb85810b06438484881a5078643c22b6c6890ad643d43e38ec282db439c0d884cf256e247449d85ff038e1414286816d0ada14c4297901921da16fe19981ec82db05b42df90af289a43840fe8b06838f133c282850d016a43a40f892b71246234448f89571136247449d891b24661c3403487db0c06424410e821121c242bca2683d5038d180e48f8957123648cc02185850c06158425047db83e21f6c10890af0b862e9a3edc7db0c0618042b885830b0a17043d090a9271242aa3edc689212243d402185850f8e1284399c55f175d185e84893c5203117fe28590e282db01d40b64549836202c428290e4816302c4835441188e61142058c4110162029c0d890e70e66143c86f84cf1aa2439495b929712fa17fc87590e30dae1ca43da85488bff185c87592b7124623446a890e100d217fc48c90c28c2f4adc48e92fd12461224034827300ea08641b88b8d10a21f6c1648617127917fe36b82c90e5e25fc4be92330bfe10ac03a821906e224f2399c50921d1104683590df036202c42f5850f014e3544208873321d51f6e03a83712076032408e825503ce4b640ad90a70076217a399c7330362133c87387db009a04fc5c680bb21ca007495b9321252e43b44be86528fb7439c0d884cf0e66215c02685eb0b7e439495b891d123e24ec4ab85710f62513487687db0bf916fe2df90e690af01d41b88b8d21ca122495b891b123a4bf403482732032032408e825503ce4b640ad941f21211f6e378858109651cce0d88217043a07c403485eb099e439c8729091289a42bc95b891f1136255c9df860107a20f8434490f321ea4e042a94411882243aa0e3c1c70559194e36987b10e51104605884108bff01a4907929712324adc86244118362133c873806921ca438495b82c9252e26ac9bc897d21de43cc39889730f6a43c420890f48163437c058906a87af0fbc0f540cb80da2462058c1b10a0602c487481b100f2133c87383d7019626445c690eb203210ac2988911127615b42dfc6890a93120487a417f878616c20b6d4370175032e0d88217043a43ac034827303e2121c26790e702da036c8578f3f1e764244021890b0b0a05744868913109e22544ab80cb02fd05b626790e7215e40640b6909087af06c427f90e286e3011ca0640b1816243aa0b6c043019214c42a440b182da02c20bfd3ab02fe180c2ff84550c96091c34185bf1252228a0b6c2c921c102c60d884ff00f2140c05384cf21ce02c40b6899106e2466c8bf89ef20710dc603c899106e2438c1eb90ea8a93121c0ae8585109e243425043d780d21c0436b928b055625fc4be83d12466483c21582a9202e0cf42a4903f20864e045c6885720890dc603c899100d209cc871848706e240ec0a180c9007e14c41eb890d126e12842b685ed0bee2f5a1ebc87d109e04740ad93b486e31c0436b928b27ce0aac4bf83d124664d441eb416d836213fc28181f1016a087487484cf06e2439a058c1b10a0643a487381b1099e13fc0348503014e02c40b687330fb6055c87587010ca625fc4be9233241e4f5c440842b202e0f548194881a1860f548b647db8e6605b403c80690176012487587010fb64a9c329473380f250443998bda87af10ac806416d82da26b420783d722da45ec8b985498dae4c3a1ebd3f303fa2f4a0b6c07900d209cc0b681572822220439983d713da46048d2903b26524af4064803f02b64eea1ebc70100d2220439989ed2652056c2a489b327ce0f5c855454980d209cc8c490a1206a4af4064803b277505b603480790176005c023804903ce07ac12a83d1131e26cc0b6903b02862be2058c1b100d213fc05384cf21ce02c42a490eb0e02194c4be920f21c2246485747db8e02220448c90c327ce423a2a4c0b503e2133c873821106e32d1c87190eb11964242058c06909fe133c058917b234a462438089b327ce4fcc10890aa816313fc26780b1135a103c1f085c51a9102c6385806909fe140c267821121120f5c87189b321d5029e17e90eb014e0be415f81b1099e02c483f908100da1c0448c83d5119e248415584cf0daa1b5c8459083253e13fc84393c9210902c605381b121ce02c486f411389721eac98d40b185f20dc43ed82f922da1b5c7b9870100ce02e405b80b1057e133c39782ab261e25fc4be83d122f648cc907929708560aa495b9033067a45bc8bb850311021c742a1854902251f6e380806701720afc267891907aa233c907892112fa4adc4b087db0a0626cc8be4961835607f49458653081e46242e28c008fb726cc8bf46538e5e1cc436a86d70f561ed4741918686e3019c17c82bf099e13fc284837122de45c44b092b713564cec8bd929722ee0f4438b897d12e649448bc43718e020f5451540a7814e41aa179c97d02cf4a5c95b40a785f2)))) (q (q (ReplayFast.packedGroup 6 0xeb4a2fc8ed11b5516e0b5858c81431bbc05054318a4a516a3b8c2b125b51dae3b8876b0d9d173e4a885ce81fb1d143db86272862265207bc0fd01ed51763bf882a81ef03dc017545b824a0362a2cc38b0795515e0b583b0a8ab149c2c554538de212c2a28c7f70356103aa27c2af0811513647a88b2a8971c6c15b5449a3fe20aa4a4c8ad1291511e423869ca887210ca20d2250cba50f61998820a87715dc2f040ff81fe489234bc4c90d9d0f9615283e48c13182434b5439832e0f2aa1bc77f0e8923de47288f6a86b195ca1254338ee620823a2c745105550c6496853ca84b213497648ff870a0a9447f88e50681503640c87fd070a5032a0fc46510524804130541b8fae1fd2a0cc7fd1d8550460b98244a81f189c29e4927924e26faa06c907105916562ca8642a80b195c34a53f38ffa20a29f8c38511f94f9e229864d01de05f4124495192a226fa9e9c6f705354f3e07f9236913f223444f53c980aa0a629e2c1ab0fee10329e0ccd501de311a9dfc6ed05354ef614d82990d66004c15c53bb88ce10a4241528581d2045c1309285276b222c45a44bb80c61384386809d254612ea9cdc21125b14e5e376938580960a729c0d35f0a0a0764060535f8a0a51029a8c6eb26bd4d3e8b783a1083d4cce0ff90c3117a027a5c4c15f042a013c5c45227808a45bc913929ca41701ec90553298e1a0aa298ed2b30fe94c6e0b08394a61f465c22852cf8db200dc436886b24aa483c005828d135a114c18292ce80130274004809ea59f1c0403189ad259e4f5a984c8e306854b3e1c2845b0686239447f52118ac64842965d3c125394b26376873c86fb16241be52c3802a034c1dd829ea57b04fc952435b80fa0d6a957c6ed02d923a647483aca55b21cc4c192a78e021cba949c70125154a4602781a724424ffa932c6c50fe9498647e88d7063d48fe01a84ed2101488e028829c838721ac44b920f10da09cc85f83d502ba1aac15393090385486e23f8450a423243c251518b8df2462a903c8bd051945de02a917693671b944d951ab8cf248228d4c013053d469e3ec8394a0871be402c9042a34b004c14e51a380aa1bdc1e2829ea34325342e5519d806a07fc4d8519b8df201642595199862611428cbc7530625465601c809ca3271b1435a87f4a32300cc02f93d2a31f176427d9312a31b0bb41e0829ea3170164258518980661bec0a391878f561756965809a8ba717542e9864298033004146518590e64cca8c1c205013d46062d2927482271bec089517f862a4b328bec05920c545ee02b9210927f24c449f506385be418a868c6eb21a145e62a293bca2ef0bd43769175877e0a7a8b7c3a122dd45c637284a2a2df1b8c146516d8dca4e6a382c7050066051c95251698e261cfa47dc38b0819107e47d841e980330040c1516782be15028b1c707055145860b3886aa2bf1bac28387409a87103c1ea8d42a1e31c4c27e9300a1df021415d50ed8e0e018c0a2833d01364abc15450e58e2614043a050e38102418a869c2bb0d660a7c14e83b3064a493422883f30569434627e84aea19f1c8415c50cd864a1142865c05f26d64a8c04c50c980ee0302863c2192525431625189b50e59430e021839f05194306286804b05ee4c1285fc06d07aa4f5a857c94512b542ae37b829ea1533a0c4bf50a7871611bc20650a58d660a72851c6ed0a0a42863898740a13f065c903509d839a05a2847c075042e0302845c2f7009601dc83150898dda0a72843c577259d421602286e521020e7c841c91710c20a32840c58509490bce179872ca0ff1b9494a92270949418e38a86ed2087245415c829f24360a72820c6f9053d40fe37c829ca07b509c2a9503b865e0a7281cc1f7206f24f42e18954a06b01d410b80baa063012c14c50178e02403694686d913453cee021848702ba46849d54e8780ee0b8c05d4e83a4aa0a326a8c67d0a81300644a88c09717013428580be9713169c0d24aad808a1b64396897f24aa4a5418a930294571b6439749ef9242260c4f6c70119f926ce02284a5051a16049f849ad8e020b2c15449ab90b2263e47983e69303018c16593cc82b7010c0ad4961974e2eac4aec5ed17410d6e1ad93848b4350d421545978b42165a0e1c15d03ea070a49ec06f279124de3e6929d1002257448940a7814e41aa196c32d123f1d3c2b648cb807e14c446549198d1e24144b548cb8ade24e449b9233252e2e22440c38b078d215e38f82b890a317cc5d347db87264b0a3dec6370c7a155230bc63b0c821542301d32d26d506c62d784b2814f06c430180a700ee4e3c25a85528c070b8c05345fd8ea615b60678312836306c42b690e50a0643a22b6c0a700ee06c426790e705c615b45c68f3d21ca4e3c1b8850509fe1c849c990ef03e243ac87182b907a21bec3d586d7068e1ca44bf89812466255c4859091042242bc03385fd0c02171420290f28bfb158436b897f12fa48cc44b9291093e000c2f681c48adb06c405382e30ada180c053807706e2439c0d880a700ee4e3c26790e509fe43bc87190190f5610ac29880aa8adb029c03b82e3271e15b42a985fd0361180e87285fd8a0a43aa2b6c1b1014e01dc171938f0ada17f403384cf21ca13fc87790e3215e1bec36b82112122242c2ffc9b50e5117f687381b1014e0b8c03b938f0ada02bc05a807704f6) (q (ReplayFast.packedGroup 6 0x3dbe7b982cd058e3dba7b9cf7b05863dcaa91cf3d05a23d627c0cf8105a23dca796c2d31e593df6a918f7d05863ddaa91c2cb05a23dbaa89cf8105963dea9b7cedd058a3b6a7b0c727175d3d3616982c71ef93d1e16782d31db53cb677482cd1eed3c7e0ec82288e7f1f1438a873e92cb08f411c834f027924e610880ba913b0ccc08144df8de60cd414e40a789be029c7a087938e2a2592053c0a71e860afc16095228e131c2416782c91edd1c267b982c51ef5137e05382bf1e863d641679522814f0afc31d863f014e07c410e8223042e3d843c9827b26aa24e42f19513113a4c4c26f8f2d1e9a3d5478f8f471eca01bc384489d84f624e410b8223043a08ec11e84cf015e4dbc017891509220f447968f4d1e3e01bc7a38f550b862272a89c2230c76085c31f93550bc619049af95108f27029c10b8223057e18ec31f95132a7a1b9c282879326bd544ea89953c9ec30afc039807700f23d84a9ec2bf2a76548ea918f3c9ec318ec32081c70ab1029e15f9523014e08ec11c8f2d00ea079c0f283fb07ee3cf4a9d87c51ec1548e02595389ec31d0c31d863f0a0a14342ef40a7aa7a004c02380a70e961af4024804b009a54fc31a844f0c7e3bdc79e8f471e3e3d44298954110360f342dc95231ec155067af8f6b0f5a3aa2a9fc2bf0f8a0dacaa240a7aa7a004c320863b047a08e405395410f7e0dfc1b5813d0aa945a63e286e70eed433e3e286e722d1029ea9e80130092012c02682bf0c7618d41b980a706ea12041b0869b05720afc0618f3d219e1434a9d50cf9e3e3d1c31a863f0b663d542c281f71ea22c1460d856b1831029e1b9953d0096004c15f80c3047a08e41b0813d2a7e141486784c5014d54fe11c823d027a185aa9ec2bf2a7a02eca9f9542aa8b0ae4a9d8f3c814f54ec053554386fe0dccaa0c4810c6a1ddc377881eaa7f08ec11e86c70d9200baa9ec079130e185aa9dcf41058a3d62a9cc33128fd54de95493cca31b1bdc8c65535921a0ce4a9a4c018dc60e9c6005535a41e0aa2a99c8bd251954c60278102aa5f168c3fa552da71e1552a95c6410c7608f411c813d06aa153aa94c7130e7954661a7807d271e5462a93c2c30135549638387ab09ce0b142d05523874e1624711552187ee0ad2a8fc66b04c1500e11e823900e6500aa8ecf4105963d62a8dc6d305961cb2a8cc6410c763c542a75517858a439a8c4c4ef09ee3e2278ac085219d3bf627a86d905a24622779d1f316413b967798efd0282050c7724efd9da2051477e4ef39da63bcc0a38f148e0b13743824f998a5624a239fc6e70e7d26a627089a89f0b07ec2e184ba89bf137ca8b84d509d63e6226fcf851f1a137c7c455179f36134c7d155158922153a003c531000d24e611d823d091e0134017400789a200fc2b788cb1272001c43b80f2aa270afc320863b2a23071c2a7550f8e2a1cf2a86cf8f1e4e3e0c1be94f31f593c9e7bc8f8322ee3c9a250d23310a605c425047938f26178aa84c7152a111c262c28708aa170df49a48f22aa130ba439e54df80aa537aa83c2bf0e7954160778b4aaa07181c266538d80d64e32a80c23b046e01540d052b18e964ac20bfc23b046e18d431f81a102fe067aa7ec065059a53f2a7fc2c729fb081404e536f847608f49b74f759eea01640268eda9eeb3b840258f748873199421c53738b7a0f4403081f326e553ee38a82b8a9f3175c20647398e72144aa7bc6ff25494a260db825c87bb0c1440c831f24c2235c8ff88e1105a0f741a049558cb24a22384c5c112aa1c22a7ac721010a410aa79c3c1053553c60778246a9df17d45c854ed8de21bbc2d847518ea2190aa75c65b01aa190aa74c64b2821539e912804f295d077e0ed81df005d539633188190466192c48254e38bca17a42bb861aa9c315dc30285b2a9bf0f14a5554dd8ede1da436754db8fda1fc436754d98122053aa6bc4710cf207842a054d58d7e1acc3fa54d38c9652e2a68c47103a2099aa67c67903a609a2a66c67903a61502a65c47103ba099aa64c64b2972531e915868ea98b192ca5c94c3a4561a42447c88f12e9530604a814e8c7318f431c85e288730984191c8af0d1d0c761918439063952fe8ff920308ca522c1308779297b043c2ac53e18cea4f842ac54bb8aee19d425f860525de1784978c7f703564bc2a5cc45701ca091aa5bd1c71ff2135c8ea54b58256132c2a954b38ae617bc2c754b18cba2082a57c65d0d2952b633d8834a9571bdc15054a98cba485aa53c62b0a4e1632a51c75710411e463c894a2a94b075c11654a388ee20da420c657242d19c632a867110821a6aa50c0db28bd509632a9424a8f71954a3d549f8e3e0ada0b4c57d02d152762348380a9370e0c228549991c2235aa4bc42f0905525603e82b4a9270c143ad80ef063d524632a92eca91f0c141528340a91b1dfca45c4650cd620aaa44c8ed0755521e23688430905521633b927c81b3149406c548383220932a40c55f0e8951fe379829ca8fb212c40f882124cb1bbc9328776a8f7212c41053238d7e4c8aa3cc65510964bb2a3bc8fd11ae0c6aa3ac8e7068551ce33d927ca8e3020415a545f88a60e1420b82830752517c191546f8de60a6a473c8b711cd51b629e86270d15092646f91fb049151ae14d94698dee1bcc411546786465196a2f83b0a8c70c1418f5461863e) (ReplayFast.packedGroup 6 0x3cee02993208aeb12342ba452189161482481c48b12053ce60fa92f49e6f115c7824efb8cd63bea77ac45f1de93cd602291708e7f0b9439f4f3380e24ca2798c6f729e53cbe38993509e5b13b49a4437d80860df2795c07527353ca6041918e9e4f11ac9f243358de60cd252bc3bd14ad06c637a81b09e4b016481f4f238cba207a790c2f7272d3c76285942c9e3702149894f1980b24b8278bc46d24fa4fa441a4f138cfe043476a92130e2e2052786c465240647fc7864f1188d65332786c66b1df6097c3fb81ab0bc53c26324855f0d213c1632894f09e0748dca7381069e031a5491b80cd24813bee23288289deb199c9f94ef18c9e52e2777c66b240647fc12f83d9105110f6328843c9ddb211493e4eeb8cc2192c3474ee983c24e0a773d27b04bd3b8e13093b502993b8633481b704bd3b7e09692089dbb1a3c76dd27110513b5e2f6921c9dab19fc23c88349da7074423884089da31e3c0864d0f8ac6052a56ac6ed066d2b260a58885110e480c496940f04c110f6073824684df11e413743eb80960bbca9c433580a20cd415043e987d610f41f44a71806e1b644d84a5782c2469a4d6c063135926ce9199255136506c602b81b0946f1b4ca004a0d8a0a50b24d2c0450dca12924cdc07502be08440f54965927a4c9c85f495980ee1c7c82149379dee05047874891874e0a3242ed3ef0551213e3da873090030f5415544df80e2137a3f2c0450dca4a523e6c23b047a295452b802e8e170b7c04546fd80464ae2368c40703fe4c1c46144df8e1a1b42227c6e52665101e37290c284af095c57e81751629095e0be817715e905fe45d88970389029e36b84a28117014426f400d9eb60034053863b02fe1c4c04587790c82153a0bfc7c50dce541a053c7c50dce0afc9c3408b857e071c053808b0dce4e9415f8f7f1ef23e947d782c3058e54e419881bb1f063c9c018829b1f1e53cc1cb84ed1f5a2174a8640a7857e1b9c3e2950e81171f1437382bf2a1e029c0458ed71dba4e9477387c50dce0afc31d844b089e18fc9c385e308263bbc1f085c51cc9022e0538edd057e022c0bf8f6f04630154a9c417fa74a1f1437382bf047618ec31f8239270e084c12b823102fe004c0f395290bbd08c61e880a7057e1b9c9c38eef0e1645dc76d8ee7047608dc02b82310342067c7768581072e1b8c3e687e91336269440093570b823b8a12bc63b0c7e08e492281e90106177a045c0a7274a3b9c15f8635089e18fc76a808b03763b6c11883cd1dda16d42c383a71c6508c615f86410c7643c4a8841bb80b254e2045c0a71daa4e9477387c50c6a18fc2d98ee10b0a022c0538ee70dce0afc31d844b0c7e4e1c777873d038e1c4c77588391dc6177c40d85c11de2209c759408b8116029c9d28ee71daa161402187c50dce0afc77686e1253a244c4d093871dde1f343f2408b814e4e9477382bf099e134c8678ee2801b3d6c9d280a7057e08ec11c8edf001a0a04379953906620154a79801300620a6c1cb808b2a3a3dd47748ee71daa3bb436b84eb21021614489889512ae26849d593b71dae1f3477783fb03ca07bc0f8925281173d6c00686f3057e0cc414d83971dbe53cc9d2953900b201542db80310026014414080a70c76112c31f84072a324d549c788390bc6213c118808b1e323c5c7868f1b1e2646240dd934884633cd47988f1d1e663ce479b86d7247e16143e689588117017c0458fa31f123c047918fa7231205040f9935b2a15022e04585c51f563e4c79586d7247e06ee91a93aa811708c411b8239011609d413b8a71141a28dc56a845704ae2064a3b408b83763cac0458f088377017c2db823911223c947948f211dea462437e93490b0624dc24380c9122e343c0dd885e9123022c7818f051df646249a4885d8f9a2172045c1fb00be05040648f3b1f1a3e448c493a701160262427c63b0c7e178c0188f751dce3b547688ed71da63bbc24393ab0b0a057406480670b8a2244564884e801b00347bd489d80fa2592006c0a71efa3cb4006801300fa3c44797813f028222747814f2f857e4e9476f80a71efa101c7978f2d1f4600340428f9b0b8613847bb803703f601849cf400d857e4e9476f80a71efa101c7978f2d1eee00dc7d181fb00c218ec31f93551f56178c7a3800d10d6026426784e126263e6a006c5c503f6018415f929710fa225c9b28f9b1e2a4e4c19c834f07a23c4400681c49e8f029c7be8f2d027e259478881451f3d101e11d863b0c7e08e4040840707ee48c42ef81ee9e5b0b4479e4edf814e3d3476f8f2d1f013b7e76f8f471dd13d3605382bf2a723d3415f801326dd4e9605382bf2a26548c3798331274a3d34a8c952c9e9b3d347748edd05923b7aa96c6412a460afca9c80130c7654b2a91d513014e0afc320863b1ede5464a9e8edf1e8e548c774553d857e029ca898f6f2a32190431d953d2a463e02a9ec2bf014e544c7b795190c8218ec79695238e7e14042a84f6f9ede3b6c76e82c11dbd544e05382bf0c8218eca9e95130dce548aa9ec2bf0c6a1bcca9e489d846e08f444e4f799efe0b0c7bc553d866253cc240881ea74b1f149d29168aa474394a88536fa71e18ec32095190aa93df67be936f1dd1544ea918ed890bb21749db4f119e320b447884f2f9e6a0b447974f7b814e3b627b9cf4305a63d627a6cf4d2a25))) (q (ReplayFast.packedGroup 6 0x1e5487755898f32536a44ec7f10eea20721a2c375068a56bc41d847f2b1222746905511a86e1e7a44ececd071620ec09f846529d60a8c70581172586227445a845111ca5442866d0cd268d56be1a293bb1cd5565638a9594868b0d1469055ada89644421a2cd791d9a0dd41a254eb8cd611941c5840b2b461fdc0d594eaaaeb1c44aba8810868b11747648e0b054a0d12ad5ccb30efe31caad4c0e70485569e09b9314a6a313042a9476b8ed64d4436754a788ca19aca53948aab4b13547f855a387161022195c32b08a156862a0807b241106660cc81010499567e05d95992b3b0124126559b847209ac1335599808e02eaacbc62f0c661562acad0cd0e793e8e7d1813caaff4a6c39e871110714e1e14a9386aadf12fc33a854ea65319d499453f380e604f400a89868ad312047b58568a4db02441528fc08ad312041ba9105234e43d416282c3229e3f543a1850b0a0a44f4891912f0dca01142b48e09054a39a2866c2950dd20f227b9cf731db107761c581dd2add3ede38f807d0571077611c838b03a20774aa7926d219a3f425f8c35b04dd0f661ec8bf11bc2024420d8fc287b355fc1ec939b022e348c5e6877f083644421eccfb707b24fcaac9c9b91de90f661ec907aab235644735558b80e6562c05d5591827e419469090f7054a2fc404881b51f8642c403a92472a9d563e39e929b0e2220caac6c073017e562e00a813cab07120c41d95832b1355fc6f05583827e560c5f88cdf0122106c0da90b11f864be697c80750175560eac1845b21ee106c6148bcd240230b2ac3c3e121ed561616190e0ab070a94abf55818cd2119477a81c1294d55fe7348cf51cda55f62309200aaf74334abcd579059a0b1c86f55799f820b047df5577aaee0b241638fccaaef43f41698fc0aaeb1adc39e506791e2228a832c41b18553ede7db906505a6419aaa7c0752a9e02eaab9c38b03a255bc76941c98cfa15040e49208aae30b3c86f556f881a1c7c15c807d04cd55b6743954f8526553a44ec89d1e1d418603e808120c155ae3bc8836aad31fdc4165567801a1142ab2c46d09050d1608b92c30efe0d1445a43079e8641bc228807b060d558ea25949f1065558603b8914aabf11ac24152018efe4b0c900948aa89f0774a27555d8cce3df290ec5ef2439556e0da83e6aab306ac2a050f18cb643c2aabc66b2501555604093e0aaa7467c2f05551812235e2aa7c049078d55364058838aa97237445a54758efe51d2aa4ccd32586362aaa3ce0b258634826ddc7f71df506166d98dbb1b56039c0c25545888e0e34aa1c13724113e963fb81ab1f491d9e9a692c28ec7155c351c7670d461d8aa85d50b1d6d550633a8f1a8c8319043aa553f832e0f3aa9ec8a31de1410e82183c68393072409b552d8ac63a72994d3290bc12b262b1864d159154a629187950ea918a625f851087b7480c08b83db0c520982a91c75b1d4d547690f81a885230a441e3551b85220f3aa8bc75b1d4954567788eb6aa2737247788eb4aa230c0c19f550d866e206c1e754118f1e5042a85c64f048d541e65a843d1d4953fe69d8117198153f610d8540a9e70c3422854f1897e154a0c2c55d092e14ea0c0c55327260d72001c18500060602a75cefb294f480412f53c59df64f1412f545d85020f3aa1bc30b08a10f6e11a920311c20f6c47e52c38cd64b0aa09c1cf282550b6182831a868b23941a2539ba7363822a0fcc45022e31ca742c479021e3a12452c8a511694b7e43388de826f04dc96f54118cf620da9e5c46104c104e609c93caa803182c11650e3822e118487153f3a0de525487b53ef91ba22a29f4cc73087a37d29f2d2d100264b329dbc08105714eae33f9212a74f17bc75b53a58316066401753a1879e3c942db539b822e347a9cbc30308a1308661081c117994dbe22683c8a6cb300c73081b719e91f861c787e0a6b70f241e58adb80aa0a7256ccad915b61b3a9a8c5230ea94d261c6802e87b70cfc1ed825aa667022c1e650ef901243ba994c63d0a9d4c9e89990e7058a43e2990d06d20d60b1483a531380a24222983d2370d2a013c96652f5a0d641d416882c51f72462483652e1871e1142961c11704c14ae60e0825a9d2b328c21e8e94a527382c08b8d20a5131adc3598814a50b0e3c1e6527b931222fa939c4932a29494e6b0843d18a148d66bc9231812230aa908c0bb0a2546d6a8b91b4a34f0ecc866518f80a612ca8c4c077056945c60698312a2db0ecc22850f1833a094a877c8050d9d3c0632d8f00a1c719a413050d3911a10f2861c343021e4822840c47108a140ee028903aa0ff0704334825ea087113419b503f863e14f448488de8f1b1e243c686ce9f5f237418f4fad821e3eae33a85549f4f03a4a6c4fa5897e17920e1c06d03853e8e11e92c29f3f11849424f9b88c650da2b4c5692421232e26888ca85b70b6c8694f93903249ca789cf111e252596386896492b30b744ac4f918e02546a7c7c23729d5188631094a69f1b018ca7f4f8989c253f27c1c72121dd3e0603593a08227136c08942df85be438a2d0c4e70b41386e26a8e1a9eff1bd42554f7d88c6517276bc6611dad28de37d8a3691231b8c4484f7b8cd24a227bcc66b283d3dde22a9410801300cc0044f7585924a4a4c0c4f713013dbe01e916c9e9b011483f4f47808642021ebc16507ad) (q (ReplayFast.packedGroup 6 0x16e42da860527e9061697a81850cba08dc23594af29ce48840c593e58cfa487caa152f5a5ea077442488431c16372c1828fe127ca3482564c75b15914b4e3f992d2ab671bcc1e455b1916656b6450820a959303a456454b381d2343a34bc7e302d652ca2aac5550aa6148c34b52238dee488c1e35585aa8e3b329e2c66b08ca480c8ff93c48def0f1c37b83caaaef1fdc2f4554588e2102aa27c67d2a894eb6238944ea1030e2c84052f5830a08dc32e8f2325ea11b491093ad2ad94bd6aaf8d2103ba382c97a955f1b963f8418293e5822e3b34aa888e725854bd60c2955f1c1607742418d2108ce52c4791813f022e0dec3e294af244a537c9f292f51af151d608b94752585552645b8444aa470f24379935aaa1b22cc45082068bf317e424b858b0c5614daa2ec2a519e94ed648f8450a1874ed40a443d391ca430a0c2ccb504660f4c0c28e0b2a92210ca86845701ca0c14a2e958507060e2c97f88fd1032188c76594b911522374a919462aa93382c1e98955103a1d5c539950c9ddb4e5cac24a75821240a20c2c3d31092255440e881f0eae18bcabb8a73030a1efc7764a7388ae03941828e95071f4fbc18f4185aaee0f4c424881f0c8a18cc317881d0ede1da43ab895503ba373423181851162557caa4418583ba36cc5398a75111a24b4ad4818502d60f2c1c786cf0f1a13042a7557787a6212440f862f12aa07746c58e951146480cad695771c1a1e3c77655ad9092557aabbc3d31092207c40e81dd15162a24319862f0ede337c335846504c2043cabb837b26b555de1c79576ab2b0a8c205551b832a546a0f2c07b03c9517622b88a311ae0904a2e8318ab0b115c1e483cb050205acac2559188da542aac4c30506315616a8c8240a8bb05aca2e551580e602ea7d1c46d108a525a1e9d48707a632d25ecc84909050f4e1e987f31f460774705956b1b962f64a8a830511462384aa855838a5e3cd2aa8cecd1d92401e231877f06852f660728457060a401c74a837b11c222a444588dd02920c64aa88c2d17b2118c161833eaaf711ac904556b88d64692819cf150aa53e8e0ee87f3206611ac24194871092372c70591a522024bfc7d18cb4a5ff116c2318e6ca20319f49094fa381ca115c1828fa31d921dfc1a1910111c5469608792fea067521c1e9500791463a521edc4612406238413083430cbe55aa1e9d50d1c161fc43f687f303ba3f841e98d21196a045c182845701ca0f6c7d1cecb1d72193c77889af114622a447088dd06861e9c18f43dba58622c4446951487a73f84182813f109204241e9837b07b632dc622941f1932314496180e9116a222c4728149067e0b1c1619007206646947d143db9fc20c1422b80e51d2a228c454920311c2222c46e831f06321d5c410862f0c6618d491083db147e3304abd833f05860522abdc10f2aef1e342aa43db822e4b0c19f8149058635ea1e9ccb508ce04fc0848fe1060a08cc22b80e5203a4a4c74a88a311c20cfc1ed8d2319ea20641e988fc87b7480c1ed92c31cd93a5622b8ef11d2955b642190cd28e55046236941090ab215404e554f87b6228aa8cd3ef063154360ee8dca9fc311842318d229fbf32dc0728dcc9faf3f7c7eb82cf1fc1542e4229410a99b22a4a5ec8dd063950de451846324064b0a9c3d5771f8643dc165910ca58b19fc90f526d878652ba8fcc92d111614f40a5851b29794406446950a9dcf15cc3348ee681fb158c231877f01f943363ca9588a1270b0c80d5065a3ea053a44fc89f041d2a8e3278aa2a0934b4400992c4839f073c98a4f17897e1782607c65d244a0ccc4114aa382ea09124f9c2c521ed15a60ea877087b33b54086867f0e2e54720eec36f06c235e40ee842108f60dd4240889d07b2525415a950f0102099c2b4833125264bd22b4c1dd08420f64a4a8481289648eca6643d983ba120444e837508f61084217813f0ad20f645518757065200342289221071e0edc40f862f1e2e006c01189f295470774217842108f60dd4240856907b2303c44e813f103a20843f683b70c5e18d4a1b883524421c5c36786fd003627ce5458aa313e602ec9364c0f83ba1204a3943d9913a382c73582a507b24a6c87e8ec90f6a43e21eccf4112aa47e4880904906520ccc228901b07b20ed48498c0f0efe3a9c0738cb6a093255440e90ff07861e948498c0f18510d161d9832a83bb0d84a4381dc860f006c01681a083bb35e41a2813f06ea0c1c11c846b20924194866838b03ba1144abd90f7064a56147e150cd888e382c7e18091185a300c61482a50efe56b487b50659aa2553c03a844d2b3202ec14980492a194126aaf83069dcb3adc0ba8cb4981f32cc0ba8eb4888f419473543d9985a300c6148c0f177e1dfc15280e720910c1e1ba8345027e111c41d847f07b20e2c183956d219a3f44192832f08a254647724307871604fc20595a32a9e4e1c7a183071f864cbc0a0901ca70f55e49c3957687b3560c15182b72896527ca4a82b523121c5404083d8888f111c24151f9846e197479194b10eda0ccc8fc83bd04a5111e1a28375088e119cac8923b289652548c495951fa20cc4a66d59710413b4e38d879e868b04fc1a2846b290e0dd46bc94cd1cd60e2c0ee8ed2a99b533470582a51d920f444098ecd1d821dfc3fe9103289645521a2d487068956be33d8837106a) (ReplayFast.packedGroup 6 0x188e072888d2056188ca5c43599da234bc1bd8ed118c206046ca845506b236cc21e88a9111656ec6e485631d0a052a768c35910863b4470581812b76488c18284532b763eba911cc811c7a37648868e2508ae4696a3193ef1e093ebe76495071d4a22a43ad8fae86b3372c1ac8cb4a0ff1f54a6a881086b3115c119813f06b2212408492d508d608e40c0837b1a7635ec9298ef9060a118c45188a911fa23741c1831f0cfa11443ab920922e2208440e86c50d6a0e6e32c87f486b332d4235818101ca0d6469f8d3b1af635dc182881908c61dfc81588e320fd0d661ac839b22234bfc6f0845f1c190e6e1cd83d2a0ff46941a143d3830238fa1cdce0b01ca11ac8d28ecd060a206481588e32aa10d661ac8e0b08c63b321ccc75b1be90d66235818120fe20eca6b83591c7a39046ec8e350efe0c14aae89bd0cfa0f4a1acce0b084e11ac766830501ca115c1198181027e206481589b906b252e430e8f7d1d910d6645188a911fa23741c1839906324eb480e839b2b3607441ac510d8eb6389283fc46b2083109c241502b88ae08cc446922910b209041cd8318a04356b44534eef860a37821acd01d212a013c9fc40d386b2034a1ccc44307320c62776c8451da13b96376829e9113234c4444eb983b23a5633a93189ad338fc20e8c2a9aa31154327817d048930b622e907e9807223412249f380b2410247cc8a711da0ea23a2c1c10cd20f9ca26825e881723b4459429194ae11420eec0512155061601380190209060609f81dd030a06041c5846f052208dc32e8744869327cc8864291830210840c28365030a060423784831076521c1a4813f03ba0e2c1488c032b763bdc09d8ae324424d2c228924d0696102cad194eb205623e4af183cb0792196402a928691f3206ca6d90290e221e8c8134349830a0d940c0813f03ba06141c5846f052207c41e88339072e56ecae68ef708a249341a583492b46406c81590032ba601a43838fb3055a0b1c47c4291985a040c148823d244530b6028804f078d300e1b58184979b465c2414181830a04ec0c04a759cd61e5e76684758ffa3b021dad34d1e6d060653a81810f2e2f3424081dd030a0dac912846912aa207c40e8ec90c6a56ec23a8c2d076a300a616d34b08a245a41a590270f5240aa601cee520152f360c0879714ea1fcc1e1922503ba3b94add900a8f2f0604912818514ea07741b295cf2b9506060c2846903ba04fc0c08d51046e1974a5783b50e8b114425ec30d1e050966421923c830307743cb818508d20d941b58a752b9e354432e95e310461d5ca57818b097a3d0c91084831076521c09f945d03da3f0c5e68c032b8a11748378a75030a077409f81ed27523f0c9238145216206d412c8c2d03021de43a24797830a11a453a83652b9e3d0c910848306d6206c764910f0f2e52bc1de8451069635a23cbca752b9e3b243f687971ad344443d3910894eb07740c28469292e21241b2883b085e521c81094a9027e5734add8cb51b963a54aee8d6914e93a5675c842f03ba52a4add818508d2525c42483652b9a32d46e590211dee3bb41c6883b290e1d5c74a8197079e3c94a9c804b0b6e004c112860703dd3a566e58cb52b763a544548ecd11163bbcaed95c91d493ae60c28469292e206c3f981dd10920d9441d842f290e4084a5495cd2b7632d46e590291ad335a475c95171ddd35a66b48d7aa04304fca5490208f2f077409f8fdf030a1fc43cb5223a9e6488aaf2c6f10a292f365e68091198153ae68f94eb1d95578ea918822abc34a1c37b55d78036536ca98c3cb00aa0f22911d531244551765718138a75300740098106a09b11a43178635275249f27efc0290036040a148c291020608f42284eef9cd2347ca2e845f1dde228a75cccb71b9a3ae477888a911ba3f7c76595d71d4e1d6c82682cd0639577e335846504bd57763f9953d8cb2208a6b4cd4b198235a422f8eef2a79576e65a8e951152237418e82cd1af157662328eee9bd3011c6f4551f88ca547aaebcdcd1d963ae47538cb71de247d4ae44ee59dca30aaaeac7350982144aaded5d5267d11d609f81092b7656f209ac475026957561aa810c826b567c09a807504cd574e10895d18dee012c1e355cf888e35e2ae6c13f0212572eadd901c830311340c055c98ac6571e074814eab8b30a40488d76ab871bb437483ceaaa719d4aa94d17837206d468b55c18d8a1af440a55bf861a0362adcc523210d544ea2683e28def0f1c37b829c8f2f1e5c3cd86cea9ff1de4a4543df88be19ac77d83df04bd12f60278051079d0a46226830d0206013c1484185830a108425e545daa2632ca7e0cfcd1f820b147df526d8a4a3c0a810c1dd021135460ee926c897b06142408185085a10bc0ee8955232e382c93684bd2b7256fc0728a730eae20741e1900b185605d40488d68897b49b423d95bb082a382c09f8fb301864624267901b28ba30ac6a881ab00ea40d400b8049009601340f5900b2032407c2de86790dca482408784bf02924084444870d00e212f4450891b041a48cc7a3545da312406c09f93f32006045ca2e94fea4db04fc0845197a4da3c8a069c0d3232d56fe5df809118a156f6240902eab774b546e555b997ce02446974c03980602446a555b78cba08dca5883d90e960432adac75710394b5607292d4aa872234a5c52f58aee))))) (q (q (q (ReplayFast.packedGroup 6 0x9321acc3ff2499037606e846d06b208dc910867b106a49f43ca8799246b08dc91a4d699ad235e2947c19304a549ae32e92212a3930866109364a46b1974a8e48f588ba23d2918c46d11111b4601c86d0884f109c216839497e344345f886ce9ddf100422841e59382079268bceef1b41308668b8c20a09300941c8930e9bfb11e411b8dfc9e2f04040c7824c9bfb4884adb440188024c5a56eced52abe11e433f854107f64cfc0868237262e1144069836f265e4d9c12645efa1560a7c379881c87eb012c05d435995ba0fd4192832f283e0d8406e846d06b20afc0c08dfd086a52b406e82bf08da060482492310bde11443ee8395002e0a7c35980dd0cf606043ee8395102a05942be92350c163c5a91ac01f002e0afc09f80bf289a48d2918c46d027e270496184511dee500c7a881471db14126236823926ee3c4a6fecadd07ea0c94a0f80dd08da10a46fe845107e252b26fecadd283e0d841ac813f047248c476c93f30bdf4a4c78743f5a83e2b741b080dd08da0d6415f818127f20fd4ab184350cf620d49358dfd027e270482492c3264e17bc3ab83292acd49ae236883524fa1c5c11c85411e223c4c93590938fba3eee947881c9383009400f813c8bdf04fc19b92ab1f82051c849901887eb037423694ad01ba19ec06e8add08da507c1ac82bf06c227041fc83f51bfa563c37586e908524a0c91885ef246a18cc9af85508bdf0d640c0813f246248d49798fbb03464a4c2f75235a5263ee27ddd2f326be467c2d84dfda5264c821fad41f15ba0d841ac82bf07f210a406e9283138211b409f93f30cf649f42a3854d246a563c9ba86e90c2a3eec76c83f50b2e37f27ddd23106b137f60c08fb31f7637f291ac2bf246a3f024e0c0dd08da0afc0c08ed5021a19fc4e0933f0a820fec2a6843529fa085c9ba8fc10a2e513604a8e88a0e70b04873505f882e39aa5f8c6fd005204f24e0c9c117e117be835907320f2417c1d385eea83f559406e53758e864dd4ac753f988da563c37486e710392b7606e813f06b20afc56e531782ca4b0a2f7ce2f17fa17bc71a52c38fba0e523a2c45d0e892b7691e838095171dfc69d4a3f846608d462248d59af2372c14188d491df05aca5048d588a6519a469c67d2ab1222621684828e4b075c039822c81bb3b340c080dd1c7d18e60d583d38fee043c3bc83ab8c723eaa06ecec90756510406e43ab81ba0d8465a8ea51c161154073843d08c6228c45492031116551cab58d0e85af118c96142d582e62a2a156c679262d038e6bb82831b9103761e980dd1b9628fc0c08d790506038c0748ea4852352742414135a7a651bc40e40e3a05e4b9c87a40dd83024fe471f94b10eae060451f8f2327a61f8c32e8d79046e3b246e584530506507c23480dd1cd60e1420b83ab11de237418e831b01b60c0c148825281bb0f449dd83390506114c5708add030204fc6158d69246a222409a80db01c60374690825308ca19ac0b583b111a623bc0d981ad11aa216c16a82d7119e1c94156541f947e04fc1c04fbf81b6489209ac1351f7d504622f866b036a234ea86825e9113222418e88db11be234c43382d70f6a5362444c7af0f660b5c44494d8a7f3060471f83591d9232d4add8dcb08aa0a0ca838ea511521d6ca5e53f18fc656d29f4d01d25ce43829dac77f275b0c1447f539b8d8a1dda51fc2bf147d4e5e33a8f0ca697196c84341cf826e073c0174e3d8aba053a47ac8b311ea38f298cc45d08ca39b296ac30508a6216271ec3850832556a51fd2d506de0d948208ecd1c7a382c51f8d20a613421c2918776947f28fc1828dca9fc310641d64e3d830238f47348385103206046e48e09273638f468f8453060a3f84a8f82352a914bfea5794e703494b561ac9287a9623c8c11b846b2abe4894a57842714ae496e1b2836f276941062339040a4a722c445a885911ca0e0caca833ea48f1bd43fa5223822e3c3a886c027004204f2815c76d0eea43ba1ecc479047248841ec882087cf10641f343d98eda0f627d7c45b27e13c1622d8385115520e633d86cf21de1e6441c47df8fbe15f41ca4ed182d60ea2742ce9d01ce32aa6fecc8101ce389223ac4751cd532de01280170209328e3ec839a959322346a84a8b82ee328a1acc3591af129ce9cb88fc86b30dbc1ac4901872210323b3c80b24b5082e0db820a845702e41154623a91224021edc7d510210d661ac83651af10d661ac8dca873311ccaa6435987320d641bd8c5086b30e64424835908ae0f6c9f488a328223a121edc457030250447f083db19d6389472087671e090f6e1828fe10c4622c41ed92c306f635ea1edc37b19810e661ac8399188a31cca0f8cb3060a28fc65b884308da0f6c44294b319310e66072845706b206041cc8ceb1c7a376408b8305147e3904421846d07b6443446b9462947f1184a3a4399947e38241ac80e508ae29cc421846d151610fc1cc831f11be47ec9f44a8b95162a2466f867b106e20d43cc8795035219646fa8dfd25262b22539ca3f06b2337c706929314e53a169018cdf1c1a1194ac24a7388ca19ac22b8261116222349f44a3f86b23b44421846d0cf620dc41a87790f321e545398e8508c228ec51f8d1f035219144d785631a0d29ce08b939b147628fc0d486591a0e1d6c5394ed1860a0d647f0862311625612742c3052612) (ReplayFast.packedGroup 6 0x57ae1e89560a1ef438487b82c31f8549c6332883d0d2249c477d4e779cee2e3c2ad8b989cef159c2b08e769db7198c76d4b878aca15ac5c355e98486579e915868cabb706d422e8322aba7212c40f55cfa69a097aae6cf77269a3b82a1cc38b084a50e2ae5c7b72b9321944b7447788ee20caae2c28321cd56fe4219282920f206418289071ef956ee22a8244ab6f01f4a7d55b588c63b72ad6c2b7056a1acc8d455a985320a6c00986b31229546e32895a894e30b445384f89806e3e2295cc45d257137a60ab8de8886310c4a8d489180822242ad5c6e92a1153a622a94e8826704ccadf55a3806e439a967c2cb259d231e03888c68943121c250547d8caa51f2a5fc66b297d503622f940c936f121c4db55958cc634a2a24c66328921a3aaa4c5d92a9156167f684e71ff555ae5f485f31b89559e22b8246aabb198c3328cc6a82b09eca0a438d83120e32626c64b0c923132aadc6630cca198468e5559822e345aaa8c6630cca2ce2aa6c08125b14f2e08b93ca8f831f042a946378cea17822acc6370ab1552604184ccaa8f30cca8bc5fb1d21359e2928faa95f32d042fb8af89aa719243238d5e8be317c46a985ed1aa917c62fa85f11acd1dae367830b0ed5543635984ccaa0f115c1224edb9db61a42a24d44912d153ae2778d5aa99b009400b8106a97b14d481154b38cba208aa50c5610ace323a9c2d3851721527632586491631526e378805aa10308e4840549993ae156c4e8548991fe4eb2a3acb9d0ab62e4aa33c0651c350e362be838ca8cb19243238b94a8bb1ba437683c8a8af4894a7392cca89b192c32486471929511676385ed1d793b763318edca83f068437b540b83560c8aa01c46106454fce5ad8b0f1e6e2cc29dac0e7186d0976332886904b94eb65c8855b17354e162fd8b0aa6cf17c4a225349871611cc204509d8de64e121c6c38d21390d261a490e0a4d7425c8739119210a4422428c015002604f22cfc851161516562cf8594a34b32bc6168c8aa31f223479b51738de2463a7dccfb922e6469481151af83820c8a8d2c1411f9145ce0a181451f65459603c804b017d4576457825e9f7341c480181471f710c8e332832304bd3f967ec8fdb81d2039461f4fd9966203bc5874411871610427ebcfdb1fca3f6416282d11fad3f967ed82d305923f5a7eccfd9059645727edcfdb1fca0b041668fd69fcb46bc1618fe49fb745cc8b282c71fb544465ed85fb1ab542462ed8540a0bf2ea461285ed183941260db90b69fbb06240ca81389d0317dc2fd8e8083a7074c30585e09d9748849a484509d2b53bc5d04e698ac22cda72dcbd10bee344a704cd1b0bda344a68fc691115e098268bc461087130a638388cc87cb116c1f245598c7a15625d4c5f30bee3ac251fc4971fd923fe2b388ef8ac239e246cc6610b95235e36586b90fe92356a3188d91ef9102e077875b299a3cda096c12d267d0f76077875b2349038e71f80e30cf649f43ca879908da20d41ee823724d50f769b2837301c648f470580e308da4d9c91e867b24fa1e543cc936507ba20d43bc8edf1af2417c51f9563001a04d4910951d0cb223542308dcb0506114c182840b08a6322472a8e5b27ce05f461448d5947e31146698cf508aa0a0c182845b08170a947b888fe87e310d424143dd81c648f433d927d0f2a4d942368835212208dc9dd848306e60fc482484510bfa0c4c1269237002a502a071ce3f1d9a037407183731755038e46a80e308164d9c9b28edf06d24444949836907ba2ea411a88ef0efe347c20b8d171b42395414184530eb60c6c46b88e1068252c491282c70592055c7ee939d1fb5347e68f891f1b95028679180a1296135a6377877691df37846c58df50eb652bc47792249a3f345c6d08e550506114c3ad831b11b623b479194af0fc6515a5d4ccd319be33d4683828308a63184182875b27e50f766608d4b1a5e358469d82350cd6114c3ad877f1f7e0f7248fc45f08a620649da48d591aa0dcc9b248d588164d9c9dd8d691e4652c4a5792250fc61d5c0b580db11a9038e40c840b26ce03745d48edf1a3e0da411a84651c12247c734838506e6038c6e48453060a51dc3ab94b0923f03745d483691c1208dc233837301c637242298305296248943ab891f293651da205c40b1c7d31863bf948e88173b349b393651dbe500c1b98369222228fc40c8d79081632246308c732b56114c9d6440ba6ca0da4705936726ca3b7ca01837306d2102c6bc8a3f1b961dfc22a881922220c1447f8e6a985322a445388dd11da0c6c9f883b08817444451f8ecb196635dc68f8dc91c1239a440c84550cd60c1420b838508164b5447e8c29116223cc4518c2d04be0f946a88ebf03561fdc74a8eb4a80738fc848d3bb21214fcea4c831aa12342449b38d68801b18d4a51800ca643196493f881ea1234eec65a8c2b26ce4d941b9813508aa0da40b993211b960a0c84881a31c1619641828821103e1d5c3f1946506354c869b38d7888170e140b9840b26420b0ca08537582fa23e46a8440b870a11540b9955708160ea2990c465036a4c828ded29b0e1e46f29b3c37926c93b7e33e846b1dbd4d9606e8baaa643544caab43e18efe19ac11a838508be206496a8305137222c4471882d04be0f841a043f987f2512c4185317870a4b52987c1d50562103a949d2e72792)) (q (ReplayFast.packedGroup 6 0x299623582391076037c363802d0d9600a41ba836b09060c4c3df867d08a220742a083b707de0e5250ec0df109244f446b8ac10ac2279a4e4d4990ac2159c55548d786fe037a3ced63929d1165607384d98bee471224ac42f2abd037e2ca89c915c658b406f44858a6214bc814430786f21cf206fc595092a287406f8307103e235c236948706d20de41db9671001a2992183c79d060e1b1c35c8776860f18d42ca80df143a1254236948706d22074b3883b711ad037e3ce86c70d72037c3bb947a81bf165450e846d295a13642ca9009143a1e7424a91ab08da037c241802d0d9610a4219842f0702235c1ca904d103d037e7ef86c70d72008c18386152cd216f42ed948726aa1ddc2488485213244ac81490b921fe2b0453f803b01be01bc0ae827327c64ad28d5c79d158229fc3ad8aec943b210c2ca44958b2a210c8d590090f3a136424a8239001a4d845718a6506f20d945498a7f13ce287452581172cc546ae33d8594a01358fc2ca479d8b2a58fc3ce50059e46169ca57479d86e61e724e4c6710b291e762ca879d235639da3cec9e70b2a1e74549859509b21e7450e867b0d96210c80282391e26125430d836f0d821ae424880230036123c4e450058052006c0828ae30d821ae40168023027a0dbca0a873d14ca2b0452580e70cca118408b90091dc60b2c80254bda23252f489a55cbab961a4aa61c43f086e0c7a908c83d08ca5122869c5650ab62af24e4c73d2421165636386c10b2a0da43cf45978d8e1ae407f94af0eee208cb3585a88b2b1b04363879f0b2a18bc3378ae30b2e00a44e483611e05165e36386b910760d843bb88208b2b1b04363879f0922124c1aa8550892b124c24784950b2e1654b224a23a9863cda1eec45707b927f6452826093932acc014801b020a1b1c360879f02761de44e48a23158e58bc4f449c9acb2198c7c98691086e11944b589c913fa434c5194ab3ac6a277c2b08abc89b3136436086b90922123c55985110a1e597e17e873cac6b157cb1a56278c96597aad2d5a50922123c88c9627224959c6363802908a20dcc189521f8c8a596411b921ea543579c6a84e778cf61244011849300524a842a74b879cee157c5c351d58922123c8ea94b709aa59be2718feaa3ab124424791c11fe24752986c491091e449485a91092266446489d909702ba07d4986566d926225bab35d217049e235ab34c4cf0c361362b33d18f12d55996074902ea58b08e496256638c9626bab30c2c321cd597e346922b29d122be457868cacbb1184ae6565b8842120ab14c491092619ecb1456598c9619245055657a4064f2ab2ac84929621dcc32e802906fe3c0ab28c65d2ca252c2b29c773103959463b98f02ac9f35444a4858eac7f19ecb1f564d9086038ab25c6592c932124a19564790922552b22c6590b713f3626b8fcc83a719e40e95643816a08bab20c6590b6558fe11b865d243d47368e6853520b10f2e1c58421079558f61c5842108ce1022b1dcf372c7348ac3494a07940e2aac0778a6aac6f2aac2af8aaeac6b15ac4eb563188c65122abccfd50586441287bd57921ed57a62369496a3a7158434851c582ea57a217bc2f7053d46ae32a8493092a08e4b1a4fe988d646aa26ccfe909b2124426984e522491366248848f1fd2446426c91169fd33fa424791d32c620bf48e256358ce6190ab19c62f0d2958c62489126a3a7124489384cf0d821ae43a0848f238b474c8e284d523bd474e26d84d1239d3fa67f48491091e474c7f68ff309a23fda8e9c491091e474c26e84e92385474e248848f238a135c8e952738cde49cab13c4d522655696248848f2b4a445c26d911cab4b134427391289fd3589c248848f1fd13fc627795a49fd33fc47f484d91fd53fc627284d31fe1589e2769626ac5f039c811511f8a66447ab16c49109262b042af867b2c522bb2b15c1d9132d58a63c7854eac4f124424784f309c24702253c589094d0fce21584e70bfd0fb61f983ecac4b1acc35e8776ac4701dc9d8562180be051427a809aac370184b0d535585c24d52b0fc7b11ab1587636c872cac3700dc0fc82cd013958663f99438abfb1b74afe50b3ac3233122e1d0b7216a1a2485e45c18b8242cc2e2912c8b83170c2e090baa533057494c56198e4e3492b0bd22b0d15243e268890f2b0558566bc8ec90e4e3a22b09c0450949574e32a95d2ac231584754528b8446030236dc6db246625fc329493980ea24e24dad29d136a4a2ab07c06b0286232ab06c06b27a157f601f95fc800325fc4be9233252e00020fec1fd206d582e1e885bd133548b6916868cac13019401a81ff013945d602a91749a6b35746ac877f1a691d863a487a30ec153e69c994f91e35581e03081f92329581601c80b0a6a71b5c2779352835f06bc42953cda2c24f32a0ed41d2569580e028832f2c03054c96655ff8066051c04d55fd8a6a128a8cac4ef23291b6e36d85830a5e127a25cc6d709aa4b8a000c4d10a5e1b7425c8001094557ee37682f106620a6aafcc7a70e920c5c3b0485d8e022172afbcfc105a20b2c86f55f582ea408455155f38efe3e4aaf8c67308d61502ad8c1b525021064ad841dd878207724b2c2c112c94e4603a8049272122f645e916e8fd31aa43f4531385e24c4aa93c0372a4d57be1978f24a6270cbc98952b58e1a4ad2af6c2f70115) (q (ReplayFast.packedGroup 6 0x2bc052802ea397467c97751c98dfe1b5c26a8728894b00fc25251c58dae018c16592ad232946ee066804f0035460e276918282a301cc0a8939483531c5c410874b03513a0e020872d285e25fc0bb8e82a36b1b942c2961294db07cc53651ab8dca29b49549612a30b1d2c38c86cea2d344ec83d81451fa545760a491f5048d44ae323868ea1ff15cc33085cca1df19948ae868ca1a71c6c1a883ed056d104640a8411101d4336029917309661bd4411401b8036482a3b5c01b0ed53f7600d8fdc9d97006c76550b980364c82854c01b274940ae00d902a839f006c0e750638036504a41cc01b1071415e00d95a6a0ab006c8664555803615523c6c01b0f19072600d81c8a0a7006ca27504d803655b2825c01b2b5d04e600d8138826f006c09b5047803643ba780c01b1e01402600d92b083bf006c0ef4fdf803653727c0c01b29b53dee00d92409cef006c94840f7803603da5f8c01b25812bce00d927e8353006c0d446cf80361b3a017c01b005d2bb6274958295c71c0403186d9059a00dc57193d715da027420c90a9254d2bb636c918495c71c0436c82cd24912b5e1999600958f018c9678a529583013427f84ae8fd31b543f493d8957b05149524ab380aa418a557c08104c6100c9224aab85b253d217bc04b05ed2a4ea9b923e908f211c8029446950701bc0894a7780ee0b8c9d94a6d806e018404e4a6b82be084402489b294d31c04466435f86be0d8c05f42eb80ee0bac9d94a619ede4aa4aff4a5b85c64322529c0632a4d293e27b8d5a94970d3ca90485d867a01a442e4a4582ae4cda50ec2e7251528560ba8242941713249f04a07889a0f1a4fcc0c91f0127a6141831c93cf006c07d93fe93bf45cc923882293af005c97b49d183564f82497c945125d273e2b586928da30b34368402d92aa185200dc01b06e600b239dd4fd2abd1b1e33f8534805b00b44f340df907a57ca016c73b15822b8c06f86c7005912464b48692805b00b4248873b00362bb45258af308ca48041b08a92892339dc016c0df092200b434f92c4805b2acc39d8ac115c600b4579873b15da273c4e8877f152527464e78ac115c619f490f8f9308c62a4a4e7c361003520ce41e8832939702440a6448f88ce123a4e4c42124cd241e3318f7c9067118caf947a9a206455419e907a8f4b198c8e9473b86ea006a365c88f0d191b1e41d947300591b0621094868d7305ac1224535908649f2249c4571545123e21088fa87af11947704307aaf243d2097c3d708a1042eaa1896a816f118c483402d95da20f4579402988da20ca011c223042e179200dcac115c602dc00d802321a658da011cac115c602dc00d837f1391006e08591350d8e45a405b86c70d7200b4011801b005204bc3bb837b06fe0dacb2a9539020e02fca0a90e723aa296c5038a1c825f042c05b8491091e475c8e491e309aa04bc24891d7091e472426a86b9005a008c00d802906d20de4a0a829d236a296a097caab14d6006c014810725ba2742085c12f016e037c3ab83072b4a042a183c8490f9104be05b86c10d7227e439d410b94d62aac3ad8aae816f1ae4248801b091e124c1838513016e439c177829c816f0c1c36386b90d961ddc24980df003600a405b94b11396042c09791e723c641543d48abd14ee03bc50a412f816e1b1c35c86cb0eee124c4e5848f09220c1c289812f0f5e2bb2097c0df23ca273c3d28a76816f124424783070a261b2c24980df003600a442189d7016e471c8f289cf14ee2a0c536877f0a6a29a48298553025e041a4e7c01b00520c5c4ef9052816f275c248848f060e144c36386b90d961ddc24980df003600a44f48481139e46ec16780b7062e277c82b40b781be123c8e5801b005229b45298535016e041c82b49e993ae1e8c4e7c9d70d9629dc18b88431076123c24883070a1e17ac28986c70d721ddc2498ac115c6006c0148481139e277e0ab8106939f489482589cf059e277c05b8a6093af1b1c35c86cb0eee124c89a43078d960c1c24784910a221ae4360965e9397006c2478029296247a408591cd15ae4162183c6c70d721b2c3bb80df0922165c18385eb0d721b2c360873d1076210c00d8029020e1b1c35c86cb0eee124c5608ae3091e48941b289cb139e52f453649cf939e2b1c50586632991273e24794bc9397275c4f489cb13be273c3318a338eb63e6a183c6cb0d821ae418346cb86fe58a424986c10922008c00d86cb091e21244fc850f0a260dec05d93bb0446087c10c8811261927e636391691092037c24885978d3e2082249c49101be1a7c4fc8ab3092655bc5f896551582165a4fccab30922037c2a9810f0926153c33e867b0cbe55bc34f8bf10bd62b0457186c70d821ae42479659149e1ddc5198a4513f202d4183851293f31a3c21c896908ca480c4fc4a4590762082519ca330abe2912527c37f156527e652789f89567124406f85530926153c33e8ac115c61b1c36086b90d962aca5f8c49115822b8c06f86c70d821ae424986cb0a9e154c33e8f7b15672acc1b58bf09ef7037c2488553091e05542884ad7862e29b2560c0df24e5293e5278f7b15ad235e41d949081bf235c57180df108e235ca488ae2943b411c16290528c4315cc0ba86211251235e46b8a1c94cb212489e48d791ae037c2488023005220ec532836b027a4fdc53fc7bf1041) (ReplayFast.packedGroup 6 0x483c0b3912d09fe02fc05e82f922264a3485f8f0e958f02e48168153019a3cec8a987b100a60b1401b84f51f2225fc92a917f001502e60878f631ece02e47e9806309ea051c77e8ac681730b1438086d900e605540268f35225a136c7ac8509228a02e44c3911312ca403485d909b02be231a05cd145058a44b426d80b91e7a444c10b84810bca17048ad869d0d1235ba7acc04d017e02f417c91131e7a451494f90c7272a3d068ac90bb1e72426a79ec2c50e0225948068f0e9e6b0134162854d09fe4554526942322a53c3e84d821121753bde2a6907a9db34fd48a94c6189e644ea577c4e922752ba68908ae589a244ea56fc4db22752326386807114d6232448d93d72c164ad251bc5d922891d8637d87ab057e139ca15897f24661b5c8628f35007243cc1778fd28aaf0b4c7e94001a84e455437d9113059e43cc1f591530f46155c2848503224244b489d80012391155e16790f307d6454c267942722aa0b8c55c95ef1e4a28dc89d902d062a25fc29985570ec12ae68a2872322422ae42874ad980ee012c16d4ac38dfe0afc16282c921e6444c02583eb018a40d48a991592176160c49e9037123607dc919909b2bfa0efc816832f20612ae6267913b1572440c38082c5059243cc88983eb018a454c36d9158957301e436b82bf284e3c548aa83390f561bec1f98729205a25fc4be837124662634485878521361d2410e91532226022c552c2cf21e52a5e36b82f905de0b8c88990f3220601b48428f7521762a4684d8a6b12fd15be297958312224dc449d91690add2a3653086d1205a2a268dd909a94f701ec03f85c094cf08040fd909b237642ea531c4291025297e01c84ed2595297600b801303d5295602590c8949b14cc36f828b24f657e2400c2d3233901b60368800948f17b487f4a158c0e427a327c64f1429129e02184a694830b4cb0347618da61d8251dc4e71fe1289e3328f9e920f20f4483462f907e18ba49cc0491271272623389c885d714341754a2585ce588a50cc4db2c190bde37682f6940308e49f244a1808612824ffc5bd26cd200616488008aab19d42aa49e38cce50323b5c78d0ed5277622d8c60907311cc41c49d38032575a227c2cd089d09fe13f9052938f11cc82549378cee490441a48d79afa20f46c047cd8cee1c26236860e8d9b159c2b58d588d9315dc30291e68caf06ac8f3460f9086499c29a46098c92359213ec39103964b6a0f3c6570c110616307869c820b041423f86c3020a1aec0c282bf0e7a09ec13e827f04f2114424087091eb10616082884300421b24361827d04fe0614228836906f21e7c52f8a5514ce1dfc7af418588fe0416082827d04fe06147b58450830b041413d8279030a441487a82c108f644520c2c02108da04141b486c90d861e7c0c2915703ce1dfc1bc8a6683cf0de452a418580420da42338a8d154a0614152837914bd0616082827b2209041657481051076008413e827f107a2bbc2368451001a0de4531410591ae2b7a010c02113c5040e2b09022804351e409f801904fa09fc01381e700420dac886810306ea041450c837b1dee400c22889d308f629ec52e8a5523962892081c8492ca1008601092c508d22a44a3c81e700424b14081922501b606149058117116a222c513814a830b1b24361846908da1e7c5268a410efe20f423f9156820704fc23f89dc804300841b08365027e0064013810308d2488436186bb04f609e479e8ef713fe1cf4a9d402183ce51e409f86c90d861aec3668021151228ec4ee8ad908c220ec4218ae48043079ca3c813f0d921b0c010846d0f3e271c0f3802108b211b43e686c90d861e7c09f910d022e41dc500847f030a41f480180e7157220f456147cd952e2a3441e8a468043079c09f910d0d921b0c13d92210042210c3cf8a911e823c3c19e8f5e8043488409f81e7221a00640108185001a120c49b8ed905f21f349118a24a403039c50f51cb8ac2287a8a8c4550879452e25f91ca948f2ba45238aef24022a420f3c23903cd037e2b580de95cb48045724a278ac215ac55c49c78042009c09e827b144e29044e38a3b0ad641c487c833d226d287e90588a5822e2292508d151226e1ec48a54a01940228443bf8a1e950b085c11185e2945f120488249d3950a28bc08b89d2a6ab15cc8ea53218bee44aa986c68f2456559a862c4e72189079e2359220805709ec010802b04fe079caa281ea9f8357dc7e090fd058643aa814c0e520514bde3fe83e6a5bb11c491052cf820e489220fc39f251a080c20f52c5846e488253dc27b04f2406480d82c120392946b3090f893ff294407289fe943328640728a7a87cf0e141f3462f8ed24b1441b862f10414b1622488210c661d52937d04724dd4b0640391e2a13f1fcc84f52b181d2039c633414d829a223c34852ad88ba39ca954c01d00260412793c46b0ce65684af88f27047251ec425848326d204ba315c5390c561632952c1b70be60c8a948c7791f2517e632685f8a517554c2a981ab0ef2529a93fc88f029949ce2f9868ea4cf06a441a5249a412568478052478cc244aa920c80710061b3a90fc5f31dd5482e33293caa3d303941c794d2a3cf12fc31b51e58bda15cc34693dd0b1d478e33b8830a3af48f46f151d58c9e05f4b2751d38f321e5436751cd89d229821fbc3f72311277606e89dc814b)))) (q (q (ReplayFast.packedGroup 6 0xa2c4b8872c958322444618873134757fc89d44b184e6098c8798097229a0b145388a7b1fa61b6484d84b122b2268c44844b1812e4534162909b0082056437a85a3096213ec89d912d0172089c83d4a7ba13601040ac804d0a124a7c17c93fd04464fb40608a4514b2456483d90bb00ba40b444880c9253129c60ac8097229a28dc7e9804d05f2107a51bc097073e4532131c159012e453402c82ed04c6107c2c3c39f1fa5107e2678223018201e489d84db2259098e0ac8097229a098c1658fd30a124962131c0590df20bb414e8f65053e469ca9c9153207640b48c6915902b2025c8a6909b04c63f4c284933706ee587c89d42638daa018c01d872f055625f44c183d1241e21cc154809d0136464419c81f103e604fc83d90bb04c607920acc097229a426c7b2914502b23f4c27b8587225a107c88989b1146e43cc02c918d1556456488186d505964f0a51bc097229a161c896841f222626c48a281591fa613dc84d86d905a228dc9e19102946f025c8a681591fa60b4436c8587225a107c88989b12136451427b803527b6021417090bb271e3c540309155069e44ec8b4918693631c0437d910322aa02144c0c2e1271d107e2c3912d012e45348a281591fa613dc84d82d3130243cc571900d083e440c37d83d122aa0d4491d4981812e45348a281591fa60b4c2c3912d09ee426c7b28aab22061c044c0887313064f6498f873122b225c68a9913b0f7b1ed440d915a8b0f426c8a281591fa6025c8a684f700ca161c88982d30ec74aecb044587812e453437f909b228a05647e9820109ee00d47b2876321e601648c691590daa161c4d89039059642ec881808105b51d8e1008a7082b345140ac90f30f7a44b404b914d0dfe1d8c36c909b12e228dc8898a7b1242260c3978729058a440ca138abda2aa2a163d5913a94f7025c8a686ff009a24f485d903502aa299e89d8a1920f528de167900c92e30afc17c89708f7b45140ac90f30ec6025c8a6909b0f7a0afc17182f92206405c88947bda28a05648798097229a01343b184ff0f7a444c1678d5a8f7b01e405f81550182356c1629103284e550478d87bd150925c680691128ec7025c299914c82b3451404b914d02b214ce278913a82b314cc0ac912c8a670fac8a986f905de40ec8168533009a0a7418a8097229a44ec3d886ff0da61ca43b1897e8a6714cc89d46a1a56e440a27ac5a323150e7e27a913a82b31be4560415183d643ca04bc1510dd6056428380971fa628344b84097a13605440ac913b20f6025c1cf943f22bd13768659154873f1bac8724097828a00d402f82bf05f60bc4172911321e6440c533839f012e21b40e1925521760a3497d86a1225a089e26e8abc82b305440ac8fd3141a1bac285897082b345140a8907b2136022402f80350402089c52682bf05f60bc4889822f21e60e7c89d916909e6026451b886d225a495427e828d16021b7c76c8158949b41ec02f8089227645a4279809910de24ec51b912d1e5e1e843e385710d12456a51bc05f013221ac94b92b72196440c99c9154844f426c8a28201006a054483d805f0112089c85d8083010244b488184e122d24cf2113d09b228a080401a815120f6017c04481ab044e28dc15f82fb05ca444c88181c322d2025a51bc089228a166487988cd2206021c16184fd18c22f52466d07b00be0224042912d0b8245a4270939e8b33004c044914520f64c4c816814121a217942e08159160d054684d815100f601cc03f807d21763f4c896910303e600d42cc90f3149a451453d84e1119a4a8c95a415182a243cc51b9145149b141c92c4a379eca054487981eb225a45f4881909b1e3a3f4c01a820109c24584466d313205a018c2a2c099028e44ea0f5c05921a1054684d815126e2440a0a8c1511fa60b0c5c5912d09fa4c2c2a685bd22aa44ec38381eb02a640b45269153219e0bec8898545119a13cc51b90ba9717010489d8ac78e1a05447e982c303d6137495e459982a23f4c16180370dd6004c03d807f217644b47c291450a0e4d0499884b1213645642c081f302ba30020f5c0b9229a05447e982c303d60bec8898599099e1374279912d228a4c2c2a693410bb216f48aa909b185242ea2ccc0b9229a05447e981eb05f6444c53382c3006e018c04e886d10d649548b791590b32426c8bd84fd0a95166605c914d03d60bec88981511fa600dc03182c314ce0274435886d24aa0e7c14686df22a61f149ab854b82ce44b22a2c1511fa600dc161806314ce0274436925522de456443592970dd63d942de92b5225a13f42a585450b3212aa533c20503fe45149a0909a83d702e48a681511fa60b0c01b86eb158e2e2c27e8507225a45147c290bb1dfa426c02b81eb0b7a507425d83d103e2491433c85df0aee12ca0f5c0b9229a05447e982c3006e2e2c27e912d0a0e45147c290bb158e3bf484d815f00c63d94787886b2bfe027481681f114ce4b6496e81ea9e1f02e48a681511fa62e2c27e912d158e059a77ec0b9229a05447e982c3228a018c9e64b8b817245340a88fd305862b1c3758b3d028e4dfc8164ac78dd61374279912d21ca45120a8c07302aa0bf45c540b9817240b402980cd02a63cec8a987b1158e3f4c0398efd099e13c405f914505f24a7c86381511e82444a77ec07302a6014c16287010db21cb44bf897d24aa) (q (ReplayFast.packedGroup 6 0x4344896913b00da440c1618f850e1a42ec113907b00f62b1a036c03500d245349a0914500ae434489681b122b201b4889803705d2023485d81fb26e22334526406d8dc600dc7c483a1059a481a034c06d220601a401e8723011200d489d8517012e16948cd90f2812f01b48818069225a1bfc1688037044e41ec03e817e80db01b44398983059600f426780350362456436a92a680db00f4267808900da43cc529913b017245a2036c06d012e00d2036c2cb0e0200f4267803522262b8c879827904c606bc816832f29be456436a93d900da25f485d92972376133c0449169256e027c896820509f64512131c701007a133c01a887313064f6402041af80c6133c4d14069810a01a20bfc03500ae3d940bf82d305a2444c16d90f282ff01a489686ff04f600f426780351eca05fc8aa871b06a24e3c16c90f3006e44ec113907b035e04fc0a3902d237609ac15e92d0835f00dca7b417f80d244b4044803d0e46145c03280350b4a44ec08987050da640b48b9915280d309ec01e84cf006a3d9427d9145227601a48aa86fb0f562aac87982d1006e58744c188732c4241ec1a78f1505c2444c102961b001242ec8dd902c80d301a405ec2bf271d01a60348981222501a601e84fb228a00d47b2820515560d44879923b006e0f449a780418362456201ec03500ae45ec8ac804100d200f47e9925921e600dc8b7925512fe02f4a299153073e1cc40acc7b1227502f692c90f300d200d48bd9159008200f47e9803722de49544bf88c113420e842c085a50fd213dc8a2403d817a00d402b8077007a43cc37c918b05ba0a7c0cb80c0807b05648a280bd00d2010401a917b22b20e840bf8581007a230492a89a112fe14cc3f4403d806a45ec8ac916f007a37a4816417fa4ea00d20acd181006902f601a9181228a14cc0348723006a45ec881870122b2010436a805727b201b46ad897f130642ec92a887302b23f4c03a8211017a0bbc0ab90f3205a00f48b74159882a00d46ad9145011208141808009180e462c8168197065e3c62034c035222601a4879809785da0162034d113012e440c1708068812f444c0ac8069008200d48bd91590daa3d8c7b3870105f23f4c01b8063012e451495382ab12fe25f44c19255241e21cc005828d055202741ce83a508b60c140fd89aa812f01a417c8159006a015c2d29453012e454a0acc06905f2161a034c0691fa60e7c0208d5a812f3f4c0318701006e010401a917b22b21b5489d80b90f6245a42ea406984e2010401a8057144a423c9d8821d220642ec02e807300f2030c83d912d0912055c89d902d09b62864064803d17aa246c0d7933a808300d415f80412226016487982d1058a3f4c512910280b31be48ba4041857e00d402b82d3059e0b247e990f32206295437c918b032e0a7a01ac097229a056401a911300d2010415f82d3059e0b247e990f32206013494f8a550df2462c14e829f00ee0d7ca1c918880830104896806900b242ec037817f006a444c04b914d2136098c8ac88011e723f4c881942722aa044c89d426380d2010489680352226056404b914d21364a7c2d18fd32316138cb04953321e501a6020912d006a444c0ac8097229a426c26785091fa60b4c032876280b300d48898097229a05fc0348aa500b105fe0ac8097229a1b6436a90f309ea456202cc041225a00d48898159012e453484d806921e64a34461887300b2456494f8fd309c6582202cc0352226025c8a6909b00d243cc946925512fe0104896805915be4f62034c041225a00d48898159012e453484d88011fa60bbc9f6404180b200d48898159012e453484d8f6509f601048798aab2316440c2d1859d0b260b248ac86d51e7242ecaa4871922f245543d4907b00d244ec15487ab130901060ac84fb00b200d48898097229a426c02086d9251a0b3c92a897f02fe3f4c94f91590e56098c85d8f3903ea440c9a7872105c657aa131d5490e322af20bfc0352226025c8a6817f220628dc571417f806a444c84d8097229a4a34461887302b23ca485d839f2c35016601a911302b2025c8a6909b1eca1bfc38086fb225a440c8aa84fb15563ca478d942706a243cc85d85bd1fa648ec946806103e605741e8817e806b025c8a6803500a71bfc4d8912c806b056404b914d21363d94029910305c20a2c7e98263006a43cc02c86f915560b6c81d829d225a01f4040902d064a138c83d90bb21a605040f984dc84c70564029910305c20a2c7e98097229a1b64168841f271e4554258826309f644b489d8065022512c604b914d02b20b84145858684c7014c88182e102b20a2c7e9841f271e455404b914d05a2098c81693f522a61d243d186d9213601041388a592c3a25fc92a897911220a343e59159072e1bd4a97441f812e4534168909b008201f4042907b225a089c89d428b809a142411190c884c7014c88182e102b2426c1319159253e3f4c51b828b14da464485d907b20c2292a131c05322060b840ac8097229a426c44888bb112e098c2588fd3009a107a258c4cf05c2138c89693db27263c6c9b990ba84c7426c448925512fe025c515914c80a7025c8a6909b04e6098c87982c514e229ec7e980630962014c8168971158245624b8c4b100a640b4139826321e6025c8a682c514e229ec7e9806313460a2e04b914d0db221b443992551306) (ReplayFast.packedGroup 6 0x426c01a912100b23f4c89d84e900d200f4889844f21e601740219371262641ec816805f019214c404c886d246621dc25180f10d4e1282034d37122d100f602c8fd3011a42ec0308035224213a402e80372136010c04c886d24660df48ac95ab00d240b40ee90f315da00f2034c03522423dbcafe90f322a61dcc798405d80b23f4c01b909b03fe07cc889808d2175016601a9121006e426c0218f65211601dc87994fb06720164816937120f6032489d85310286509c8aa805d01e60c5c8a9873f099e14144fc912c80bb14c4372887b10f2262c48895f91ede454c267873e80b34dc483d80472276016402e912d0a0a37a202ed0bb00ce00d48908f65211643cc37287152ac20f4403b8037213612d42688069228a143450e805d018101a62e089b680bb00dc84d871504520174286930122b10166023803522423d9484590f30dca1c54ab08077006e426c9c0912d09a20dc410c914500b23d1a02ec035224213441be8059921a4a5c9b58041a84e455201bc71504f63d9401b85bd00823f4c17580772ac201249af914529f611bc2e0815f07fa53cc0174041a27600d48908f65011200e427480412176018402c90f322ee2acc8d1911300fa45640fc91690dc202644369233094614bc29891530e1640b202cc041217600d4890913b09d2022401b805922261e4c8a9856f0f6612048ad4059806a448437284e900723d8c7b381f9059a0174b0d91ab22b221b4435886f0ae648cc92a929712762bb4251929522a614b4293831510364e748ad91550f5a01640a2936b0ae21a14344894f11b1010689d871504f63d940af808d01024edc8898ab3067201a48798041225a4bec8a2820500b200d489084e90072017c0a291cd013a40b4435804f10fa4ebc01740419eca020455990f3011a444c38a93b700d2057c01a9121227613a401c808904f612d403291cd151a40b483d9169009e010404d851110da08544d9405dac360b3445e4037806a448401b917721e644ec03594fb1e2a017403b912d1fa6135c25b891b24662bb48a986e70f8a5422035c035224200dc8bb90f3008a023485d806b1fa60bac5129145099e1414896806f096e246c919929d22b20dacad5406b806e45dc87980592276051401a912109d20d448aa803d0a5e560c3d380aa808344ec0a28035224213a403640378e2a00d48909113006e3f4c020937120f644ec8b484e900d601a4036cb3d06da1cfc1a88d5922a61e9c8aa406b806a4484274805f00723c549db912d217607e49cf4041806e3f4c8898f65099e01048968501010a3c548a28ab300d243cc9b880352242489c8ac8fd3040a44ec8b4918310da21c4919895715da454c40d915b0d121802020c4cf006a448401b8fd30072444c38a8065008256dc9db90bb03f245a49cf4041a6e2444c01b8fd300d2133c02040699eca0b34879805521123b941a683b9243101067e98065006a448401c91692732026a01bc27b00ee0124a7d8339006e4e440af8939099e1414017813f024644b4063907b00d64e2c25b403780ee53ec38a956108de3d9484590f32176429c2068037099e141489d912d00de010202cd37120f5010601a9121096e246c9199583007b1e4c8a94037809209ec03b87152ac20e44017844d29f611bc7b2908b21e60bac8a2803522422e940608363006e44b49af8eb91cee50c201bc4b509a617946aa8e1d050636a201ac035229a00dc78e8fd2806b01a489680371fa600d401e84cf008243cc02c806d123a4bf404b907b00d602e403a821112720dc409f902d0192047412a8f2b248a16f41e8809f22060b14a0e409f80d244b437f803d099e025c83d80371fa6016401a80b9127204fc89d8075008243cc1088371205a03249c6833900d61b64a1383f7013d02e601b8fd300d2025c05c903d220502e603480371fa600f428491450b8242ec03689211306248c4688059008243cc267912d006a0b14065941d12e6444c1e89159043a0f0c21a409fa2aa00040894097808243cc034912d006e3f4c01e913b00b21b6401a805700e602e40aa9103017624e4a13821d217645540008a8280db016401b8fd3007a44ec2849145099e01a489686ff006a24f450c90bb20f6055449c4059808243cc01b8fd3227601a4896805912fa4a5c50c907b01720b8c8814059857e010487986d9007a133c03492e32259010601a8041007a133c034912d0dfe00dc7e98509228a016485d893d1242260c89d89730ca60afc0dd915280b31be401b8fd3007a133c034912d0dfe00d402b8f6502be01d4108925f018e016488182dd01760a7414f813f17e20ee42288403155e462483d83392719016601b8fd3007a00d40af821100da456436a8075099e01a489688c7057e0b2402c911280db16bc4624069806e3f4c50684ff007a453201bc069229a00dc879806d03d644b2036c03500d2453401b90f322ee444c7b2805700da42ec16f9103058e057c9a09145040a09e4270809720f601ec8dd801b205a03540198009097621ac2de920f268a0f440f782650b36466a04bc03721e601a48a68f65006a015c03690bb05be440c386917722260b1c989902d227600cc113406d806a01a48a69341228a00dc8799177222608140448f65035608b4036912d1352440c559807d0b3101b6034914d02a200de01b803500d245349a0914500ae))) (q (ReplayFast.packedGroup 6 0xc7e98059213601a410e8019007a00d48908505227644b495b891b121e48cc8a98f6f205a055c2df406980b2426c02e90f30032000c7e98037220600d48909113058201b48a280690a0a44b44b288c9217501a602e90f3006e440c88982c100b2426c00c803d00063f4c9c8806880db017487980372206444c16080031fa6016484d8049003200f4286930500d3350c85d4059806e440c02e90f3003200f40018fd3006a448403491130582101c84288bb228a4a5c286805900d501a601b910300ba43cc00c80031fa600d48908069228a46d4486929700da1414035406d803201748798035224201a48a291b51222262402e90f3006a4484372803d0e861e843e187c5227645548a9852f0e921d7a034c037003200f40018fd3006a448428692f3148a4ff43a1913b0f860db43e284850f52379a02ec019007a000c7e9803522421bb402590a3225a01748a2850d00d2426c0368223018a03043a0915900e61c3c1be907b011b180c8aa406d80063f4c02e9145218242ec2868019006e440c889840f07aa393a034c0031fa601748a2850d1e4200f410f8373018501760018fd3007a428c8968f2104f2006401b9103006a44842f5806d213645dc8d1805d22b216f42f286e10b064ad403a815f1272246c07b923300d101b689d80031fa600f4851912d003200dc881803522424adc48d923302b614bc29891532bda40b2034c4a52059017688980372206000c7e9803d214644b438682f7003200d489091a322b2160c0fe90bb13363caca0b9080803300f401a912100324514272913a807b000c17e8fd28033133c00c90f30dda00f4850912c807b00d45744019807a444c26780352242006402cc0352242011401b91030582000c7e980790e264bec9d993012176426c8ac81f502ba1624600403d899e000c7e98037006a448417f92f30e8600f487987c3148a4ff41b687c506ee44ec3d4902d22a614c418b8d84807b000c7e982ff006a448437690e500332b948964003806a44845778019222600dc8818035224200f400180592136017487986ed05ea05b202ec0630dca0b0c5494059800600f400c9113006e440c8bb90f305f61f0c02e8059038e454a02ec2fb0dd205b202cc2c3006a448437285eb00c600e47b291590b063cb452f8f4d121a245c0f881fb062a0c5c907887510c242ec8168a53051a057c027813f072e067c0d2838104960ce41a9834b0b620a9c228857907a24c6a001c03d0032444c01b910300c600d4890800322a6016402e91770d761ba487991590586160c7968a5f1e9a24340fd8317241e42ec81691bb00d101768aa800322a61d2401a91210dba00dc8818707007a00648898063007209cc2438f631ece01648bb90f3058601748ac85831e5a297c7a6890d122e07ec907897710c20aa49eb87cf051a0cec96a88f307cd017601b91030032444c02c917721e6455400191530e9200d489086dd0e0e09cc243805d0f9625dc4868aed227501761e187f50b5a12044104059806e440c01e80352242000c8a986dd213648fc0318a93058643cc989902d0072080448b88750a89000e01e85eb0032444c01b910300c600d4890803900b20afc16190f322ee022cafd8331213640b41cb83c10b0a08048ac85b706fa244c48b889510ea000c04c80e5085e2f8a02cc03d0032444c01b910300c600d4890805921e645dc84d8a930dc245641e095fa80b3455489d803d006e440c031803522421b94549909b0f8a006488982fb0e0e00e453090ed205a41ec199815300ba54d41c0403d8032444c01b910300c600d48908039228a00f487982c305f644ec530902d00b24554876907b02a601b4872912d09be243c19c91530f8a0ccc1c0406d806a448437286e722a62bb429787a70e9248ba02cd1450032444c01b9103007a43cc89d82fb006a44840e387c322a61d0c57685010a96243201ec0192226451437682f521ca44b400c911322ee426c17a86ed006e440c031803522424c4c816913b028e05b48aa92b71196246c3d387ad2466454c8ad837d1036456200cc0372206018c01a912100720b1c02c8019119e21cc4908f8d013a45140fc90bb25f601aa00cc03722060b1c0318035224200e400c890d122e21d47c6809d228a07e485d92fb0a95006600c90f3006e440c1638063006a448401c808900da41ec89d9169013600f485d89670386128c84d852f05e208c48a9403d806e440c03182c7006a4484036803d225a01a400c90f325f645147969159011a426c54986dd22a60cc49ce408d85e2468a036c03d225a0064879803722060b1c01a91210a9a44ec8aa8707217e42ec178931325f640b48a285312bfa056c8a98231213500f600c90f304f200dc88182c700c600d4890803912be3ccc9a290bb06720f44036892310ea00f404e809b213607c409f805502be023409b81e4811b02248b4406d806e1a8200cc03722060b1c031803522420164368909b003221b491992550fca0c5402e913a80d74adc8964069a20645543d4916280bb00d489080372206018c01c8a6115da40b48a9804f273a2b5c8aa90ed20f5006601b910300c600d489080590da2426c1638415007202247c6961b013a026c8a290bb03e2057c97d912d227645a45468019005626cc2de891b2569016601a8aef224100de1728036807b135cb044037806e) (q (ReplayFast.packedGroup 6 0xcbc24f94df05de40c48ac8939077e160c85d9113228a032c10f8e872205009e001914d0e021bec0209102802b44ec1f590f3002a4554a139103006e000c8a68701006a448402280010016009c8ac89b5228a140c03540278f7e1d2c001914d0dde1ef400080352242000c8a685a1205a0ccc3bb4015806a44841f590f3008a00040058003229a1b5c37d80150e5a25fc4be923324aa4a5c4c687e5062a44ec2d0902d008e055c55693a9020e41ec013936b10ba44b488185030e420b8cab08e87228a0ae423789b51e8e0ce48ac909b0f0a1bbc10e8a6b0e8e1b3c3ec840c802b000c542914c8003002c001914d007e454c0009155002a3f4c5428058802b00f488182bf000645347b282d305a2444c00a90f280b300fc8a9803d2206002c15f8003229a00d4890807700b243cc16791131572140c111912d227626448168f6f2c1e243483d9297069e4f441fb806f2175016601f83eb22a500f6001803d22990006001914d0002440c01ec2cb058a00f47e94001857e000c8a68f6500020054a1390f305a23f4a01fc2bf001600d48908003229a1b5c01f910305960b141648fd321e6444c55c804b018a088c281898722b244b489d907b0f6214bc50c960f123640b4919832f25ce129c1df909a807f002c01a91210006453436b8001007e006487982d11fa62ae403b9427044626448aa902d22761e8c1f9403f8016000415f80352242000c8a686d71eca00fc9c791550df61e8c16d8051205a17fcafe40018006453488980010aad00fe15f8003229a00d48908f65003a004c03e8077010a41ec7e9912d05a6444c01f832f064a40b4869808d2bf900fe14c829d07661acc35a924d056e0c4c1f6400b80163f4c01f80592275005637983312a720a6c00a801307660aec92686bd06260fb415a40598006453416890f30596440c15f80590f561ec48aa9153017a004ca9c405980ba44b4001914d05a6444c00c8035224200e436b83f3239240b44bf8059246602c48a9405d8006453416991130596440c7b28f82807f00d48908003229a1b5c01f805d225a01844d8872e80c30174896803f006a44840058fd30072000c8a6897f130648cc4398061205a44ec058962122a641ec2a691550df61eac034c0352242000c8a686d700a6580c56b919521e6013c741909a80c3000c8a68035224225fc919842b2275017601a912100163f4c0019467229900fe0058fd30006453401a9121007e0174a33912c807f44ec01a912100163f4c01c8003229a1b5c436886b10e648cc9078983014e02c4953872f0e62454c88186fb0f42157c8aa874b007e3b4c3388e8880bb44ec88980352242002c7e980390006453436b9621148241ec85d854d22aa1bec3d5872f07e625fc816923300ba451491f8f8d2136440c13d91ba80bb002c7e98003229a00d489085d92a923c6c3619103237647140ff909a80b3000c8a682bf05a2022c879405380c6018488193db217500fe001914d06720d444d691028033000c029914c8017002c01f8d5a801700fc001914d003244b437f800b220600d489082dd05ce43cc8898059097240345484059a17601bc001914d006a386c890403f803244b400591030006453401a912100b243cc1679113284e37a48aa902d00ba45149fe803e80bb002c8818003229a016487982cf2226289484d942722aa006489686ff006a4484485890d252e24f49b590bb20f6085c93b4059803244b400591030096000c8a680352242509c6f4899922aa40b401fd07b22761eacb0740198016440c78d85bd0e42550403b827b006a4484001914d0dae0b8c6f4940727263c5483d83d1026600648a2803f2136242c48b886100b2012c879928d2226502485d8067136d016603b827b14b600bc0ec839102d100fe0249391005e058c2f140199bd20b8c78a8133069a0ce49c983d10e42501c83d8f1b0b7a01dc13d8003229a29dc2ec909b217605740338019222653e40fa8391038a00bc44c804b24aa4a3487940199bd240b40648035224200fc2438f6515b24cdc879813f04e21862005c003229a00d48908701001643cc0258019057e0b2488980c507d645648a98059225a01e4060913b04461b6c8a24059806a448400590f30006453400c83eb22a6016481695fd121a4a5c15f804b0592444c84790bb0e0224f48a293fd14cd016600590f30006453400c82c922260afc01a912100b229140ab912d1586451200cc01922a6002c01ec3eb21e5006600590f300064534380803522421b5c00c872d12fe48ccafe902d007a44b4177805982ae459201ec0352242000c8a687010dae0bcc00cc00302b24532005c003229a0b14005897f0079002e00c912d00f200d48908045000645341628f6524664954005831500ba01648a99625099a44ec215902d008e055c0838109017e0344a57824b152e174c8a240598006453401a9121008a48cc02c405d8006453401a9121008a48cc02e87a1000645341628701006a448436b87bf22aa44eca92885d205a2ab483d405da2a60166058913a807b00d44f69120806f00d48908003229a0b144f74019806a4484001914d058a0064490898309710066001914d00e24f42001c035224200dc88180031fa600f400c805d21e6016484d8069043a01b49d880c300f2055c89d912d205a4adc9968f6e80db00dc881805d21e6) (ReplayFast.packedGroup 6 0x11c4469408d853e06dc0f98acd149206e40d58aa7270652bc046807f05c50bfe243848d09163e5c7ca891885c7121c24491170b4a449a14fc2e305fa286c33094e710763c8c24392c71e923d1414f868722310bce76f89d885c70bf43308489091a1734431896d0d1e192455f42db8cb206a2129c415290d04de235813683e751e40f98a0f04a61604132c65d219a093402b81b109661bc4a5942538b0216f4a3c84870c2a446a0f9c25304ca0b8c3238667103216042de86af090e123435586a50d5a122424582f305b60a7c4a0858d0b1605dc0f98919107a209c3f3899f133a26244bf875f05fe0c042678729067613ec27f84fd1ff50cee19d8ff30a0e3fd219dc5090a164762180d4790912184c18091db1fe60134a29430186023ffc7fe94290026514a180c0792a1a179a17fd479090e122417f861323a2470c7f6807928510bfe24386ab0d4a1224267872905fe470c7f68505239d0bfea3c861484cb191c1298667090e122c1808265067614da132c56104a60994171c5810b7a51e424384891ea63d2c17f8f4484cb191c333881904ca121c246848b05e625042c587e3123220ec79182e28603094c18085610eae191c1328487091a0d2c4b589430b161f8ca5982e2806311ac018434ba48e20eca5882e28603191c333848709160c0406d8539067724b49a143018c8e199c3468647090e1234244896912d6252c4a188d90b1a162c3fe816b02ee1f8c1268a050796280a17dd479147a157cac88a4284a70994a3c848d0912094c5078a2113f61984180883b05f50c06a3c8a0f0c8e198413289fb091a122476a87f711b2218c4b6868d1412157c7768a1285ff13ec30942fda8f22b8217dd12b12d2252c2e681ab26690be615283e884a7121c246865d05f2198432382530556251c4a1893112d61a3c41d94b10eae2b14243848b1f7e14fa129c6470cc216f4243848d0912094c79194b11bfa1f8c377858b1282252c2e681b9014e28a2129c6470cba1604a3c8487091a122c41d912b0c2a25a44b589430b1a162c0b587e304a652cc8b98f8b1f0e24a217cd47915ce28f417bd335244a52bc0b1933e84cb51e4246848b046a19a40db826512a6218c45c825f0882256c32382f58c9a2ada177c487091a122c17742f3891a122c40c866712510b6e246848905b50bc676f89da85df1934176c539125e1632175c4870916039c328853885d3212c34d428b890e1234245823301ce0a2a173c935115a3cda172c65510961a62171c9c51dbe27ea14fc48d09120a7a170c1c1185a49e42e642df84f60b762e28efa85b7077c8d042a7904a0f4415342d1a15e1632166c7e3296503560c380d4857b2064246848b0cce249c77a42aba8b61a52154c4a929c10a9e40987fd00010a7e0ef894d0b990a764a0858a851b036c91b428b927e14e213dc235091a122c31688b904bd09e608782611ef222dc3fb89bf29fe09ce25f93592add09c625f928a84cb123424481b70b99098e33c943a8497024420e820e84631a4c44794d8844f57743f99332842b039c45293ca83fb07240f5d22b22a1079622d82a5067d077e245848d120901063dc8993291500fe01f804080c7061c08e4045808a018a0eec6910cc6199469441cf8d221a4c3319444839319243d241c38eae20eca5841bb81fe5894a5841af8ad65312010c0210c1d06a60108708833f00843e6417f804224da0b1c0212375056e010926e814b00840524159804246120a8c02123a5050e0109240827300840d441378042492208ec02113cd006e010801a822700843b5410580423f7207bc021217103ce01090a881e3008491a40df804240aa06ac021039d032e01090628193008441c40c78042415a062c02120a903060108554817b00843c640b980420722058c021140102ae010904c814f00844e3409f804204e204dc021026d02660109046812f0084a8e408d80423c02045c02103bd02160108fde80e300847c0406f80423dea036c02112c501ae0108af280d30084367402f804200ba031c9a50dca420a030d363103d0176231920c80b31f1c3e294b080a70c148034043889618ec41b4041890a407a010c021020900fea5e8485223d00861bf8020807b118c06f4027a3fe480c335802704bd00de0d59576806b15ac89e402b822e400a013d4511df5006679280550b6d0056a25949f1061002e20183fd08a1000e03380c90c310006001914d006a448400084e72275000601a91210006453436b8001002a3f4c01c913b0032444c005886d10e648cc92a899d13065814215884f22a640b48ad881b22b245bc9ec90f30d521f9c1cb8334801700648898003006a00540058513227644847e980390002453436b9621148241ec85d802b00c6440c13d8721069e4edc01382d922aa43cc37d87610f5614c4396902d12fe46ec92a928d213500ae001800b006a005428985191fa600648899121229a290485d85d90072000489d962120f60274aff81f103fe40b40158a888033000c0058035002a144c89d91211fa600e4000914d0032014c01b897f130648cc43980a72c0a10ac04d9153205a158c0349168806f000c01a80192242000467e914c806358cc2a0402780be3bda00ac001006a4484001914d0dae00548a9913b0f6214bc013872d218a16844bf897d0062010c022902d2466483c84d90f302ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33606681511e2229220a8c151019a01fc17e864b091a122c01488190466198c48c85eb06be22b45248ad3057a2a9c21481d12c3208a41a68a9c82a3033417e8663005201fc325848d0916539440c8233123217ac45889b904e63c44524948b2a3e577c31c8efa819b27d417e8663005201fc325848d091653944b58819046624642f589b9243e17ec1318ad31562066c17e807f0c9612342458029103208cc331891906be22b47bb8a9d29ca25ac90f8ad30bd6121c21b846508be09145248aa702d608040fb820304720784210838b2c7a0ab47de90d512b20f1a014c07f05fa192c245848d00522bc43318233103224a44a0835f115a0b9c55f883b090e3cdc53e96492ca619643f18acd0b161a24145839e805300a4066878f15d50336236802904f620ec17e82d1149219940a886bf0d8a03dc0bf8acd04e62b4c06682e103a62a9c04c92ea85a311b4014827b10760bf433f8ed505b62afc3fb82ef0abe0b4414e8ad285a30bf433082d085df0bf41398f1104c50a763ca817e811b1fdca56402984f620ec14e82ef05ce11b4363802902fe056c3fb8a4915a6023455342efab222bc41af88ad157e01fc79b837514f90a7641d829d28e60b9e578837105f90a7635e86c504f620ec17e80850c5e207441087e30c6619643aa87f508920c2c17782e70cc60a72177c83b05fa525c131429d80fe0bf43258233090e123424582e7103224a414e8acc85cf01fc17e864b090e12345628acf1502162c4a48f3684f70bf413d86890d6a1acc41d807f0c96121c24580f7159a033440e87570eea29f41738abe819b01fc17e864b0fc601c454e80cd1292354213dc6b50d6620ec07b8acd05de2074038827b15390bbe35a883b0d6603dc566839d00fe1dd437986ef14fa2afc07782ef02d605d40be89f5153a10bc1e7439d873a0bf4575855f157d0e7617e839d0ac20e7e1bf89e4873b1ad4359883b00fe12341bb80f70fc601c455a91d515310dde3b7881c86db05d41b6435f80fe0bf43258233091a122c40c86630c590d360b595ba85cf0b9c29b42d180fe0bf4325848d091248b446c408d85fa19842468489011909ee17e807f1aa205f4453894506d9077e2bb939683a7210c40f40978086025c321874d104106363c3862e819b01fc243848d02fa164203fd47900fe2b82046c1c1185a49e42e8407f943602340c68263011a0634139818d05a202340c6837703a60c5c2438489295e4894a73818703be533c066802f00fe445a0efc663103217ac524823508ca09ec0ef835f035626e4458883b1df6522c1e9951e83a702340c683770cba17ac2438489244a52a425f834d10760e7452481d30af6277c88b439d8cc6206411a846504f6077c0d589b91b7617921ccc71106fb0b7c39e437783522bc21afd225296245cc24391230d1244621a6d4b1090e12249129173222d0c5e1af8f7f069a0932178c82f02710b7e37486e72965063604682f105be093c4fa85fb156217aca57818d149252eca578487091220ec41e8f2329622bac3f585af010a131488b42f195a617cc18b42df849e196c4fa85f315e2067c569426384c627d2146c9eb0be628e2139cad30bda2b32134c48d091608d4493846505bd098e2fb8acc833720a441587f70ef209ca0c6c6790aee06340cd82691f1e022c01784c704c509a633c85770cb608dc1349237278e022a0e1c56105e102360468ad303860bf450d8301051a29221b8c83d15d50a3655f82350cba198c40c8487091a122c3248127125220ec49594b10eae0a3429f436d890e1234323858c86bf015c8bd945329650d4e11b9087296a149403741f38aee196c0f987f32bba067487893f50b710d368b994b28697093432e92f529650bd640582f50731070e50d81c315e20cee32e819e862f093c4fa43018cf23fa42359225295e058c2a042f58a8617a20f9c65d0aee1fcc0ce86050b69070e0468ad28353197406340cb81964cd20c9c1990135049e246848b046a199448c41218afa076c0c58e7c81973b542ed85dd23b9031e33d81a8811b286c17e808d019652bc3308487091a12240b5818f0326061c1688265156a16344a0894b0b9a06ac243848d0916031c5188235024d032e04680cb13ca1584a57816b0326489406d82ef1599032e046824f019503560e581d50239032e04681c3244a52bc13294e701ea061c16881f301aa28d409080cb26290356a57922500c6028c0b580db090e1234245858d128e24c406a8a3105de14fc2af855b0eae290c516812b2962130c3e0851281ab52bc91280f529ce03520f9d4af030e05aca739479090e12342448acb147a163417b81f312822b9c550894b0cce1ff42e542d1a8f20c5c17a8aca83870c0418b8669038603fc11a848714de52bc132816b1e920b4218bc6470c922ad20e1c3010cd20c5c495894112d2121c246848b244a52bc06d816b0b1a2ad429f81c30d1d0c5e3348235091a122c494833b090e12247a48f4f1eae3be48cd84fb1e7e497418b8f5c8677121c24480fb1e923d3c7ab84fb09590c06334823528f2121c246848b15962adca5782650c9a05ac2c68941024f3d244944121824e04820f9d4d103e60486090802e85c711ac05c42e1891a122417042d1890e1234245864705a10a7e421913c811b02344fa41f3824e532a046c29f036e02344fd81b9140a) (ReplayFast.packedGroup 6 0x19740109649295e212479184a1246e5944067836b046e2e9c52b803588a211b41df92ed05d50086a7394af0cba48dc11b8ba709a60ecc4108f230dde0bbc1489197086a119c01080dd0d3a40145c4897b26fa4caca6a81610faa0aec209402180420ecc79194af174e1a0425585a9228e00d42a4402185de134c1d98291232e10d4233865d00410bbe32e83b310423c8c3ab923701b652bc2508237174e410452b844f06ca346c702846105dd113e236925a8767212c7608ba705ca2e9c25084d309ae210caad94af0cba48dc06d883b109613142278469046e3c0c1d980cf12d625bc95992291116053c25c84dd18462fec5eb8c0d09bf1d6c4f444dda9b235ca262c16b10260bacaad80011a360fe42b584c50d261a442448609033a30940488e391d8e399420e9410889f036c2278ec10ad634646118e031ae2024426644d786ca135a26dc8130002346c70283f90ad6287a26bcba70942212c26884d3a882197491b84a1174e212c1ce8361089f113c76042ef9026000468d8e0507f23a8408b856313fa187417744d1877e3b02266d20b022e430a262c96912de480c445814f184a4a040488d48889f036c22744bb943e381225ccbe5012234b2258cc270bee3aca255cec3107a3b1a012c02502c24662253cd050c920a2a1d9c3b30d22192475144a5a416547c703439d873a0b9475f44a38d2625a490193c52416381a010c67b0041128632e849f88d6123634a94e70161122ea5583352965122682f8ec0816319f48b380b081e71fb403880bd2baa4d44260930300e6153c126852501e50fa61f494b2890f0ccc8174485acda14ea239d05f024d11c632386491d25113e7028a1f1a35112e0848441874a40ba080c101005d0a1e142828707a90a2e1458d1c8023226c008442b8b52451a20fc0e90eb60c7a208c64b0c92325a203c091083a0832201c7750eda01a21fccec52832398a1fbc455048d0fce2b0920087d31f8c2c840b988f23c5c05c43e788660e021f2c6651a350f7e481834c87ab0bfc1a643d389020fe451743c3a69a534a1cfd0f7073e4e1a1b8ccad06e232c21dfce051b8a346c5138ea08767072475043a5874a03a40738c5e874b36c40728c96873f1bb4abf439d8ad654b21b8ccab007a31c2002cd39106635d2001c00500050db6002885480230014008435f800a217a1a6c0050d610c86002897885ff001442d42fd800a214a01fc03f29790bee0b981751c590bce0498e3c85df045c0a58885110e480c496940f27950bae73088130f2e0002173d2e108210af61c282bc85cb15ac2b08e9e85a3198c348896b111a0b8441982d085c338dca748cac85a331c4a748dd6857b419c1f242ad836a43ba146c11708c20244771428b99ba00f468c427b88ca08d440c82d7022e0c147bc87f724a509ce23c82390d8e210c78980d326ee3b52131d495056a020498a421b8ada1142101c48f2a9a2722100d4af02c648920fbc65d2c9107463ab83c905020c820e1c8f52501049e30a9146822719cc235884b1e4e1cec17240cd88d619f4a2b92088197594c3b9889d0fda02f408987350f91025e2328819046a480c8ff83df11f9006614c93d3003101feb338f08805322c44dc8efb2bbe003e3fb81ab091d00160028a49001e01fc17e867f1e2200a416d82728053003c03f93350052521c421821b228d01fe014807f05fa192c119848d0916025c00780cb03a20b6c32f89188197003c04b800500520bf403f81270196033434989f113d63b7c4b589c3125a0baa093c00f1086025c014807f05fa192c1199479091a1224245891905fe3ea47ce84fb0c350336002802905fa01fc065869312d624b44a180cd146a2ad417582f2819b0bf41b6807e8197001406582fb1461032e17e8661108600a424480cd0196070a066c2fd1dbe3bb44ea856b1575025e0668af103ee196400282fd05b6067c33f828c800b0bf433280cd005201fc32580050402025c093868f087625a44b59203111a09140b5820304c6181c4fb8f7725022a7c55482698fe60f2a131c07f05fa192c01480971eae049a101c005040219640cf4097800a08042bb86590bd6080c007867704c653b440f87eb04d2478c960809684d304e40ac85de84c7196441042018402080e421800e840300a4244912f0052121c8918005097e074a0fbc26305f9074e255925d03071bd440e400f819a2bc2002c2fd000a09cc17e8665019a01fc3258233091a122c5788183001e05ac12288a31252196401484871086074c2d78f9683070334578865900fe115454e87f303a5003e17e80cd15e219940c1897508da003a0c1c2fd000a2b4c2f989f5019a2bc42f5866500fe192c119848d091622e46168aa708e6003c4b489290882097c0d584290451003e0668af100520bf455f8f092a162baa002c00500fe0bf43258029024e03340e88af0800b01fc17e864b0052049c21d86650d1e25ac44682450882250c4b4894b019a1abc24686ab09122b4c95282e111b21ffc4d38893133a00146a88acc800b01fc17e864b0d5e121c0078005091a1a940c187e70b15074632c8029090e210c0e98f970b463ea2066c02900fe0bf43258233091a122c40c8663123203341348ad3091a122c17e807f29ca26e401480cd1df61fdc45895df0356522c331864b2a3e043c3bc8819046624640a8c5eb0755)) (q (ReplayFast.packedGroup 6 0x86410f90b5212e16dca1390328b6f44cc88490f90b1229a22dac83b0b163c542c48d811afa34f4abe8cc48b470dd45c3409d9a7a0384662405f86ea1d0c240883b062a3ee419783331fa21b348389133226a3f2487386d300be568c94a88c310e6495c2d181f1013a42cc30485b48b471a0488891310c36160432c93531046168c88c45b581c234f22d9cd2901c2384a2d7c57b102116b6a11917b1045169602680490b65168603a8079287516762c98553219a15f4387851285eb19d42c985530aa2467c2f482f50b3720342be45998cea154c8cf93250bd1164e25f93f68b1719d42a9855126b2148c2c54591906637722c5c717257d026e33a854103b6026a1a4c3490b160b24ab8458ba1d60b0487e42cfa1ce162c16782c12365162e8dc82c5235916268999109059243e22c3d1091f920b1c87c45858476493a2c1d23b292a512c15a949f2aa915fe33288af241515f63a8879e8af3386c89241a5938221440d245718fbe11422b7d3871fa23c54192800b0bd1155e9c395ad1fa115562b585611bed152e192921a8a8b15ac2b08d628a87182c8f3453f8c9617d495044f7870a05cc7f044eb89ee13ac7f5453b8c962a8c2fb95e68a6f1e6496045338abe20ca298c659142914b63bc8fac8a4f19dc3c8450b842e3f52284ce950971141e30d91308a0b15ac2b08c9a8a07158464e44ff992617d465344df9c8e137c75e435d8c6215ec40f835d104113f63258649193913ee03d92e489eb2e84273cd51164113862b08eac89bf354465e41218c16048226ec56101c11356892913309aa138c88c804d1f91136e2b08cfa89af2e1c89e44d396c22e4c4198b8e8923159c24844d189a2134c26a8fcc89a744a42778fc689a3445c88e84e31f89131e2b58d2488e319d4238425784ae2c6c582817316e11316035834a89732e1c89844a78cca347a238d19f0bd107360eb81cd08e10bd633b82f4894b1db4251d1932965048625f8120890f15acb08447182024892227c10f04e1104e5d085f71615104693f869287f352dc51d966f23810f662b385611cf50efe349888f029d0ece31e956e873b45e42f443938ab218da0eac1d703a90dc62b58e26820303e4080435d8eea1fd2177cc330bee3af2145c64705150bae33a863725e2177a168c6470c923a62158c5e50fee3de40879552852345e4abb428f8c8e1924681428b8c923a6a0eac1cd005d073e263851083271ccc5cd41618c1600bc05294a482434b940eb9328806b04840c9400586ea0d84002803481c31994434920a806b2e9c0108caf0d020e7468d86651d420854702400586c20384255846b174e1a04008839d004210441b88161006a0014a4b848703aa208432c81ce800b2e9c010868101c200440b0841106e212ac2358239051e255430a848920ba0dbc002838b265d03860088ed5021a1c5c235823901c24eac789925121250386008868107b219645d38021195e0e741b78ea11d6230946b980e701c1071640a87d52125038604890650c9d0016340839d0822058401a800518463b14757866309b1001600280e1107a1e94419896b17de37ec446864e81c33acc6138e6702ea17dc048864f0836227a008c84b1d822e9c010883b108621240088caf1b8a0b94a6286631d8d00461b0884b174e00847608849108603840e2836f195e3b1c17286630c962124214846707a207c4421883b05221a44008910105150a46ab996190716556c168828a81c32124421884b10760714233828f08420dbc070428f995e0b9414840e1995e20ec158838b072e192c18a883b047242049978329064a57745038615091205ac8a090e9221640941ce86df01c2039c0e7828f12d625bc45f888d10ca262412286a30eca10dc3a48f930f720b3c6ba41c5902632bc325800107f238142b588331d8d05e661294e91c710046325896912d6480c44684a5241604540888a871c0e375caef95bb02ba07140bc801085a31a442518969278a5112158cec12ab60e7420884a70d2225a4901920b1c090a463258ec705a2308c4198bee83ab25ac44691511c710586742839d08220dc407380359d3e3a8c4198df280432e9c11b865d0942008491b94af02c2208479193bb14ae07541b59649065a00d20eac1611e4619744108021049e485c932944102c32e9c2508021049e197490b92371096210c424829102c2119c21482eb06ca539c245883b295e061c06d865d046e346c0ea802f019e0344934857f0c86197c1778ec083ab20ec0ea8771261e0ac422683930fee4f541ae810f00e63de487b8d7485df0e74238869112d648a47618e391b8a3a8426f8d7285d70a4442584a109a22e9a0b0c291004212845d388490cba485c91b80db1096210c0b0881329ce122c17580011a360fe46e2856b0902210ca57865d06ca11a441d816b242e08dc17787e314ae11441818e391d8e39946b98453070a025c20b88e885df439c8849139074238e216fcf03019e114415dca57263652cc35b939a8523210c01094af030e539c32e9237242e093c11b80f9005e0a44233842906de07546078333265e0cbca6a91f10fb21bf440782df081e01dc7e88d728523197491b88491086212c06d84a1174e0d840b0c4db1d810086250865d046e2e9c91b94af00420dac42496492ca2208479180cf0ede0584233926909064df434e84d082c3) (q (ReplayFast.packedGroup 6 0x3f220b3c023001200cca39837506de059c1f8805f09064e1c233949480bf0034428836f08f6071c02f8fc0838f469c2f74167864e008c004803328e60dd41b7846b29ae026c2419495086a0a4c7e0809d989a027202fd49506ae0fb201ad55f29ae00d421a402380120dd41b7802329e21d0a026c1d50a85008e1b78033009a0dd400480232776160ca398553097e168c8b2932707e10136011800906de53c4061402380123eac3198033287a3ee2004c0230a9a00cc1b7804d1e222144004821900e64aaca9592d100be059c0b681c715a9059e30583750cea143cab292d7264612cc2bb86c92c56177a02fc429085e11ec10b839a8013008c0268f1110a20dbc1ad83750a9a017c5c387430012059c96b84af07f2161c6ad4169877620720b3c00906ea0dbc011854d009a017c3a18b871e2221441ad86750066056416d81d3113a17bc1fc81691ab500261ba836f00461534026805f0e862e1c78889c103e20d6c2a38675006610a4217847b1f923d4489990f900120b2c19b4009906a4b0c004405f8c16017a004c26d1f923d4489990f909c64cbc1658167204621ac004404d86de0dd4019804d065e55948de432f809a008c1b78033065e01cc05d955f10a10cce5ed8d4129d23152197c02306de0d6c2a3854d065e0cca19bc09d0512354a197c04d00665592026c02306de0d6c1ba85470a9a0cbc8de8333018601cc4c3959f07ea01342878605289a121c993809c86670dd41b783330a2e144c302919b1f82354c04e433386ea0dbc0198b871f923d4489990f928820a24165944d01390cbe1b7803325060bfe0ac889d08690b3e2439326853b37bc2bf8d0082ff11b40bf42958bee3a6210ec83502fe176caf2415988da0a720a0c46724d103c634094e30bbe06ac2f590ee81b3045408882fe804708741ba836f006603c496b932302da0c9c011832f06664aa49c783f11042207432c87f5085e0d22011c37501e24c8c96b821d028200cc06c80230662208440e86590fea0e3414982cf005d008e1b7837501e24b5c0b69323043a050419b874b201205643cf871707e23f04011834881e319d40a0803308da20d43cc8795028603c414a8cb7250611b40cf889d0c6a205a14ac03306de0ff414b82950bdd0ff63ba8336873715c42a140f18cea03c210ec37506de087496b816d064e0e6c19792a92b324e3c7e083f087370dbc1ba821d25ae05b4991867500660e6c235846708f6160c4cb83fd06620fc441093870c62030c97c84bf0bd10ff61b784670b0611ec1ba834907e10e6e1ba821d26464b5c1b7803307fa0cc424183f1001a208440e91a707350ff61b78375043a4b5c0b693230cea050401983370e9640240ac879f0e2e3fa424183f1001a3f0422880c307fa10d497c83b70bd218c440f43fd87de0bd21f8c60901390816a268ecf1d5232e41028eba813b151404e432780665102184c5831e2a0ffc1fe8410859f132c9fb421d8cea0dbc019846d250620d43ca8143113a0fc20a0c375006611241858329095a05043cf9497096d0506019837508920c2c256836f09b20c941948327061211343cc9497006619d441a837506de0504241821d059e0b6c40e835d2712150c5c39326859f085c7dc421d86ea0dbc0198545103a4e24036803f226a44cc3d78d6282d32e1c167414180660dd4241902f09ae41f40a08fd5043a085c0b480a4895b0ca41858375006612b42ca879f09924fdc410459586161124019889d02fd13662c192831da512b6194830b06ea00cc256879f096f208440e865929a912b6224836f00664a0c1f842cf8e860b3a019c361006510462c193e111f64e3c96b91a887a319d42f285e107260ffc38f863f2a210a2632c9086840b198c2ca416398662fd44198c2e82bf192c26c409d9b0235f44198d3c80cb15dcb20405f8a2e1444375929a8067212404e803300e60dbc032805f097e19d4240815f040a3c4497284870b124abc0b1420580e601941fa848702c743e4839910882bf120404e803300e602241b78065021e017c25f8675099e20ec2de815f1e224b942a2883b224a43e42089109283a4de41e893250001057e0398089021e133c05d83f5009a01242a2926b082100ce1b7809d00ca017c240815f0066121c2c3415f897e19d4788860b0a2e18a439286eb02da4b92032c675292a535c256403388fe120404e805f06de151425f8675099e16f48928fc92212019425b891b1246495446888752c12425c0198541216a12b44af90f88067133c18a816302be08048118033001208148988605034606841cb82930512439a04ec8491fd2017c25f85530b260dbc41d858b0c1618142ce850d0b3224e403a869507ea51342409427069202722ccc4bf0c2e16622cecfb91086135204ec5450139166617a859889ab12fc8cf86170cea162c302859c895b3c541ad807d25c90866ac68f110185017e1b783750e8611fc240805f0432563442884d50b4644248998fc90b6a44c430387432266442416984ad29d644622dac2d3149d135602f836f09020dd423f82192b1a210c5c386750e861a047a8910922663f2416991112262186c2bb865922f2190c892854709c634d489b42198cea1d0c78895a10a82026ca6b80c3056a4e1c36691112262176426a8d5a80bf19d41b783750e8612042de957b00be030c2d188430b6a) (ReplayFast.packedGroup 6 0x34a423084988b2b31643278d8686b70d6c58945898b12039c0748c588b1354145894587a5622c8c0778b5c8ae32d9c63a94c91b190aa632c82a887eb0fd46ff456f99c2576c6f14403857e5254240858682ab1a0433b884305b6055430d9147059f3a0420141558cee0b6cadf86490ade564414f855f0ac204ac20982ce825756fc33b884324fa067c2c9815908da18d4092812b06e6034c0a9815506f2521c21a83db22da3b2c9bd949a8adf067c32e8677108611b441a82db0ade3b7cac880230ae215f62fb8dff194e36f41ee8eba8ae342448a3456f833e197476f9591004615322abc55f0ac22c222a6cbf50a972f0461783dd17d1151e2fd8e7880af015c2d643d987b251d20c9c48703251436330850c80bf211402f44f7846e4d2a0acc15928e5122e22a84f680a3014424545458bda491a066cedf019914ce23392b2854f16f4153450b88be142a004c13f00110016011800486ef21241bb450d8c8e4792285c1b925ed142622b91e889c7192c34640c18fd61fbc06044d99cf2159475444d3a7d635a20b4d4f102d21c5c8a540d781ae0c4a262d1ff033512ce0118b52828720fc0c68142895f17dcaed4143893601c4318881d0ede02140a187e082a319944dc88b112d63beca4595df2a3e1a3c3fb87790356043c0a844ad88ca12b2079d4b10ed21dbc32e94331e4619d40f9826501e512b625f8675240647fc130825f021e06aca78919f0ef255a42f441398b2604e204ec4392892043c04e449b80e2207a24cc83b064610e40d5810f0b31113632486471d2d1126737839b1d7504e633a84bf29e2467c09c85e8869701bc1a54411893612641ea4353846e1974adc855306a6132426240c1817a030217ac4bf0c2e0bd2201d3b9180d0ffe33286490d2225ac44689692406193c55180ed086e129c12f81ad00050ff6324864718150fe63248b9a87eb3aec4198ebc87e32f7c79b8bb687b71fc440e43d18eb61eda1e0c10920450eee2fd82f307671924443888b125a25bc29e86270d190e7e4b591f912dd0d765cc8b9d0efe2d8a1adcf3716950a8615f839e80ab0a8402a80510499011e023959c866f19d4144941a864f13bc8e242ffa1c23c64883402386c2008a158cbb329762cda011c3750045085e22f8326813b1de4a7840758c3619d498892e52ade53c434f807b0c7a0e72032d4492916118c594402386de01d403293bb0b0602740118357220a3c4419b8217097e182c17f914f17662cdc16482cb0562142c88a421786ae1d0c8a78baf0e4e2e42011c67705b601942368677106a200c403807506de005404e8b4706b6182ca4b8483001a100c1ae8023103a479c9c482171f810d6e3a18b871ea2008c993421189021622032c07506de027442183bb0c0e0d6c32c8a15066e0ecc36482ff03b212042ab8349042227cc03243b389020eca1ddc84300ea0dbc1dd860b07820d6e2c1846706b50f061dd8843013a0bfc1b78075168e182c25f84810692466c28743bb90860dbc04e8743066e51945c384d31ec244ca1d9c743170e16221adc1d90b063c541e88fb70bc90bfe03a860b097e19d41b791bd0766150c2ef81d92ae908660bf821908ca11845b541c788ce596a00ac6772506005203ac07506de0bfc04e8baf038e0d6a17fc46d05fe521a1cdc5f705590d6e03a913d013a064a1abcbb3068b20f45d74309868a0f0440e42ff8cea4a0c17f8836859f2c245c095db166901d604e836f00ea210c5a383570aee196416780c31d0e18142d242cf86de0b3c9b883090e850d5e1b780751e2a160ca6b8357284e562c2a94357813a0dbc03a8843168e0b04167937106131c540b442cf8b06535c33a847f09023f4419883251ee6152c20292b3061215bc42886312156208a160c6810c36142203ac36f013a01d432c8b47090215dc33a82c10c0a4bbc16785a106ad0b3e9c390f70e224b22160c74301864e1a03ac09d06de20ec42182cf08261a0424082c10c360d6c286807506910d6e0c985868583442c87d82c1058e3f2a167cb410c8e0b3a03ac3f500e601d42cc42c1818612fc88590fb0b160b04a8a804b21d10d5e2d280ba866f2d1459d8b3f16920cbe3248532864f118c5af42cf968a2cec5a48af9052f1dfcb18426d8aca20ca10cc4a702fd071e41e8bb282ff2cd45948833167105a625f8617097e19d4a788593233e15f20b3cbb10abe2e7204ec3610011026e619883d185d017e3c3817e8093349441e8d28806b17ec6f740338b5e1792011c36f06620c940b38821103a114414b8293194500261b780090cea008c02f821900e612fc0198f1125c900ce1b7802300be086425f8073001200cca3980bb07ea2144024846b29ae120c21a80350a1a55bc9ac8711013500d6011805f00e60dbc05d8851006600241fa94d7292a00d4a398375059e027204dc81107b64a1202fc023001200cca39837506de026c02f93710e86182c1f8816921ee08bc19891a3103905a6019809b06ea0024a3984871e220dbc1f8805f00464dc4428842f1dca09b202fc02301363c44004803328e60dd41b783f12776525402f938682cf0cc419281690bdd026e0118009006651cc1ba836f02ce4dc404d885107e2121c2c3800d06de4dc423d81c704d9026e1ba836f02ce008c9b88009006651cc235803529ae026c241843505260274243826d94a2)))) (q (q (ReplayFast.packedGroup 6 0x1ac1a985e90b3639221a5ce5905ea39e219ecedf004e342c76f837f004e3aa43bf8833242201ec26c42cf8c96327215ccc952976323a158cdd51eee31b204ec09d00f7198c412807a84e35644694407ba97601ea10ccbe90bee36f20fac02316b507860bf902e83bf4e14158841282ff03a49da4163897e00da0aac3731b21024e76f8ce281173b7c694406598d23cdc6c14035821216248174027804e019401a808b0ac20dfc9c24035804e212403281550c921a04045855b0ac20dfc01183d916a2198c347896912d6223479b8b17060252c45978035006e01ac30d408b94ca009a01ac675006e3c34264857b0109009e03281550c92009c2f582cf0cb215dc02b80350126118c76d867501161fdc2ef823922f255ea01ac03502c5022e0458093aa2e058a045c2cf0bd6198c348896903be022c4198cff0bf62f3a045c0351789009e045809300ca009c5c3869300460554709817f0b0e0f020bfc67500460c0403583bd1765024e0328027170e1a4c4b7888b12d2055404581e103ea008c324830100d600dc67f817f179e335404995c683eb1a4c4b5888d004604241e885ac83c3022c0328027170e008c0aa864910660784324883300460c040358595043101ae27b85250cb208dcadc84c9099601ac1a541e182121624811408b80ca009c340861b0971009e032802700af156c2af8e8c804f192402b86630d1e25ac49680650d02022c32c81f50116192402b86630d1e25a49018edf02aa09c40f084632892349401b951f0992132c19e8379057228bc0138e6f2aae058a138c6490cc61a3c4b5888d12d2480c40c8edf027e16f44198ce3046a4844938858b2bbe547c3bc84c900ce043c1b983f1035a3eac108c6590b021924347896b125a146c291891900d61f4441185750eae220c9fd853c83c307845f9405780ca0554324868105221a4c045896b0cb224b402b81f58d2a13dc912851b01b614f43ab94b30b7644c202bc1551dbe015c1b983fe80af055403282910116196402b8fa11042207cadc86ef06e61dda02bc15500ca3b7c148808b04e20e54349896b111a1964324837309020de412e91090e861184899843921de046c0fa81f9212e3f2402b8a77276601e488c82110af109c61488270872b055403291310523156c2af8e8e84f3302424b8c1e84e319240b1408b80ca022a0f0c69312d247fc9018c7519c215bc3ce95df1df6003c6ed408b8d02141a032c4bf02aa0784424854d011601942f5868300f61964410881f06f60dfc3e280c12b16145a03dc5eb05de396c138846504f10196045854d0ac212fc33a81550c920d6c1ca95510d1e25a44b591ff111a0e7403280370ef22ca49f994f12ade1a7c97295b5046e18f403d8290873b05542a6856117660e561bf81e086b716f40b2c3730009022e2a6856103c205541808edf004604240b285eb0116104a0b2cedf00460c0423582390ac2212425f86750c9215c4331868f12d225ac8ff888d06b6118cada944903361fdc3bc860529e255bc34f91ef22e218f4410881f00c211441ce876f263a05941ca83b7090515c601185610c92161c5ae8b0d16d62c8c82e83051e6e115c30288a9114e22345d188dd128a25ac0ba93210c4a1634297831e8a9b29940f0439f806e25a212eccd91e6e312a0f0c25d032612fc0f086490cc61a444b4803704ba008c1cf859d046e19742a68e5b24da0a222a6c649097e0784331869112d200dc0aa825d02fe008c2b8859519c10e7e12e802306020e7c2f5808b0afa153201bd1ff240619d4a5f95df006e3bea2cac6490cc61a4433a858b0b4a33222c5c6630d2225a49018675297e49c4aef80378c7a00da10cc6630d2225a48ff817f16ce019493887790fee08622b8c64903c2097425f815508c620ccada8f930fee1de410c80e11a490866331869112d2480c10c817f021e2744aef439f8c920784331869112d6223412e8023097e19d418081090b1615c41ad83f10b12409430285950eb60e7a2c5c25d00460c04084864903c220cc2c545ad963e3cdc5ac458b80462ebc1e8d24320450ef632480e107a107860aa825d03c20aa62b0816683c3097401181550c92162c2f58bb305de16cc045c57725de1b2432c823908d6076c0f082892b721494189808b08a212a415492c3077a16c22c5c25d004612fc33a81550c921a4c2c58b6b1c2236442d2c75b01d20e7e1cf95ca8b17055412e858b0d26008c25f86750c920f442bf8bb28b4749b47d543d192de219459c8d2707a233622d0c75b01d2530a1e8c3d10eb603a41cfc779073d162e12e802302aa0c042c38bb30d2625bc445867502961356087957a84bb055476f825d09aa44f42af85a10bd6168c0b444d584ba3b7c25f84d50abe16842f5858b0b47043c2d1846308ca33822d1c5eb0cc6066c4df88b72a3e34922d0c55f0cc63b7c324868f12d212b469244d584ba198c32484d48b3b1924331869112d622342cc8833199201fc61c459999aa3cdc62344d58d2225a42568edf19c6198c3488969095a3b7c4198d2484bb055412e8499227909760aa825d0933157c767425d82aa097432e93cf29ce48940ab960109a90ffe7088ce51b2231e4332807e84bb3b7c25f81550c920ffc36486050356162c087825d1a510ffe76f813f02aa12645fb8ce5152a31e41ff8e008933055476f864905de) (q (ReplayFast.packedGroup 6 0x2fa40facc6502bf1584073814182ea057c32786270c4a22a44538931128a05020ddc19f0cba07d4ac88b2107ba2eba0a0c53d27e2163a09cc0091d5a022c0118009027205046e981bb144e0a2465e41bb87ba3b3a0a0c08b02720d5c01341398012022c09c8141144e06ec144c3011a5106ee013883b0012022c0a08cbd02720c1428487571042196479b888d12d622a449885612cc6043c07482ef0d1a189c29c81bb0b2609e20ddc5611e6e22a44459663021e03a41798fa70b260dec6ae41418012022c5d941398046374a045c009011604e41bf833d1826116c0a08edf1a15050633b82db036a0a54877812b09b104e60048ead0117022c0cf865d0272050476f8c48828304e41bf814107ba0dcc76f8cd682833b7c6924139811619dc013883b033e197494182db06fe118409c81410ab6157c0958c908283322c653839b178104e6045802710761184332837f0272156c2af819f25060dcc6e78f371146480c130810f02824a0461741418b26393209cc19f0cba19dc16d83730a96118441d928308920f742be82ad1b45022e004808b06fe009c004883b06e604e465e823729623c8c0dd94af244a1bbca6f832d0282465c1bc8533056e1cf40ab8fd71b01050641d94b11e461bbc3bb874d0cba08dc19b413986e6026c41d81391c8e071c332814082731184332809b10763ddc451920304c2097c940810f035639cc09c962705ea551a09cc1390521050673981411ba5079679b80ef071d05061da92808013009c41e80091d520504011800908c6009c33188191076304c5cd8db7060a0a2472c81e51a160c0464e84570a1208143ab83851042207471486330cb21fb43f88e99017a14ecab788fe83cb396418282d7022e22d447281e5053b0dec6b242899b6e0c14231881908ce0a7468582390cf20c047748c9d021e115c10289af0706159c2288e79097e0a2214ec4671b6e0c142318819046a0b5c08b88b1116a223447294b9067e327415182370cba52c479187690ede0a744e4880d09350a766db8e29066e4b5429283832331081611988ab297105060048027107a0dfc7544009804e00240a08023053a0c0441e88251076026c1ab81931b9e32e410283050cb2528c28441c3907a209404d83571afa064c6e78cb903863e9a14ec0090282008c013883d104a0d5c6e78a271a49070e8c7888682830de400480270cc620f4412883b013635f400681c31d1a3b7c6928141197219d425f94b11e4603fc26941418cc612b445181408387156c2fd868d12d624b44a181c319721974a588f2301fe1d5c3f186ef0bf21ddcadc83f48387156c2fd868d12d622340a0cf3706e6373a079c55b0a7d03c620d82f880130024180800908c6009c331883b03ee52c43ab837f01e2099407980f719ae396c5e8856101d20ecc0a7808907760a747d384bf0e72331207bc561144e08642bf40f3804e20eca58876f0ed23c8c32e81f7046e2c2c59b841301ee126c0a090ef01e64eb20a0c1ab036a2e0c2338421101a23ea07bcba1066e1fd45ba852502ee0c4cad88141170503c6a5887690eae07dc33a81f300d613dc07b851b01e2158415c8a2703862fa215cccd719de0c140748453207d070e2b08a27051a0dec69840f18aee2c2c59b8b7503864d6430293ad01e1070e3fb880d03862e0a060c46310324c5a004c0c10012035c09f81090205035e07480e718c90306060837f1615030623180270cc6206441d837f00462d6c5908ef3060a3cdc22b8233114622a444691fb088a480c46e896b0706030459b823908d619e4228813708261a349d684bf0512154c2a8878901ad0a2606991ef22e104de32c82892b72035a060cb2108ae555c5c1904108ce2d1c241842106320a0c5ba407580d64c42013c0271bf20ae401381370c8a192c32380c116062ee4605819f060215dc60a8bc92afa304403580750bd60baa060c1370572009c06083950c8a067c7564395859e2e6c1808d0b06a755f475440c1804e0304ac88eac8183009c09b82cf060203042a383bd05a1030601382b91736342c03ac0270572008c09b82cf06a60c1411b84630c8e187434082d7022e480c45b8f7900ba25a44df87f70ef21a4c2b388491e46030473a80750335030633a8681297601ac06084fb29c50d4e3238daf00d60c0466694bb006e12446d34137804e304c15c8027072a0d4c1db867517360f042fb8e99032604dc0708d0a87832e6c01195590352033468643b7872a0ae401383b686a70e5433a82b9004e0edc1a980270572008c1ca83b717360f0464e94b9111a25ac0c98692878319d46da8db918ba15ac29a88430f3a1de40ac8d932b961d5c1ed43b79d52064c419439d937e066a1cad591004e3ab41ca8675004e0e741db43bda976342a1dbc02705720e541db80232ab2033468543b7804e0ae45cd439d8bee151c74c94bb026e342a1cac2b9004e008cac88b9b1d5a118c6db8c9d0697198ca6494b90bd6151c26288a28573009c6fc802705720d2c32280c71d590d2e76f80271a16009c6098027057219d41a583539d5a17dc16d8e988697576c01382b9067b3ab442192831cb10ae676f80271a16009c609833d0c8e192c322837f004e3aa4483877f137e529c45b8933035606d4a8f810f05721a4c2fd834a8573159415c83531ca20bd473a4353846e209433a85772976) (ReplayFast.packedGroup 6 0x1fc66e836319a10b86324868f12d622344b491ff2406577c77d81ab0fee123c170855f10660da46eb962718e10eae1b9859c872b3cdc6e2437788ca4a921a5cef519f10bbe63b8caf03f23122126cd291c263b1c0fcc461254900260048057182501d6048841b04190026004813b00e902765cc94b91b6901d603a800904b20dda03ac0571a16015c126821103f20bbc1ca834b00ea15ac5c394bb28ca027203ac057049a01d21a5c05704220d2c5c394bb089a02721a5c05700eb0844340869300ea25a2108c83d1d5107e602b8d0b05de093402b846506960e540fc856b170e527404e41f980120d94126869312d2480c01b82112bbe12fc24080c303f10d2e0118c9b173236d4325834a873733342498457048a340c0b58268872b0a541de8546813b119404e4151911a05421c7cc3f1eee33a21bbc0571d59042e0858692843332747bb8e2883eb19245ad8dbd043207d21aac66300fd0c3e1aa86c683e703a432494c51e6e189c45489310a7a1d6c7674057801204ec02b41df96223ddc5a6405780ae2f440ef82590011060e378818283bf077c02b824d0135077e126866500ae192417780230aae1a440ef896b12de30c45868beb125a222c432838e83bf1a0417786490cca1a444b480750c921994348896b111a008c02b81c397d23cdc5e0405780ae20ec004923d0386015c1268048837703a42b08fa703760ecc67796471cb5070e02b883b001248f4126800903be015c177802305ea0d9401182f90ac219940e18e73250222d44458fa71b01070e2b0883b00461924232883d03861124a5881f30eae0dda17ac36505f211a42b0883b05ea08dca588f230eae1bbc3bb830f0a660ddc72381bb1b010dde2b0883d1c8606ec6be42f99ba620f46e742f5907604240e184831ba6161c2108e47026a40641418d808573068c80541df80ae0bbc126835680af0ae40ef805705de008c19d8843058304240f042b98582077e02b82ef00461924004866503be1584348896924064a0417a82b905f2192433285610d2225bc432888b12d624b41c742f585ea002217cc7671b450ae632486650ac21a443b382b883bf015c177800903be157c17a8bae83bf1994324869112d2480c940805705de00243b38b8280af09340ef805705f1077e1bb856112de2194445896b125a19241ca838f05de008c0ef8cd6872b09340ef8d2486ef077c160c2ef166d077e0ef824d05de0b04011837712d615844b78865111624b43248ecf1ba60e3e074875b0a7a052c3db851b0a590dde4b4868100eb47fc77d87f729161de4901951f021e577c0d5803700ea0eaa160c1df0ac225a4177802300120424160858720450b0608492032a3e043c01b84bf1f720d94061421182c6135a0efc2ef03be25a45d9802323fe522c3bc92032a3e043c32e85a283f344240fc8fc883bf199411a896b111a25a48ff9203049a0bbc011864900120ce42de85ad0abe2ecc40c95df2a3e522c77d81ab036606b408787790fee077c2c58a0b1f5612fc10882c0867b11bc959424d86d60022094ced10499048e0918129005d0c0632e94b12c4a126a17cd59505f1015e33280571e123b3a17ccf091a490bd641f852685df0da400442eb998a0a0c66b42b992d2480c9408e6e80f73ddc79b8d9680af1994324868f0d2201ec02b42ad9eee3cdc66542919eee3cdc6cc41db88da19dc2a081db1fd208e442194870a6a20d40698803100e1144200842702860e02146d5c90d150a263ad821d8abe04ac46f94628283116ca47412b8c9224cc484946c81ef52bc11b84670a66161497f40938abe28ca036c83d19710196152828322d5009e33a83370fae190c24d80bd09921562004c0091bf203dc33b8009004e20ec324819f05b619740368bf500ca008c2be8589012631dc0a08dfe8127157c2b08b6680cb009c00480f700da2fd40cf865d0cee0b6c41d928306e604ac2be80930c921994032868c825701b407b80090ab6157c0958dec80db03dc0cf865d0cee11b4013883b106a201c401927d0f0e017c1bf808506ee008c084806d007d056691584e280cb25a44b59203111a4a040324139904e450a07bc0091bf2009c004804510760dfc0118bf516d2363c2b080e902b231dca58875701ee3774b238dff0bee0ecc09c40f78ac203dc0ddc0e91f4e4b7c4f441598ac23cdc454888b02733e9c07bc37b1a790116707883d1c2500260048645004e20ec410881f0dde0b44022802309fa08dc9848027001201141fc84fd06021a1c045c6490c3a304c685828d06f61822022c0271076002416886451042207c37786490c9601141bf8c9d0eee08dcadc40458c92192c07f8c9c8013009c41d80090116008c09c80451736067c32e8db7060a304c19e8c9d29721424453875711da056440e83db0fc6122c7144045827219dc013883b2506022c01181bb033e0b6c32e82892b2201145e080271076022c0118139250619dc93e81bb05b6067c32e81090512564402280f708da15f40ac879501d2158433b8835197231243ad83bb0766324c687814f1f4e12fc087808918aa09bc39b85db043a416a022c0e9060a0f7479b84570a1222a43ab88dd103a0c643f18c2f1e6e22344b588a711da22a4498888b01d215842be8fa705e61a340a086271cba14e424580448513067c32e867705b620ec01182191b7a))) (q (ReplayFast.packedGroup 6 0x6640bc412f8cfe11e4ad09335267e08e4363948701a604ba0bcc1790062564433d82db006200240f988430be6049e340812683e7210c33d923d05b6068c0f986810afa09720f9c2fb18fe05dc650417983e608c40bc4291864a281a118c00900620dcc118823908da210c3638ed50e2e095e055881d06520b9a118cba703d2095c0db823084af2cb40dc8231908642f20f9c0310d8205e61b08178833306a40184179833205e206fc7751036037a0ccc253006105e60bc803101fe192417b800903322cdc0fc8b6882f300c4004817903e608c42f9867f0d02210c16d81a304ae097630a90ac84633b7c0bc420f846615cc551864f02ea083a06fc76d01be1f6c06441f39dbe2e9a0bcc17903e6192433085f30d1e08364b5888d18923ddc67741f38c9219842f9868f12da22840fc81ad1bba05cc177417982f20f94324868f1e1256442a4417992d622340bc8cae83bf0c3419e41b38c2a42da0ccc0ff174d01464aa8126806301440ef803103e6033410682310c9200240f980210be619845d985610d1a25bc445803103320a4412e81b31a5219242f986610ac21a344b59229254a576c21f8437083e369212ec42d0c9217cc33085610d1a25ac4a19229046e0e2c29992d30606097466c8d271a2a03a43ad831d05024dbc34b83c684bb19242f986610ac21a344b5922912d2480c87192a5086e097420f83651b2109761b2825c852319242f986610ac21a344b592291afe331c1488d32846300240f98021176600c410680cd046219242f986610ac21a344b592291b32391467882918b424a92118c6490be619842b0868d12d648a46e98d291d9e1d6c074845323fa4a92106c2e103e506667d38dd2816319742464031801207cc324803104620a4432e820d08d61a540cc80b0841b00842f9836f04190a4611b846707164cbc912423183e62ecc2b086490012008433085f30d1e25bc4458fbf29b100c600481f300422ecc32486610be61a3c1ca896d114200c2106ccc72bb6353a03ac1b900e900c60488e47083a00c410681b71a5107ce0048bb3075608c465e856103e6374a118c5870ac20a441da8cb10be608c41bd8c56876b0ed479b864f2c8e36fa148ccbd0c920a441dac88d12d6487c76343ab8c922ecc00285f30ac21984346896f11160936126839586de3602126c091197a039c0a7420f8b1a10ec7cc41df80a2077c32e849f05c2083c1268009004219241bb81c904d2338c4b7888b0ac2335c7d3836519890936170820f0c920024010837704d20024010837704990b8600480210be61a041ca420f801200842f9864906ee0b8406680090c92083c010439590923c8c18dc42b295d0b8632e81f729ce52bc170846b01610b863318649166a157c345896923fe241c1b08b28850f1ff42e7420f86ee2cda018c20f041a05ac0d5803084d300f469241df80a20c6c17085f30cc61924347896b111a09a42af85610b5a2c8444686491e6e0d2c0ef964716a909a6170831b050e0e5413483950c92198c2f9868f12de222c08483ab18ca3e9c3248cb918aa20cc1d9c36518ed0eae424966518c909a632486630be61a3c4b491ff1dea53146d185f30c92198c34794c512d60d2c446951b02d607f46cb82691b790e5632486630be61a3c4b491ff1dea25ac590888d0be6198cb138f37169a2d3c210838b21020d2c5aa96470fe657741e4874f24950d2e4a1888d0be619242b981750c9e5394295858c86370dd418d855f0ac22eba18dc28702760b841ba86630be61924345896923fe3bd418d8e6f1066379218dc2e106ea0c6c324834b197220cc63b434b8cc617cc324868b12d62234073951b03fa193c0b5834b0b22390a1a5c42128b21fcc1fa431b8c920d845d7883316d10b860048154850f198c324800902aa17cc1bb868f12d62234143810927e615840bf9022850f00240aa83750c920ddc692855f106609361b08ce282ab2e9c0088005089501460288edf02a9082e189832d094505560048154836739c47628d270be6576a0aac36902a906b62f9820a82ab1924126412988a6107414189e90636036c221812880a305541bf8edf0cc619240048051035a3c244b4920323fe06cc1bb834a8367002468d8663250239920d6c6491cde117c0d685f30ffa3b720d6c6491a321524aed4051801206cc1b4855f0c9220cc07f805106ee338a028c6631e1225ac496896923fe480c2af8649106604fc66e8a871b12547c77d95df0eb6019c3fb81ab035a123c91280511bae036c29e851f023e21fc17e828521cd06ce07f83690c92002491280db03660ddc69241b38cc6206468c8ad11b86380c2a4823508ca0c14ada94031a2e1a3ca2487f7035606b40d9811912d61e043c1848f245238dc22992d506321f4c143425d9a4e07e470841559dbe0dfc00482e1072a1924aad85f30d1e25ac446815506e609720aac64903f20eac0aa836918f1055603f836902a90eae1b48e10872b556c7628cb100fe0dcc6e342e18012556c1bf82e10c9217cc347896b111a0ddc1ca855f06d20eaa1cac3730b310b86aad82e10766346c32485490abe3c24419896912d63814901888d06c24a041ca8c868767346c32495db1cc6321c2af883300fe377c1b08d9e85c3556c32483b305c215242af8f09106625ac4468e0506c60e5465743b38c923464621855f1066) (q (ReplayFast.packedGroup 6 0x1440d68007037611ac0188ead006220ecb2d8209854e39620ddc1ad006232741bf85f3043238a45cd88a702e62284125829c80a300c40d6814700121a042f98050828f0b044b5888d0431001e0d681bb107600c43d084fd193a342c12689551d5a06dc2f9834b07ae22c44598e99111a250c45088630ae605d43278a47092608242c68147000d093675684652b9a38a20ddc031059e06b42f9800900621a040dd805190920142107c3771a15083664f8377187d06ee160896b111a25a49018d0b07ae327c7bb8e2a835b00240188ea082bf12bc749413983724872018c035047206ec018883b08d604e4aaf944129623c8ca57922529ce1bbcb00877704ce1d3c22883ef14ad04e60048031027200d40dd812f107605e476a87f70cfe0b6c32480050cc217cc0af855f0d1a25a44b7894b111606b45908ca71dae06ac137810f13960dbc62a41ad92de222c4b58943111a25a4107836f174235b407394d882bf32e441d8179000a17cc33f82db0c9206b40af8eba835b2ebc0bcc373025d059e591883d163d04e6004803103760c9401a81390c9212ac17c806d0cc23cdc446896b0d1a158476f83568273002401881bb064a19241b980050cc204e42af883d0d1a25bc445824d06ad04e6192883b06e60014330864906ae1584346896912d622344a1806d1eee083c194407ba1021084148406d80da32f201ac139035206ec09c803110760024106807b006a31242af864902ce19842f9868d12d225ac4468943055a3cdc107817882cf33441ee923d19b900d63248c4719aa34642cc93c1006a115c2f988a9114e23744a2867b247a0b6c6708d110ae605d42c6852f28c501ee0048031041a192433282fb0be606dc0b3855f0d1a43bc4b5843f086e1184446922900f6319463b841f06d22c8203dc83b0c923cdc03d8aa30605059e0188009041a0bec0db85f30cca20ec17a81ad0d82059c458888d04a73cdc6e741ad84a606b2181c9551b790bee0048031041a3b0c41d8dc5195e0f7491e8e04841b20ec32482fb1a3619842f98d250abe1a344b4896b111a250c10689551892083c689420d8be61924330820d0d1900d662385f30cc21924346962712d225ac676888d1286255401a42fba90e105441d86490cca05942f981b70606157c34690ef12d610dc230845d111a0bec1998955191657d472f43339916589c70c42fb88420d8417d430390761a04a438165036e17cc20a82f5035a2554210861503d2170a17ac46d107619ec91e82db106a31dc17a8ca4835b0c0c45188a72406228477081ad08c205cc91e8dda860706dc2f9846d0c923ddc33d923d05b620d46ed8e3105eb1fdc2308ee682cf4a04770846123ad04e60dd816702721264004803109560c94aad86490d1a25a490180092ab600c40248ee125021184739804506d20bd41ab413983760c0c0b38031001220eca588f230dde1ddc3a586c52c4a197419280090d02203c34a80010b5204e20b3c1bb060619740048031064a556c324833306c615841a293cf02cd0d1632e93cf06890d8e346896924060124770846106c20112199d3cf00410c0e004803103760c94aad830309560d8c2af8ecf0092157c19943638c920d8c346896b111a32f479b82f886c71924024834b836e11948774303806206ec0248009006206ec1928303001200c42af84ab06663b3a19ec17320410cce41d83d7116211943248cb906965734194cebb12aa390a192c5f309550c0eaad84ab009219240db868d21de25ac21b846108ca223465e8045087a0d8c1ab41bbab2206ea17dcddd1eee31da177c28303eb0a9486f41bb86ea00c441d81f503760b8632e823708d60dfcaaf9287179a515c7819225086a4c54067936c837707d40dd800906fe00842f986491a522ecc2b0857f06d6384a0ddc37503ea00c4004955b10763c8c3f194b10eae19241bf80210be60b84b2381bb0be620643248b37174208d40db846507ae15cc87788b1117218b44a1945485c317cc004955b0c920b840ddc5610d1a25a490183d719ae06ec1bd8cc485c32cdc5ad8b7507ae114c458922906f60dac5a38b69050650b20fac00906ea07d4763837f0cc217cc3248dd3197a2ecc79b85612bcd07d6004837505f617cc01886631032002441d86490d020dfc08483032c8e18540fa82ef1dfe0dec1928b2105c23152192c5f30c923cdc45188a7111a25144b5868d0ac218845d043038be6198c324830300f647cc454888d06f60dac46e896b0d1a15845ad8b75168e2da422b82832b110c0e2f986630c92319459085610d1a25ac4b7888d11163e9c1bd833285f73714657837f1e6e2e9c454856111163e9c1bd8d7285df03a477942e785064062170c5610d963e9a160c66124e5054e0a992248463570423b417992aa333a01acc47041e3442018c03102f200d433f823104ba17cc2b080090d02210c16d861523c1097609f80090d02004401083a505b6042482f861520b908c61188178824f210c33f82db000a17cc0048126806b05e4324813f02aa17cc2b086610d1a25a490180310462210c01a81a9058100d6421813f21c606a491e803482ab00240108154846300c409f80050be61a040048843228e1854113c67b05b506761c5819d21e24b4c211822683e707a44eb838b08420de4af0417982f200c4421895500120666340847282f3) (ReplayFast.packedGroup 6 0xda400f806f295202aa078c81308ea0002037cd2106d25934078806f1d9903de189832d23e103c6b26801f08520de4055806b846e52bc912815301aa018c0ab80f1049e01aa078c4cb296a11c404385fd080901aea57922504ca054c06a806302ae08b430884c30aa646f4289401f9b9634841b4806b1856007c7359557116a23941bc8e0b13ba35e2037ce3f1cd60f84705406b86d201ac00f806f015707cc65a406f88420e2c11b83790cba067429994af244a578c2fe818b118a0cb40ab856d0fe21af439e8fd11516284200fc01f1d9901ae1b4806b003e3b340d6806f025219ac233823501c602ac07b8379090203c42298f43026e11441c180b718e60b8469d40f783460b541bc8481212a03c620e8d78815738946ec83dd190101be09484651032119c11a8e0b060a1dfca4694a7137226f40d581b711ca38d41a092d501c60a8c1c18481081101ae1b4922501ea30aca57805506f2007c05580f100de04a407b81e31c1603dc3358465060a1dfca46805d137a043c4728341054652bc91280f500de01ac0ab808681ef03dc70541299076038a07bc77f291a529c4dc81b7245223ac71a8e9d025235ba078d225041603da055ce411af6107414190e10902038a00fcdcb1a42007c61580ab08da210c33b88350fee52143bc81a9247a0de407881f3850e3a92078cc8918e631440da80f08157007cb26846d108619eca3980ab106a1e5440e92890eed007eb26838b084206a4adf8379041e07cc1b49349091e215c00f8013283d0b860b9828305c24252174c28319810b869e490e0859f207c41086ef014d0b06178883480ab1974a34805482531d6c09442b1816a50020e8d3e702fa23e20c6c3830886074440e415b8506352a0a1c83f0a6e050a04cc18d107e056c975880901310ab640d9522853b006c11640c98cb2208c064830b2a510a560c48195005d0a4632e9217049e52c49328f22850f0f747054277879e206c821427584ea09dc47e425d8cda0832125c7fd1809086618289e2841b195417441db892e41420bbc56302ed04be0ed812e84134d349e541b981de546479b40fd81d21d6c07e88d4835b51e461541779f3603f630e80fc824f471c8ef84ed1ff101d60738d0f23ea4542016c031193a0024018800700a2049c058802d00ea20ec76a86c70e2e08e4236815fa512570440a87d50fba4d7440e40758cfe0b6c0fc8ea1052a38a433081932c4d00b60188c9d000e049ca43841500620024325815f03d205dc2f981ad00ea42dc028883b00620024340802d1c5105de0028ba71a0a394c08483a5036a40520afc64b082a10847508d0b1c5217cc0db8074824f0024028883b000e05e40188681193a192c75085f31a1606dc0af81e9024e38a44aa86150be641246854127824e39620afc00900623a8400381791a163274325815f0d8238a20afd65d050d03c607888f7028104e620e8074824f106403ac33d1eed014600381a9028e001c421895500a200c4004944d02be05e476a87f7024e05dc33085f3058206e44b4896d1296228490e8139172a532403a8daf06de357a0bbc009000e057c0bc867f174e001412e412780620024003815f02f201447298c8516f619842f994c9024e366a0afc147000e210c4aa944d00a200c4004868103d205dc0af85f3035a185486e415f82be34120bbd44d1ca632147288cf3058205d4952896b086e300a09ccc85027232520a3c007028e0bdc33f8176828f001c0d48146835b06e40db8cf282b720fc0c6849b0d66056a064c7eb0fde0322028c0510352001a028c007035a07e40284099900a026404283da83f3420442186c708423b543a98809013201c41ed86f326dd01460188009193a192c0284177800e00c4004868110860b6c14a8615034642b40fc8c7d02ee32520fcc17302ea388a0d6c1470d82001a0a3c007006200240a38c97187e06b432280c6835b210c0fc923d18d9056e3c5815a828f192c00380310012210c75082c112d622341c781f9247a0ac2058d591000d01460a38ea0800f01440048031000e08247504007800e00c410881ad041a11ac00380b100620b3c0188ea91dbe11ac11c82c112d225ac8ff888d120e051c210838b21020864125826f97363a646db8ef11939092e01883611bf10866aee87f30e9e0f24195924a841f19643f995e2841b001c0188009041a3a8410880310be6198c107861f04de092c679420d800e00c410681ad042200c475485f30522086448389bf116e24cc1eb829c849b15ac5984219843217cc01882d11bf20674126808a853b273c598424d86ca0932148cea9052226fc45b83d71a150a46483828786d237e2106c007006206b41088287059e08341bb82c112d225ac8ff888d120e0e3c66d836107350a1e6848c9b0c960dda10cc377011700c46854007800e06ec003821900620a1c343837f1736022c1b58df8850f00240188ea10be6191434088490636207a137d5811cb109360db83d7116638a46b28b9b1142101a125cef503720a1a10cc051043220ec003803100121a0432e881f10421da41258ea112aa01c40dd85f304ca1854685837f06962e6c2b38e790e6a1304287424b800e06ec0d685f30062342c1bf8e29036e0f5c5cd88b31142101c14e421980623ab4003803100123a8410781bb909207dc170405180623ab2003c031059e))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c6944387816230321b8ce990bea39e219ec5670afd0506473814086633af42fa8e908623192c3238c4086130144611424d8d223c24126421d8ad60382092c4570eb603bc10e404d8aee19d425f80b50a2212a40268525024a154216cc64b0c8e32920bfc17f1a150a760a38ddc852717d42b3868c84ff0654092829c829b182cb214147828e006c671866529520534149837f2c8e2da46ff85ed0bea38140028def028604c413f8e12852703141498e0500a617b4b0c8dfe852703140228e0f295231dc70982d90bd610bc1c685311bfe17d41498dee85b3192c3328b690ad649c434894c512d2363c90180050b8a577a149d643032a12fc0b0812525150536a54866505260dfcb23814d1bf22da42b0868d12d622341ba813085270c2414994a9018a381463b8e132b02192c2328edd1bca003c19142afa746565c4114071908611b40218533071610bc247934910120abc16c888107920a54188807085270a4c184c83b2bd20112149d4a90a620534332842f0d1e25a490180c51c26119476e95df0fee06ac01b848f24763794aec958684ff12b4451414d8c96191c637414780362fd401a8df8818711b442180c28063383c2b58b688037006c0188ddd018a3c4488080528063006c018413198ee534c6c740b9a456534a029ce051026000470987fd1bc9006e76f801b16ea04c40118053003608e405c883b028e11e40868ed50e2e4eac99a925108023eea0a3c375025d02e609880530036051c05c80050cc209fc1b793ab267e043c641864b1c8615ac89e814d0112100c6a0427f86ea04c20a3c01b1c8e006c098800500a6008c880881300021ff470c41318262006c5ba413180a6006c098814708d620ec084955f1906192c6cb80e50cfa4824a7e810f204a1a244d74147826220ec029955f295e515c10993148263014c00d8f110262033413f84332abe00440a3801b0526320a13fc3810263006c13f8849021204c464142938cc253146cb427f80a611aca5788492ca24894aaf801d0426566a0fcc5611c51051e2b08370826340bc07380e51b25014e00d8bff005a006c029814702622ffa0a3c83b15b904c600d8146825f391c41e8e4280a70cf400dc01b00a603162179486815b25ac2a2401b80a604b402980ad03f24cfc0988479266a008c11c8a5d04fe006ca4388430d8e031418483cc815b04bc029407ba11243da029cedf00f60e1c0568bb3015a0e2423594971e2200442178baf120e26ec4de886311ca19f4880854124122e0c0d5810f0ffa014c76b8b5b06622e8213bc2a7170502b6235949710763c44008842f0c960e541cd80ad06625114775896f11160b8c33e81950526482413b8ead021e036c154814a815b11aca4b8f1100220e6c32583950cc220ec217838105c60654056822f0bd653246e9439b8c960e542359497085e0dec3e3957304c636049c3834900960b8a1cac03d054e0e248808e6e871311ac4249496870f52a465e94a908d6525c78880110cc220ec217838906ea032c4df893306620e3c1c343318fe65774198953e871f17b46534389a95211aca4b8f110022198441d842f1092032c1c089bf12660b8c0ca8431015a1fcc11785eb070f51340c9868a80f701ec1c3883b000e2f042358bcc870f01442508bc084f31ff45c140cb920e32e2061c889070101ee76f807b000e2c2c003883b06ee09e433189550012192c11f868120be18546098c1d0ac21a344b5888d0386032c1b78c0703a6030c5ed8095147d09e64aa80070012192c3408c15184e158433083630d1a25ac4468f3717d6032c1b786151812074c13c80c317ba02547f64377800e026a03dc00706ee2c2c331800900f600146068be50ac2531203dc387001201ec424895520bd01ee331864b047e56d434787fd12d62234609951b02d6070c03d8c04870f192c617803d1066155c5814377800e00245868c15184e158433094c517d60dd40038b0d182a002461386610c961584348896f1116039c33e8c3109aa343a1b1c5f30bda307a1a5c56729890d162f68e328683198c3bf875b29010cf60038bfe80632fd40188df8851b0a343db4333920e39bc77a8cac865717b46ff432980a22ffa192c05116150c6e0168dfd000d0c4e2b5856118210c2e6de85f51b590c0e75e8cbd1de2374a17dc56118250bde3fe8ef512a23b5a17ac3050a110bc66338ef518b50ba65d18ef516f9034e11c8479021a3b5499f80d326690b861c2845b25aa263a08cc66b1032118418284531e6e228c90191ff11fa577c1c18389070e06ac20687f7105a1e0c3c0811885930704a8992b88397072c48042c7870a0a9461681c12a25091e4f493ef048d0a1615182848583005c00981ee81a7034c7774287850e0b0416482d31fc50b068db82c720010a8e15184eb024d0a8e27284f109e63fba143d1bf1fce0b2c8d84285ab0a3fda139ccd305d233aa00fc373003d082e0f8820a808718d431d82c1008508a633584ac84174e9c24441cf8c16073a0f9c229044a02d430841e3870a4dd20c5c67503aa17a200fc37f003d046e11280b32ba10466182845303ca06e4a8f875d050a046c08c83d4803f007c76441579a7e0e146a5415388420e2ca2e873d2a1e1c444e44137818226e2094c457292503c67068e6d054a35ea055c273267d007e76f801e80df03c4766401f9b96) (q (ReplayFast.packedGroup 6 0x4ec05085eb06d6054ca54820f290e08242348483042206540828231211243dc1a887430a02154a118cfd1270e0f141dc939306a2565caf1421181420894108860b0bb21d0c9c38351069e154a108c2c1002e570c844934721ed0826aae8209225625ac44681e8841f14c40cb95dd0fe608941e782c128fd080e6168d4c82a70dac050868108de0e2c2b4961903be0a54a2c88810dee3c9411281d90c22054c2419487055a080c4e493a30e3a144a104cb41189e5324695420387160acc1a8924d068e19044e941e983d234c20efc23d03bd005e7e89387010207bc48a8017214907a662a94d3168d067632385450ae64f7a050c0a1072e0d8401240a1872e00941b580a083330d8c258416598962ce4a5c8cd882ab159434841218cc200240b240a1872e0094090883b014211a4b2d40a182420ddc004883b072e00940aa8301014208c20aac83b005a48f404d4121801204841cb80250d020da41b2815507161084107905f0c2a3d54299816d061a275c96795e082ab0e5c012836902aa01440ce8843033106764aa8051072e00940aa923d0339079632594c70485078603d9386817302e427141c78c9619245dc41b3980625aa0d0c4ef223506662de8813033200020cec5bd10260664340861520be47b20ccc24b186502ee0e18c1280ef01dc05d418d88ae192c122416d87164934b1e41518aae0c4c5814033806617820a1c303176504861cb813b0049022e38f93a2804b00a414e801b011600940a1809b06fe2f4404d9647107605440e385bd20be198409082d1115d054617d8b0a8287050c1bf814308da20ec5e880bd03521184b2d85bd20be1a0430a8bd103d230bc602944d038243bc3da87b30f5a435c86c90db0dce0de40b64143ab2211b441d85bd0d0202f4021861520be2f44a4380c3246210848d3889d2ac6563c0f490e921f644fc85b82c503822f4a08dc5ed18150276182845703c900960458029053a006c0a8809d004a10842338bd8804b119c2108143071616f401287f32bba0f2c1e486f304060dcc3bb96250d8a203a012c5bd08ce10840a1811b17a21184330905f004a25a42a28eeb17750096210838b08ce16f4901825f035658f4247871f2746203c1e583c92a621b14a8081a106e6009208dc421071608dc07f83790cba14cc91294af2bc615b408d820282870e2c5e8818d12d215140a18199033a2f020cccc1b160a55f460f418da4064f148718b0c82cb1a3c2a48f091825054600d8029011602745e88c052b0230ca0a1c6610b7a192c77586910a9215ac2cf409d805216f404e4121985a482c57f408b80a220ec0e3801b005216f40f48051011606dc41d85f30d0225540d9411b8d7a4e8a05ec84312a9025e1c48d24806b00b45e84029805200d41bf8004806b00a402b829d003600d4a54837f174e3e8caad8d1b279622c4446809729a6371204bcc5f144e325a01ac02900ae02c4612402982ca0a7400d80571a3602f401a842f2952046c6e18cad060a115c79b88a3111a521c76284ab012e00a4731411ba95210bc08d883b1b8a0cbc1ee95e91961046e1978665290e32c403f8dc6806b00d46118be5065e0f7461381a9177903ee22b864b0cca08d43bf8907016e529c4dc83830356223435c811a817b015c750409d908625540cc4057813a03ec1bf801b053a008c0a88057085e52a442496470286078440c8209017a0fcc5ad40bd80ae008c8f984610cca08d43248305144e3cdc22b88a31152223447e867511ba25ac0c687f10fda02f409093ad1d2a1a32104c169164107860118dd3144e2eca0b3c1090c9213745d98b2116b603bc79b904f11462234aec80291705054602b815110760d6c1bf86492952591c1388663166e335c6248d1305ea3cdc3ab888d0cea20741ed896b0fda02f414981211a01054602b94a906fe21240a18023021205444b5888d03c24fca0a8c6491cd2077207dc09d053a08240a8835b0422015ca54883b08c2199421780fb27760de403682f9060a0f7479b84570372228c0f2828124061d5c12f8821035618c42c185430e860d246be40fb8422015ca54864904de03ec13f816684df20f42af826f0b0e287a13fca2718c5094e1ee8b5a82d3289c6324151853a082404e801b02d20d6c02b853129521184217815104fe32e412986650c92228c446920312d6097c0ee868f0356156c2f5822d016a0e6c73f427f80ae52a41978cbd07ba374a0a8c64909ba09bc2d68151176109be1978b5d07ba2c8a0b4c1690139084602b883b2bd1082604e829d0036015c21794871a4a19242af88331a5105a60628056813b00241ca829d013a05a41bf80230cca52a4b23826f04122e6a0b4c83b292e11b40a6c2111d5903ee1ab82f9022e121c4d7409d813a0dfc04e8009053a0e547d194a92c8e51347568b9b08c219949e580e12ab222dc47f85eb07390276004829d013a3aa40628531085e03eca2683b5085e17ac1b8814d016a09fc0b443b5852e3ab21d5cebb073717d474640fb871a0644a4180f501f604740ea80a3044902760048395053a52a41cd809d0a62513204ec0230cca02745cc835d09662e749088305106617ac02e844f170d027633293cb01c208744588505111a02721cdc02301850986230866504c210e445b864b0c8e26fc654948d19490e5600d8d0a84d30c441348b368713) (ReplayFast.packedGroup 6 0x26e442c88131e0d017665e80930276006c33e805d18ca114c07e8c7680bb198462e8c6d0efe0c1426a805c812719f43308edf0276484c00d8093046611545d9814702ca2d645b380cb1701059609d8edf0cfa484c10b8b6906822d6a0a3cb5306ba2d8c10c8b7a81272c8c58f8b111632024c58940fb802e320a066c3e70905031606680ab1e22051c0628edf0276006c07d816702ca44040bd82a71b3905eea6988a323fe3bd472f41679d6636fc3309445299103ee09d801b028e08cc0628edf16ca2e9c07d8b54828f329c062cedf018a051c05e8d51111a25ac2a28f1102cb2e9c0fe8ea0828f005c0a3888d12d6151409d81651e2200449dd4165802e051c446896b0a8a05943238f1108aa371c7038011174e399c1828f6d070a116c10241659e2238ea0a3cd5116ee3bc46cc40c5a2023c4409d801b0c8e3b7c65e866303be1a3c4b4896b23fe03140a3801118e2321c7b480c0828f3bd46454137818632f207dd10117462df409b82e881970304ac940c585e2317a061c7fd191502f609d801a811732f4645808183820bda038d63d091e022c9ad401780e20284127807101020e5c00b80290cc2006c05e8c491a1601fcb238d24817b0e5c1048081872e028403896192bba1fcc00b801b085e54fc040837907d6083a040c397014210bc03880bd2c8e093cb0c87f3002e051c23081970052198404085eb2742064412f9203116e25a44df80c30c96032c65e40c380e2591c1cb80170052198404bc1930d210206040864b293a438c90188b712d226fc34980cb0ad632ea040c4610cc216f4aac832316f2070414b817b1b4501c61cb80170036020403880a129523122040c01700e20284a54808106fe03141bc944d072e00a40a38461012e16f40ef8261021e0c8c0d5848f2c7a16ac81940978b7a077ca2683230382322a040c0a1295251341cb8017028e00a403880a1295216f40ef9559164101c61cb8017005216f400d80811c12192c038814701420dfc062809681030e5c00b802902ca17b40508081084a030c03885bd028e0dfc0628ebb01f65112040c397002e00a42de801b01420594062808082cb030c1cb8017028e1184038864b005216f405086811dd60c8c4b581ab111a541c0b5842f03e5030e038837f072e02840388017005216f40ca80c3028e11843258323035610e4087842507164eec247963d018a0de42d5871f1e2a0ab415740c3872e005c014814708c2192c19181c11b4502661e190e280e30e5c00b80290cc216f400d80711c12066c66b4071872e005c0a380290c9601c4061809904220284212838b08ce08ba061c23f072e005c01485bd0036030c7048eeb12d622349f994d319ad030e1cb8017028e00a4038801b1092030cac88397014210bc00b814708c2192c11f80290b7a006c0408167064607045bd40c38c9616f4aac9591010101c6325823f072e005c01485bd0036051c0388e0904d23bac4b5888d02ca005c061407184560e5c00b814708c202840eb84250716192c01485bd0d02119c1178071035647cc0c98323143e2582117c4570b7a1a04117944504f62582117c64b1dd655644b493c5176508ae1cb8017028e192c01482118b7a0654aac8b5a80e301c41c041d7847e0e5c00b80290cc216f400d814703ae3824775896b111a0844a6493f284230e5c104c0170036335a0ebc64b0b7a1184104821103ae2e0a108c64b0b7a1a040e0832303ae2582104c4610b7a0654aac832303822d3a0cdd4c9166d06462f581ab045627fa0c4cdcf0ad62d6a0bdce71170a06bc64641718c9631920a9c22f044a17aca054143897e0e7a099cf091b6d04162af963a802f0da41b28016814b11940cd40178142005c052819712aa57743f9909d09020f3a052c01701421a0405294a9020a3a540998960820b02940508017020a04ec19c949d166e1994347896b111a2e8459089e116b62e0c0c6956708ba05c40bd81908007577c001951e814b0284a5481430142005c08281530cca0dac104838d04220624a6285670ad602947464211814a0c2a104c19503ae077e1c78cae83af1994a6994c5114615ac9018ec3185a39ba0cac1951b8906261c680a509fd054e0a18017011204ec0508e0919ae31241c680e529a622a41b5888b03ae053a0a1c0a12952028400b808903120e340a9866506d6077c4b4896f124a050ca648c55197215ac05282591926082465e414382a61994050836b03be25bc492896b111a25a40c4838d002e02246988dcf0ad6029412c8dad0286082639384f9096a00da0a9c0a103120e3400b813b06220dac0a981d703c31a4c4b5888d297231220ebc5670ad6029467f41898142005c08281890cca075ca64836b03be25a490191a483bf1a4c347856b05b1075e0c480a1002e0414a268da31b8a11748d74105871610940824189802e022409d815306d606246218d1901ca15ac1df41898cc206220cac5ed1b7904ce1c680a5826602920c8c323000610e20c4d4c91891054e09d8cd6820b01ecae84017814210bc09d80a1020a08b41178189032a054c03d801703ae078448a86b30e2a2b6c7e84153814204141179215045a521c03d80a10322065409d8209198a054c0ea8133821204ca0a9d4451ae617b4ac08d468103511470485ed2b02397a03dc38b0ad2077c14a401783de005c040807a820b))) (q (ReplayFast.packedGroup 6 0x489408e8265016a08b404185108103018c00a801700aa52bca73922505220de40c3811d0e86028c24080f50bd60da411680d528e207547eb85f0802b02dc05e8665036602040318017043202a42148433016602d40d3818d0cee210c1b48135002a0494183807f1ad5069e75d866500fe0da46f883e11ca1063605b8ebc816719940d38eba8153086405e81b300c617aca4380a9016a0ac40a981d908ca4ab2054d487017a086405b86650366020403185eb002e0cc42328153016602a40c68217034f01fc1b8418d88ce3c7c0b581a7031a0e449e288a282a7192c3328153045a05ac0d595cf0319086605b8ca6842f39746b58283082e4384ad49031277e4e1a0e7c69101d720cc07540b780c617d405e81b30102114c10b80b7043210542148433048a39bc0e78d7c848b199403f82448433521c10c82b0848b1054214843303e508666a888a3240606ac0ec81e32bbe4ab205bc081036602f403185f5042e005c65c80b7197a521cadf884308660da409a801504d102de3328235016e10a42198c8b18aa247c13840b788a60da41588c7703b202dc1c28c8a842f199464982039d1a01fc73c41e38cca573c6a840bd8022344c05e82330366020403180110bea349468081e3290e34a4331820283c7114c20a8429086633e417581e28407114c1b482b119c6076405b838519f106ce0d9866500c6077c1018ebb1d6201fc10242038cca17b4761807f1d4106ce03180111c11020600b801119de1994641806b9c8601fc71440658cca06cc347406386fe018c00b806b0cca02040d4867708da521cadf8843033e14d42198369026a558c3228779020a080c0cd821718a639bc0328c74842f1d6c2af828c840710540f941259ca2357c0928df083e7114c72c8c9d1aca3a640e7c38505064dd2082c1050539049615283d2820b390c64183dd1c51020600b806b010252bc0b5922501b6018c0e781050cca08d4168812508ca07cc1018ebb04223a32101c12505a20a5c3ad855f0256237c4f48203042235b41b28dfe8407356c1b28dee83e7206422994af002e08dc754826f09b20a5c72c82bb0d1637e41c2896908d229ca092cebd1d5a08447484105843238a2040c06b027e005c0408105049632e2082c06b010204fc00b824b197a119413d8c9c810301ac09f80171c8e390c0ae8c8280d7018c008806b295e48940b580db039e085c685406b80220da46858c491a4a0494671406386fe005c0088203020a07cc0d4955b00c6091476181a90d023b3c75d808100d639ba122c453244a036c3ad855f051204ac46f89e906f20da469e40639c8652bc912806301b606a43ad855f025626fc71c8e471c66020477d8f9b1c321fdc14e8429261d07ce6778d2508a6489406d875b0abe0a2409588df13d207ca0cdc6650c9203bc9864105802e080c3248261048a19940828cb903363aea082c203020a005c13f846d290e210c214843306d204d4ab1826884ff32f4232827b868209c61b48c76833703bc0cd42618406004400b8cef1a3619843248d251892344c2af961727cd080e1bf8203002206a4685826f1d42098474c426f8d0201aa130c1a91d5a020472c406b86f210a41b4806a84070dfc00b944d032219941228261290e210c2148433026a1a3c87a89690506480c1018d7284d3322c62a806518ed0986a26813f049632e465e8369052e31da125c665289a1a3c4b5888d09be35440ae8eba8117329c0458cae848b199409f8e391c86320c347815d12d2391c9019487185a10a470c4243854a45aa118d1231faa453c1939104845f1924332868f12de21944b5922908a61584074875b083e27a4115831d0f760efc21f84ef23560c8a0cec54512d6250c2b98017033a16341d183a705fd08ae2af84851e11086671982111c41085e68982111a01073ea57922500c6028c1278265039d0846324855b092e17d4108896b0d16189c31282ec842324b44a1862a841f034419b42098bda3aea102c5ed1d3107ce6718367198907ae02e902e83cb192426e410381ce040a0ebc561028d04a64dc88b112d604a4347419b82fa07920cbc011166d0576332864b0d1e0a5c075415582aa03ae4b492032bbe25ac446864b08ae0634ab380eb02ba000e90182351032119413a800283230044685417b8c96192461f41679146059690191ff02530b74aef40cba7ce4fbc09440c5802e365a05ec0111891016e02d93bf09a1004605580108127042482c805da4c63bca008cedf018a01741278f1102122e9c008844080bb017412780c480bb3b7c02e8093019602f42b09101054e366a065cb5d0ac236e2049c05d0196059404994d30ac2228c8ff8ef5220239620b2c05d09c23b7c5d940cb80ba140c76f8b2080bb017406586611dbe005c0b28d9716b607f46db41658c96005c5ae8db91b32051e0f586908197198402e94c50c963b7c5118b9a80bb017465e85bd10924eec061881323d502f676f8b5a81273b7c5d980bd1dbe2c8404982331dbe3bd44dc80c102762da2049d10117050176062824f012619f43308edf0276484c00d805d0466051c0fe81651b6a37dc0658e5682cb192c0d7803d1b09051e0a38eab1ba20aa4a6241478c9615ac0d7869103d636e202ec13b003619f490980931dbe04242de8cbd1032017464d8c6318ea39bc921845308b60ccc18287fd070a) (q (ReplayFast.packedGroup 6 0x446948663166e06bc6244037810600dc1bc8015049e004400b808f013e0a0c624840b1a15027e61a955d00fe32fa047cc3b19e20d546744083844e005201bc0111a49005600a8dbd011e020c01b8647002a024e1b58b5b1b6e13746c7408f86fe020e00a8dcf0106027c01b8647002a00440478b5b061606542b581a91ba6050c0ee408f8022027c04181a9244a036ca57816b006e199411a8647002a2d6c0c48a791ba608740ee881908ca48449388d8f12d225ac87784390efa1dec1b292031286044408a8d31077e02540478dad02c600842b987f9037a24642c684110125020e00a8dcf002e005404f80a50bd6020c18540a5814a00dc3328647002a36dc2af868b12d247fc7be83691b1d029604f81a9002a374a04fc0151b9e005401b80c50cca027c6a8888d12d604ca04fc01518c9024ea8f8521022a0d7a045c455012500de0088cd7002b0294045809f006e0054008801700aa21241bd836b28ae344c87a907d022e0a741418d36814b022c01b80a50ad63aea052c0a90116029404f9225002e015401b80db143e37fc1b295c51ad902de3a18348815300dc00b8e32814b00dc0088d12813f00dc0088d130116027cac88665194e534ca6294c9114623fc2b085eb040a47fc74d80a51d25027e01b808b0022344c332809f194a53142b08e96813f06bc653408b802a00dc5d040678aca073a031c75b01d227a201bc0150022005c01b884900c608dc32e94af244a0dec1b5965129623c8c9dd945727520ad406780d10ede1da452b845108da019c045907d022e009c029408b802e015467782eb198a338c1218cf880cf2dd49128849295e4eeca58875701b605ac1bd8b4728be2e0a031c0371092005408481ea8073042400b8b2b1fb633a42b09058806f00dc00a8011002e018c033808b0072349433281a90c8e3b3c04f85ed0042058c4b484870d21027e3238665244a036ca57816b2ab21a3c707896912d60d940b19229128635f401089e90ae61d5c166858e8073018c05b856b00ce489406d86470022005c00a8037035207744b7888b02960454088814f12d6250c9148969043a015404594af02d600e42f6802102c602a44f4875b1d5900e6901823508a6133c32381f12b8a02a440c84652bbe09d404f8573037a163401c836c816f018c2b580170022005401b80670116114c0d48d29016e0d9467180fd1a1502de008801700aa0bac873408b9c8606a491280db295e05ac323856b19de08740ee829d12d225ac4b783651286222c0a7808b0295027e0b18020811747fc901856b0c8e391c54d8d4124e2577ca45808f02c61c0c3bd80210bda15cc0de850d0ff2163406c86e10699019e031801100ce34943328cb9010f121ca62406780c615ac04f86650c8e1a444b5888d12d2480c0d7821d006e04c412c830300ce49c4aef85eb1f4a077a033c0630c8e027c2b586650d2225ac4468969240606bc00b8011006e021c181951f0222058c33286470d2225a4901951f2bbe019c908877b24e21c0c40c8a1712de219411a8caf011615cc3fc81bd085224a40ce923908220f7a04fc063002e00440438c49035e198c69482591a16032c67140879c8633bc33281af1905018e00a8baf002a004459b8063010e10cca438bb316d211941a08b9a810f018c00a838080c7005c00a803700c60044a579225166e2dd40c394e700aa191c34083650352021c5a38bb312c20a0c23290f50902058404f80d11f56064c948408786ca489406d8b471736064c3ad812b11be27a2031c015175e00540318b210cca01fc5cd4063802a065a01bc011010e018c01b801503e2005c02a94e7244a0c5c05b884906f60daca588f2327764ea43b794d5056a02fc3a08230816f489406d86471a0238847468665043a15ac6f7869106ca25bc3a18d5b11160a0c0a790eb21ea120497440b385061c9c875408780c600dc04394af02d6489406d82110c8e17d419e80b306ca37e2059c5670c8e17d4332868b01b625bc44594c11ac902a670983651b01021e01b94af02d6489406d82110321018e00a806317210196265818a80c700dc00a94af02d6489406d8211173500de00a8011006e53bc2fa84ff1a021994a4494c4806f191c00a8011002e00dc0318065010e5324085866509b5021e61e836b0165019600b801100c6191c05484531926042c04984c680c7191c58b8b2f16da115c03240378c8e005401b8849016e018c2b3810b021201740ed8c9c80c7004400b808708a6018c0498b20816f21240e940938c8e01960be806480c72c3c7ec8b3102fa084201bc0930ace0a7c32385670216005400880b701aa02f465c85670c8e1994345896912d625bc492888d067a04c42b38037096a018c1b281e881ab159c32386650d1625bc492896b111a25a48ff9203067a042c05e95df195e3bec2b385c9197204c41b2806318a902f62b38647021632f205bc6470ace0782049c0150022005c05b8843170e024a043c087162902de3239551166e1a3c4b5888d09ce2ddc5b9815d162902ce63594a101c102a663d8e1f16da339c33281ae810f2cac0cd8b6e81032c5461d84dd18f9018e04a872709f100561bf80630bd6005c00a8081010702d411b94af29ce48941328291030e03d408e8083085210cc109847d0576114407b81230986145404380a38e2a0df2041d4af030e) (ReplayFast.packedGroup 6 0x35446d740698fc603aa01ac5c507c5004e01a80c506fe01a40978379002501a61bc8068802701a401a80b3018a2ffc0d48012818b0da400c40b388da0dfc034883b292e521c9fc83692776558c7148d4100d20dfc41d8373026a0da414e93bb1f82088c0629327054a157c70b406986fe02cc1bb8069290d02ce1bf8069072e20ec9dd80b32abe521c1b4848300d6235c024806d06e6011422c823508aa04d407a82f880d30e5c1bf8069086a0ddc41d92830352004c01a8c2480d30dfc41d80b300d231541b483731a7a359469883dd1af901a641d837f016610a406c8f1106d20e5c1b9813500d2012403682f9046a1154035845d008a03d61c282831e7e0e5c18282ef28ee0adc3ab84b680d739cc41e8e6e80d320ec1cb8373026a11ec1bf80b3085203641b48415033e558c33b8659106a1fdc07a80691b1e37946fc806b1bfd01a60348dbd1b460af46a8406985060c1403481f281eb31dc63282ef1915036641d8369072e00d4255846d2ac60dcc09a80d901ea03dc1778d7281ef00d470240f5806a399206cc0351b89031687c868921f502fe2298283083a0ec205dc45501de1d6c123409b870a0c1414182a5082e3dc4311406b88a60a0c062403586d20dfc05d806b004a00d4036809b025e192c06c883d017e384a06cc03506fe02ec036806b01360094097864b1c1e02feb2e8edf009100d60358025017602fc05d806b0b7a05e41bc808d0c9600d406c85f32cba06dc09c8d3c81b302ec035837906e6036205fc01317fd02360098bc080d720ec9dd806b01ea20f441d837906fe02ec2de806d1ce63604709864b08b60234097801b12aa0124a2281c121de0dcc61687ad02820be2046c06b01ea20f470983791b020dfc7398edf017e0122035c83b277620ec236949706fe02ec0358373020a365a035c3790176521c20a8373011a379463b8d8f1a7a0e14141806b044e37fa046c0bb10760de4096846d292e0dcc09a9487082a558c07a80f701f602346d183dd1cb102361c2808d0e8903ee6628cf905d607d207bcc55189202fc64540f590764eec07a837f1cde0a9c76740f590764eec41d837f1dbe11b41bc95631c1e20ec236949706fe390c1b9883b08da525c1bc837f026a03d473780bf1af903d66618cd505de33da075c5ed26a9037e212838b07b61fc4ad940bf882e02fa06ccc1301ab2f045f48bf517b60a0c064c30500d103161c2841703a102fe23082c681770dfc0d480bb06ed02f640c926081770dfc41d80b381fe0a42014c09300120054612837f002a024c05981a9005204844b5888d06e602ea059c3690166024c05ac015182502ce1bf801501262fd4619832f185d02c600a8c1318662f045f481c302ce066a054cbef177a308c60b80cb17c9029600a8bd0813f354474d409386e60042047c2291145020e1c284170105021e32c82cf01be032203dc42500f50216004838681071174164407f80120c22035c45526e901a622b81b880cf158c10a405383e202c2028c151035901360f8831a80732ea41054037861e4cfa016c3fd035900a600981c6804b0e5c0124019872e00a2003c1f1000d00560f88050802707c40164011802600541278171002219640638019006e00e404981928073004c00c80150cb2031c1278011006e05c4332869112d6223400b8db716b631948a88d96806f005c6658c37199a33640fe8b268033005432c80c700260dfc1b48dd31b6e373c1978d8e8027013400a824f021200dc01c84570c96004c30680170cb2031c0298849103e20843f5837b0f8a1efc042801926a2130408785170112019c072915c80cf005c03540538cca021c0c98066809b0dfc00b8015002602d401b80390c1a1994127822706d20414034846502a610a403f804d0852298c029800107c2506203fce6f00fe3962034cecf00fe3ab2033c64b0cca1a444b5888d1e6e3ab40758ea88073004c01c80150cb221244108769103e1fbc3f580690e6a019c306824f002e130428b837b07d6023c641406786fe00e60418015049e32e400b81f1002a16041278037002632f401c94bb0ad6199464184fd193a32bc348822f02ca25a201cc015049e2c8400a8037049e32f401c8369197211940334039802a093c64e40138072027c00980370cca2e4447794c4813f027c1bd809f006e1994009834b00720054127801710921964a35810900d72dd45a391f300d5027e00a8659018e00dc01c80130cca0d2c3258baf176609b4332834b0c962ebc0aa8bb28027004c1bd801300720054127801719060054424824f002e04d4047c10918aa0174035c2832089004e0098039006e00541278cb90cb201ac0638cbc80d7093c590957d0765004e00a824f192600541278017002601ac3a18cb901663152035c015049e03ea01cc37f0071016e2f582a280274b9c9e48f1905320a6c818801900b6004c35995028073020c1bc803880cf0d0463b4039806e005400b865928d600e4035864b0e8604fc332808f1afa36040338d5a811f1994141820321d61c9c047942121cd023e2f5819b1d5101ae01c866500d500e61278c55049e32e465e8c930e4e159402083690efe31da01bc0372b2200dc1bd808f002a093c00880371fca042442480390cb2005ca359045050630d45928cc703fa32fa047c37f006f004469280150cb2031c01b8015049e)))) (q (q (ReplayFast.packedGroup 6 0x1c5ca439335267e034c1fd84010046494422893691039006600680290c9656440068019006600140084033801a002403f80c5174e08745f740198cc211543259591001a00640638659006a00cc126896b111a3544599843d1a0500d6330864b001a00c45b481471bf100ce325800d043a25740458ba0803319843259591001a031c32c82090d1e25ac44683f71aa23a5c0738b9e802700a4006c00d00ae011400c883b00921254050400d8cca015c022883b12aa006401a801306ae0284a54806d001a0be41b08005090e053414e806700b9003600c805700260d5c243801900ae004c1ab883b008a00d405094a900da534c451920324160a741b288d7001a19944aa96630172043c2f580710956021c035845d04be06ac01984bf066220f41d540338cea0e4c3cd8032810f07640b6407180ae011441d8955003216f4104883d2889017616c82090afd015e23680451076525c0504045803200d4097883b008a00d467795bd0035011600c8035025e20ec91e805d0cca006401a8013053a01140028e290ac219242bf85f3068a2ffc721824f00ce320a022c05d006a0a7490588b1111a006409780bb29a606a46414019808a01c4b23803506d6006c01294a90032198402b80a91c12342c2b08c4901720dd466b4071808a00d4677836b00350116022836b004a52a401a829d003201c41ba809880e30dd4ac8804506d60094a5480a7010e00d414e846100ae00643328013107602cc79b88a3240630b412f81ab170610bc06f838b06f601c2022c05d006a004c41d80cd062a0daca198005008a0a7432281f90afd033602e803501760dac14e8a271c5102ee01a8d9680bb00d40098b74808b0d14b258d96806f05646a84035806a017401b8376806b00d402e803710760114a2082f8808b017441d8035277600dc035922501b652bc0b594b10eae01141b2945f11ad01162298315006a489406d883b29621d5c06a805d006e004c066804508d60c14024831f2a96482a01ac05d006e01b401a864b10760d9406a805d006e235c0a680bb06c20be205dd151114e23b445488dd01ce115414180bb13d20c643ab84431042207432c87e3075e05f475d403580ba00dc036864b01aa017401b883b008a053424391511146223490188f112d6482c0248f112abe12ac9dd84150866298c330806b11ae0004346838508b60a9401a40d580ba00dc0098356819719843318c2680bb0dac02e40b380262d6a053c0131641021e0098b9a80bb004c41d805d010e592c0fb9653000a1f8c63b80eb1bfd021e043805d1bf215846c78397014e01541bd95c51a79029e1bd805d1b1e004c6fc858902120e5c41d813505ce34f202ec37b06ea0172030c8191f5d017601b8007010e017403080090376029c5e885610c92289cab5857e80c320ec02e94b10ede3c8c32e8237072e04d40438013049e5944912945727761fd4a6a80cf056e0184235922501b6016423d8349198a045c50f84cd20d641bc83690750ace2b8a02ec037000e017406a80a7800e304a02ec08710760e5c09a80a70026042401b805d01663c444098001019604dc65740cb8206192c6db845504660c14a5c80e511463be480c8faf05063512059c013021205fc1759018814f20ec214955f01660176053920b11622234009864b00ba0fda059c2eb1892342c0648cd681330264053c1691939026604c83f31b6d023e14193e8810f021c047409d860a3eba043c037000e004c41d80871e22557c9dd8ba714c6000413c8bb2811f004c1cb883b01662e9c04782370cba3c8ca58876f2ca2083c91b408f802600dc05480b3174e554404e8bb317362c845d080f31aa2023c5c8409d8026527401b80a7015202cc0028235000e021c41d865910421d5c04e8bb310322c845c1805d16b611541fb83051e0902ce01b8007010e004c41d93bb04ee2eca054c013166d029e0098b68813b00dc00984670852029c5ce8b23013a2d72053c23500262e6c4f08b2102322d6a034c65b251d01368fb83f6806f01a401b883b00d2013433f82db072e2b74ac88013014e02a400280ab17d200245e08bef181a308c0658c16815320ec0348ed5021a1c5c11c846d2b2216f40af40a7907601a4026867f05b60e5c56e959100264eac9418bc100a2417c053800501523a82053c66109c625ac5648c1c810f004c58540698166510c034883b08da02cc0098023008619eca398799038a20d2034c0b306c2004c05980050cc2008cac88069166e31242638d0b22a222344b584e3010e3822034c83b2b2202cc0098005004601a407a84fd014e021c3ba881d0fc603dc0ef80d881ef19840758dff00ce3a6207ac0692b22383c65c83f31d510366282857f18ed01a600980b3000a20ec59080a7010e1dd45d08069103902ce41d923d016603640d48c4881b302cc06c80f5035215ac0098c7700ba287a07ad591035232e2059c83b247a0364ac880f5018e18c432c80b319ae34946718d130196342a059c64b047e004c33280b3090e01741fb88a3111a480c4b5920b09c637946ff8df90bd6117407981e30cae37ba07ad591002620ec8208380816708fc05983a505ca12ea059c665016637e42aa9151111a25ac19584e281b3004c06c81a916410366ac88013107648f45b48b9b04a62eba059d3cb269a02ca062c009179502ce22a843d0132) (q (ReplayFast.packedGroup 6 0x1e0028841109607dc0034005800a005400bc00103022eaa00ac0011c7d001625080048027489432e823705bd00460008010801f000453a40098002382a002c00500124894a57884906f607dc06d816b29624eec3ab800f286a000469d8d8b28be3782007d4af10924eec7918a57046e4894a58832d08a211641bd81f727520ad4a1a8001295e061c42493bb0b7a48940fb93a903de52c43ab816b01b60dec0078cd319ea517c660400f90923c8c3f181f70cba4c1c1cb94e706f60a649dd8235001e045c00088250b7a11d44099069211a0704008c15b1b41003e0008b5716fe2d0c229809a801300241cb884b000d00260028001049e003470580011a4200047528001046a037441d94af02d6489406d86671032003c2b9864d1d9252340bb89b90eae250c0048904801f000475b400d80022eaa004c52907d1001e127944128f9001600281f7046e4894a5794e710920dec0838f232776033c52b845108da50d40008bad1a4638340788d7b1cda045c0414005800a093c1cb800728fa000a003c84305210016a21800310965102001cecd00030004006801b002d00060088001001a0ca2000c00d005200041b58011000e198c0018005001e003400a800900a22e9ca628be4801f008c0088003001a00540048bbc8007001c0088003004600342de85f3006a167a003c0110046003400a80368007003401480070cc60034008800f0c961154347896b111a53a41fb95bb007605bc0018663001a532400d8be88007198c006868f12d2000419c8003005a2bda007c01100460232003c0190026001c00c800d001e3bac4b5888d00622eca003c007004600da009c01300470064003802306d60002011c01101422ffc0088c2f000204ec011813f00120084008802500362f440008c1317d20d94324875b01d22f6c022922913d100b609d8000804b00b4008c001001a0d840084023801a00a4006804300370d84000400f801a0044049800480030064003800100660094011800f0036003401acbc103fa304a000c00d0022003c7888033004a008c00d9101027e001400c800d054e204c00080c303fa3962019c00f1dbe2c2c0078edf00460034008910104ee0012011c035001e006c01280370066008a01bc037001a006401480091786305458680cb03ad00ce0068019005200dc0078bb3220200ca01bc0190c96192464f4033801e003400c802900220014004801b2c96204c019800112d604dc446803188aa10f47564023801a00640148009004a003c00d8023183e2f0c60a8b0d019606642b0803680470034014800f00924404007800d002200a4002801b0cc2008c006801900520024a2288130d1e00044b58137111a115421e809e804b12840074013803232f2007c01300ce009401e800f00620174034806b00a62ed2035c00d002a2f240fe8bc680d3014c57b4067806200341ba8010807b003c01e800d014901760078066808b19940068128805b0064619400f805a00c40078045001a2124004810908822e9a022c02d001a003c00880190161003e007964b006100b60078031005a093c0298bf4805b0034016800f03ca093c00680b4805b003c12780688047006432586471951003e018800d002a0024035800f004a0174011804503ca00b40424045801a005414e8bed03fa2eda011cb05174e2bf40228af4801f01ac0068011000a003c011829d18ee01146ff4023801a0044002944d03ca0814aac400f801a0044002806b001e0a745b280451625003e0068011000a51340248461001a56045c1895d00460c8c76e800f16e901ae004800d002a008401e806917ea00b60068015005a079408d955880d30034192405d801a005400c8c1517ee0794586403d806200340fb8010806300c4692806900ba00c4033803d001a005414e8bc519b607f41278c38807b003400a803d065e05ec1278bc880d300c400c828f0012556c006824d12d247fc00680671efa338a033c0191a5101760188b3680af08f409e404980322eca018c057009201746fc829d001200340fe8031004231c2018c00d039225a490195df0062119432484a71f263b6c38180150ff2171c5fa8111022a003414e81fd00ce093c63b4067801a08d43248665039225a40b288191232147490195df037a25ac4a1829d03fa31dc5478dff0cba1044155405d8032384a024c00d03ca0d4c90588b51116045c00681e5002a00647558c15043a15ac325828b0296012464f405780122e9c00680150cca08d400c805716d62bec4e68b6716c600c440c84651e1219242538edb1f2625a44b587f90ff61dec90181651286577c0df81bd0b8e246428f811f10fe0bf41908759093a08ac06d80ed00762c4c2c6806916c9015e00c8bb3175e0cbc5cd404981b601a2022c00d0bda022a011c00d174213d444680ac8013003400480230021006612c80188087004458540338cc2003404b4019801a00a401a8019053a006c02194430065010e00c801b053a00cc0028023001a031c322865900860204677800d068a3bac4b4920324162dd2021c84308da19ec41a94730f32010c12b4033801a005c0088be117f22f1c5138afc8033210c2368043001a0e5c0198018806b003400a4019802606a400c9591001a031c3228b210a0a31dc0708c488033003400a8397108611b4021800d003200ce3638ed50052) (ReplayFast.packedGroup 6 0xdec02e4041827e0102022c13f02124074020c0d70082025a004c05d109203c4004802f81ee03b2004c02f001201ec02e80ed06d60112017c05d001203b400f8233047e04240178099015a02c40598fdb08ae45441b58ef911460274068402f8036017407680470152025c8a888a311e2564401780490a1602e2023c01508ae007c11f8041021207c41c2841902e6090445388ed075a1f8c40f86590571011604c80b5015a02c405980d1060a03a422994b11e4652bc1c284190eae1f8c0b5946080130174022801f001a011c1b580170cd608d400d92811162223400480cf002a03048a8801903ee00da023c36b06f60134ac8805301b2011a026c25503e206d406f80c701860ceca42805f06ea1efc0848183007d011e06d80c3008e0284071825b070a1064a89404780a6045c028404590920172021c01501361074011404180820334077807c808303a40728080805f00bc067403b82ea0292017c02f01e63fa408780ed04aa024c03a805c805f03cc03d802f29ae03b478880e108aa10f4454888b1146194407382331dda00ec179804d021e04ec42480410b2629fca7840418086011402080c5060a018201dc13b01da3c440708455087a229c450817308d600ec087814504ce06ac1038419083a0dec041403b9dda03b478880e110920dec2ae843d1146238432880e7007602440458079010e01ac23183050686019c25f87790eae165a017d4d701da3c4403d80e108aa10f445388ed1092594c3f1848b0035002e004807700ae011c011836b01ba210c032800b06d20d8423480d5013603d4036823f295e063ca2b80fb00ba000c00c8093005e0dac06e883b0fee3bec4dc922900c6033a017c00500420764987840f005e0d446b3406d86c20da4005806500da0064051803701ca042480c40fb80da005207ac23b04fa0d640e540d580160d8403280d901aa006c20b801481ab4384051c08f0031011e004807700ae01940058361008e00640f8802301aa0364870808f85060052023c00900ee015c032836101b2011c0118019002a039420e808e808f015c00481f106d601940058369004600dc02390f701463f42023d4af008e24e41a48399081d034e03884a10109024e003807b894200da03bc0fb001101b603d888080cf115c124831e80cb0da41b5806480170dac1b4800b00cb1204018400b86d60d8403b946f25ce4efc9e4903127a603ec949800b00da03d404980671c860394069817d2a7a019207ac0190eb6033a069d013201e0b4c7d8406d80da021c3ad806e80170dac07d80dd06c201dc973946f279240c407a800b25264efc069902900e1034e7e7910f05a64522005d46f1eb640c49e493bf010e034c14382252b520d1c00540fb86d2003203bc369002d015e1b294790011013e11c80568067295c8c9821a804f21241bf8027108e013a013d4af0cba212440f81b1004e20843b4837f00aa08dca739225299a15b40f6843512f60fb402c85190065009e32e884910421da440f86ef06fe08dc0029225004e0082027c65d103e5014128804f299a4bfc4bd80050d3219b40104047808e01da07cd57d001103de1ba80dc81eb12048878fcf03fe4262079c01501e30364076c01f0019000600082d481d700040ab40e3800203c200fc001003d038600081ac81bf000461040dd8002037206dc00126310366000818081ab000422340d380022f9a068c00119bd033e0008ea4819b00045cb40cb80023852063c0011ca903160008e4a8187000473640bb8002306205cc0011b8102d60008c448167000468340b1800233d2056c00119d502a60008d94814f00045fe40a5800238ba050c0011c81027e0008bbe8137000461540998002334a04bc0011b65024e0008dc8811b000469f408b800234ea043c0011a5d02160008cc0810700046a540818002326203fc001190101f60008b1c80f300046bd407180023142037c0011ac101b60008d7680d700046ab4069800237d2033c001196501960008eb480bb0004764405b80023a9a029c001175901460008e0c809300046e6404580023a2a021c0011bd501060008daa807b0974089403b8ca2039c8ae4037800232d201ac00122163f0c858822d03f606b2019c03300023f046ab4027aca2515c068802680670a1402d81a1024e13a48e7403180024d92016c00104e500960008e8880270d84002802103ce004c01680251e2e0014010824f03ee0734a579225094a061c07c802f006241fc60740318852203411687250f3e01e41c9402d83ee303c000824f094a48940028021004a038c41d94af030e040410f82210c160dbc3a196151e223c5c19d85d729aa42ac3cf855300fa3f5c5a18d77198235846bd8d3b0efe158c0204025800a008491294af030e04040fb801301f2197478b82370cea132c032863d0a9e4b5c19b8c0e8027001419d8020800b00144208016800b004c0029405030e063c234884b2ba6120c4bd869c8027000471f800506d600b4012800508d2004ca57402d86c20012014c00100dd0096002836506c24eec41d8019244a036ca57816b0cba0dac0068469046e12f401180011d4a000414184510706114c764875b0ac6018c46d88df245223b44338995075248140a74023800235e200dc0011cd500660008dca800f00046904005800a001ca1280052ba651ec127884124c9))) (q (ReplayFast.packedGroup 5 0x240054019a0d641e4240800b000e41bcabe83a10141004600f800d000200bc02e800b1e22001cadf8010802f0004250801f001a017400a80370cfa55ec0878075019d002608b8006800b0014010400186fe0004a12800c8003000400d8375004e1e8442480250cb2038440f87e3003200da000c01b002e0dd401d802701ae0dfc08487a101e22124012800901c200040d194d700721854808401b807a005e00b802300360dd401d802701ae0dfc084837b003a00fc7929018803b006c1ba803b004e0dfc1b5837b01ae04247dc885128fe406200bc01706ea00ec01380d706fe042400e8fb306f60dd40148041206100a600b801d00360dd401d802701ae0dfc0848fb5005221341b5837b06fe562c0c2958c8053006c1ba802706fe04245c690e6802f006c1ba803b004e035c1bf810906d60dec0058029002e40649de93bf2062406c81382cb1f6500a603880c9010d006eac8801b004e00ec1ba837b284a002c0388087010a01e432894372971008e1bd8375004e00ec06b8089284a002c03880870046021200dd425003500764268091003a0614070401b86ea00ec01380d706fe04241b5837b001600ac07080d9005a118408b801b058600a463280a922a2228cac8920305ae0122014c30505060cfc03f918f11c5006e1ba837b004e00ec06b837f02123ecc00d8029008900ae0f88091002e3ecc016958b0055009ea1a837f002e0dd41b5837b0f42009c004403ba84a033a011c457022e05248ae88850c3a595a00dc429085e003c818803b0036008c032800b231207d201dc42f0075007604a801c808f013c1354041a84a0362017c83b01ba03b200cc02f002a11540b9823f0082090445388ed017e0062017c37b0045005606c8014804f119c0138bd880530364007802f005202a201dc00f0146008a017c023072e010c00780a28053023c0114025a776002200ed47900490006000809f014e05f405d4001800200ec03f400f805e210c00f800d06ea0174005802f1076003c008d57d0005003e003910106c20dd401784810022003c15f826308d619fc15082e3015e012c05b401186de008a007cf1100510026004809b01da0174023837501b204fc008808d010e03ac041806f08a603a4424800b060a116c007823f000a1974a5880d30042067c3ab8235017a01e2007c087060a01bc0748453010604fc084807104660074aaf8f1108d602ac20a800f10263c2c46982e0803b01c422d80852a9e10f2008c0d9003a010409f810910920dac005813520320134008901a809b098ca4a802b0059007609f805500b221241b59651004e007415a834880230a9400880ca808f) (q (ReplayFast.packedGroup 3 0x2001c66f000303b400080dd0006005406e802f00ba00dc42180170016001c19c811700ea02cc02d957d00d1000e425865d027e000c4118c0f0011000e0019225027e539c9668003109611fc9128201027e002c19c804700e61284a57848101e2004c1b781a50086169c01a4003800a212c42484a1001601740788843000e045c41d84a10902000c8374005909604fc006800b067252cc078865d046e093c0079237295e001423f8032800b212c0088004801b206c607884b0019000e0218003000e0d9407c400d827e002600080f10cba48dc19a94e70062206c250884300ba00bc0068009259a0062004c4a1001a) (ReplayFast.packedGroup 0 0x3041a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39361 : (runProg 6 (evenMask 217) (s39361,get4 s39361 0) p39361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h80 h88 h96 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u96 (R u93 Z1530 93) 96) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3023 u60 60),Z6869,(R u1 Z3 1)⟩,⟨Z580,Z4134,Z580,Z580⟩,⟨Z1402,Z4996,Z1402,Z1402⟩,⟨(R Z2267 u60 60),Z5571,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z3385,Z7084,(R u65 Z128 65)⟩,⟨Z883,Z4367,Z883,Z883⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5122,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2435,(R (R Z5771 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3593,(R (R Z7419 u16 16) u80 80),Z290⟩,⟨Z1039,Z4741,Z1039,Z1039⟩,⟨Z1852,(R (R Z5274 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z6074,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z482,Z3797,Z7525,Z482⟩,⟨(R u88 Z1250 88),Z4845,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2136,(R (R Z5416 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2802,Z6510,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R (R Z6937 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z607,Z4187,Z607,Z607⟩,⟨(R u96 Z1440 96),Z5042,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2299 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z167,Z3434,Z7205,Z167⟩,⟨Z934,Z4495,Z934,Z934⟩,⟨Z1734,Z5172,Z1734,Z1734⟩,⟨(R u49 Z2490 49),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z328,Z3649,(R (R Z7451 u16 16) u80 80),Z328⟩,⟨Z1120,(R (R Z4765 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z1894 u39 39),(R (R Z5304 u60 60) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2617 113),Z6194,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z507,Z3847,Z7550,Z507⟩,⟨Z1322,(R (R Z4886 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2175,Z5449,Z2175,Z2175⟩,⟨Z2840,(R Z6626 u104 104),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z3293 126),Z6956,(R u1 Z43 1)⟩,⟨(R Z692 u16 16),Z4238,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1476 29),Z5066,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5646,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z191,Z3493,Z7309,Z191⟩,⟨Z991,(R (R (R Z4612 u60 60) u102 102) u124 124),Z991,Z991⟩,⟨(R u103 Z1797 103),Z5203,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2513 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z354,Z3707,(R (R Z7469 u16 16) u80 80),Z354⟩,⟨(R Z1170 u24 24),Z4792,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,(R (R Z5349 u60 60) u124 124),Z1950,Z1950⟩,⟨(R Z2678 u124 124),(R (R Z6298 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z531,Z3886,(R Z7733 u104 104),Z531⟩,⟨Z1348,(R (R Z4918 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2197,Z5494,Z2197,Z2197⟩,⟨Z2871,(R (R Z6780 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,(R (R Z7053 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z748 u16 16),Z4300,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5097,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z5693,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z258,Z3536,(R (R Z7400 u16 16) u80 80),Z258⟩,⟨(R u88 Z1020 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1827,Z5231,Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z5990,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3738,Z7492,(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z4816,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2045,(R Z5385 u102 102),Z2045,Z2045⟩,⟨Z2757,(R (R Z6338 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z557,(R (R Z4037 u60 60) u124 124),(R Z7802 u104 104),Z557⟩,⟨Z1380,Z4953,Z1380,Z1380⟩,⟨Z2237,Z5527,Z2237,Z2237⟩,⟨(R Z2942 u125 125),Z6812,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3043,Z6895,(R u1 Z10 1)⟩,⟨(R Z587 u16 16),(R Z4155 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1407,Z5020,Z1407,Z1407⟩,⟨Z2275,Z5577,Z2275,Z2275⟩⟩,⟨⟨Z141,Z3394,Z7089,Z141⟩,⟨Z904,Z4402,Z904,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5133,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2452,(R (R Z5780 u60 60) u124 124),Z2452,Z2452⟩⟩,⟨⟨(R Z297 u102 102),Z3613,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z297 u102 102)⟩,⟨(R u93 Z1076 93),Z4747,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R Z5281 u102 102),Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6094,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z3813,Z7529,Z488⟩,⟨(R u29 Z1261 29),Z4861,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,Z5425,Z2156,Z2156⟩,⟨(R u103 Z2816 103),Z6542,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3234,(R (R Z6941 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z614 u80 80),Z4207,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u96 Z1445 96),Z5047,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2304 45),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z178,Z3455,Z7212,Z178⟩,⟨Z959,Z4511,Z959,Z959⟩,⟨Z1753,Z5177,Z1753,Z1753⟩,⟨(R u49 Z2496 49),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z332,Z3670,(R (R Z7455 u16 16) u80 80),Z332⟩,⟨(R u88 Z1125 88),Z4770,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1930,(R (R Z5311 u60 60) u124 124),Z1930,Z1930⟩,⟨(R Z2649 u60 60),Z6222,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z511,Z3854,Z7559,Z511⟩,⟨Z1328,Z4894,Z1328,Z1328⟩,⟨Z2179,Z5467,Z2179,Z2179⟩,⟨Z2845,Z6651,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u96 Z3305 96) 126),Z6967,(R u65 Z63 65)⟩,⟨Z696,(R (R Z4243 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z5663 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,Z7314,(R u1 Z195 1)⟩,⟨Z998,Z4649,Z998,Z998⟩,⟨(R u103 Z1808 103),Z5208,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2517 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3715,(R (R Z7474 u16 16) u80 80),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1177 88),Z4798,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2020 103),Z5357,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u49 Z2682 49),(R (R Z6311 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,Z3984,(R Z7743 u104 104),Z539⟩,⟨(R Z1355 u94 94),(R Z4928 u102 102),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2209,Z5499,Z2209,Z2209⟩,⟨(R Z2887 u104 104),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,Z7066,(R u1 Z100 1)⟩,⟨(R Z772 u80 80),Z4316,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5103,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2395 45),Z5698,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z263,Z3563,(R (R Z7404 u16 16) u80 80),Z263⟩,⟨Z1024,(R (R Z4710 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1831,(R Z5238 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z6006,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z3758,Z7498,Z455⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z4823 u60 60) u124 124),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z2049,Z5398,Z2049,Z2049⟩,⟨(R u126 Z2762 126),(R (R Z6345 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z561,Z4048,(R Z7811 u104 104),Z561⟩,⟨Z1384,(R (R Z4963 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2241,Z5545,Z2241,Z2241⟩,⟨(R Z2970 u60 60),Z6839,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3047 u124 124),Z6910,(R u1 Z18 1)⟩,⟨Z593,Z4174,Z593,Z593⟩,⟨Z1411,(R Z5025 u102 102),Z1411,Z1411⟩,⟨(R Z2289 u124 124),Z5583,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z158,Z3412,(R (R Z7188 u16 16) u80 80),Z158⟩,⟨Z923,(R (R Z4410 u60 60) u124 124),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5153,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2459 u16 16),(R (R Z5787 u60 60) u124 124),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z302,Z3635,(R (R Z7440 u16 16) u80 80),Z302⟩,⟨(R u93 Z1088 93),Z4753,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z5294,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2603 113),Z6114,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z497,Z3823,Z7534,Z497⟩,⟨(R u93 Z1292 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z5430,Z2161,Z2161⟩,⟨Z2822,Z6558,Z2822,Z2822⟩⟩⟩,⟨⟨⟨Z35,(R Z3258 u125 125),Z6946,Z35⟩,⟨Z618,(R Z4219 u102 102),Z618,Z618⟩,⟨Z1453,Z5053,Z1453,Z1453⟩,⟨(R u109 Z2314 109),Z5634,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z183,Z3462,(R (R Z7296 u16 16) u80 80),Z183⟩,⟨Z979,(R (R Z4579 u60 60) u124 124),Z979,Z979⟩,⟨Z1762,Z5182,Z1762,Z1762⟩,⟨(R u49 Z2505 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3675,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u103 Z341 103)⟩,⟨(R u88 Z1134 88),(R Z4775 u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1937,(R (R Z5324 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2653 u60 60),Z6254,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z516,Z3868,Z7583,Z516⟩,⟨Z1333,Z4900,Z1333,Z1333⟩,⟨Z2183,(R Z5475 u102 102),Z2183,Z2183⟩,⟨Z2852,Z6714,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,Z7000,(R u65 Z67 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z4254,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5083,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u45 Z2338 45),(R Z5673 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3506,Z7318,(R u65 Z227 65)⟩,⟨Z1005,Z4677,Z1005,Z1005⟩,⟨Z1819,Z5216,Z1819,Z1819⟩,⟨Z2522,Z5954,Z2522,Z2522⟩⟩,⟨⟨Z380,Z3722,(R (R Z7479 u16 16) u80 80),Z380⟩,⟨(R u88 Z1181 88),Z4803,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5373 u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z544,Z4012,Z7750,Z544⟩,⟨Z1360,(R (R Z4934 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2215,Z5505,Z2215,Z2215⟩,⟨(R u49 Z2907 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5109,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z5704,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z269,Z3572,(R (R Z7408 u16 16) u80 80),Z269⟩,⟨(R u88 Z1028 88),(R (R Z4727 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1835,Z5246,Z1835,Z1835⟩,⟨(R u113 Z2554 113),Z6026,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z466,Z3762,Z7515,Z466⟩,⟨(R u88 Z1240 88),Z4831,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2055 u39 39),Z5404,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2773,Z6351,Z2773,Z2773⟩⟩,⟨⟨Z565,(R Z4087 u102 102),Z565,Z565⟩,⟨Z1390,Z4974,Z1390,Z1390⟩,⟨Z2247,(R Z5552 u102 102),Z2247,Z2247⟩,⟨(R u126 Z2990 126),(R Z6848 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3121 29) 45),(R (R Z6932 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z600,(R (R Z4178 u60 60) u124 124),Z600,Z600⟩,⟨Z1416,Z5037,Z1416,Z1416⟩,⟨(R Z2293 u124 124),(R (R Z5595 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z163,Z3424,(R (R Z7197 u16 16) u80 80),Z163⟩,⟨Z930,(R Z4435 u102 102),Z930,Z930⟩,⟨Z1729,(R Z5160 u102 102),Z1729,Z1729⟩,⟨(R Z2484 u80 80),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z314,Z3642,(R (R (R Z7445 u16 16) u80 80) u104 104),Z314⟩,⟨(R Z1116 u24 24),(R Z4759 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u104 104),Z5299,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2613 113),Z6146,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3830,Z7538,Z502⟩,⟨Z1309,(R Z4872 u102 102),Z1309,Z1309⟩,⟨Z2170,Z5442,Z2170,Z2170⟩,⟨(R u103 Z2830 103),Z6574,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3263 u125 125),Z6952,(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4231,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5059,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z187,Z3467,(R (R Z7302 u16 16) u80 80),Z187⟩,⟨Z985,(R Z4606 u102 102),Z985,Z985⟩,⟨(R Z1788 u39 39),(R (R Z5187 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),Z5846,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3690,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z345 103)⟩,⟨Z1148,Z4783,Z1148,Z1148⟩,⟨Z1946,Z5334,Z1946,Z1946⟩,⟨Z2673,Z6286,Z2673,Z2673⟩⟩,⟨⟨Z522,Z3882,(R Z7706 u104 104),Z522⟩,⟨Z1341,(R Z4912 u102 102),Z1341,Z1341⟩,⟨Z2187,(R Z5480 u102 102),Z2187,Z2187⟩,⟨(R Z2865 u24 24),(R (R Z6733 u16 16) u80 80),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R Z7015 u104 104),(R u65 Z71 65)⟩,⟨Z742,Z4275,Z742,Z742⟩,⟨Z1553,Z5088,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z244,Z3528,Z7378,Z244⟩,⟨(R u88 Z1016 88),Z4694,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1823,Z5221,Z1823,Z1823⟩,⟨(R u49 Z2526 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3732,(R (R Z7486 u16 16) u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1190,Z4809,Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5378,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2746,(R (R Z6326 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z548,Z4023,Z7776,Z548⟩,⟨Z1370,Z4947,Z1370,Z1370⟩,⟨Z2224,Z5516,Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6795,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R (R Z7079 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4357 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z5114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3581,(R (R (R Z7415 u16 16) u80 80) u104 104),Z281⟩,⟨(R u88 Z1032 88),Z4735,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1843,(R (R Z5255 u60 60) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2558 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z476,Z3767,Z7519,Z476⟩,⟨(R u96 (R u88 Z1244 88) 96),Z4839,(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u109 Z2115 109),(R (R Z5409 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z6386,Z2787,Z2787⟩⟩,⟨⟨Z573,Z4120,Z573,Z573⟩,⟨Z1395,(R Z4982 u102 102),Z1395,Z1395⟩,⟨Z2257,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2257,Z2257⟩,⟨Z3011,(R Z6857 u104 104),Z3011,Z3011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3037,(R (R Z6886 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z581,Z4139,Z581,Z581⟩,⟨Z1403,Z4997,Z1403,Z1403⟩,⟨(R Z2268 u60 60),Z5573,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3390,Z7085,(R u65 Z129 65)⟩,⟨Z894,Z4368,Z894,Z894⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R (R Z5124 u60 60) u124 124),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2440,Z5774,Z2440,Z2440⟩⟩,⟨⟨Z294,Z3594,(R (R Z7421 u16 16) u80 80),Z294⟩,⟨Z1042,(R Z4742 u102 102),Z1042,Z1042⟩,⟨Z1853,(R Z5278 u102 102),Z1853,Z1853⟩,⟨(R u49 Z2586 49),Z6078,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z483,Z3799,Z7526,Z483⟩,⟨Z1254,(R (R Z4846 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2150,Z5419,Z2150,Z2150⟩,⟨Z2805,Z6518,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u65 Z27 65)⟩,⟨Z611,Z4188,Z611,Z611⟩,⟨Z1441,Z5043,Z1441,Z1441⟩,⟨(R u45 Z2300 45),(R Z5618 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z172,Z3451,Z7206,Z172⟩,⟨Z936,Z4496,Z936,Z936⟩,⟨Z1735,Z5173,Z1735,Z1735⟩,⟨(R u49 Z2491 49),(R Z5806 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z329,Z3651,(R (R Z7452 u16 16) u80 80),Z329⟩,⟨(R Z1121 u24 24),Z4767,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5306,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z6206,Z2628,Z2628⟩⟩,⟨⟨Z508,Z3848,Z7553,Z508⟩,⟨Z1323,Z4888,Z1323,Z1323⟩,⟨Z2176,(R (R Z5451 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2841,Z6630,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R u96 Z3294 96) 126),Z6957,(R u1 Z44 1)⟩,⟨(R Z693 u16 16),Z4239,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1477 29),Z5067,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5647 u60 60) u124 124),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z192,Z3495,Z7310,Z192⟩,⟨Z992,(R Z4618 u102 102),Z992,Z992⟩,⟨(R u103 Z1798 103),Z5204,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2514 113),(R (R Z5857 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z3708,(R (R Z7470 u16 16) u80 80),Z357⟩,⟨(R Z1172 u24 24),Z4794,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2015 103),Z5353,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2679 u124 124),(R (R Z6306 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z533,Z3975,Z7734,Z533⟩,⟨Z1349,Z4920,Z1349,Z1349⟩,⟨Z2198,Z5495,Z2198,Z2198⟩,⟨(R u88 Z2873 88),(R (R Z6782 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3333,Z7054,(R u1 Z91 1)⟩,⟨Z767,(R (R Z4302 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1568 29),Z5098,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z5694,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z259,Z3538,(R (R Z7401 u16 16) u80 80),Z259⟩,⟨(R u88 Z1021 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1828,(R (R Z5232 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z5994,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3739,Z7494,(R u65 Z441 65)⟩,⟨(R u88 Z1230 88),(R Z4817 u102 102),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2046,(R Z5386 u102 102),Z2046,Z2046⟩,⟨(R Z2758 u62 62),(R (R Z6341 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z558,(R (R Z4038 u60 60) u124 124),(R Z7803 u104 104),Z558⟩,⟨Z1381,Z4959,Z1381,Z1381⟩,⟨Z2238,Z5528,Z2238,Z2238⟩,⟨Z2946,Z6813,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3044,(R (R Z6902 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z588 u16 16),(R Z4156 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1408,(R Z5022 u102 102),Z1408,Z1408⟩,⟨Z2277,(R (R Z5578 u60 60) u124 124),Z2277,Z2277⟩⟩,⟨⟨Z147,Z3395,Z7092,Z147⟩,⟨Z906,Z4404,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5135 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2456,Z5782,Z2456,Z2456⟩⟩,⟨⟨(R Z298 u102 102),Z3620,(R (R Z7437 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u93 Z1077 93),(R (R Z4748 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6095,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3816,Z7530,Z491⟩,⟨(R u93 Z1281 93),Z4862,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z5426,Z2157,Z2157⟩,⟨Z2818,Z6543,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3235,(R (R Z6942 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z615,Z4213,Z615,Z615⟩,⟨Z1447,(R (R Z5048 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u45 Z2306 45),(R Z5624 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z180,Z3456,Z7213,Z180⟩,⟨Z960,(R Z4556 u102 102),Z960,Z960⟩,⟨(R Z1759 u102 102),Z5178,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2497 49),(R Z5813 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3671,(R (R Z7456 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1128,Z4771,Z1128,Z1128⟩,⟨Z1931,Z5320,Z1931,Z1931⟩,⟨(R Z2650 u60 60),Z6226,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z512,Z3855,Z7560,Z512⟩,⟨Z1329,(R (R Z4895 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2180,Z5468,Z2180,Z2180⟩,⟨Z2846,Z6666,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u126 (R u96 Z3306 96) 126),(R Z6984 u104 104),(R u65 Z64 65)⟩,⟨Z715,(R (R Z4244 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1491 93),Z5072,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z5667,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3501,Z7315,(R u1 Z207 1)⟩,⟨Z999,Z4655,Z999,Z999⟩,⟨(R u103 Z1809 103),Z5209,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2518 113),Z5865,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3716,(R (R Z7475 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1178 88),Z4799,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2021 103),Z5358,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2708 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z3992,(R Z7744 u104 104),Z541⟩,⟨(R Z1356 u94 94),Z4931,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2210,(R (R Z5500 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2893,(R (R Z6786 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3351,(R (R Z7068 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z773 u80 80),Z4332,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5105,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2398 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z264,Z3564,(R (R Z7405 u16 16) u80 80),Z264⟩,⟨Z1025,(R (R Z4711 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1832,Z5242,Z1832,Z1832⟩,⟨(R u113 Z2551 113),Z6014,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3759,Z7500,Z459⟩,⟨(R u96 (R u88 Z1236 88) 96),Z4825,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨Z2050,Z5399,Z2050,Z2050⟩,⟨Z2764,(R (R Z6346 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z562,Z4055,(R Z7817 u104 104),Z562⟩,⟨Z1385,Z4965,Z1385,Z1385⟩,⟨Z2242,Z5546,Z2242,Z2242⟩,⟨(R u126 Z2978 126),(R Z6840 u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3048 u124 124),Z6911,(R u65 Z19 65)⟩,⟨Z594,Z4175,Z594,Z594⟩,⟨Z1412,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1412,Z1412⟩,⟨Z2290,(R (R Z5585 u60 60) u124 124),Z2290,Z2290⟩⟩,⟨⟨Z159,Z3413,(R (R Z7189 u16 16) u80 80),Z159⟩,⟨Z926,(R (R Z4412 u60 60) u124 124),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5154 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2460 u16 16),(R Z5796 u102 102),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z303,Z3637,(R (R Z7442 u16 16) u80 80),Z303⟩,⟨Z1091,Z4754,Z1091,Z1091⟩,⟨(R Z1867 u104 104),(R (R Z5295 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2604 113),Z6130,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z498,Z3826,Z7535,Z498⟩,⟨(R u93 Z1293 93),Z4867,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2164,(R Z5434 u102 102),Z2164,Z2164⟩,⟨(R u103 Z2823 103),Z6562,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3259 u125 125),Z6948,(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4220 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 Z1456 96),(R (R Z5055 u60 60) u124 124),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2315 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z184,Z3463,(R (R Z7298 u16 16) u80 80),Z184⟩,⟨Z980,(R (R Z4580 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1763 u102 102),Z5183,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2506 113),Z5842,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3677,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u103 Z342 103)⟩,⟨(R u88 Z1137 88),Z4777,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z5326,Z1940,Z1940⟩,⟨(R Z2654 u60 60),Z6266,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z517,Z3875,(R Z7606 u104 104),Z517⟩,⟨Z1335,(R (R Z4902 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2184,(R Z5476 u102 102),Z2184,Z2184⟩,⟨Z2854,(R (R Z6716 u16 16) u80 80),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R Z7010 u104 104),(R u65 Z68 65)⟩,⟨(R Z722 u94 94),Z4256,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1505 29),Z5084,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z5674 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3510,Z7319,(R u65 Z232 65)⟩,⟨Z1009,(R (R Z4683 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1820,Z5217,Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z5958,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3724,(R (R Z7481 u16 16) u80 80),(R u88 Z382 88)⟩,⟨(R u88 Z1183 88),(R Z4804 u102 102),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5375,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z545,(R Z4014 u102 102),(R Z7769 u104 104),Z545⟩,⟨Z1362,Z4940,Z1362,Z1362⟩,⟨Z2217,(R (R Z5507 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u49 Z2908 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3357,(R (R Z7075 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4350,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5110,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z270,Z3574,(R (R Z7409 u16 16) u80 80),Z270⟩,⟨Z1029,(R (R Z4728 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1836,(R Z5249 u102 102),Z1836,Z1836⟩,⟨(R u113 Z2555 113),Z6030,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3763,Z7516,Z471⟩,⟨(R u96 (R u88 Z1241 88) 96),Z4834,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u45 Z2084 45),(R (R Z5405 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2775 126),Z6358,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,⟨Z1391,Z4975,Z1391,Z1391⟩,⟨Z2249,(R Z5553 u102 102),Z2249,Z2249⟩,⟨(R u126 Z2991 126),Z6849,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3195 126),(R (R Z6933 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z601,(R (R Z4179 u60 60) u124 124),Z601,Z601⟩,⟨Z1421,Z5038,Z1421,Z1421⟩,⟨(R Z2294 u124 124),Z5610,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z164,Z3427,(R (R Z7200 u16 16) u80 80),Z164⟩,⟨Z931,(R (R Z4457 u60 60) u124 124),Z931,Z931⟩,⟨Z1730,(R Z5161 u102 102),Z1730,Z1730⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5801 u102 102),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z317,Z3644,(R (R Z7446 u16 16) u80 80),Z317⟩,⟨(R Z1117 u24 24),Z4761,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,(R (R Z5300 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6158,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3842,Z7546,Z503⟩,⟨Z1315,(R (R (R Z4873 u60 60) u102 102) u124 124),Z1315,Z1315⟩,⟨Z2171,(R Z5445 u102 102),Z2171,Z2171⟩,⟨(R u103 Z2832 103),Z6578,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,Z6953,(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5060,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z5642,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z188,Z3488,(R (R Z7305 u16 16) u80 80),Z188⟩,⟨Z986,(R Z4607 u102 102),Z986,Z986⟩,⟨Z1789,Z5189,Z1789,Z1789⟩,⟨(R u113 Z2510 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3691,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u103 Z346 103)⟩,⟨Z1166,Z4785,Z1166,Z1166⟩,⟨Z1947,Z5335,Z1947,Z1947⟩,⟨(R Z2675 u124 124),(R (R Z6293 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z524,Z3883,(R Z7707 u104 104),Z524⟩,⟨Z1342,Z4914,Z1342,Z1342⟩,⟨Z2188,Z5489,Z2188,Z2188⟩,⟨(R Z2866 u24 24),(R (R Z6749 u16 16) u80 80),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨Z87,Z3325,Z7017,Z87⟩,⟨(R Z745 u16 16),Z4276,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5090,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z5688,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3530,Z7379,Z247⟩,⟨Z1017,Z4696,Z1017,Z1017⟩,⟨Z1824,(R Z5226 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2527 49),Z5974,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z406,Z3733,(R (R Z7488 u16 16) u80 80),Z406⟩,⟨Z1193,(R (R Z4810 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2041,(R (R Z5379 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2750,(R (R Z6330 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z551,Z4027,Z7777,Z551⟩,⟨Z1374,(R (R Z4949 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2225,Z5517,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z6800,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,(R (R Z7080 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4358 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5117,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5760 u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z284,Z3582,(R (R Z7416 u16 16) u80 80),Z284⟩,⟨(R u88 Z1033 88),Z4737,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1846,(R Z5268 u102 102),Z1846,Z1846⟩,⟨(R u49 Z2576 49),Z6062,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z477,Z3773,Z7520,Z477⟩,⟨(R u96 (R u88 Z1245 88) 96),(R Z4840 u102 102),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨(R u109 Z2121 109),Z5411,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2789,Z6406,Z2789,Z2789⟩⟩,⟨⟨Z574,Z4123,Z574,Z574⟩,⟨Z1396,Z4985,Z1396,Z1396⟩,⟨Z2260,Z5566,Z2260,Z2260⟩,⟨Z3016,Z6863,Z3016,Z3016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3038,Z6888,(R u1 Z7 1)⟩,⟨Z585,Z4143,Z585,Z585⟩,⟨Z1404,(R (R Z4999 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2270,(R (R Z5574 u60 60) u124 124),Z2270,Z2270⟩⟩,⟨⟨(R u65 Z130 65),Z3392,Z7086,(R u65 Z130 65)⟩,⟨Z900,(R Z4386 u102 102),Z900,Z900⟩,⟨Z1659,(R Z5129 u102 102),Z1659,Z1659⟩,⟨Z2443,Z5775,Z2443,Z2443⟩⟩,⟨⟨(R Z295 u102 102),Z3595,(R (R Z7422 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u29 Z1044 29),Z4744,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5279 u102 102),Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6090,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z485,Z3800,Z7527,Z485⟩,⟨(R u29 Z1255 29),Z4848,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R Z5422 u102 102),Z2151,Z2151⟩,⟨(R Z2810 u39 39),Z6534,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,(R (R Z6939 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z612 u80 80),Z4190,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,(R (R Z5044 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2302 45),(R Z5620 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z176,Z3452,Z7208,Z176⟩,⟨Z941,Z4498,Z941,Z941⟩,⟨Z1736,Z5174,Z1736,Z1736⟩,⟨(R u49 Z2493 49),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3656,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u103 Z330 103)⟩,⟨(R u88 Z1122 88),Z4768,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5307 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2635,Z6210,Z2635,Z2635⟩⟩,⟨⟨Z509,Z3850,Z7555,Z509⟩,⟨Z1325,Z4890,Z1325,Z1325⟩,⟨Z2177,Z5453,Z2177,Z2177⟩,⟨Z2842,Z6638,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z3299 96),Z6958,(R u1 Z45 1)⟩,⟨(R Z694 u16 16),Z4240,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z5649,Z2329,Z2329⟩⟩,⟨⟨Z193,Z3496,Z7311,Z193⟩,⟨Z993,(R Z4619 u102 102),Z993,Z993⟩,⟨Z1799,(R (R Z5205 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z5859,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,Z3710,(R (R Z7472 u16 16) u80 80),Z360⟩,⟨(R Z1173 u24 24),Z4795,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5354 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2680 u124 124),(R (R Z6309 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z536,Z3979,(R Z7741 u104 104),Z536⟩,⟨Z1353,Z4923,Z1353,Z1353⟩,⟨Z2199,(R (R Z5496 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u88 Z2879 88),(R (R Z6783 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3335,Z7057,(R u1 Z92 1)⟩,⟨Z768,(R (R Z4304 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1569 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z261,Z3540,(R (R Z7402 u16 16) u80 80),Z261⟩,⟨(R u88 Z1022 88),Z4706,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1829,Z5234,Z1829,Z1829⟩,⟨(R u49 Z2532 49),(R Z5998 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3741,Z7495,(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z4819,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z2047,(R (R (R Z5387 u60 60) u102 102) u124 124),Z2047,Z2047⟩,⟨(R Z2759 u62 62),(R (R Z6342 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z559,(R (R Z4039 u60 60) u124 124),(R Z7804 u104 104),Z559⟩,⟨Z1382,Z4960,Z1382,Z1382⟩,⟨Z2239,(R (R Z5529 u60 60) u124 124),Z2239,Z2239⟩,⟨(R (R Z2967 u60 60) u62 62),Z6833,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3045,Z6903,(R u1 Z12 1)⟩,⟨(R Z590 u16 16),Z4165,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1409,(R Z5023 u102 102),Z1409,Z1409⟩,⟨Z2283,Z5580,Z2283,Z2283⟩⟩,⟨⟨Z148,Z3397,Z7093,Z148⟩,⟨Z907,Z4406,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5137,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z5783 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z299 u102 102),Z3632,(R (R Z7438 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u93 Z1082 93),Z4750,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R Z5284 u102 102),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6102,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3818,Z7532,Z492⟩,⟨(R u93 Z1286 93),Z4863,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z5427,Z2158,Z2158⟩,⟨(R u103 Z2819 103),Z6546,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3237,(R (R Z6944 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z616 u80 80),Z4215,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1450 96),Z5050,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2312 45),Z5632,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z181,Z3458,Z7277,Z181⟩,⟨Z962,Z4567,Z962,Z962⟩,⟨(R Z1760 u102 102),Z5179,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2500 49),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3672,(R (R Z7459 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1131,Z4772,Z1131,Z1131⟩,⟨Z1935,Z5321,Z1935,Z1935⟩,⟨Z2651,(R (R Z6234 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z513,Z3861,(R Z7580 u104 104),Z513⟩,⟨Z1330,Z4897,Z1330,Z1330⟩,⟨Z2181,(R (R Z5470 u60 60) u124 124),Z2181,Z2181⟩,⟨Z2848,Z6690,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z3310 96),Z6987,(R u65 Z65 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z4250,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u93 Z1493 93),(R Z5079 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z5668,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3503,Z7316,(R u65 Z221 65)⟩,⟨Z1003,(R (R Z4663 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1815,(R Z5213 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2519 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3718,(R (R Z7477 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1179 88),Z4800,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2022 103),(R (R Z5360 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2713 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z3993,(R Z7747 u104 104),Z542⟩,⟨(R Z1358 u94 94),Z4932,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2211,Z5502,Z2211,Z2211⟩,⟨(R u49 Z2895 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3352,(R (R Z7069 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z774 u80 80),(R Z4336 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5106 u102 102),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2409 109),Z5701,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z265,Z3566,(R (R Z7406 u16 16) u80 80),Z265⟩,⟨(R u88 Z1026 88),(R (R Z4712 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1833,Z5243,Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6018,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z460,Z3760,Z7512,Z460⟩,⟨(R u88 Z1237 88),Z4828,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2052 u39 39),(R (R Z5400 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 Z2769 126),(R (R Z6347 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z563,Z4059,Z7832,Z563⟩,⟨Z1388,(R Z4970 u102 102),Z1388,Z1388⟩,⟨Z2243,Z5547,Z2243,Z2243⟩,⟨(R u126 Z2979 126),Z6841,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3049 u124 124),(R (R Z6917 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z595,Z4176,Z595,Z595⟩,⟨Z1413,(R Z5028 u102 102),Z1413,Z1413⟩,⟨(R Z2291 u124 124),Z5593,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z160,Z3417,(R (R Z7191 u16 16) u80 80),Z160⟩,⟨Z927,Z4417,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2461 u16 16),(R Z5797 u102 102),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z305,Z3639,(R (R Z7443 u16 16) u80 80),Z305⟩,⟨Z1095,Z4755,Z1095,Z1095⟩,⟨Z1868,Z5297,Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R Z6138 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z499,Z3827,Z7536,Z499⟩,⟨Z1304,(R Z4869 u102 102),Z1304,Z1304⟩,⟨Z2165,Z5438,Z2165,Z2165⟩,⟨(R u103 Z2827 103),Z6565,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u125 125),Z6949,(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4227,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),Z5057,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2317 109),Z5638,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3464,(R (R (R Z7299 u16 16) u80 80) u104 104),Z185⟩,⟨Z983,(R Z4595 u102 102),Z983,Z983⟩,⟨Z1765,(R (R Z5184 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z5843,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z343,Z3679,(R (R (R Z7463 u16 16) u80 80) u104 104),Z343⟩,⟨Z1140,Z4780,Z1140,Z1140⟩,⟨Z1943,Z5330,Z1943,Z1943⟩,⟨Z2660,Z6270,Z2660,Z2660⟩⟩,⟨⟨Z518,Z3880,(R Z7607 u104 104),Z518⟩,⟨Z1336,Z4904,Z1336,Z1336⟩,⟨Z2185,(R Z5477 u102 102),Z2185,Z2185⟩,⟨Z2857,Z6717,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,(R Z7011 u104 104),(R u65 Z69 65)⟩,⟨Z724,Z4258,Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z5085 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5675 u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3512,Z7343,(R u65 Z233 65)⟩,⟨(R Z1010 u24 24),Z4689,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,Z5218,Z1821,Z1821⟩,⟨(R u49 Z2524 49),Z5962,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3725,(R (R Z7484 u16 16) u80 80),(R u88 Z385 88)⟩,⟨(R u88 Z1184 88),Z4806,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5376,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2731 u125 125),(R (R Z6322 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z546,(R Z4015 u102 102),(R Z7770 u104 104),Z546⟩,⟨Z1368,Z4942,Z1368,Z1368⟩,⟨Z2220,(R Z5512 u102 102),Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3359,(R (R Z7076 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4352,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5111,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5754 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z275,Z3575,(R (R Z7410 u16 16) u80 80),Z275⟩,⟨Z1030,Z4733,Z1030,Z1030⟩,⟨Z1837,Z5253,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6034,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z3764,Z7517,Z472⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z4835 u60 60) u124 124),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨Z2107,Z5407,Z2107,Z2107⟩,⟨(R u126 Z2778 126),Z6362,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z568,(R (R Z4111 u60 60) u124 124),Z568,Z568⟩,⟨Z1393,(R (R Z4976 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2253,(R Z5554 u102 102),Z2253,Z2253⟩,⟨(R Z2996 u124 124),Z6850,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z6935 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z605,(R (R Z4180 u60 60) u124 124),Z605,Z605⟩,⟨Z1427,(R (R Z5039 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u45 Z2297 45),Z5611,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z165,Z3430,Z7202,Z165⟩,⟨Z932,(R (R Z4459 u60 60) u124 124),Z932,Z932⟩,⟨Z1731,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1731,Z1731⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5802 u102 102),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z322 u39 39),Z3645,(R (R Z7447 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R Z1118 u24 24),Z4763,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1879 45),Z5302,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),Z6170,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z504,Z3843,Z7547,Z504⟩,⟨Z1316,(R Z4875 u102 102),Z1316,Z1316⟩,⟨Z2173,Z5447,Z2173,Z2173⟩,⟨(R u103 Z2833 103),Z6599,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3272,Z6954,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4235,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5063,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z5643,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z189,Z3489,(R (R Z7306 u16 16) u80 80),Z189⟩,⟨Z988,(R Z4608 u102 102),Z988,Z988⟩,⟨(R Z1791 u39 39),(R (R Z5191 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z347,Z3694,(R (R (R Z7467 u16 16) u80 80) u104 104),Z347⟩,⟨Z1167,Z4789,Z1167,Z1167⟩,⟨Z1948,(R (R Z5337 u60 60) u124 124),Z1948,Z1948⟩,⟨(R Z2676 u124 124),(R (R Z6294 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z525,Z3884,(R Z7708 u104 104),Z525⟩,⟨Z1343,Z4915,Z1343,Z1343⟩,⟨Z2189,(R (R Z5491 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2867,Z6768,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7021,Z88⟩,⟨(R Z746 u16 16),Z4294,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5093 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5689,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z250,Z3531,Z7382,Z250⟩,⟨Z1018,(R (R Z4697 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1825,Z5229,Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7490,(R u1 Z408 1)⟩,⟨Z1200,Z4812,Z1200,Z1200⟩,⟨Z2043,Z5381,Z2043,Z2043⟩,⟨Z2753,(R (R Z6331 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z555,Z4030,Z7781,Z555⟩,⟨Z1375,Z4951,Z1375,Z1375⟩,⟨Z2235,(R (R Z5518 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2934 113),Z6802,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R (R Z7081 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4359 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1639 96),(R Z5118 u102 102),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5768,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z285,Z3589,(R (R Z7417 u16 16) u80 80),Z285⟩,⟨(R u88 Z1034 88),Z4738,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z6070 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,Z3793,Z7522,Z478⟩,⟨(R u88 Z1246 88),Z4842,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z2122 109),(R (R Z5412 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2792,Z6426,Z2792,Z2792⟩⟩,⟨⟨Z575,Z4124,Z575,Z575⟩,⟨Z1400,Z4986,Z1400,Z1400⟩,⟨(R Z2263 u60 60),Z5567,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3018,Z6864,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3042,Z6890,(R u1 Z8 1)⟩,⟨(R Z586 u16 16),Z4152,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,(R (R Z5018 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2272,Z5576,Z2272,Z2272⟩⟩,⟨⟨Z139,Z3393,Z7088,Z139⟩,⟨Z901,Z4397,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2449,(R (R Z5776 u60 60) u124 124),Z2449,Z2449⟩⟩,⟨⟨(R Z296 u102 102),Z3596,(R (R Z7434 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u93 Z1070 93),Z4745,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z5280 u102 102),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6093,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z486,Z3811,Z7528,Z486⟩,⟨(R u29 Z1260 29),(R Z4859 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2152,Z5424,Z2152,Z2152⟩,⟨Z2815,Z6541,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3216,(R (R Z6940 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z613 u80 80),Z4198,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1444 96),Z5046,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2303 45),(R Z5621 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z177,Z3454,Z7209,Z177⟩,⟨Z957,(R (R Z4503 u60 60) u124 124),Z957,Z957⟩,⟨Z1737,(R (R Z5175 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2494 49),(R Z5810 u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z331,Z3668,(R (R Z7454 u16 16) u80 80),Z331⟩,⟨(R u88 Z1124 88),Z4769,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1925,Z5309,Z1925,Z1925⟩,⟨Z2647,Z6218,Z2647,Z2647⟩⟩,⟨⟨Z510,Z3852,Z7557,Z510⟩,⟨Z1327,(R (R Z4891 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2178,(R Z5464 u102 102),Z2178,Z2178⟩,⟨Z2843,Z6642,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 Z3304 126),(R Z6963 u104 104),(R u65 Z62 65)⟩,⟨(R Z695 u16 16),(R (R Z4242 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5069,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3498,Z7313,Z194⟩,⟨Z997,(R Z4620 u102 102),Z997,Z997⟩,⟨Z1800,Z5207,Z1800,Z1800⟩,⟨(R u113 Z2516 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3712,(R (R Z7473 u16 16) u80 80),Z366⟩,⟨(R u88 Z1175 88),(R (R Z4796 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2019 103),Z5356,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2681,(R (R Z6310 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z537,Z3982,(R Z7742 u104 104),Z537⟩,⟨(R Z1354 u94 94),Z4924,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2205,Z5498,Z2205,Z2205⟩,⟨(R u88 Z2884 88),(R (R Z6784 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3337,Z7062,(R u1 Z99 1)⟩,⟨(R Z771 u80 80),Z4310,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5101,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2394 45),Z5697,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z262,Z3542,(R (R (R Z7403 u16 16) u80 80) u104 104),Z262⟩,⟨Z1023,Z4707,Z1023,Z1023⟩,⟨Z1830,Z5237,Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z6002,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,Z7496,(R u65 Z447 65)⟩,⟨(R u88 Z1233 88),Z4822,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2048,Z5397,Z2048,Z2048⟩,⟨(R Z2760 u62 62),(R (R Z6343 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z560,(R (R Z4040 u60 60) u124 124),(R Z7808 u104 104),Z560⟩,⟨Z1383,Z4961,Z1383,Z1383⟩,⟨Z2240,(R Z5542 u102 102),Z2240,Z2240⟩,⟨(R (R Z2968 u60 60) u62 62),Z6834,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3046 u124 124),Z6906,(R u1 Z16 1)⟩,⟨(R Z591 u16 16),Z4171,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1410,(R Z5024 u102 102),Z1410,Z1410⟩,⟨Z2286,(R (R Z5581 u60 60) u124 124),Z2286,Z2286⟩⟩,⟨⟨Z153,Z3399,Z7174,Z153⟩,⟨Z908,(R (R Z4409 u60 60) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2458 u16 16),Z5785,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z300,Z3633,(R (R Z7439 u16 16) u80 80),Z300⟩,⟨(R u93 Z1083 93),Z4751,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z5292,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2602 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z496,Z3821,Z7533,Z496⟩,⟨(R u93 Z1287 93),Z4864,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R (R Z5428 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2821 103),Z6554,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3242,(R (R Z6945 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z617 u80 80),(R Z4218 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u96 Z1451 96),(R (R Z5051 u60 60) u124 124),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2313 109),Z5633,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3460,(R (R Z7293 u16 16) u80 80),Z182⟩,⟨Z970,Z4576,Z970,Z970⟩,⟨(R Z1761 u102 102),(R (R Z5180 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2502 49),Z5839,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3674,(R (R Z7460 u16 16) u80 80),(R u103 Z336 103)⟩,⟨(R u88 Z1133 88),Z4774,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,Z5322,Z1936,Z1936⟩,⟨(R Z2652 u60 60),Z6238,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z515,Z3866,Z7582,Z515⟩,⟨Z1332,(R (R Z4898 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2182,(R Z5474 u102 102),Z2182,Z2182⟩,⟨Z2851,Z6694,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,Z6991,(R u65 Z66 65)⟩,⟨(R (R Z720 u80 80) u94 94),Z4252,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u93 Z1494 93),Z5081,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,Z7317,(R u65 Z226 65)⟩,⟨Z1004,Z4671,Z1004,Z1004⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R u113 Z2521 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3719,(R (R Z7478 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1180 88),Z4801,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5362,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,Z3996,Z7748,Z543⟩,⟨(R Z1359 u94 94),Z4933,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2212,(R (R Z5503 u60 60) u124 124),Z2212,Z2212⟩,⟨(R u49 Z2902 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3353,(R (R Z7071 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z776,Z4343,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5108,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5702 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z267,Z3568,(R (R Z7407 u16 16) u80 80),Z267⟩,⟨(R u88 Z1027 88),(R (R Z4726 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1834,(R (R Z5244 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2553 113),Z6022,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z465,Z3761,Z7513,Z465⟩,⟨(R u96 (R u88 Z1238 88) 96),(R Z4829 u102 102),(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R Z2053 u39 39),Z5403,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z2771 126),Z6350,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,⟨Z1389,Z4973,Z1389,Z1389⟩,⟨Z2246,(R (R Z5548 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u126 Z2989 126),Z6842,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3050 u124 124),Z6918,(R u65 Z21 65)⟩,⟨Z599,(R (R Z4177 u60 60) u124 124),Z599,Z599⟩,⟨Z1415,Z5036,Z1415,Z1415⟩,⟨(R Z2292 u124 124),Z5594,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z162,Z3422,(R (R (R Z7194 u16 16) u80 80) u104 104),Z162⟩,⟨Z928,Z4418,Z928,Z928⟩,⟨Z1723,(R Z5159 u102 102),Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5798 u102 102),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z308,Z3641,(R (R Z7444 u16 16) u80 80),Z308⟩,⟨Z1114,Z4758,Z1114,Z1114⟩,⟨(R Z1869 u104 104),Z5298,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2612 113),Z6142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z501,Z3829,Z7537,Z501⟩,⟨Z1307,(R Z4871 u102 102),Z1307,Z1307⟩,⟨Z2166,(R (R Z5440 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u103 Z2829 103),Z6567,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u125 125),Z6950,(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4229,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5058,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5639,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z186,Z3465,(R (R Z7300 u16 16) u80 80),Z186⟩,⟨Z984,(R Z4603 u102 102),Z984,Z984⟩,⟨(R Z1787 u39 39),Z5186,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2508 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3689,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u103 Z344 103)⟩,⟨(R Z1146 u94 94),(R (R Z4781 u60 60) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1945,Z5333,Z1945,Z1945⟩,⟨Z2670,Z6282,Z2670,Z2670⟩⟩,⟨⟨Z519,Z3881,Z7618,Z519⟩,⟨Z1337,Z4907,Z1337,Z1337⟩,⟨Z2186,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2186,Z2186⟩,⟨(R Z2864 u24 24),Z6732,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3321,(R Z7012 u104 104),(R u65 Z70 65)⟩,⟨Z741,Z4260,Z741,Z741⟩,⟨(R u29 Z1508 29),Z5087,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),(R Z5676 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3527,Z7377,(R u65 Z239 65)⟩,⟨(R Z1015 u24 24),Z4692,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1822,(R (R Z5219 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2525 49),Z5966,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3729,(R (R Z7485 u16 16) u80 80),(R u88 Z391 88)⟩,⟨Z1186,Z4808,Z1186,Z1186⟩,⟨(R (R u103 Z2028 103) u104 104),Z5377,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2734,(R (R Z6323 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z547,(R Z4016 u102 102),(R Z7771 u104 104),Z547⟩,⟨Z1369,Z4946,Z1369,Z1369⟩,⟨Z2223,Z5515,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6793,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R (R Z7078 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4356,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z5757 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z276,Z3577,(R (R Z7412 u16 16) u80 80),Z276⟩,⟨Z1031,Z4734,Z1031,Z1031⟩,⟨Z1838,Z5254,Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3765,Z7518,Z475⟩,⟨(R u88 Z1243 88),Z4837,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2110 109),Z5408,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2783 u102 102),Z6378,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z569,Z4119,Z569,Z569⟩,⟨Z1394,Z4978,Z1394,Z1394⟩,⟨Z2255,(R Z5555 u102 102),Z2255,Z2255⟩,⟨Z2999,(R Z6856 u104 104),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R (R Z6936 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z606,Z4186,Z606,Z606⟩,⟨(R Z1437 u60 60),Z5041,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2298 45),Z5613,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z166,Z3433,Z7204,Z166⟩,⟨Z933,Z4467,Z933,Z933⟩,⟨Z1733,(R Z5164 u102 102),Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5803 u102 102),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z323 u39 39),Z3647,(R (R Z7448 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1119 u24 24),Z4764,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1880 45),Z5303,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2616 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z506,Z3845,Z7548,Z506⟩,⟨Z1321,Z4885,Z1321,Z1321⟩,⟨Z2174,Z5448,Z2174,Z2174⟩,⟨Z2835,(R Z6606 u104 104),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3292 126),Z6955,(R u1 Z42 1)⟩,⟨Z671,Z4236,Z671,Z671⟩,⟨(R u29 Z1474 29),(R Z5064 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3491,Z7307,Z190⟩,⟨Z989,(R (R (R Z4611 u60 60) u102 102) u124 124),Z989,Z989⟩,⟨(R u103 Z1796 103),(R Z5199 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z5853,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3706,(R (R Z7468 u16 16) u80 80),Z353⟩,⟨(R Z1169 u24 24),(R Z4790 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1949,Z5347,Z1949,Z1949⟩,⟨Z2677,(R (R Z6295 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z530,Z3885,Z7718,Z530⟩,⟨Z1347,Z4916,Z1347,Z1347⟩,⟨Z2193,Z5493,Z2193,Z2193⟩,⟨(R u88 Z2870 88),(R (R Z6779 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,(R (R Z7038 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z747 u16 16),Z4298,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R (R Z5690 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z257,Z3533,(R (R Z7398 u16 16) u80 80),Z257⟩,⟨Z1019,(R (R Z4698 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1826,Z5230,Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z5986,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3737,Z7491,(R u65 Z434 65)⟩,⟨(R u88 Z1228 88),Z4814,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2044,(R Z5383 u102 102),Z2044,Z2044⟩,⟨(R Z2755 u62 62),(R (R Z6334 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z556,Z4036,(R Z7797 u104 104),Z556⟩,⟨Z1376,Z4952,Z1376,Z1376⟩,⟨Z2236,Z5526,Z2236,Z2236⟩,⟨(R u113 Z2939 113),Z6807,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,Z7082,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4360 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5121,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u109 Z2424 109),Z5770,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z287,Z3591,(R (R Z7418 u16 16) u80 80),Z287⟩,⟨Z1035,Z4739,Z1035,Z1035⟩,⟨Z1848,Z5273,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6073,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z481,Z3794,Z7524,Z481⟩,⟨(R u96 (R u88 Z1247 88) 96),Z4844,(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2133,Z5414,Z2133,Z2133⟩,⟨Z2796,Z6434,Z2796,Z2796⟩⟩,⟨⟨Z579,Z4126,Z579,Z579⟩,⟨Z1401,(R (R Z4988 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2266 u60 60),(R (R Z5569 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3021 u60 60),Z6865,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39361 ok39361)
