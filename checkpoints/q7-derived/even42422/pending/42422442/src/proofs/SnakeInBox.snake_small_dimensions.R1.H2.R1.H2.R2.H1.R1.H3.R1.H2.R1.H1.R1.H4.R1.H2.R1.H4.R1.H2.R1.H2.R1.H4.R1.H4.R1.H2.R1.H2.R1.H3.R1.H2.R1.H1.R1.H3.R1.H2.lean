import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 11068532865973856059428) (lf 1080973874818842696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232104501263) (lf 9371729702649489375262) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722712109) (lf 1007672) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476787339) (lf 3195219) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 6641611572038928285712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416773) (lf 8264952087519248678956) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363537) (lf 13288128520) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 115460667555987) (lf 878297594512916496) (lf 115460667555987) (lf 115460667555987)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 9150485879449511854132) (lf 6510338079) (lf 6510338079)) (node (lf 135805995245751) (lf 7674737325460087685134) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412490009117514285188) (lf 878300893987373086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 117660629778496) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1080980466318344270) (lf 1892455) (lf 1892455)) (node (lf 141304358904001) (lf 108864805060676) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 1117009268907638868) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192783) (lf 8855301933377975222302) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 17181139000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787525) (lf 3440993) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524279136297) (lf 7822239221555506102288) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430150857) (lf 7084360467899201519662) (lf 14430150857) (lf 14430150857)) (node (lf 16443662515) (lf 140750642249736) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 11544059948) (lf 1269787) (lf 1269787)) (node (lf 175926223028284) (lf 98967589650476) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818512) (lf 8265096208204882935862) (lf 193520556818512) (lf 193520556818512)) (node (lf 1693419988264583272) (lf 11140382742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100617059360903) (lf 1008913530189774888) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638077641) (lf 123158993305676) (lf 15638077641) (lf 15638077641)) (node (lf 16040911047) (lf 9372063014101892137072) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 17181818990) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 112159850332176) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298454544) (lf 8855446048566051340318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826572574767) (lf 140751447654427) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789794827) (lf 3211631) (lf 43432789794827) (lf 43432789794827)) (node (lf 417835) (lf 9371846788543219826704) (lf 417835) (lf 417835)) (node (lf 778333) (lf 7527172397661583638574) (lf 778333) (lf 778333)) (node (lf 16712114405) (lf 140746883776524) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953313425) (lf 13087801408) (lf 12953313425) (lf 12953313425)) (node (lf 46734143692805) (lf 11677581358) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 954868679756595264) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 108862657576996) (lf 1040507) (lf 1040507))) (node (node (lf 31338833158153) (lf 107214061289518) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 131955757547606) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 936833944040112140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162383) (lf 7674737355146901635140) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 6420223621556246741008) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151123) (lf 7379562412976084877352) (lf 5839151123) (lf 5839151123)) (node (lf 1144046262788374702) (lf 107756703088648) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 9372026932528314974224) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9150548926545760272430) (lf 1728715) (lf 1728715)) (node (lf 66528440279095) (lf 1153035863212032012) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 55528894341157) (lf 15033172003) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 136351522422836) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 9150666034429723279432) (lf 7047258149) (lf 7047258149)) (node (lf 141304358953199) (lf 114360350015526) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3020251147) (lf 900827140072210486) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 8264898036627138740254) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 114359611818006) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293463) (lf 9076870049835984470086) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 112163272900684) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 8855247890182446678046) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722466349) (lf 15570526312) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740152582155) (lf 3424599) (lf 24740152582155) (lf 24740152582155)) (node (lf 135802505322663) (lf 783705505234534416) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 8265006130714777223212) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419314385) (lf 2097160) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1243039678052057092) (lf 107212048023568) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953575583) (lf 100066832859176) (lf 12953575583) (lf 12953575583)) (node (lf 8523604047) (lf 9150593965840568942644) (lf 8523604047) (lf 8523604047)) (node (lf 135805189939383) (lf 458772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 900827138461597726) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 139650862661696) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1080987063388209230) (lf 7047274535) (lf 7047274535)) (node (lf 17249018049) (lf 114362497499206) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 1117015860944044067) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 8855337962174994251806) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676941) (lf 1071964473856475204) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 3539297) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524816023593) (lf 7379562399781945344016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843415) (lf 8264961095818015064110) (lf 1843415) (lf 1843415)) (node (lf 1108019665060905138) (lf 140750776483848) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 17248559293) (lf 11543363628) (lf 17248559293) (lf 17248559293)) (node (lf 1843421) (lf 9371954895824997842998) (lf 1843421) (lf 1843421)) (node (lf 1693419988130267192) (lf 13959299094) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 6715398561535624495238) (lf 878300894926897196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181279307) (lf 14227767374) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 91269867290632) (lf 15503777959) (lf 15503777959)) (node (lf 3457285) (lf 1044942872669356088) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 123154966773776) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 9372026940224896368670) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438094895) (lf 1099009161364930670) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1548459) (lf 9150503874056812068880) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 918829986730311726) (lf 778315) (lf 778315)) (node (lf 136905641074869) (lf 9395699724) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 123158188507280) (lf 13691543628) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926681079912863791333380) (lf 131953073193006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1116998268757852224) (lf 1892547) (lf 1892547)) (node (lf 17248919773) (lf 130852890460196) (lf 17248919773) (lf 17248919773))) (node (node (lf 10920724715757726105608) (lf 1144009973803499566) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100344827885064449117683724) (lf 136354475212896) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 140746883817484) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375377) (lf 8560226106682844512324) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 40133315338245) (lf 40133315338245)) (node (lf 103366241173668) (lf 756683907470262288) (lf 103366241173668) (lf 103366241173668)) (node (lf 14295916691) (lf 8855337967672552390696) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 107756703105032) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389073414974177288) (lf 3408255) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 9371954891426951331886) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 16107462768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 112162400469046) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 1008918473160114252) (lf 7852564549) (lf 7852564549)) (node (lf 1153061708850118878) (lf 140748628885542) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11611234443) (lf 1116999922186387510) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 6715389548831227346974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 17181138966) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440927) (lf 1153049061915164752) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674276) (lf 116561319460942) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 8264961087021922041886) (lf 1712209) (lf 1712209)) (node (lf 13429734148748914294828) (lf 16510050422) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 42332338626565) (lf 3391835) (lf 42332338626565) (lf 42332338626565)) (node (lf 135252212596902) (lf 6715425569931664982032) (lf 135252212596902) (lf 135252212596902)) (node (lf 12617996332616565440534) (lf 7896125292435443646508) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153054011731837136) (lf 127550328602632) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47832446984211) (lf 1144021517400522768) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325175) (lf 11274928168) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 8265006136212335362102) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 891820483057057812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811120682653817520134) (lf 963877533244899358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 117661166649416) (lf 13490512069) (lf 13490512069)) (node (lf 7986798663) (lf 9150593983432754987092) (lf 7986798663) (lf 7986798663)) (node (lf 9482770504547611443392) (lf 129756331606096) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 86871082516496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 8265060166213724373022) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1044943975603830854) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891648401540) (lf 3342691) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 499763) (lf 8855301925681393827856) (lf 499763) (lf 499763)) (node (lf 1843413) (lf 7527136368864564609070) (lf 1843413) (lf 1843413)) (node (lf 66528306044981) (lf 1062977062656868360) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960982613777399830) (lf 12080144436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 131952938975276) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7822320312737077985344) (lf 843877) (lf 843877)) (node (lf 141303956300009) (lf 1044942872669356054) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8486322024707295297670) (lf 94568939372588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 16643981390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 698136016963354636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 140750776483896) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 6198817656675055681552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229187940496) (lf 8264925063722461151272) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140203907735783) (lf 140753864188020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564827) (lf 1116971880478785552) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 9150503890549486485550) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150688575524852891828) (lf 127552744914956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 417827) (lf 639043) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 105565196386356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 9371909865326282195008) (lf 1925283) (lf 1925283)) (node (lf 140753327849660) (lf 1044925280483213348) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 11342758052) (lf 900827139937992756) (lf 11342758052) (lf 11342758052)) (node (lf 130306155323595) (lf 139654620758136) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 10403037198) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522833) (lf 1153049061109858372) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3539277) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1098981675319574692) (lf 9371702673355143708688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 1116985074618318888) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 11006148616) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 4362592311) (lf 109961766567966) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 8264961099116549947444) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 127552879132686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517145063557) (lf 16643981379) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 123157516910646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 8855392030659290234956) (lf 15638241477) (lf 15638241477)) (node (lf 1148553160883421374) (lf 13288128568) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8633859947400709554314) (lf 107215269249088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 8264916051025648255006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 91269867438118) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 1153056758496673872) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 131954482479182) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523155985) (lf 864777995108745246) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726093) (lf 114359611818040) (lf 15906726093) (lf 15906726093))) (node (node (lf 95117487743115) (lf 3539291) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772813353) (lf 9371756716550672252944) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 8265105209906579554348) (lf 14967038151) (lf 14967038151)) (node (lf 7986913395) (lf 891820483057057800) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777031044682629126) (lf 13087522846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 131952670539816) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 8265060179407863906358) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393833) (lf 1044943972181000212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005338443943) (lf 774711505823563816) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 139651399532616) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 9372026971011221946454) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 17181573200) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 98965710602256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 1116979577060179998) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929839) (lf 1044949473161969744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 43431850270727) (lf 3342697) (lf 43431850270727) (lf 43431850270727)) (node (lf 516147) (lf 900799095546380304) (lf 516147) (lf 516147)) (node (lf 1843401) (lf 8265006131814288850990) (lf 1843401) (lf 1843401)) (node (lf 136905641320629) (lf 78074720927756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 999903581552459918) (lf 13087719478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7822338327135587500096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018101) (lf 140753058463766) (lf 17249018101) (lf 17249018101))) (node (node (lf 57727112241189) (lf 878300895061114926) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 10403020812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260681) (lf 1107999865461932088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 711647911196475408) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 7084369471799921393704) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 140746883694600) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206245908618) (lf 3449251) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855787295240175770) (lf 8855401004873196158992) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 1080959575597367342) (lf 1810587) (lf 1810587)) (node (lf 69827109511271) (lf 936825693676175372) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1466531) (lf 14362001443) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 116560312827956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8855355999663247949896) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 8560181053094384680996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15570641062) (lf 1116991674574110772) (lf 15570641062) (lf 15570641062)) (node (lf 130305886871693) (lf 7084306415907579953182) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 90170355646486) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293461) (lf 9076734941847163109446) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006739467) (lf 3539279) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 774698305979777040) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 9371954888128416448552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363565) (lf 891803990382395400) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114358941237388) (lf 878288798419763216) (lf 114358941237388) (lf 114358941237388)) (node (lf 4228309039) (lf 117658348077086) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 7822284277342989189172) (lf 1810637) (lf 1810637)) (node (lf 136905775440055) (lf 936826793187803150) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 9371909871923351961676) (lf 15906676901) (lf 15906676901)) (node (lf 17249067201) (lf 15972810808) (lf 17249067201) (lf 17249067201))) (node (node (lf 59926403964941) (lf 918844288233209928) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 7895990176750040891422) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 1107976778201088038) (lf 16040943787) (lf 16040943787)) (lf 3309861))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 11068532857727317475340) (lf 1117002671837872200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028197523471) (lf 6715425577628246376478) (lf 61028197523471) (lf 61028197523471)) (node (lf 59930564993069) (lf 13154607172) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 6715398548333900709904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364932) (lf 8264961094718503436332) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 13959299080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122323) (lf 878307490117713936) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523341855) (lf 94569274638376) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 8265060178308352278580) (lf 6376054863) (lf 6376054863)) (node (lf 140204310323415) (lf 1153035863346249742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526037914533249156) (lf 819744752982736926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1117009263874179150) (lf 7449944167) (lf 7449944167)) (node (lf 141304358772929) (lf 114362363281476) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 1080981571400237142) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750412305) (lf 9150449838557864919070) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177933) (lf 891820483057057819) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552868493) (lf 3473761) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737953542185) (lf 8855256889685120040976) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711868629) (lf 8264952088618760306734) (lf 16711868629) (lf 16711868629)) (node (lf 16577880275) (lf 936857579513495560) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 11543273516) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 100067101294636) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556802128) (lf 8855401025763917086774) (lf 193520556802128) (lf 193520556802128)) (node (lf 13872496543863466164280) (lf 891803990382395414) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005875364007) (lf 1144006675268616232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249747652) (lf 131955086458956) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 85221547401228) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 17181884534) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 7717969971) (lf 9664315408) (lf 7717969971) (lf 7717969971)) (node (lf 101553901350691461164236816) (lf 9150593953745941037086) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856700463) (lf 140751448268880) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 94905178124558540946620442) (lf 918813494055895056) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 900815588220796974) (lf 761939) (lf 761939)) (node (lf 16712114389) (lf 90169349013516) (lf 16712114389) (lf 16712114389))) (node (node (lf 1581201) (lf 13422362659) (lf 1581201) (lf 1581201)) (node (lf 55531042086981) (lf 116559910174766) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 963875879145553984) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 114360215797796) (lf 1007723) (lf 1007723))) (node (node (lf 57728185999397) (lf 1008901984982138926) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 136353804124246) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 1044920335097200652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211535) (lf 8560181070686570725444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 108862792384647) (lf 3424585) (lf 108862792384647) (lf 108862792384647)) (node (lf 93091568025198314593337380) (lf 6715371526736136437776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102158438002440724053245970) (lf 8265006128515753967656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144046262788341934) (lf 108856348934152) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953559221) (lf 9372062961325334003728) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 9371909855430677545006) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 9529622542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88253503491431971867082756) (lf 15033720928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 139650057355316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 9372026963314640552008) (lf 7852630117) (lf 7852630117)) (node (lf 141304358953183) (lf 127554489745446) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7181033515) (lf 107214598160438) (lf 7181033515) (lf 7181033515)) (node (lf 130306960629957) (lf 8855193846986918133790) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 127553751547926) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326231) (lf 1153056757825585222) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 954875284275494988) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 7084369466302363254814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930162339885) (lf 15838961772) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 42332338626571) (lf 3490135) (lf 42332338626571) (lf 42332338626571)) (node (lf 104465887019174) (lf 8855220860888101011472) (lf 104465887019174) (lf 104465887019174)) (node (lf 65426781003799) (lf 7527172396562072010796) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818464107210014928) (lf 107756703383560) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645083369476) (lf 963877532305375248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114341567) (lf 105564391079976) (lf 17114341567) (lf 17114341567)) (node (lf 6375989279) (lf 9371954894725486215220) (lf 6375989279) (lf 6375989279)) (node (lf 9372063017957968363734) (lf 13959299092) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724199943) (lf 918841536971112478) (lf 30239724199943) (lf 30239724199943)) (node (lf 12101532530700077023300) (lf 112163608428616) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7986864231) (lf 1117015860944044110) (lf 7986864231) (lf 7986864231)) (node (lf 17248952545) (lf 127556637229126) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 1117015865977405536) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 9371846796239801221150) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676909) (lf 1107993270875504708) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 3162467) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11511056563710617616424) (lf 7527136352371890192400) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1761481) (lf 9150404811357684154414) (lf 1761481) (lf 1761481)) (node (lf 2007157) (lf 1044949469739221000) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 11677491246) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 116559775957036) (lf 140750441922748) (lf 140750441922748)) (node (lf 1843409) (lf 9150666024534118629430) (lf 1843409) (lf 1843409)) (node (lf 141303956300021) (lf 2097174) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8486322024707362447522) (lf 878307491996762156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5167996939) (lf 14362001486) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 1269768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 936857579513495608) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 131951059927056) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 8855211866882985787432) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 1108016360619688046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96216999387275) (lf 3457393) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548443) (lf 9371864802941729341456) (lf 1548443) (lf 1548443)) (node (lf 1007711) (lf 7822338317239982850094) (lf 1007711) (lf 1007711)) (node (lf 16443547861) (lf 107761535320076) (lf 16443547861) (lf 16443547861))) (node (node (lf 303139) (lf 13690830915) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 136351119769646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1144019866924728384) (lf 1892515) (lf 1892515)) (node (lf 140753864851676) (lf 134151425392676) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10920940896786378440740) (lf 819754099167117364) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100344827939109294114947084) (lf 139653010145376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 140746884603916) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408145) (lf 9076734940747651481668) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319574692) (lf 8264898028930557345808) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16309215443) (lf 8265060171711282511912) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 108856348950536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851340) (lf 3441023) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548469) (lf 98966650126366) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 9150666020136072118318) (lf 6510321749) (lf 6510321749)) (node (lf 113039213253971786519593014) (lf 9529917454) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789314) (lf 12214452278) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 1080976068271784012) (lf 6778560549) (lf 6778560549)) (node (lf 1153061708850118846) (lf 1153035864956862502) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15772000427) (lf 1144014371850010678) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 774706002561171486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 1153051260938453072) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 117660831105102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 8855256897381701435422) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177963) (lf 2097179) (lf 16175177963) (lf 16175177963))) (node (node (lf 42334217707533) (lf 3440987) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252682399910) (lf 7379508356586416799760) (lf 135252682399910) (lf 135252682399910)) (node (lf 12618104422856248672278) (lf 8265060173910305767468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153054011731804368) (lf 129749620293640) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30238650327047) (lf 10603487262) (lf 30238650327047) (lf 30238650327047)) (node (lf 12819226783) (lf 116559507521576) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 9150485880549023481910) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957162926262) (lf 936856480001851412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811120685952352403462) (lf 1080971123556745246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 9371954912317672259668) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 130855843250256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 1071952929991475342) (lf 92368640737296) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 963857187447881758) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1107994370387132486) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 9150449830861283524624) (lf 499755) (lf 499755)) (node (lf 16711852233) (lf 864786791201767470) (lf 16711852233) (lf 16711852233)) (node (lf 66528305913909) (lf 1108013059601661960) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10551960982613777399822) (lf 13087703092) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 136350985551916) (lf 680003) (lf 680003)) (node (lf 876645) (lf 9150485886046581620800) (lf 876645) (lf 876645)) (node (lf 17249018103) (lf 140750642249750) (lf 17249018103) (lf 17249018103))) (node (node (lf 1384489) (lf 107213927071788) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 17046683726) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 85221546573836) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178761) (lf 1044949469739221048) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 6420178585559972954128) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653840) (lf 9150368779262130241576) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192058031) (lf 140753998405750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466539) (lf 1143993478645661712) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 954858784151945262) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 1597518) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 109963242962996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9150593972437638709312) (lf 1990851) (lf 1990851)) (node (lf 134156258083004) (lf 1062939679261130788) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 127554691580068) (lf 107214463942708) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912724082829) (lf 6420223629252828135454) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 140747891392526) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178773) (lf 1153056757691367492) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134153036538020) (lf 6420241635954756255760) (lf 134153036538020) (lf 134153036538020)) (node (lf 46734814781461) (lf 8265105207707556298792) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138960) (lf 1062939679260966920) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 114908697059469) (lf 10939924496) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592303) (lf 112160789856286) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 7379562419573154644020) (lf 1843421) (lf 1843421)) (node (lf 140204444672231) (lf 129751902421006) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125906229469349) (lf 16644595832) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 131953610063926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 9371900864724097204300) (lf 15638241445) (lf 15638241445)) (node (lf 17249067257) (lf 13959299128) (lf 17249067257) (lf 17249067257))) (node (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 9150359766565317345310) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 891803996086911014) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 1153052362060709992) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 136352529055822) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 7822284265248361283614) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 127553751547960) (lf 15906726061) (lf 15906726061))) (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279136309) (lf 7379517363785671557136) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 9371909854331165917228) (lf 16577650887) (lf 16577650887)) (node (lf 7986896979) (lf 936856480001851400) (lf 7986896979) (lf 7986896979))) (node (node (lf 10256777044239291965458) (lf 11275624488) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1441187619047702584) (lf 136350717116456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1008906378532208694) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393785) (lf 140750776483860) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100616656707719) (lf 819747494782369827) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 13690847308) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 9150666047623862812768) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 17181769832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487368) (lf 1144001175227056158) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856897103) (lf 1071971070926241872) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 25840603766799) (lf 3359083) (lf 25840603766799) (lf 25840603766799)) (node (lf 516139) (lf 8265042144118633463824) (lf 516139) (lf 516139)) (node (lf 2040033) (lf 8855301942174068244526) (lf 2040033) (lf 2040033)) (node (lf 16443662549) (lf 639588116658765836) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302673) (lf 12885426211) (lf 1302673) (lf 1302673)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 7896125303430559924288) (lf 1892581) (lf 1892581)) (node (lf 16712114409) (lf 91270471270436) (lf 16712114409) (lf 16712114409))) (node (node (lf 31338833174537) (lf 864786790262095907) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 136353669906516) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205487820840) (lf 85221546852364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293449) (lf 140751447654456) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 8264852992934283558928) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 819747496393097256) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 9529573384) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 783713206245908614) (lf 3506553) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548349) (lf 8855446040869469945872) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1116988373153202222) (lf 1827027) (lf 1827027)) (node (lf 69827109511255) (lf 1062926485121597452) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1351717) (lf 14362632278) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 117659824472116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1080973869248528456) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 1153030367264423972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15570641060) (lf 1116999922052169780) (lf 15570641060) (lf 15570641060)) (node (lf 121510062301381) (lf 7379454321087469649950) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789159081) (lf 91269867290646) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162391) (lf 1153035867104346182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 5033287691) (lf 3178833) (lf 5033287691) (lf 5033287691)) (node (lf 65424767508503) (lf 8855211853688846254096) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 6715398563727063498796) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107217) (lf 140748628738056) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675923) (lf 756694357259911184) (lf 1543675923) (lf 1543675923)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 8265006135112823734324) (lf 6510338135) (lf 6510338135)) (node (lf 136905775308983) (lf 1107963581578018830) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229436549) (lf 774708756708950046) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 112163071557696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8855446073854818779212) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969585) (lf 16375513144) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 33538124849165) (lf 109964249645128) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 8264925058224903012382) (lf 43435743043599) (lf 43435743043599)) (node (lf 1071986469458493610) (lf 140748629696550) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 11068532865973856059404) (lf 1144024269602144328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 7896017198347805163550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 13288824902) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 7084333429808762830864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9150404810258172526636) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 15570108424) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801122309) (lf 900827137522073616) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575607) (lf 95668786282536) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1008905279020580916) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 1153049057485979662) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 878301993499017246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 131954281152576) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1008923970718318670) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 127556503011396) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 11142328842320922066958) (lf 1144031966183538774) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434513) (lf 9371810767442782191646) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177901) (lf 936856485035114564) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 66524816023605) (lf 9150404794865009737744) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761493) (lf 7084369475098456277038) (lf 1761493) (lf 1761493)) (node (lf 16577880243) (lf 1044943972181000200) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 13087637548) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 105564659515436) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843423) (lf 8855446061760190873654) (lf 1843423) (lf 1843423)) (node (lf 1693419988264583224) (lf 458774) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 127005338427527) (lf 783720904101576748) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1269883) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 891820483057057848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 116557896908816) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 9371954882630858309662) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324303) (lf 140751448006736) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43433863667727) (lf 3309935) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 7822338300747308433424) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 8855337970971087274030) (lf 761931) (lf 761931)) (node (lf 16712114357) (lf 1153011673955860492) (lf 16712114357) (lf 16712114357))) (node (node (lf 1843345) (lf 13422362691) (lf 1843345) (lf 1843345)) (node (lf 46734412128261) (lf 117659421818926) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 1008911876090347584) (lf 1925351) (lf 1925351)) (node (lf 17248985325) (lf 127554355527716) (lf 17248985325) (lf 17248985325))) (node (node (lf 57727112224777) (lf 1116988373152940067) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 139652339056726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803303) (lf 1098963530625744908) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244303) (lf 9076689904751377694788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134925950983) (lf 3457353) (lf 40134925950983) (lf 40134925950983)) (node (lf 93091568025198314593337364) (lf 7084306408210998558736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9371810772940340330536) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983726) (lf 114354578161672) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953559213) (lf 92369580261406) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 8855446057362144362542) (lf 1663131) (lf 1663131)) (node (lf 69826975260759) (lf 90169483231246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274378863047984037892) (lf 15033172035) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 105565330604086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 954875276826361932) (lf 7315693637) (lf 7315693637)) (node (lf 141304358887647) (lf 134151559610406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 90068884478223274941366282) (lf 1008906383028650038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 9150341752166807830558) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 130852286480406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 7379517371482252951582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749316948012) (lf 15973179502) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 42334217674763) (lf 3539287) (lf 42334217674763) (lf 42334217674763)) (node (lf 1107989974220161190) (lf 9150368766067990708240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65426780905495) (lf 900814488709169196) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 108856349229064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 30238650327059) (lf 1080971122617221136) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 109962437656616) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 7379562420672666271798) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363702) (lf 16375513108) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628540203047) (lf 107212987547678) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101424440460528091144) (lf 13422411848) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449927751) (lf 1117024657037197390) (lf 7449927751) (lf 7449927751)) (node (lf 17248952513) (lf 17181491270) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 1144037461594194016) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 7822338308443889827870) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 140750642962500) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 3195235) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11511308765289750364200) (lf 864770298527350800) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2040023) (lf 9371765740242601426990) (lf 2040023) (lf 2040023)) (node (lf 66528306159669) (lf 1107999865461932040) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10551816850382935736334) (lf 13087653934) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 565315) (lf 117659287601196) (lf 565315) (lf 565315)) (node (lf 2105569) (lf 9372026953419035902006) (lf 2105569) (lf 2105569)) (node (lf 136905775554793) (lf 114354578456598) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486285992611741450374) (lf 918828892922937388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7181295691) (lf 15033172046) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 10402332680) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 1044943972181000248) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 136349106503696) (lf 16308953267) (lf 16308953267)) (node (lf 132505178546321) (lf 9371720700947792756776) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735787) (lf 140753461534830) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 1008885487811280912) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 8265060175009817395246) (lf 778267) (lf 778267)) (node (lf 16443547829) (lf 108861046964236) (lf 16443547829) (lf 16443547829))) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 139649654702126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9371900858127027437632) (lf 1990891) (lf 1990891)) (node (lf 140753864851644) (lf 135250937036836) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10920940896786378424328) (lf 878301994975412276) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344827939109294114897932) (lf 136355548954736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 738675560569667598) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457297) (lf 1153035866970128452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134153036538034) (lf 8855193839290336739344) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430134419) (lf 1008898681950814248) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 114354578178056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225023080250851336) (lf 3473791) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548461) (lf 100066161770526) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 9372062977818008420398) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 107761669537806) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 95119098552453) (lf 16107724912) (lf 95119098552453) (lf 95119098552453)) (node (lf 963880284776317062) (lf 116560447045686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 1117004865827618892) (lf 15906709733) (lf 15906709733)) (node (lf 1153061708849987774) (lf 1153049059096592422) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11745452171) (lf 900827140743299136) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 7822194193255813709854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 11007123492) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 1153052360450097232) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674252) (lf 123156241842254) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 9150404802561591132190) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 2097307) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217674757) (lf 3473755) (lf 42334217674757) (lf 42334217674757)) (node (lf 1107989974220161190) (lf 7527082309176361648144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104422856248573974) (lf 963864884029276204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153054011597586640) (lf 135247849521160) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325167) (lf 117659019165736) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 9371846809433940754486) (lf 17114587295) (lf 17114587295)) (node (lf 9372058511608756486326) (lf 140750642249748) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100617059377319) (lf 1116999920575774750) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 131954818023496) (lf 14027399367) (lf 14027399367)) (node (lf 6912794663) (lf 8855446079352376918102) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 134154378182736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 94567664025616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 1008893184392675358) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574827) (lf 140750777180230) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 17043571204107) (lf 3211625) (lf 17043571204107) (lf 17043571204107)) (node (lf 499739) (lf 9371810759746200797200) (lf 499739) (lf 499739)) (node (lf 1745097) (lf 7822284274044454305838) (lf 1745097) (lf 1745097)) (node (lf 64328208916533) (lf 140753058463752) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 86441664369572064459407374) (lf 12215148598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 139649520484396) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 9371846814931498893376) (lf 843843) (lf 843843)) (node (lf 16712130793) (lf 1044949469739221014) (lf 16712130793) (lf 16712130793))) (node (node (lf 31338833174565) (lf 1080971124496269356) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 738675560435449868) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 1071971067906097208) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 6641539514444890226704) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080987069898621072) (lf 9371729708147047514152) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 140203907735727) (lf 9395339272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 711647915559436422) (lf 3342711) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466523) (lf 9150539902853831098384) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 963865983540903982) (lf 1810643) (lf 1810643)) (node (lf 69827109511283) (lf 135249326424076) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 112162266251316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 9371954901322555981888) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 1071946878650089508) (lf 2089087) (lf 2089087))) (node (node (lf 127554691580068) (lf 954870335466537012) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 6641584558137745408030) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1269780) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195157) (lf 8560226107782356140102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205152083120300038) (lf 3457359) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499191) (lf 6715389541134645952528) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 8855446054063609479208) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657386792527921232) (lf 140748494503944) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14026940559) (lf 9664225296) (lf 14026940559) (lf 14026940559)) (node (lf 4362592287) (lf 10603839518) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 7527136372163099492404) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 130851414065166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125905424130181) (lf 17046986878) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 136351656640566) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8265105227498765598796) (lf 16443613413) (lf 16443613413)) (node (lf 17249067249) (lf 15570108472) (lf 17249067249) (lf 17249067249))) (node (node (lf 24741897609229) (lf 1080971125838446656) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 9371720695450234617886) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 1044926383417786406) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 1153056760107286632) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3506479) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 139651063988302) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434569) (lf 7896071241543333707806) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 130852286480440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737953558569) (lf 7527091316375616405520) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 9150593961442522431532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896691) (lf 1044942872669356040) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 11274838056) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 139649252048936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 1116992771199713334) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440295481) (lf 140751447654420) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875314855) (lf 107213658636328) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 9372026976508780085344) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 135255768875116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 105562780467216) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 9371900839435329765406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856897071) (lf 1098992668690514000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 43432789811215) (lf 3195245) (lf 43432789811215) (lf 43432789811215)) (node (lf 516123) (lf 8855337954478412857360) (lf 516123) (lf 516123)) (node (lf 2040009) (lf 9150449847353957941294) (lf 2040009) (lf 2040009)) (node (lf 16443662517) (lf 882782497342128140) (lf 16443662517) (lf 16443662517))) (node (node (lf 1581215) (lf 12886237248) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 109962840309806) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8265060184905422045248) (lf 1925349) (lf 1925349)) (node (lf 17249018089) (lf 11006312484) (lf 17249018089) (lf 17249018089))) (node (node (lf 57728185999399) (lf 900827139535339566) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 139652204838996) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 882790748511567884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326217) (lf 1062977062656868408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299797) (lf 8855148803294062952464) (lf 64325524299797) (lf 64325524299797)) (node (lf 7718215763) (lf 8264961092519480180776) (lf 7718215763) (lf 7718215763)) (node (lf 9372026984762366017710) (lf 78069083783176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206178758790) (lf 3539321) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575925) (lf 9371954874934276915216) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1144009971320078382) (lf 1827019) (lf 1827019)) (node (lf 69827109511223) (lf 140746884055052) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29140078370853) (lf 14362001475) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1144024264971239496) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 8707908128071660404772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400875) (lf 1144013272338382900) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 7527028273677414498334) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 1269782) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211543) (lf 9076843028238220197958) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 9150359758868735950864) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879316) (lf 7895990184446622285868) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363561) (lf 458760) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5570224147) (lf 774708755769425936) (lf 5570224147) (lf 5570224147)) (node (lf 8523341879) (lf 131951999451166) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 8855301945472603127860) (lf 6510338127) (lf 6510338127)) (node (lf 140204310421719) (lf 140747018272782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641602578041397330052) (lf 878296495940796446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874311) (lf 12885540928) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 9371954907919625748556) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969537) (lf 16509747256) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 59926403915789) (lf 954873085252239432) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 8855220868584682405918) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 458779) (lf 1941613) (lf 1941613)) (lf 3162407))))) (node (node (node (node (node (lf 548871) (lf 3424553) (lf 548871) (lf 548871)) (node (lf 11068532865973856010252) (lf 112161125417036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100948774286038799349235726) (lf 8264952079822667284510) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722662957) (lf 13959913552) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 7527055287578597376016) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 9371765739143089799212) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419347153) (lf 16375513096) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243022085866012676) (lf 918841536031588368) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953575599) (lf 98967321215016) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 8265096207105371308084) (lf 6376054815) (lf 6376054815)) (node (lf 140204310192311) (lf 11006148628) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 878307491057238046) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1144031961552699470) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 17181474884) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 1080987068958376032) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395977) (lf 900806792127774750) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 1044942876092203076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774698310208405636) (lf 3514795) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279119913) (lf 9371765723749927010320) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711950551) (lf 819750794927980590) (lf 16711950551) (lf 16711950551)) (node (lf 16309182643) (lf 1107994367903711240) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 11677319203) (lf 1269907) (lf 1269907)) (node (lf 17248559295) (lf 112161729380396) (lf 17248559295) (lf 17248559295)) (node (lf 17248821469) (lf 9150593966940080570422) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264484920) (lf 13288128534) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127005875298439) (lf 878297596391964716) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302231115) (lf 139651667968076) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 135250333098102) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 936856480001851448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 107763146522757) (lf 3506497) (lf 107763146522757) (lf 107763146522757)) (node (lf 12148170899) (lf 117657408552976) (lf 12148170899) (lf 12148170899)) (node (lf 114912724066449) (lf 9150666011339979096094) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438291535) (lf 1108013062084804712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81604190059559036492267526) (lf 3342703) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548467) (lf 8855355968876922372112) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 9371846805035894243374) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 91268860657676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 13423370312) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 123156980039726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1080969471202017344) (lf 1990887) (lf 1990887)) (node (lf 17248985277) (lf 129753378816036) (lf 17248985277) (lf 17248985277))) (node (node (lf 57728185999369) (lf 1116999921649516590) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 1107970729880502284) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326223) (lf 1153030369411907652) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 22541129293829) (lf 22541129293829)) (node (lf 134702322573477) (lf 7379454313390888255504) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 900812289685913640) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 91262015422472) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 1581245) (lf 94568603549726) (lf 1581245) (lf 1581245)) (node (lf 999920077649821850) (lf 9150593962542034059310) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 69826975162455) (lf 738668407972724750) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414891845003001860) (lf 15033983072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 963882476215320652) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388959) (lf 17181229094) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11745468587) (lf 1116992774085738550) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 9371702681051725103134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 135250333057046) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408159) (lf 9076843033735778336848) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 1144026466477916236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 819741998834958366) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429720636300764741676) (lf 16375832692) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740152582149) (lf 3359067) (lf 24740152582149) (lf 24740152582149)) (node (lf 135252682399922) (lf 9371729694952907980816) (lf 135252682399922) (lf 135252682399922)) (node (lf 12618104422856248672326) (lf 8855337969871575646252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085498367919587536) (lf 114354578456584) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47830836371475) (lf 1116999919636250640) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292319) (lf 112161460944936) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 864791189248278582) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 114354578456596) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811084653856798556166) (lf 954870333990141982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 116561655005256) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1144046255204073550) (lf 7449927719) (lf 7449927719)) (node (lf 141303956250817) (lf 127557308317776) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1144037463741677664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 7896125284738862252062) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 936857584546742342) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 3309923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516157) (lf 7822284257551779889168) (lf 516157) (lf 516157)) (node (lf 16711950549) (lf 7379562416274619760686) (lf 16711950549) (lf 16711950549)) (node (lf 64329148440629) (lf 140751447654408) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 123156845821996) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 900825483825446976) (lf 17248821457) (lf 17248821457)) (node (lf 16712130805) (lf 936856480001851414) (lf 16712130805) (lf 16712130805))) (node (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 16107044942) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 127553751547912) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 1107994367903711288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 16308920467) (lf 139647641436176) (lf 16308920467) (lf 16308920467)) (node (lf 1080987069898653896) (lf 7379481348182792060968) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 1108019659154571380) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564843) (lf 1080943082922950672) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 8855355985369596788782) (lf 680011) (lf 680011)) (node (lf 16443416757) (lf 114358605185036) (lf 16443416757) (lf 16443416757))) (node (node (lf 352291) (lf 1335374) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 100067638165556) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 8855401031261475225664) (lf 1925315) (lf 1925315)) (node (lf 140753864720572) (lf 17181212708) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 128104447402149) (lf 864790095440904244) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 139654083887216) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 747682759824424974) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490065) (lf 9076843027138708570180) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134152566751396) (lf 9150341744470226436112) (lf 134152566751396) (lf 134152566751396)) (node (lf 8929188018558074372242) (lf 1080956277062484008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 127550328324104) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225023080250834952) (lf 3506559) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7379517383576880857140) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672243) (lf 114358739402766) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692598437) (lf 16644333688) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035937878814244998) (lf 117659958689846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 1144026463994495052) (lf 16443580645) (lf 16443580645)) (node (lf 1153061708313116862) (lf 13153894456) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15772016811) (lf 918841539252813888) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 7895981169550786134046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261412394) (lf 11141341222) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522847) (lf 1153055658985029712) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 131952334995534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 7379562407478526738462) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 2097275) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 8855247882485865283600) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134471) (lf 8265096202707324796972) (lf 14430134471) (lf 14430134471)) (node (lf 1990771) (lf 17180327944) (lf 1990771) (lf 1990771))) (node (node (lf 10256632915856606773254) (lf 10603749406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325151) (lf 123156577386536) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 918834384776822838) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 936857579513495572) (lf 2039929) (lf 2039929))) (node (node (lf 96218610196615) (lf 1144021518340046878) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035271) (lf 136352864600136) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 9150666042126304673878) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 135253889826896) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843385361) (lf 1080950779504345118) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929871) (lf 140750776918086) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 17043571204103) (lf 3309929) (lf 17043571204103) (lf 17043571204103)) (node (lf 1007677) (lf 7527172381168909221904) (lf 1007677) (lf 1007677)) (node (lf 2040021) (lf 7896071250339426730030) (lf 2040021) (lf 2040021)) (node (lf 16712114419) (lf 140753998102536) (lf 16712114419) (lf 16712114419))) (node (node (lf 14966579343) (lf 12214362166) (lf 14966579343) (lf 14966579343)) (node (lf 1630403) (lf 98967723868206) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 918839882334961728) (lf 942147) (lf 942147)) (node (lf 141303956283625) (lf 140751447654422) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 22542605918217) (lf 1144008874291871788) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 123159530176596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129453998121) (lf 747682759690207244) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227913) (lf 1098992666072973368) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 7526983229984559317008) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 8264952085320225423400) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773485231) (lf 76969572139016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783705509597364358) (lf 3424633) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1400987) (lf 9371900831738748370960) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1008901980485697582) (lf 1810635) (lf 1810635)) (node (lf 66528440377399) (lf 17181016076) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 12080234548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 9372062987713613070400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902529118) (lf 140748494667812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127554691580068) (lf 1008905283517022260) (lf 127554691580068) (lf 127554691580068)) (node (lf 112713566560397) (lf 6715371534432717832222) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 107762541953044) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277077) (lf 8781587036667273412678) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083120300036) (lf 3490127) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772698647) (lf 7379472327789397770256) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 9150593959243499175976) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 11140382728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940557) (lf 13087408144) (lf 14026940557) (lf 14026940557)) (node (lf 8523358271) (lf 116558836432926) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 864790089736650804) (lf 1810645) (lf 1810645)) (node (lf 140204444672183) (lf 17181032462) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 139650191573046) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 8855401037858544992332) (lf 15906676933) (lf 15906676933)) (node (lf 17249067233) (lf 15838576696) (lf 17249067233) (lf 17249067233))) (node (node (lf 59926403964965) (lf 1116998271643877440) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 6715398556030482104350) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1071947981182058534) (lf 16040943819) (lf 16040943819)) (lf 3260709)))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523123217) (lf 8265006123018195828766) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177957) (lf 135250333057080) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743109) (lf 3408225) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524816023607) (lf 819734302253563920) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101255893) (lf 9371954890327439704108) (lf 15101255893) (lf 15101255893)) (node (lf 16443662547) (lf 1107993268392067080) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044239291965446) (lf 13087604776) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187619047702584) (lf 95669054717996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 1144014369366589494) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077753) (lf 11006148630) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127004935774343) (lf 1008898686447255592) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 9372063005305799114848) (lf 16577847527) (lf 16577847527)) (node (lf 3293443) (lf 135255903092846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3557187603) (lf 109960827043856) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298487312) (lf 9371909846634584522782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574799) (lf 1107999867945271376) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 3342701) (lf 43433863553039) (lf 43433863553039)) (node (lf 1007679) (lf 9150485859658302554128) (lf 1007679) (lf 1007679)) (node (lf 1117015867253227720) (lf 9371810776238875213870) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 134706483601589) (lf 140746883760140) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1843359) (lf 12885450816) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 112161863598126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 8855355995265201438784) (lf 1990885) (lf 1990885)) (node (lf 1153058410315284712) (lf 107763145932836) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 57727112241161) (lf 918829992434565166) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 891797947766325260) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 140753058463800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 9371657637358869921808) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 9371765736944066543656) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317913796782) (lf 936826793187459080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 4362575917) (lf 9150666003643397701648) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 9150539919346505515054) (lf 1826971) (lf 1826971)) (node (lf 66528440279127) (lf 1153029266142167052) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 29140078338053) (lf 14362894422) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 8855446071655795523656) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 11140530214) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 756691604051656734) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 108862053597206) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277079) (lf 1153049061244076102) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13624254603) (lf 3244369) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 9371720687753653223440) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916741) (lf 7527082324569524437036) (lf 14295916741) (lf 14295916741)) (node (lf 132507192074449) (lf 13153894408) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161436819) (lf 878296495001272336) (lf 14161436819) (lf 14161436819)) (node (lf 4228243487) (lf 136350046027806) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 8265042163909842763828) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 7674728318260832927758) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113757855906) (lf 878297595452440606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453641) (lf 116561118134336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9150666036628746534988) (lf 15369543845) (lf 15369543845)) (node (lf 141304358904033) (lf 2097208) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61029271330887) (lf 9150368773764572102686) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129722712141) (lf 1269816) (lf 62129722712141) (lf 62129722712141)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p37836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc38f825b055a455a8b5c00d003a15ec240835aa2d3226c401516789ba0f9a8b2d0f91165422e030908aa2c71a742bd8556a0470cd4811516184fe455a42fc32f06ce04648a9885ea2bf16442468366a28b451402888b70f7701cc149c89b0f750a4614882cd052545762b7873b0bc920be0a5882ea2af05348ab510b829a09e40de8191221617028adc65f0cca1dec3b647c591a21f128acc14d0376063c8888072a2af162402b819086d70cdc1b55155829a03ec13b819110030474400915391861f7a1b7c05f06dd09ce0b8826f84e60b1c137507180c241c28a8c49b06d5453e1ce85710bbd453626983110ed9452e37b87d8a293054c020817ca28f0bd428090e8902323344084815909620528a2c5870b7d450e0ef8226a28315fc0c2513f80fa029a89ec30d051544ee2aa80269ad3109421c84311ad1405e1138741202d44e60498ba0917320f445c4165829600d40fe8164a26f1a74894513580fa034a899c07d01551c4e34e86d08e1f1c3c2a38712a2633e447c986691f1d44be1839084a25b035c0f4807d042d20ee47882c3109620ea895c8eb1053236441451298b3e1d843865127842208640f480a8a24b01f40545123825202a2233c4670d51448603e80d4a20b44147c7511f82ae07a4013510d80a2443288ec2790321446e00d855686cb0cbc1b25119865e016c1b35117848a0b6288ac2cb05ae083a889c1550b46155a888d01f0f65440e1bf9102a21f01c43f9c7f311c21ed2885d01f1165440e881910b00e14436197836500e2216642c910b91be1eca85cc019217144260f3822ea20f108421c8a68a20b3e5438c8f96a2070cbc0a687fd10b206443718366a203165c2f050ff9622108458b50fd858620fc4738832a1f70bcc18e48d78e4a1e9e3d388d686930cb41a44ebd806a00f475e50f991be216287bc4d909ca0fa287ac14b02c943ce196855f07060d22878c65f03ce0b6234fc69f09cd20be12b85610072059a156c2ad0ffa237c41750ef8d9e1d3a876c3a709da0f1a875c513027102c628a83170edd02b6056800f016143a686e851ca1cf1444383876ca1cb048c17f80c50265438e36586bb0aad43863a086db0ead437e28f90dd86420f3645288a7108d0f261e484c50799436e27b86c30ea54366185876ea1af124c86ad06d0fd1434e27c8750a1a3108431f8feca19f1d3c3a8869d0aea155a3ccc7b50f2f002c3cc8796a19b1bbc3b684db0d51432e28f875d2193401444e50c7862a1dc2862c57106a9430e2b981cf0bc543062b081648fb30c443b547a18f421f6285fc5a1072a427a85ec49b06e142ee28b8148a173007c06a50b7849a0b6285ac4f507d942ce122828ca1630bac1768184a15f2e940498b32a15b0b7c8004831918620c2855c33502a6011401350a98aee0f8c1aa50a791c21f52852c2e30291428e2bf804506b1215644d8854a14323843f947fb8b36427a3d2c7a50ff5021609480849f3f160c2c28f9e86db0cdc1b6509f866e0dba790c0e71e4142762d0908f8b5208c2793c0df02913c86026804f00a201247948f271e42423c845c3372115426e82c8dd0a10f05b401347e5a10e1f9284cc6330469425e20390958f561faa837d06f0fc9424e2bc86308f631f943d89015913a148243ad01510e94246262851ea11f013402883951e4d42362f8865a836306c42d185a70ee1422e2d4836ea11305540d8487390e6421e473889ca10b079c11a5083a0de21ca1b9c33706e5420609e8afaa0ff0cdc2d48372a0fb04f4580507b82aa16a40d8507985ca0caa3dfc8d10f7d41762af905ca0ef239c43947d791861f5a83ac6870d063e3a839c8e1109d41c62d481ae910b239c44247ab8f5621d2406c8e3101941be3d8889d0a3d222e453888aa0db1e9c444506b8c52155a833d06716011e76429879d0fae0422834c2e70655419e09e8b88a0cb215444d87f8a0c713e41f7506185ca410a82fc5fd0ce941762b28674a0b7213c47088b4a0b3049409480d4a0af05747a248c9919219c2472c8e511ce208282ac1e70461414e2cc85de8bd3079c316816f0421179e2f3853b0bd141462a3854d0cb5413e29d853d0cb541362cf870c9193239447388c8981b0c0c60648cb8f56232a825c7410a1218fc3ab5049852a411e1698238a08b055c0ac82d8a087079c10a50018e8218fc800504185da18bc3a9503f8b6a19ca81ec2f1204940ee05990398f561f3407547cf908e03ac3d6c7ad0f9d40de0b582e9041d40d6420882391c6208a819c3390676139a818c45b08f940be22d8492a05b02940bb8216a05709148135029817a142c807502783ce0ba416c5025847a0a12811c57b06b540863f8901f91be1ff280ec08701d5198e7fe82ae8cc319842a2866281b702f480440d981b2005c06d501b907e0c7280cc8f110930c743d7c7af1091207e3d7881e91571d04284875c8f2b1e544558538a02f40443ae5015919a23b2809c227202323b440dc8cd1035205e4738816a0131d04804500f82460bd41908133201b20fc805c8e70fc9402628581230c7e0c0c3ae8133200f23bc3f6c8a70fd9401647388e4a0070ba4108500185ee14243ae8fff86423ff647288e7107d0c96210832389fa147a157c325055e0c8a7fdc1230a020bd40984ff98c8619ca291c3b307cd148629184c10a413fde2fd82d709cd) (ReplayFast.packedGroup 6 0x13bc22d83cb10da219a8dfc1cf237d475e2b891d68f6f21fc3db51eb8ade1cdc2ef51e98ad60d221cbc59b072d476e2c7802b01c2476a8f2c58d23c9479e1ce85e2a3cb00ac07383f32219478e1d985faa3c3091414751df8a5611528eec58f009e03948edc21f23b301c4888818e872f0e5c1b751d787260d628eac5a90359216601580e110b1474e037836490b3012c838806f90b201ba8e8c7db0fe145968b28364a39f00ec12b8166a39b015c13b8190a39715f40c151c9848a0c3414751c78a76427a8e2c2e92085470e05183eaa38315cc0c048518b2e21428dfc59d0ae646f60d781ad030640ac0c051bb8afe060a8dcc57f03010fc62c481bf031d0fae1f584d707e1237e3b088dea36f189c34751b5845a168c84448d9845a236282dd05b11cd46ce187828ea363161c45a88b320e643e4879841906c946be35b85568f3b227428e432d8f3a0cb2870c305065510f601b83bf087921f628e8835113d10f621e887d10f641cc87c90e0a35b19ac7a451ab848a09a28d4c24d08cd46560f78556a2e3165c2b686770bc145be2b685e090bf03ec42f472d8ade166439685e0a2db0c4416c516989e61d2a8b1c5a106e5457e34e872b232945662ae871f0b7d239e01b88e695b315a41a547c38f860322005c00b0191214633e85de8f8b2a8c08a8ad880171f1400545c389c20fa22e0c87f10a114c62e185310b8122c638e88b0a28b29a420d8a6aa217145409c5103876a0212824c30d209143b63cf8802a1c30d242988364a0b7416c860c55f0b7921864309140a07b14b47a748e7877e43ca471c5d311c31cd439d86a90aad237e828919491b3168c0d648d18b520dc2466c59b06e122ee02d91708b27164c881485f80b2217a458c589221522be0279158914f0e048a248a5837645ba44dc58d22d9200602d8800836305540d84899866a46a2376c2790dd90ab602782ac912f0cd48b1489580b645a2448c32f22bd223e0a590c0910314148704347882a43b2096c123025904ce091813282d3052c0b441638296058a0b3c14b02cd0cb61968346869b0cb41a6484b852e40f209ac123026904c60918130825f048c0974193829a064a1b3c32f06cd063e0a6818e8eb31d043ac475f8e821d7a3adc7410eb51d5e3a0875686c70cbc1b1475d8e821d72416c84b10591fbe42587ee8fa3212c3e84837914e20da43bc8a7114921be4538876907b229c43747a3907a1e8a3e3c83d0f8d1ef641e87bc9017226c405479f91361e7a3f0c89b0fc100fe466803e90db23344364865919a2192404c8cd10111f3646687cc90c72364431482591b22092403c8d9100d20d647188348f37238c3cd486b91c621aa2f7c8e70bdd20e64738838904f239c413487f91a221fa231c8e108c50ec647083b08f27237c3c945ef917617ba29cc8b10a7121a6457853889a322642684867912a134241cc88f09a120de44b84d0906b224426844639102118a1d8c8670761202e43483b0858720e416147a9906e0b0a3cdc8350585079640581e4807f1ea401f400b8f36002a3c9c79300151e7e3cf800a8f471e8c00551738b420daa838c05520e1450602d917286df0cdc1b74ebd82a645020b2c56702c900e601c8ebca1d7049487550e58a164392417c1c3105d42c60a990b0a1530cd485450c5866a4312861c59d21850406093810083e3055c0f841ad82aa06b20d5c15503550ede19c83b6830b054c0c2418382a6060a0bfc15302fd06060a98180835305540d44357866a0d5a1aec33506b90dc619b837084a30564128446f867611ba0bec15302f904e6092813886b30cd41ac4355866a0d52873c31121cd41ee030907aa1470cd4851504189f241028d4c3df06b1469e16982cf0519086636187908427084c1648218a34b168484f51838aee460a815c30d2055201641e8804a32b167c8ca51a38102035a8d0c59f0be2155a8abc1bd22ad45968b285bca2a316948a8519f88f2227c441c8e3110546760188072a33704ac0a4434b865a0d2a0c8c14d0321466617582d8a2db0534838821f22d9465e2cf9176a32b1d84385489381c201c2444c4d111122364449519380be0dca8c8c5f10ec2196a83fc06120fd22e63de88b90b79455645c87bc8e37015c8aa46ed8376013c2c9871b0dd9432e27f90ca855b096c38d82ac917b238445e42ad837609e415680768f83237c3e048c380a203ec400c27f091a20048b9483391ce20cc16147df8fbe230c3dc517b8b3645ea8c7c69d0e151f8e41e87e2a31b15b42f886770c61042e12d8477021541c62c6840306c923560aa90708ddb01dc34c86ed11aa20128c5c6fb05210d6e19a835aa31314f432f47db91be1f6a8c1c3350086460a03bc14d00ed1f5647087d5020d461e2a4854b004d45a6197827f22be45cc430d16910c1213e42788e10f6a01ca8c2c3370ada010c1c9918387ca0d628bdc57122f542f619b8599073242f23fec7fd11be1ecc00051818cb645fe377855685130a1c14482d8a2fb19dc8bb48d5907a2352456c8e1115a14e20d7c155035d44762cd83930ae2179203bc593223901d62f88630800301d40008076a2f70e4c2ef5179865a00c41a551778be2197a8bac1ef05b145ce0a68595032145be0a68277032245bc3fe5171865e05342ca819106ce09d42428710a2df237c3d98074a2db21848b4818ea2af)) (q (ReplayFast.packedGroup 6 0x15941e183ef263607f46f68dd51b560cf401484d909c61f5c429834910ae1ef4855817f0afa383c2418477173942ae6d58029036647ba429c375070e0dec8558e088faf36ac16582d502e21f5c1c3837b1c1238142cd931904d91f5e1298dd500520d2442987d7020e03ec6ee531b89b2139419e83ef1b72382c1e182cb05ae0854593531986ea4572855c7fb1c0926c6026806c934f15bc39d85de8f2b0dd41c483af1c611a5e34b8794934b035411a49998a024bca1c9d0ab07260b2c16b821509ca049c16884d9025204947058db91c1a37b44d381fd07de0cd40138155046237bc4d2821f12f703746e8439385960b5c10a84e5024e136409481251c1636e48558ded03fa269c1f683ef066a009c0aa854b12f637bc4cc81b30726059470287f10b2a016c80f818f043603744d891e7818a37424ccc1551bde152c2a189990372382433f91e6934f37b40fe81270252269c1e083c31c0e380c19a802702aa150c6f78359073a36ac0ea81b7133142ae6dc8e0b09ca049c26c812902a642ac01383ef1c060f0c4a653178252049406e90590436037c8ec49afa22201c24d6c2f5063d269e0938129135a26bc0134393a13e0e4c0ea49a5824e04a44d389a5004d43be27b82eb21dd4c560ca81d8a62706642d553119052210a987c5f709cd4c360f68234a6170cd419c83e6a613187c3098556a60f1af43668556a60b13fc94b9303a192147280bc1df017e405a980c5470a761b4280bc3010c92405a97fc62307dd4bf60ca913d03b20b4c33e8230a52f0bf494b52fb817a108c3d88132a5f3148497bc0eb0fa31f4445452f580d603ba979c133040f1f9428e4203840e0acc10152f189fe140461252ef86120c5c3c84fc988aa0faa755cfc91d560dec7ea40758cf601d2976c38507063ad2975cfcd1d420e247e852e9832a08ca973d11103214b9602f849ca5c715f40c252e1832e074296fc315046f1bd4288876c846708dc1678232a5bb188c1f352db88b620e296cc19505214b5e3bf8d138caa4b32680c707051d33be6898d01053e33ba689c2a5052e344a96ac6d30ed94b4e0ca92d1a34e08c2946c417251948fe152923ea59f16b439052cd862a1dba965c8eb0eb54b263248226a58f0c74962cffd0eb5404e32490130ebd4b0e2d381aaa583057415385b51ea14afe1738750826b143418186e902694af602e81a8a577190495cc3030a1a1d7295bc82504c54ad67bb87451ef54ace21688c8a56315e40c0481f844e207c205483b8e821b7411e883b0eb54abe351846e826b04543af900702694ab60629260a13302cc84c52a7a54e089a955c57902fd4aa637b876ca54f1fb440e52a58582098a951c6410eb14a860ca8230a53f08f414d8262a53b205c113529b89d6146294cc17f0afa15e43a9529789fe483294ac5d903b54a4e1d383caa5231e1c947c6c50e9d4a3617b863f0a122322945c5fd0ea54a260d0913ca50f1e7c43452858c42185c2ab524b8a0a492a941c2f70eb54a0615190faa49b1424926527f90ee236a92cc4f305da143c3bb83110ea21db43b7861b24b1493e176924e8133027c04c527d83ce0c5411a527b8a160c0c926527985460c7293bc8d9052149d60b58268a4e719043ae40998132009a938c16b03a149be122826ca4db13741f6526b8b6a3dd2934c57706b5499e0cd828aa4cb18fc4645263830e0a0a930c2fb0a0e04543718135050a497e41487e8a49f13cc927525d8b4606aa92dc655062a08c402e8234a4b3167c8675257a00a1d7292ac24b08d311a40805253836e3d8a928c7af11b9493e3c59232a49b18fc3ae524b8db61d6a924c20f0af2060a923c5b50ce949160b5924124871d14108524182d609aa895d12b050548fe3598724a47b0624141523b85423dd291cc3a7081548de02e8026a46b190446452338c4a1d42918c8770a3148be313922d81460852464c8c90eb948ae84a840aa4530c0c3ad9227a00e04ca912c59f0e15488e2d2836aa44321d4202469f8d3e1b4290fc6490eb94876285811506c2425c09a4d978dba1ba46cb521b8eba21d4205521989920f2a90bc7250f4e23aa90ac83d11dd20de41b88ee892b0d8424a52138a120d84374845b091d4846374875aa41f0bf4906c6dd0eb5482e11e8832a41316740d5481f903e21e2903c88b11dd4816369875a9e4715f40bf4e79876e139a735c6d3051d399e0ca822e80b315cc0bf40579e46015c02d80591ccd015e7918e7900ae39aa791c04d009e01447914ad98ade2b623f9d1cf0fe60002901c595031d46663688245233146d602e91b4a403158401787b50f66428480f888f02ce0fc417081df103147fe3fc829323df47bc03948198b12013c1f88191047a0be43cd8819044d2b662cb867d0e6e1782433c50f0ed90ebe02f91a4869711dc56c414da0e6013c0a680310abe1e5c1a58349075e13bc20587ab10cd236602e88d8a3bf037c8ef51fd8082060245cc83f064115fe2bf88b8a3f700340c151f9839e060a8fbc6a104a1221e443848ea3eb010c1ab51f38afe01141ae44998b0e0e040178561093147c62a6853d0da1224e015804b112547be7908000917301141ad4499917201c224bc499092e139a44cc38f113121b62af886ca2cb160c33583f322c944ce2b5834921ea0ee40f99132a3db00ac036489980862262436c34b0692) (q (ReplayFast.packedGroup 6 0x443e093812902aa018401350f78ad600f488790f48003071c00050bd897212a41b550ab8a1a04ca3cac37f0f2917062e08348a11f16941b840dd80ba037282dce0707e638127fbc44d01b1394e70483811c09393e03091d4902320444224e4d824a0522725d00b203529868f38a609c930c640a44e21a322433a2b3c56d0036007416a84e30b2e159a619c0f501b1238e2b685e28213000c6dc81091ba203846d5480197f202fc619410980be01746d58e051bde37740738e071c42039c7038595005614ac4718dd51bfe03ec0dd91cd10021c6c3ff8e11090a429c39984bf08e20422710c59500560dd41d08e091bfe071c8e6911123dd37de2a78541089a111c3184c7f8ee61d3a626c3f51b99283e35b86a892f70e6c4bd43c1859613642f3873b0781281e01580311b7927e6017802b1b6926fe16b82d10252049406e908f06dd23862bb88e092f712041aa449980a21262471c2cb05a2049407a852b06560522470c3dd00e9230e01591ee905f20bc2d1859f1bf120be72585a71bed1efe02883668b77387470f91911c4109fe13f8e491c9e4644728427f84fe1d14729427f8aea1a743a28e4d1bf607d62f8911282cf380c703806f8aee07d201bc5f10edd000e13f8e0900061fd46d5403580de2242001c27f1c1200d42b08037005236e400182d7059613643df83751b560e1c1c483811c06381c702804507ba083c6f68355090225ec0b387f9052616ec2a286310d0e1d3a3dfc27f1c1200d40148db9000636ac8f787bf1bfd15862af85611c0601146f6481982ee083a3dfc293116e1ed485090731032380c4738e070f7e160c2c38e0d217e38123dfd1590f7e383a40cc0451bda20bc6ea4037806a000c2bb8579008d00d601a827f1c12000c0fd8e030252049c40c80271b5636e43df8e0f006e1fd60e38dfe806f0cdc70283791b5600dc6ea87f50695206613f8e0902a637b40aa8def0372075448d4397824e04a42a9913a83f715dc1cd81f587ba0d6201ac27f1c1236946dc800305ae049c09082cb0252381c1cb802702a605542a18551041e37b46f780350ac216240dc88c311c2238c2de88b5116622dc850901f052643d40b381fb03ea25ec93483911b5638148f28893103125ee2408dd504be383a471c3891b552386001827f1c1204a40938397004e150c2a882cb05ae054c10781551bde16246f681b91186381c1c982d51c2a1d1470788e106ea0df42d9835b1c0a0dc46ea82710946097c4ec48e19c0e382433581531bda05546f781b91b7200d46d281211b560754073804f11f601c407c80b32401230e7038db909ca136470183e90706416c3338630872f381c13f8e091b72139426c8335066e380c1f48383077e0e8c4fc427f89ca049c26c812904fe0e5c01383351186381c1f48db9066a380c1df894c918709fc1c980030fbf1a1416584d90fbd0e5e13f839300060b2c26c83970d0a1f7e1d087df134e0f021cbc2cb05ae054c107855102aa09fc001856d1b72139426f82d109b2381c1cb8e0307d20efc31886830cee3834118876f137e283c3248a06872f054c6f682cb05aa0e7c6ea835b0902383c138825f125d0e4e0938129230d09fe6d5827f03660e5c7018013002a36e400182d705a2230c70390f701ce0efc1c2839307323814028843d0b2e16744718e0d1bde08c46e883f3043e332221ec56d05aa138c21e8e0d0be223848b8443d87e610f43338ff70bc10e4e6d583971c06000c13f88c31c0e0e146dc83bf01ce43dc0d9856d156e03e41c988e385ae0b4409481250b2e167411880dc918706cc2b686850742178c429cdff0b3a06ec6f747f590ae1ef48f747bf8e8a385213fc3971c0636e416b82d104fe165c2ce859b1c1a37bc1188e051b56016c094812506f6476c4bd467f86ea0e641d08e0523ca381a13fc3971c06000c2b68db904fe19dc2f8867f0742381c87b8047077e18c40b68b0e84ff37541cb8e030052000c2b68db91c1a1efc6d58ff70fbe381c073838523ca38141cc85e504fe073c6f747df8ada1a143ebc3a10bbd1efe0238397800615b40228ded1b56025c1cf839702ca1a5e7fb85de8cff004c00a856d05aa138c2b3c6770be2177c47185e287831cf43a7427f809e233485e8ddd090a384407d89b104fe1f7c08e43979baa36ac2ce859b0b3237bc4618e048727178c0b2c6831c29000e1c987d71c0601146f68dab0006025e0e08dfe80070b2c16b82150726382c6dc87d71c0601146f681fd1b5600a40b287f50ff21efc14983971c12159c70383c101ce0e2404b800300e1159e7048ded02ca1fe41498dab0736159c2dd8e050702214a2ddc36f2155159e7048ded02ca428445a87f1203e07f42b38dab09be0b442c0867f0702381485f85a90b4a38346f781d51c221dc4334804f0322313436e85ba8cff37b44298daa872f01146f68e0b1b7205943fc82931baa36ac0148013002a1a5c1cb867f1c0a16742cc8def118738444618ddc8d2f0e7c6dc8e0b1bda07f46ea82cb05ae085427284d905aa0fb470390c507821204707827104be31fa33fc5711bda382c0b287f905261fc42b3814b072e381434b867f229e3fde39e8e148d2f0cbc70584e509be13642718ff71c1a155c2f5858d0d2d0e5e1cb90ab9bba374407089b090a747fc0b247d79b72382c1c982cb05ae085427284d9067a) (ReplayFast.packedGroup 6 0x38140aa805d0296443482d819f81e641620a5c127025200a40188027066a380a063c001012e382c16b82d1025208c46f7804f0b123814706889b1ba2031c0a5910d029b00c40178e031bda0f9410680ae8297049482d80f301b1031e027800d00524c5a000c003000201746f780c70fea394c704814b0b12000c024800d0212025c70580710f660a4c80f88b707e20534702910d20b6190c0fd90c11c05053600180490b1204246f288a51c39031e3fa8e530002031c70585f1000601743fa80490212025c1fd814d1b7e37cc6ef802b00e21ecc80f83f122c2086c8f38e32829b025c084800300921fd4000805d1c1617c4063827f07f600342c3814d1b66067c6db414d8b0e02cc04b8125005601c488687b50f66407c87c814d1bb60fc410d8c32829b161c1b38503065e104470585f10c66025c0908891091210041f89141043604448f38da7029a07ec71544018c66382c4178df9232237ea1fdce311b8637d46f1802b0b2a22540388e470f6647548f3427f818e382c2f88003000201743fa809707f6100413f8e311bea378c44a91e71c8d09fe3fa800107f6042404b87fd012e1fd400080c707f6100470585f1000601748f3827f1be6377c8b08e3284ff000c000805d0092042404b827f0056126603887b321f237744488e108803000c02e8049043612647188df308020fc224cc0030092042424c8dc31bea00ac2ca91d88933000c0248499080304243fe43fb8f2a38e41c08e2e818f382c2f88003000201743fa8049001a042433d867907f6100471a80c70436294404b800300921fd4000805d0cce38d42988dc31b6e09fc2c383f10d3a407c6e288b30aba16f2298c003000201740248109012e00ac03887b3203e382424cc3f11bdd1006001800100ba1fd400d801d012e382c2ab85770af20e8c72981d516190fee705867b0cce025c2cf83fb1c6236fc6f98ddf1c5e38cc0158389135e45821fdc0971c1609fc01583fb11c237d46f188951c8d0fee1c080710f660a4c87c88b70a620fec6ed8de10b26379a1fdc581112237e44528e1e84ff370c6d98db71b8e0e0444a40c79c1619e4001800100ba1fd402481091c6a031c0158dc31b6636dc1c08587033f22946dd40c78212000c02487f50002017470586791c6a003406388e11bea378c2ca88a51c35031e2a38e0b0cf2199c2f880030092042404b84df05a20e042c38071052622dc33285bd0eda157434e8e5080031fd40008e0480c7137c16882d509c61aa43a2876c8003031c3fa80030092003408480971c120e042c38063000200ac038910d0f660a4c87c88b71ba2000c70585790036003400e82d509c60fd4201819f1bc237942f885a30cf6444c32f865b032e060c6f493070ec21aa20cfc049003622440cf827f030e20bc2c380971c16389471d8e3f0be2225c71e91591c3109fe0c3882f001a382c0fd8e291c5619ec8c88e2c833f061c41785871c16007404b90c10cce067c41780971c16456413f419f8cce16ea000c5870702382c0908da31b6200043da87b320e643e41b2836707f610041fa8dc103f6281c4368dbc800300046dd414b805636e2031c0630005031e3fa800305ae0b447298e05033e086c11781a1032e382419781090006012404b89f900e21ecc3e090f90b0e0d9c0a58dcd1b6a376403c80c7021e04544cd8792829704240018049012e01c43d990f90b0e0d9c19787c10f6a052c6e88db91bba01e43cb810f018d067e001885303aa067c084809713f21fd47298e090b0e44342c180971c1617c432f86670cf612646268f4294a30e04470c8e106fe38e2429c9f90fea042404b88530b0523861c0837b03f6389a2c1ce531c0a37447048e0d0b06100c88648538fea214c4fc91150006012408480971c1617c433d88e11ca6382470180710abe1ed483983490cbe0ee429d807490a7042404b812501f229a45308a508feb214c00180610fea0b4402f82d7045e003404b8e0b112636bc6d68dee9b5f0e3c0374dad9c1a27e400180490212238c401829300e2239e70483871c05238e2c7818f043f087c6e847f585a2000c02f82d700c208bc02480971c16214c44987f51c1a380c6f78dd11c1236e41c391da8feb0e3c3fa48938be2168433d865e90a70b44001805f05ae0184117801b012e382c6f78dd11c1236e46ee8e070b1200ac1c491dd112638343da87b3052617c42d09073203e22dc47391611c06384444b8e0f0aba16f4333865d0ec238523fac3dd2145025e705809702cb36ac3fa8e08812f06cc2b6809702a636b4001801d02ca166442985f10cee46048b848539c1a06cc04b8dad1b56000c47180611c0a05946d7805d1ba2100c4294daf8b3215b41ba87350bc9214e2c681b3012e36b46d58db90056000c024810923a505966d5885302c9238e6f781bb1bfd059604b81b31b5a000c00691c10ada007447181650bc1238e0a9856d05aa138c39d86a90aae185c25e88e29b5b010490040979b56025c6f64da99be236bc6d481bd1b5919ae3358d5a9be34c6470d81bf1be14c660e381bb1be948062bc820d030147fe1f09122a3df0b2c26c86310aea1d3a2a8c1270252153c2a88026a3cf167c32f51d58436407c0c751cd81ee029a4bdc57b12f5408681090f4a30f0b5c1658129015202b40208210a29f0dec1b2513b89021b42888c0df2219)))) (q (q (ReplayFast.packedGroup 6 0xc5432a876a843f1bcc8bf41fb862e1454058876d0ca245fa0cfc3172215059e020820d030905361ea83e309cd052e2ba81f48097049c094804a824317c42d0865a812f1b0c3a74001800236aa03bc627015101c602e80d280df007488d40638be20b2c26c80630ec2433a024c197045d000670580010ada0124706859700e219dc2ef85f109be0b4432d87350e7a1db2024ce0b00ee01c40378e070092067c702816700a2025c094858d20b6479488683651b72037c072885b2306029c6e890732142380c10691331bd901de015814d1b7101c60378e071c1601240cf8e0502ce000404b839f1c0600c4038859903f60e4a038c001073e380c018806f1c1601240cf8e0502ce025c16b82d1024a0484038814b1ba201746f7859500ee3834118905b2222036203bc01b003a382c16584d900ed052e00d801d006201bc7038e0b0092067c70281670002025c16584d901ca0fd4886858d1c1a01de2f886771c4101c600081210e6a01dc1cf8e03006201bc7038e0b0092067c702816700a2025c16b812705a204a41cb8551043e01c43d9901f21f222ec6f78155004e052c6e8907107ea38344ce83630cee197c2428e670e21052e0248097033e382c702816700de087c13f8e0d0b1a052a13fc129024a08b407880d2843f0d2c703412180020e7c701803100de381c7058049033e38140b380971c2216440fd821f1c1a416c090910c843f025c0cf8e051c1601240b3806f1c0e00041cf8e03006207ec10f8e110b2201dc2f8867704fe44341fa865f045a374213fc12501be03946e8822d2269087e10f8e1083f738440fd80e51ba2017410fcdef112a37720fdc051093101de000839f1c0600c40378e071c1601240cf8e0502ce01442b6809709ca0b5c16584d9000604246dc83e9003a006c038867f077e1ed43d98e0d20e6407c2f88597231a0d242ab843d041e15a40e78e0f1bfe37bc34e80771c2101be00083a11c160004024806f1c0600c4342819f1c0a059c028809705ae0b4409281fb07720f84001810900e21ed43d9907321f2159c8f48e0d1bda41c48618dd1046230ca0fdce0b00021a14295844e80df0e74037416786ea0dec1bf8166833f07ec1ba819f00be0cdc024910f1bde013c00080971c16159c70688e310060a4c10f810923da36e210fc375066e443c09491851c060e14703868507c20f04057820d03a107ee0cf805f1ba20b4419b8049221e0b5c1178def009e00042cd80971c16087c6dc91db03f5087e0cf82d1066e012488782d700be08bc6f7804f0002166c7058097029a01cc3d9901f11c607ee8be8e0c833f0cdc024910f1bde013c000859b012e382c09381290006009c0a6918502a6380c6f6856b033e01cc3da9073214247a487a83b904fd067e2b68375070a381c342869680930004705800d0006010c701804906f60e147028e070b361f7a024c00d000637540208ded0086380c01480971bfe01240268ddc809301243dd87f8818f15ac3f940498ad6473a000ce0b000201241ba918311cd01260248e088097054c0208026809300047058129018e012c0248029006200bc01681fb1bae02bc0cf820d1e85012600080c7009601247058e031c0e067e2bb88988093012c00080971c1604a40cf800d0092381c1f091ff015e037c0f9820d07c9067e0cf804b018e087c04b8e0b05ae0b446f78e07009e16244499317045d087e0cf804b018e0cdc000809705ae0b441188def1c0e383402783f1008207541ca89bf043e313a1f8ce0b07c2025c093812923fe009c05780df02a607cc1f2d0f71bd9067e063800100c2012c0cf90bf1c0d067e0308337221e010416b82d1033e08d40ed8e4e833f067c703404b8002012c00680430696010404b8ded1c0615846ea87f31bfd0d2e09280df01ca44846e8412181be039484d404b8242031c19b8001012e382c887834b07ca012c1f883ff00e10fc609381290092013c01381531bd5012e000812106960f940638337221e025c0ad81d5080201c402583fa87cb382c09480df014e0fc483283e487f70fec03844019c160ffe3da907307c90fee09381290092013c0138dcf01e223ea1a5c0c7066e443c0908001012e04a4057912303e6037c1a5888f0ff20a4c038804f009603c46e7434b9c1604a4057820d1bd90486000814d1c15031e0008e0b018e17c404b8e0b0252381402885870242053403887b5052641cc85088b707e20f9405780430ac2380c6ea85bd0696199c707874523dd0f961dc83e107ca381c8798e0287e3025c70581f3041a223c6f6414d82520532090c0511c1604a406f8121005200c405483e51c05048606f80971c1604a409080a923fe029c1dc83e51c0e07cc1068e0321e637b442b87a5111d048606f85871b4a021c04b8121008601042b08e031bda0fc405681f3111e1fc43fc90f910aa0d941b38349074e140c20c886c87e3010c70185610b0e025c70583b907c20d24703884d236243e4860842506c9031e0008e0b018e037c7028e0d00a20fec01483f087f7383409480a923fe029c1f2905b1c0e0e8c313866a87e3161c6d28087012e382c0908043008215847018ded22ca381c1f080ad03e6223c3f887f921f221541b2836707fe0fe4436427f83e602ba0fdc3e107ca3892063c0c70002025c70581291c0a38342c3814b0b060536014814c8297) (ReplayFast.packedGroup 6 0x6646dc859903ad36fe70782411bce3dfc174834b23d2037c6df4de78f220c5488680df12ce258c5e48b7105e20a7c1578e4d107e211442190272016209c3d382491bce2c5c3ef839d1d7b186c31585569bcf232c3e6896312ce2f1c06f85b51d7a2e8421886730c66052418a8db90da6379c3918e270d5643da75ec1e705d24104133910b1d7909067079141048245465e4915116e10906175879101be377c5e3896112ca2f245b88b47165e0a7c16f81df240637f47008dff107e21040a48833101a145418b823b0482090c0d882d91ebe487c0c6818b02b607fc1008089011e18043039286a283383c8a08bcaa3d3349414f8d9aa283037c5e38bc916e22d1c14f82af108a1f3446591e92282052291bc1e30c72089a8a0c16b05d2487c8858ba10862450410b9235810e48a684d80eaa28317f48a08670a2170c5c3178217010e442c0598bad084a03aa90fc2d304d147a65a38b71178e47a458b5209842e47e63a2826ea3d306242da8f5f24123dd2707d1e91c1e47a48fc8245243e0bac5e580df02920c4409280b105b2067c32681f0a43f47a48fc824501be0ba4312874d23da1af43669204a43b06541e05211830e02cc1105205829204941e0830f05b20a3c2d381eb00de06b2707cbcb01be383a901c5bb165d480631190d2a3ff189c10851f997922dc414f91e91efd47be2d68722a3db05ac1748625189947a63ba8bcaa3cb18cc3698db8a3bb142490f51db85ea36f28ecc42b23ab0cfc1e451d3908a0c6a8e7d007026147067358792a373135427083eea36714245d651b18bb21a328d0c24708d1465e0ac8e04a2fb45f40a451958caa02c284cd2b9213242aa8c8c245061a2eb4147850924094616269926ca30739348155181978e45fe8008baca2fb0494187828f0df245960f582d8a2c30ba40bc86c704d5376e2868dda84fb09f41115159965e37c64498bac909337c407645938b2621228a8c29f1efd453e40d82289c7738ec67251418c862eb281cd0390fd544d620f8361080d44ce2288690a2370c6c8068130a0e3209c40b8189053a41c288ac06b0b72073210ec2c1043a0a0a888c2ff0265443e2d68672a21b049c12390269c4f034471350f782ee09ba879ceeb257a3d7a865c0bb05fe36b2719c3c11c6606b285fc05d01ad426e059819ea0cb41945e44e67a136399c63b509b85520a746935071a47a0b041105065853e2dc282dcb1705522f2282cc445236d40be0bb9124a02f02fc4fc4e07933a381a75ecafb1b7a2eb2733c29f18b9394e16982309ca3176c98a4e4fa01622e2723c34f07d538fe80681329c1f19547074e3d8be2084271dc0bb188106c60d88e3380ba067a718c1dd05b138be0c4829d1ebd38ae16982c905ae37a2714c42501d9389e06780269c4b03440cb82389c430b4c164826c9c3f09243544e1d84921ae48664e1b87de0e6c1f64e19841a09ba707c0b1029138363998db89c0f079c1749055046a4714108815500fa01748c3816b02ee46f481385491c0b091c0134e0382f208426fdc56f04dd37e6363873e9beb0ba481390450492155a6f9d0e505fe4a9a6dac7051b6937c63d688469bdf08c46f082349bd70c5438286ff1bd341148ca82d89bcf08ec1698283030e08e26f2cd1b017a30426f1c041227d377e1798dde9bc301740d74ddf85e232a26eec24905b1376e05d81329bb304540964dd78a7e14ec3884dd5940e09c26e7c2d9208a07ac2ab4dcd9b9a335c05e8bfa9b9b02ec05f8c349b8f07a406b46a38d46155a6e2c4531f31370e0c48f669b830f948cb80b09b7f114c6b48f9883e302040f84dbd817a142c0994dbb87ca479c0584db98a2a0c5c3b84db78cb2155a6dac6ff0aad36ce0498419252536c604980ea9b5f07ac8f14dad8a0e04ca6d5c2f50265369e21286709b4b195c8f14da38f5e0c82680c30f05b131361ce82689867176c4d74c0d822a141c0984a69848a19fa530c17303b5294647d868c940f0b4c10b46f98de21be42ab49f9844e26fe40b883e936309148d949af82d6076a4cec2e902f2266e0f3821091f7193c329855691cf0bec90e48e3860248d2470c7412195234627e92fa88fb13ac23e48bb8d9249ba459c30124e5229627d902e913701448a7489986223402449c509202d224601689b0911f13e497f486d8a1a48a23a1c2e9248117be3a185ee88c70ccc23141e5829e07921d8c3310761202e198880a8f2714343c9466b85fa19aa1dfc2eb077d215602d920290a715cc8fc484d866e45420b3c57902cd20be02291b89007018446847fd808a3af23fac30b21b246843b647f3a4f6432419247df862a19640cc90548f8313b4216851e8f774a940ff47b389fe108493247a5a146460c10747958a5e115a3c9c3030eb51a5e17586cf04d919fe0ca913c8cd7141490845bb85be0c6a2c9c50d20164014098827b0eb5160e27f851c8acf066432990548ac3140408a84931ff6130c10345518caa14c63bd80b089cb435c098427da00a1d743ac84cd04fa20ca24cc2cf058a0842227c29d055d10f628a83170ee249dc0cf440185fa30321ffc51d07f743243ad43f1861a399a1f2c515062e1db21f1c3a709de13421f0c3cd0a3d0f06187828a877f1b143a6439d85a60b1c0b58210872f08c411a807d246d0e4e16782c50c4e08521b1c43101d50d2e31790d284ff)) (q (ReplayFast.packedGroup 6 0x4a2c77781ad1c76017413592a31dd501c612282e901be0c0c9458187168e02ec6ed80710fd6206c7184e3b8d9a0ba498385e11c1245924d0c32b060a2dc21ddc12305d2037c3c6862521de480419582cf05de0c141088215195234a40bb91f30176376c8928ee30fde3bcc1dd8eec933f037c13a82fb1c76314463c8ddb0a1a1fb447792a7133e2684174878d0c4a399c900832b0e9a4afc63b82cf0d7a1b3426b86dd0ebe18cc91d4e3b84ea38ec0c381ab257a16749964e3b84ea3ba49999323229e0a8436e8f7d10da38ec2da8f750b324544386532399d24c8c6cf514f85f6366c6738189229d4cce17486c50f1241361958efb859a09b2774c27505d2037c3c686251cce434c3a8832b0e9a135c16786bd0d9a084410a815302ee02a489280231dd2339c150923b209a3bea91dc6910d1a17ec2ab85c708a13ba60c48ee89c5302f47144de59882304462185b5247531b65f08c7501b631b2692cc111a4a346c6f29008a66337840cf4ea386f23a8a995c00d002e0ba40bc8211041e18b4054526d860649b2774cdcd1dd11d663ac8e8880ef01dc107501186024042777c5a7051d396e72d8eb901ce3bba718ce3104414c7e2f082e9263d3bae72d932b1dd53bee67486dd1b9a3bea996cdcd26594cbe72d8e5501c63a0a996ce5b21e64cae0e38ef0a65317242ab5327a2021784992c5990ee14c8e0c482a11ebd4c8609e80d8a63f05e42b7826aa63b169c02e81aca63723640cf4dc19b823b7298cc5e1220216643b553178b6619ca97dd2fb19514bfe23784e6a39f141c181866b022a473a97dcd25182234a497ac2ff24094a9e6288c7518ba2f8463c82f924094a96180924aa2a314fc2f050118c9214248a890110ebd00de01b8b82a54705e42f0514f8176376c320914f0fd5374606f902b221a04a40008109004e17f4052918680e304a40388dd0a5170914145526d83ce08bc82a80b30c6646cc855523d859a09a201bc319006d48163208ddb2367401c95c5191862a49b28c0c6f707c909c611d8270a2fb141445951598626409a4cec6211339454632480bf045106c628a831703613c9646c828c8c231c1c3b844d181664ba21ddc7411a42346460884ef08e60eec28684d08c1b165c0ed4037806e1834308906b2301184630680371e4a41ac17b8321107e40148c880370c1a3c94308906b05ee0c845d08b2f012620fc80280df015a2dc43358bbf1d9212b48324611a0d60bac17b92010f0a0c8441f900523221842792c60d1e4a00da835c2df165d3c968ac8b468c1b183436290f720820bac06f8f2503ce41ac0b58743059a09241ce820f0c56186c054912500464c34889822ea0d73c943068e670d8a0bac01b906b205613649458000a0d70bdc5b88b17178e113c41f9005249a2eb2792c60d0d8a3c947cfc16b04dd3c963068e670d8a0bac01b80df1e4a09148b0826b02a6259c8be4f2596e22c5c5a3829d03122f1c7af8ef78c8249747bc4e678c4a1e141df4e078a1a2bea42fcb470c822f1a3acced701c23bda308cbc916e21b748d9875a8c1b1d6483582eb0eb20914134816b04da1b3435e80df240914ce30885330c191d663ac81e705d6217c0b5826f04221d148a8485f8eb200dc3aa80df1cce4a9472681e705d618944ce8211238a054c0bb81490626409c12482672082381c054802311f51d6601b885f05d605ac134875916e2419417b82af107e40145a38bc9178e1b7495147598c4a0e7210ec21d0eb1217e01b8b711cce0abc41f900b05ee2d1c6ed8e67055e20fc41382eb05ee2c5c42f8269047648f436e8bc890bf056c73382af107e4014335884510122c5c0c481cb039201ac7848f5f11aa49749618f711f3e217c79252a58f223dfa949c2b30635185630a91e2a50f06641185277905e09ba939c59f0e29490636986330ebd281e1748a0704d137060708e96848305ac1094037848237045e582eb0d8a1dcc1df874f09a613e49668655006e1b1417587730e9e134c966865709aa0efc3159240a4db196432b8df4a4cb0c4437b828e9b832f2c12080df0ee60efc9328dc1029100de137826d0af20b3401b8630a4cb090436282eb0ee61d3c26984d5077e187c309924192ce258c10f87690e7e387c2cb8556a43f1b1c0b9826ea407189c10941fb816219340fd51e9883236226bac4311ae9460e6de80bd207138663a28e189db710ac97a4dbf81763bda120c2411b7e2f2c12282eb01be3b6a835c0df23053b6e0a48e0f861a04941e082d90456067a6dfc2411c1e2f2c06f8dbf048a0bac0a48311024a02c41f282d90bf2479a6dfc0df0f220524188824505d6037c09283c105b2067c04090be8cd340cc8674241a0ca383c1208dbf1efe41943344de782e209a2334c2eb0f220c5406f8e4d055e4114420880d178e259c5e48b2f05be3b6c27c814923d2379c16c81dd03de41ac1758f770ea64c1c32c8f791b7219a42cc8f74a3d313e44b382eb062a411458b91e90b6a0b647ba81ef04da4c1c56c85991b7141ae2fe87450402056c1354edb965e037c0568ba10c12024c76d82030e8a056c1374de78a2a40cc1758315208a0b4c12491411bce18648354de785a60bac3a98da504ce379a8f4c2eb062a0b4c12491411bde195c2ab93070c521d4a8a0c3150cb208c4885c5a71b71379e1758315208a145481993070cb2) (q (ReplayFast.packedGroup 6 0x4f1e17981df0b764136826883ea78b480436982c7051d4eb6361874a84fb04f401b827d16ba2d1c5c193ad27870a9414b8bc927822dc29d6cb8305e6077c01b8b5d05c237f470085bb107e210440b8833047a2dc484d93aca7831dcc8c053bf801a035a13ec03716ba04f41708b4717962f1c5c1885f03be4eec3a08321107e401440b827d22fa089c5b88bbf01664ef618790eaa7770bcc1808d54a7731a74980870ca76f13dc36853b5a01a3032824c195209143b602d90ed10a94ece41f85baa76330345df52d1861a06549d887ed11de1e4c95c86d30c664b429d8d0ab01664ebe9d783f0a2a32bec5a38dcd03be4542729d2d90cfe1d8472953af85a619fa9c5c6a527154eb60ef82f304421e6c0c3823b07814eae3bd9180a02f2eb431990170b754ea6125867ea74f0bcc2dd53a5a2fe2f2a9d1c2f10b75088e0c38222a7431b4c931443d8dee10f29cfc1a1045d4e768278182a737092c16c539983ce410c1088041272f15cc0c14229a01640148e082d32131089611482bb04494e561a89360a727232c81f4e47888a391a9c8c82304c54e3e2fe9246a1330c0c84c4c0d85f630329c6c1dd0429497e8bf8b82a37701148dd4285822a141c142925f02614e2e0088250a7130c6c81a8262a70f4e0c7bf5385852e3dfa9c1d38319e20a8c688538385320a7467d5381860e0caa9bfc215042201048e54deb8042004c05447638ec640cc6f5537d8d8a47a29bdc04104d1490e3ba91949df3490c41f4ed99db23a3c0708ef8a6f30bdc926537785be08029bac1990cb536de32b8db6a6e71b7490b52c585be0812038c2f10dba142496282ae806f01c401b537188a635a4056932b1d9d4d96056932b1dad47a6175826c9af708bc11a899f222535a66b491e91af501c6038830705d64d949b7c77906554db60118015014d4dae286830302614d965e5936526d304f499ed33d15f54d9e17586cf09ee1d4a855c30321554d960389363860e0bac3c6832aa6c313d41f7935f89c2120a73dc1bd1cf54d76178831a9bf715cc6fd535b85ee142418f8ffd241d4d6631980b304654d5e2a685450e2123761b08f88905b20b446e53558b4e1c426cfc5c51b3d4d4e80c875ca6a3055c0aa8230a69f14443b8534d9eee3cf40fe8ec8a44f4ae4181850d244d4d2e11a823100ba44829a4c1c51cf94d1e13492c903014d160cc8232a68718cc3ab475f8dd21d7a9a0c63f17594cfe2d98b92a67b2f1c06d8baca677091490e5339832a4a2a99bc2fb1b794cd6169826ca6670104137532f97922dc436e8bcaa65b08d411785a3035d31fe17586c518fd4cae89c8b2e9cb74cbc72d80e101ca3b3a992c5ad0ce94c8e27c90d30c3231d298fd207091d4bee16f8320a3fb4b248fe8268a38340148e052a986224aa2964c2690afa09b295ec6d309394a9e18080bf0c92142420c83a7103d4a8e4358883078e133c23c5267861e499a680c2451a0149ae0ef914ea3f310646d84df18a12404a3f5c0bb10d901c601b8b4700e22cbc3f587791be1413640b91f88fd71fac175904ca4a713e4311875297f72fec06d8cd6a48740143c9427d8602205c13e4df19be22f2a8fcd1f9175948f617b8320843b0be48028827043a20ca91dc043227d48162819077110a102c26784928fd71fac01b51f9860202fc9644ee389ea0f9a4d0c5b30ce91fae09e82e31dc62d1c3f5877913422bec0ef80bb22a32f1c5d6914f8c8637ca4d0d2011b9a2bec5d68ba121ca106404990388fd73b8c5a386c505c601c44d0878d24020cac06f80ad1c76077c1828bcb15f637345e48b711742376c04987eb1d921f3440d82a101d6088458b842b030e07642ed8b929de71b8c22d811509253bbe2d3870c9ddb091444c47998f3201ca4d0c9a115f53bae185878106553ba62ec86949dc701c45974e5d83120a848794e3b85fe0c046224e318ca21daa30ac64d0c2938260738e5c9c0714548194de58b2e4c926e8c4191b5302fc0754d9f8b4e1cfa6cec6e31b37116c272c50709c906e60dc8f4524a63a120dcc1b9037e071479d4d258a12486a0d2c1a5047131e61698267042131d61f280b10a2a167c334407180e200da636d1f9042101c603882e918da0cac0b591f9189b05ac1748c4c98db05ac174923c94573a247b381b71e9d06e673881b91ced289e1ae91f30086083a4cfc5490a9e196a038c2e900e20c1c19587790f1a04f44cf8c6d18f1267e03881e705d20c1c195878d0f123494122902b000217f4108815302f231d44cf81a11ba228ac51385b51c11349603881e705d20c1c1958ee3027a1de43c6878901be36a471d82491c0634942d181af002e007499581f5238a08440548267208134966f2912f016638c46cd8d9d10da1b746924d9b9b36367a718ce311a4a0a846cdcd9b2012362a771c2e902ee490c87b4e0383ce16747018dee9c77079c82a8e3b1c0637949368d9f1b3b49ac6ce4e0385d244048b88e029c7738c49368c4305423042718cd9f054234a26d4c1e705d20b6400085fd042205e463a899f02c931d682a91011b5131462d1865c80e304f4038877905d20c2c1954a2f85d21b34315874c93432f2c17f9205178d267e2ce931e877716742f0407195f6267c1dd807118a231e497a8c7480e3267c1dd82e913421e2419392fb048a01c46748a2d145e367c6ce80bb0b6a) (ReplayFast.packedGroup 6 0x189418981e7032a0fc41259055224a389c34084f92615059e092811f062607e40f382d9009244ac01b87910696486c30d862b02ce074c513812506260b6406f912508a635a46bd80431e863c747e6874f1fde11dc27b8d0683a70c4c0ca905503a6196a44ad3c52796389a0e9c59703a5012608f8313024a07e40f382d9208a0124821820f0c4a186c0b69139112a289e8429375045d225601b81250626079c16c932f0c56186c312862f208a037c0678e27076e114c6b4824f01fe155c0cc85cb20aa04842cf93b7012e3fc47b58f371fd23f6c513889506f23f3289cc31303ce06541f8824b20aa267c7134049824a0c4c82281e705b200dc06f93cd265e44e43c28048a27300dc18981e701be4f349e79085045e066489c861b0cb544e60f38313024a0b6489c873927a71d4c9e8c4d302714f3e06f93cd024a0c4c0f382d9006e4f3c82a905104a20044892834b20821cdc0ec53cf819e00dc092831303ce0b64997904501be06649e2899b0c5e186c31584531ad244942ab83b71af63d0c02186a7279e4ede3a493b6a79f025c7f78fcd1e3a11dc683c25f1a0d4f360928313208a079c16c819507e2092c82a9385224a389c1a58785133d4f2e82a824f11f54f1606880cf062604940f3816f02da02a4013824f276501262ec83130ace04940f380df00914eee2298d691f314ede09b84e6a767079c0cc822d0aae18748f1424f849e0b629c2c16d03a14cbe2a9802504a147de00f8011015144e61a5899b0e9a05b48fb801f01510126024928505b21a94350873e809317640248313024a079c4cd868d02de05b447d80a9003e0b648fb86a50e7d0126189812503ce17a4313904314a2029404e82d9049e389c0248026a257047c0fc8037060e04f489c8b5d15f62f24968830324da2dc49978187047a0a6c8958792a67b402c8029098a2730b941839139267935ee35091f71af60044892521b93361d343a8816f0d424eda71dc5050a12361242fc2dd21011d7e282875e823f047c5e58b471c762bec6ed87ed11de4e1210ec4c50982486a08fc85f162d046e11e821c800b047c002811a90bf2d1c5e5813d2776217c01b8b5d17062f2416e9081107e40149c2d1dd1759462e361904090bf2f2c01b918b10be1e149c25389847a0a5c9c4538596ba2f1c8bfc2dd22fd217e8c5885f006e2d749c28b70a31704f45c1485f97962d1c187813d006e4eec9e2878517064ecc875918b0166061c5ae82dd064220fc40b885f04494f160fc82ed01be0d2c9e286252793176434a93c7897a11429d9c03716ba4eec9d953c5827a4eec01b8b83095a2d749d9c2dd064220fc8028bc722fa2efa9d1c16d03b54d962528bb6812f13dc04b5325874e106420552fd8f120caa95bc16d014a084a89cc78f065543b606b8138843b1d0436e821ca1030bdc41dc2a5063d193e311874a83f307e4597427d8dba20ea0fcc0df210205248408b83006e2d741708b170c9e09f410d92b724864f0c3b98bc7179244e45d68425006e2d745b8823d17060bc4157884511961f344208823107e209c83b82e112ca258458b819f016603ac076808f01123c84992884b050643b40c384cb099a4bf441980fb03f226843cc532596e208f44b28961162e1b4c3718db9177e18cc8da84a50ce64bf45db85b302061e62876c23d05e225944b08b1710960a0c0c392fd01f61e5c87687ff081a18ec0c752fd85c24bf413052298dc6212a89cd0811706193c01b8b5d04fa2c5c17092b727860abc42288cb0f9a21044119243178e258c4b38bad084a48a489c84f9032a0b8433f92d904760b1c97e82630d561d4c30c86291b694bf60ad81fd264a075a95bcb8317960bdc190883f200a2eb48008509178e4a0c3c28e17265d4a9e14b829f1a1143b619790eca4c70a94693525f884a10128ccc2f105ee34a27bcc76125b1385e18692fc8f9f1f3c1574e13a0164eca327cb17210209f406f8149170600dc5ae80df1c26193c5b88297274620fc802936524862f2c4b1896709f2188c3a58bad0a124a9c33485d90d6e2942327c125032a193a709cb83006e2d741708bc71ef22dc4178823d052e16ec41f88450f9a232c92f8bcb01622eb43198425033e02cc0758e171c2619c40fc8832a09b19a410f4f79978e2e0c01b8b5d12c606545d6900117964f0c05886331ef245423d4d2b70f51223e19a833926da223a334c4f92099193e8d7830d032a0f0496c8159058e0b4c12683f1046204dc32786530cd213dc0ec85d10cee46643a651af8bb20762840c27d006e0c1c8d787790f122c5c5ae8bcb17920b849e28b71265e420441dc2fd053608f4091850d0f2621b441d88eb016607744149263045d4dc62fe9370a78b1de45e592d121014dc63558752a65718fc3ab51af84fa0b9c9c0515181be4dc213ec27d165d1ac63bc814884fb09f406f86b10291413631490178d821d2a308c3110c21373627c90d30e9e186431491ae8d6309f406f82e70d621e34900932b015a037c6e6901381b23ae2358c27d22a11ab635686b10a7109f613e8b2e9ef304941e08f7905220b1c3b0932284fb04f401b827d16ba2d1c5c181df05e6404c3ba93c3202e02c2809c1df006e2d745e5901316e20a5c82693a2a54f2f2c9979282a0270bcc0ef803716ba0c3c9e382a517921e145d680bf0a124a9c80993c51741))))) (q (q (q (ReplayFast.packedGroup 6 0x44926f7c2d3048a37baa11c42f086a2e2aa06c4ed14811afe12486be957f2afca06942328592afe55f8ac1260a2a6a680c1251a0150d63129366a867010c1ad543182ae084269cc4ed09d634e2665c4ed09d6332aa17c57f07d550b65658427158111b62fe8000820311b40804ac589da13ac562542b97b20abaa14c3031331509e85183550af609baa12ce8303763d82a11c427260a2a7291dc4f9281e48ec1f6540da81a2afaa10c57106b5507e80692faa83b0b7c599541b9ffa4a0aa0cc305060e41ea73bc4ed09d62e72022c0451ced505e36e8b6ea82b30345bb4c7985d231e2505c4ed09d6282aa09d3051475504617593070ea50ffe27f83fea81f13e41f352ff848e092497f540782a6501a097c50120de04baa06c4271591502e0b88046a8130bd419046bf8d7e119a6e7c2e91b9d501e0aa81d0a7e715dc1aa4bd997b24fcc5f2829f17ad501618886ff144d081e28082070261500e518940181262bca71fc2f51c7d45b66da87709ec709148b64e7d89f6147273bc2e9008637520dec1bd1ebe3d8c0e38e76837b500474281bd1cf950060df81bb1ee904061238100a7ff15e4137528b80ba4a2a9feccb7181a3292702d0451c0a0b629fdc5b90e514fe628082f527ef147c3f28132a7e70aa414e8c149c970bc41414c0b9c9604ca5f9c2ff13312f665ec8c230542302a5f4cbe9053e2fca660c435085e3302979c50105ea4bca9f6c8770a41212642482aea7ab13ec24753d38aa615243885099a00a402c0f3830d2131268621489a0a0330bdc80c924aa6470c5c99153ad89ee4eb29c5c2f705ea31129c1c82f25564cc68a483eaa63705747a7531989ee438c3a7517f83420a42834c22d052115d62b685750e7d3bf615288d7855e235c421406fa7a601bc2ab4e33832a469c1f84dc1a706317462b829718c506d66e08efc8093037c8348149009206cc8bf80b1062e38cc98d81b4a303472c0c185790e9906d67b38f7f036606d40de8f4f26323e6a719d17f01620f942cf8317024a01240d99069006e38cc8c0938326620bb49f793d527164efe7af93ed1e79003e00793bea7174e2c9f9821ea7eb003c00680d4a63315cc98c538b8a7a45949c581828d4740cc35184e68e271c4c3b640d385460a9c6a9406f80de008c06953f3802a060a9f8c25105b14fbe31586c10e994e1e71391e69e1b096412b8f0c9c67012483480371c664e1a9f6c1b71cf938ce83480df1c6605228a8cec71caa06fc7684e33a2fe0f9438280b1062201240d9915126460b1c71983c1045a067a991c125208a4c8a834d17f061641a29f5c17103a14fa63528250a7cf08f4142c2fb05092fee28480bf17f5069e0d38290a7230574631536982462bea474d39111d145fe5e5803716ba2f1c9b4917f17051d7e17e875e9bb70c046ed53e5a12a4c92114c30d04514f8e79192ab0e994bf6173830525f94f861738096a7670b74132537583c202241025353852e346a997c4bd08ad48d616e82df1901483e651829719513de616e83208237401408d84cd241d3af622d833f08f135a617d83031a5133a60ef82e10f352fee324932486972fec67441f985da0d2a024cb172766037c0a49353246a07e402493b3248600dc06f8f7903ce0c54092932f0ee633c49ea82ed05b23af49f084531ad23dca75ec12503ce0c5417682d90fbe36e493e90550d4a033c9ba8251002202a475e9042a7c30bb482085e90d4236da988c23d05e24d749888282a7bf05b49535353a766037c9a98148a7bb0bb435b874ea7b718cc0e953d9a01a4d729a9c1f9009248d418a812527aa02c432b83e526a6259c9ec535381be00dc0fc8049246a0c5409293d505da049418a81e726a54f660ca8db502de07429eac2ed20894cbe99793c385da0b6291ac1f905da48d29dbc4551f314e3627a83ef276e0fb291ad3b301be05249ea804903f24ecc3ba8bc7246a2e842188b83006e2d749e180df08a63dca91acb470c5e1dd45e38b83006e2d7416e82f3064221143e6883f102e2eb405f8643084a089c91a938ca7af05bc2e881daa7ab4ecc06f814903f20d2c5d08049168e4ecc5c182f3006e2d7416e93c3063620fc40b88450f9a4f545e3843101be37129eac0b10c660d2c5d08625175a02fc6e88227010e4e32994c5d126514f4e010801b01a518f631e85af0ce54f3e3718724a79b020c1db51d1a3a204629e5c61b0c5636d29e2c6d30e4931d618b8125208a31d43a853bb803e006406b48bf900a22fa9dbc34f08a94ece02481f920f31de41859078a6a74d4c16c53758bd24eca7bccf7903a54d4e99781e7228202c41f286570d4a155c12885e902de007c00880a9041d31d630d8c7487af13d427383d70905482e17c920aa54f0294107526386161df4195404980922f2a90dc6a708da0942024c049162d44e6176862f26fe4102895c6251df34dfc3a64d7ba6ba341e36e8ef8809344ac0248f2699e3341c67d92a719e1341e68392a724c5341e6a9829b1a21289e126828c912b08f413141d3832a0c3482a416785ee4d4a08fce891dae039c7cc404983f20bb408f81f902ce410c31281f9023e059c821804922561e4431780df2775059e024811f062604940fc81e7006e037c16c904502ce18944cd921b02de05b40e9932f112a421447d86a127a522560b6816f062604940f3889483a7) (ReplayFast.packedGroup 6 0x41361a68a3d0e8e293c1a784eb148a4d9c51c87f585ba22d23a3c4eb148a23cc47b940d0fea1d8c3a38a4c8ec71dcc9d683e50c3241323a3c747069a28f43fa93e1258e0abc17982f1054a0aa451b8a3b14724cec5194747869a28f42758a450d8629343678a39054a0b7436586bb0fea0c5c28a8125069e23cc47b84e927c24d7418f8a3b05e628dc6db80b10ee2435c3a38762a7c30d3c464532b8c461dd43a552c7a81a410451a834d147a0d3c7f547f5869a28f451882f5069e50343fa90d1a08228d47f5c8c925f51fd61a68a3d14620bd41a784eb148a1b3c3618a39149a124e16e82a511920c7a1a6c34f09d6291447988f7281a130c26084e9098a0b9c7eb946b149a0d34527877906164afc0fc90ef0e9e4c8c30c8a3514721aac35d8a310fea14445218a471fd61dac3698db51476045414d84929fd723cc47b86331b6e28dc0ef80c505fe207a1a6c4eb148a3faca068fe5069a145c25084549fd713ac5228fd7149a50347f28a4b069e130452386db148651d49954fe585ce1e3490048c9a7da211a1a6c34f09d62914a068a43069a292c4648a4d0d86410451a8fd7147a0b7c7cc87732002293a7ebc78927c1232627592c7119138e6a3a88809193290c1a68a4b1fd628f48688779149e18fc2758a4509d25034173946b069e23cc47b8a3f0b663f5c71c8fe50cc24144183941b0aae37a42fb85f111921204a07541b869a292c8688779149e18fc1a785b31fca13ac52285a128363f527ebca3f149618fc38b85df10a2166c7eb941b86c2129452350d185ce0d34525834f09d6291447988f7281a13a495f874f0c32438ca0d8a3f0b663fa42cb85991fda43443218a4f146e51ce18a876aa83713ac963c4b5148948ee9c1888b82ba3d0a249c7250926222c46d4feb869e13ac5228feb21de28e4860c2a51f753fae18c8a43069a1c5c28b87911fd60522840c2a528753fae1a784eb148a130426284a5096a14840cf8a47147e2274059836120ee101a1a8c59b06d50d361a784eb148a5034311936714720d4491d8a3505c251c4526834d0eea1e345278a3d116b14841e69080869b13ac522940d0c4628d42c093671472199c1a784ed09d21d2c7f58481281e0fac7e68f1d076a159401d834d014e41cc02088b51d5e3d0c0ae8a330b923fa41c390c0a47713ac522940d0c464d9c51c81f90f0a29343c68a3d054a1dd45278351069e48ec7da8649146e079c89c85c9236d48eea0681f90eea293c3c68a3d05ee0d3c260863328ea1d721a8c4eb148a503431188f311ee13a4a398481283613ac522940d09d223dc479862328e60d449b38a39069e494c820874b058e0b6c16482e724761e143ba8a3d149a293c96386d30db61b742338a471476155c9de91e3146218cc95c9475a1921482963c2f7054a1304963541b89d62914a0684e911ee23cc311947306a24d9c51c84c109c20ecc871855724a61d2c16382db05ce1e143ba86a9147a293452786d32835519617b92c6869f13ac52288f311ee5034274841128ca290c210841b149628fc311834f28e7503c29184e121c6120aa38c78527595196a32841109d62914a068a430842106c5258a3f069e171c1d1541ba8364202a32ca43082213ac52288f311ee503427484210836292c51f862309420d3c1f5852328ca1684871837320825122a32c623281e13841f58a4728ca0bb4a2483730b36120c3a3868aa8cb188c9b38a392402436c3ba878d149a293c51e901985ba0a9480c50d785a65034a3782c709d213ac522946b059a23cc47b94650d4a155c2d382390166435aa37c61923c5435e369940d058e1c0c38286f3148e28ec52690d714624c8c3bc8a3d28db0a7ca1d50d78986130408a90d71bb151962758a45281a13a4166876b218e36e43b985111462293452394650a412326a0682c709d21d4c30c84eb148a51ac47b88f30aae17f48208a350e9e494c52586330cb2167c2cb8a4f1486108446482fd05ee28ec51e82450f124b6451c8a4d146605fc96048c989822322a35c6290d961d4aa32c89d200a519452794698606492aa32c89d2016303451d824d059a0b1c47988f728ca0bd451e87790e9e434c36586191b6e36d43b55465913a402c6068a3b048a28e445487af28ca28f4a33c2dd1075519616682c726dd518e062922aa8c31de4873545f818a453aa2ec30107fd3e167c2838707023e028fdc1ab035214ec8fd545b82fa05fc006853b035d3bce2838ef29c4b0c4c71253ef85da4fba6ecc2fb1bb138ee27f8e3aa26f1cac89b4da583de36928eec30123b90b5e16b80010bfa0b2c10a4397a6a20e5a3ddc2e10f75491617492448ac31b8c2b040638a8e018aa2cc2fd1949093e093824ea4af13fc92b851c995b0bdc17982f11959515e27f850117cd5156162828ea8a712f42568370a86715c4a19545189da2c3aa27c4ff0a0213ec61f544d9f063a0c1bd8f8897e702ec5f9544b89fe140452f511181764442a24c017001a029a746ce8b06f23a327c2cf8506f63e2aa23cfa906f63eb2022c04506ad51167428e7f06f23a02a21c53b06e151061758752a46348c447743fb87f6147aa1fc4ff0b060bdc92bd25711393d8627f92828ddb3dcc7418f611f2e1bb47ca543d89fe0bdc86f543b8a4250e61e682aea863054ca18502f85d208448178214a86f0bdc470542da666)) (q (ReplayFast.packedGroup 6 0x1c6a012c0251c86259c358896d0c6603cc29088a311964f642d6866d0bfa259c4cf85e30a9215042f081e7062a00540e7822d01e207448588214839f079c11781cf05da266a9ecc337066a0e8c4f652ed81e6267c7d6c3151d3503ce2a785490cbd00964cf86b112da390c7d6854f0a92197c18a896705da00942fe86330e8d00960f382d90a921504012801d002a154c10a821101e608bc8de819502d60942358c96d0c66153c2a480150046197c17686b10152390c4b387470bfa410a947c4f329093f5672189668d63267c27c81f91c061ddc3584fad803a52523a3c7470a413d6618192569e334bb49754f0185d64a3a77fc14908a613e4701499789fe14044cb4e9b85ce4dba72fc339066a4db427c83e89c1b5314470830312312ade55b890d085e283255bc42d2955288e14b82dd27b23032500d4c92942108421c89088e6b1dcc81982d105961db4397874e8bc71cd409d84bd0bc62804210843313f52806a648a01083628622f1c4ad12be12dc4ab94c70a36227480589190bc6254c872892c8bc712dc4ab94c70a3622748058919181a12f4a6485490a820cdc00a89390dee25b44a9894706c23e9449992d90bc6247c0c185b71e323eb412b8f5892af13ac4ab4a119c1a02c2481d40d085a2ada39ac4bd2992145c22a89030e6a38d44f6c947066e0cd47ea8eab06f2261e1c08e9a8e6b1cf439a83e4920712f4a64851708aa12b419b801d066a008c06a89031446284c485899113fe108405e8f011dfe0dec72f49039422008c00e80d5097a532428b8455130e254c25e8337299a1084a6b877d13da521c48154d7866e3c0c7ed80bd06c22412a66d4c913ea24343be80bd08463c0aa43c0bd06c23c024c3ca11097a532428b8455066e261ca43898d13121df4a6e4a11897a532428b8455096e12b419b94cd1422521c4c694db1311284625e94c90a2e115425b82f529ae28442758207228e045416e89e31f4a274aa6bc4bd066e535c48689050842536e1b08fdb0e7a3f52a66ca131216264450f80bd09d64bcaa64d4c9295352a4a6d855129995326a6d85171c9253227eac337066a3f047518fd4a9b752a425b94a9095a12f43bd94db08960cdc4a9894712be106ca6ec3611fb5536ea5484ad097a1dec19b833512a6251c4af8957129a0d8419f8fc6a9b30d8420254d785ea2342a5cc3152971532e1e6831ea97f0bcc19054a9a9ae52a44af94db113e13eca648775111e2534a5f8953082a0e9ca6582b7056a0b7441a893308b643bc4ab54cba8fa04ec48c54bfa9920c6428b94cb0291223ea5f81f9111d535e27494c5297e188c447877505da1d42a54c97329921dd4a6b884710ee1484a6c94a90a39536e73e852129b313a4a6292dd88224b72a6bd0e71272535614f82aea9a7105428f54cb8276532a701c1251c05534618b8236a99f402c60652f789da024c97b851aa99b007401180d7033d5326a648940a99700740118515062e490c87654c985ce3baaa63c4fd0a022632992c0bf264927c64f889eea98b13b44a654c3826636f405d89c0a0631acc81854c185da18943a6523385da48caa5fc44b288f13e496e4e8d9d1a511c7484df383be03146f954bd854a0abaa5dc4f70f1a189495f54b98caa08d2a5bc625133552d63c690eea4cb13e463f4fa5848a4992746ce8d07020e1c7d24483866a0cec36784f7090552ce3c88048a96308f414d86e3050952be19c83350c5e028c83154ad8bae1a52a55c439120d52a627e8952a94f0c0492b54a585ee0ffa71ace3512d9528e49c89790cd6257a480c8f91212439448054a1921a108c50c549f85460abaa4ec42f0a3d526e333845293e310544f852dd86720cd496e5499884a105c483549781b6254aa4ac0f7000544261839108a6170b8c7754e358842254a716ca0513f626241fa83f3244d14a6278930a8a4b38b419b83390676390c29685250a520ddc71a84e69c5b0cd429685250a5238b48194ea3870e3a8a93ac24505d249d2a49c14f02a21e6a721c52b0a5a14942948e432065524605e90aaa91f108c504548d88322862a45c4fd09f6284aa44d489141210b450c5489882a1084506548791f2108c4c654858a1e40caa22c53b0a8a18c201ac04d00693e167c29444a33b1b3c9375119a2322f8c2d98be4a2f3070c7b851198b6e16e46234d639f1e070c7b94d5d8a1e1152535c03714d534ce2178d7e87f30fe441c4d0d9446289431f8a1299e733cc32186491ac533ce6ae86411ab5064e402819299df01346af4cc799de3434679829b1a6521864309118909f213c8bc4cc5998e18fc6624d5f870e46726accd5f1ab610546ac45c18b3e1992221c3bd0aca170422145bf8f1e4e022c4c5890b7d170e27a85c30905520e2c183cd26b952062758582a8ff1904470547d85ea140486f526b818a49aa8b6c30d22d951ee05e842327f14a4617584f3252151e614f935ca233165488c4169886610a4635403d807a05a2a3bc4ff24624a0aa0dc5010a3e43243c9540da81a2af42138ac6a81b10d42178d5887f713fc1fd4ab7886610e455b53e19e863fbc12c8fbaa58f0b9c3a650d18b6a0a84394504d8d8a51023a3c671069f232c451434da81a13ac522834f069a28f43a38a4f05ee413452686c321a1435e3119470a09b0d3451e8747149e0bdca06904d0bfa188c52587b31485) (q (ReplayFast.packedGroup 6 0x259c3ca852111521ebc2f147958676267a2f1c97912820bdc97d89410676259c4d989788aa70b7493c454992820bdc19d8967002a263c4c984eb13e9150617b92fa8a4b07e439c90408677150419d85248a8312ec296890c8a4b12e42928a04867712ec2a4855309521c2c19d84b9002a009419b85251c8626244ff86db10da27ec71683f71fc10cee25d84b90a4a280a011c2f721d1007620d88b4802b00545048125128225e400e897309ee40cc289895f2032120c499401d896e00564a0813f002a00744bc82f712ce255c2c183ff113a22a436990050f5e528c18791e11ef224ca00ec015027e259c4ab8941066e0cec289849d0da6251c44e90051ec225e200ac13f12ce04ec01285490a8252a40588e030bc613e455b80150956177c3ca89ec802b04fc4b385e3004a36e49e9819f016652a409d80151c0613e455b85490a8200740118eff01ae38342f081d3124a522c4a692f711ed383619b8335074612fa705cdbf12e526964d289570a3a227480294a29bef0d847ec4dbf8db64a0a486c4a9004a24321fcc5050e82116c2758519113a4014442875b0eae123c15e83f8921b143c4864941802a2502512c4392875232621c88c8928f251c28e49b3a02a40144d94a1d8f0a480250cc79103f1283621c8520941313dc70149b58c92495a4d9c9b526f226ca4fad2570c7e263248fc6fb25b124462878768921b1dbc3b4831127a52426188876e802b050c00a88f6920f1e240fc48ff860a4782447c4ff1165153e21c806f860251fa00ac88f004a153c2a485410aa604f400a806f125a24644b680bb1dea190c4a948f9860e4152447c88f0286051c4b394c9027a246447b8979125a376c3f688ef23ba254a447c143002b0054012801d0046241c89747d7923203144a9473585ca4e02336c4ff29390ce69189296839f1de486c41b58f120efa0d7c66d11fd02ae7a28e8503823dd200ac14712ce15242a081430fae04f400a80ab298a0d3448c891f1fca17844b69497067102ae0a188f7039e06d40a3896701561cd44b640ab815610440a389670a02147c44e900b0fae376c4968307201642ac05980250a92007499e823305a647040d741b58fae247c0a1813d002a15242a087d70cce17840da83388cdb02f44d94339804a0cdc00e802312e625e42da87791fe63f7c06a895308063c120dac14712ce02ac2088143002a199c9b687d706720cd427f851f1146232c48f8973124a491c2fe90630cd900563eb888f12da247c0a389670bc625e40558143027a223c9b680150a821f5c0c08919028e259c7eb8957082213fc28f88a311962274805878911f20ce419a90ab016612f422b81b520c617f433a81c7038639d247cc9570bc623e4488890d0fe62422447c1470f12050c055888f278d27c6864929a93df19d49f688ce934b13fc27d8a248faf050c3eb854f0a9215042a9813d00de269448c88f71b7e24b24d2c78d0ef223dc496896d12324bd44bc47d793de02ac4d286890a92150439e87d6934b00740a18307004a008c4d249ef860e050c012801d004627bc4d2d381059204f44d249ef815610440a389670ef21e2409e89190a4225e44b993150a0222741818939200a48324e0c30b0ed502ae0a18e5f015526ae4a9897923ba24b24cfc967083610cc50c494789fe251a4c5c37b1fb502be0fe8f908157050c00a8023015623dc05789251d9e024c4a647678c12238a057c14712ce02bc3b38909085e2822057c14712ce5224a6494c5015e02cc0a0898b285225e2057c015004602bc07c497d8602192405f8d24920f04f406a4767882a108c48344f186fa0e2474c43798c8218fc4e04025804a0de42788766920b4ae43ae8505132113c6278814512cd1d9e27889670ece25f429284b9120925f64a6841912a51d9e7ea84f18c6613c44be899f298a50dc4a0899f12fa13c43198766933f13c44cf89ab12fa18cc0a089f1298a50fa4d5c97d09e218cc4c58303298a495a4c5c98d082a262a4cfc4f1133e241c20a8908933f13c4217948e92fb1cd4012494789fa28723b3c13d1c191d9631994368e6b53244bc471b85fa2382294c15d1d8513c60128379a88e1a0444741cf827a246201acea106f23aa2012c03512ce38d40124035804a10444cf803509e214a42369484806b00d401240c781e2000a01ac145006a2834a46890c806b52645048431121100960638035133e0094279928f05961d42012c035004a18cc4b38925002a0ce419a8023039e13e41f791cd07cd149e17a92fa818f00d49768025133e18cc3b280c70a4e13e44b38925039f25b43368746818f380c8198e0b018e1ddc4b3852111521ebc0e789f5135618244f741cf929a073c4c9860912f9073e17a92fb1249031e00e801506720cd401183ef07ce52540534035933e18cc2fe80350eee073c4b34035933e009438d80350bc61cd42878966806b17f44cf803512ce00049474035933e009438d8e030a8217f49768549066e005419a85170292037c00090330a221d9c6fb85df097e43bc0c280c71e663f1c7508f151fa20e0401680351fa5031e19b89471fbe3ec47548f5b1e3645e41c380c6928f251c1bd837986f23ad26fbc0df066e0cd41ba8df71fe23c747e68fdb1e6e3abc01d80348e37153c2a084f90c611ac61858e9a8cdb25b4304894c839f1d1c4b640f38376) (ReplayFast.packedGroup 6 0x47142bc8cc313020cac886898911f218cc33c898502d126060bb8579060e46fc47c85f10b2e2602661c9c711aa23e25eec439084630da5ebc0ed0fa2147a55dc423156f10bc5cd4a51806e2aea297c6870a5d120e17181e7041e05dc18391c50af240ac6ee9045221a0cac0308a510c6627b42f88679090626144c480cd1302165c0b4c30705c60cac8e2852f037a079c10781770af240dc296862f02d20d761d184b506b905a60b4926d163914be297862f08a52946897805d11f1018602f8061045d02ae0558a5103864d22528ce710e37071c79e416997b62f8c5ee8be717ae2f840b484ed0e35288611a93511311005e00b800d0151287e08a829b0dc60bec8124a1b85ea393c8884a138a06107c1b0840c94170b34169933c941307bca3747e5a9221f941914a058fa203b2501c9d30ed9280627d88f693ff1c0c37e855693fb140488849fb8c6627024f6c1e713d927d60f3908513db08bc8218483041d0f1619f83c493d314443b449e3a01643924f0c50f09e61db44e9876e809f518c872402f805e06dc02790210321276e3a784d309b21db4822821e8b13157c02781bf1abe45542c449d585da4f749f787510c36155a4e9c59f0ea217c449c49d18d76052a4e6c05f06d9271e2f885a10aad26f61f587fd1e85025e04b9471058e0b14866876b0ca2257a4dcc45b09f612424d9c69d0e561c423b1c7111ec61c2a00ac0150ec526ae00a916c935300546e749a5802a50424cfc015232d265e00a9386932b00547024993802a4c624c8c0152795263e00a8dcc931b00546db4989802a389a4c2c0152321260600a8df492ff00546f44979802a38aa0fdc01503f525ce00a8db4872f00541cb421f802a087a025c015009507d600a81f4829700540a5496d802a4a1247dc01511f5259e00a8a508df3005437c4063802a018a4afc0152611255e00a93068133005404c4953802a49624a6c015223d251e00a9112928300548714939802a433a2abc0150aad009e00a802692670bcc40d91d2925b1ebc492c29726b9246600a94072651243687e831c920b33cc6628cc28647108c19149018872437a3ebc015042a084403e90868e67005418681e7048a40ac886812905ae4dec013928b273d178e185934e8a930b4c1648268890700542bc81f488e70054025800286770054a028db6866b0a443b087330f2106be5978609178d00965d68bcb20122f1a00ac01512320cec4b38335002a250401282f50a0211cc5008521113a402c09980b3090606bc2a4927d120115264a082f50676259c280833508e62804290889d201604cc0598483035e009493e94c289070cec4b3833508e6280429088a90f5e149c4a0447388e60cec4b389410a4e249424192f3295e5312241c335002a0094059927d0fae24b2239c33b12ce0cd4a64884710ee38d4290437985620c7a19bc2f5040d0cd61bc897308e61b4c4bc83350dba0cdc8e48938866f0cec4b3833712ae00544cb851d113a40144d54337894a0cda239c337128225e417b833b12ce0ffc2528548866b0cdc2528473066a0de44bc833b12ce25044f48a2113b613ac16e829729050cd6239833512f21b744f08483139911ce2398337066a25e425285e3120a243448789fb0906274a487d1dd200e4392486c905066a26f424189b8920b0de44a0897905ee0cec4b38a211436271c27589b48bc70cdc2528473066a0de44a0833b12ce178c5018a211436276c275841b05ba51f22f1c337094a11cc19a894112f20bdc19d89670bc627f44fd89d109d60b7492b92f307ee22d22f1c337094a11cc4a0897905ee0cec4b3848313aa520444e88a921321ebc97d89a889070cec4b3894112f20b7445a841b12a511ce19b833506f225044bc82f70676259c00a8995131212944c784eb29020ffc44e86d3121a40144c6841b23ba25fc8e487f513010cde19a837912f20cec00a8941066e26544c890191302120c25f4337928225e417b833b12ce00544cb8337250621b447588ef20da21dc4af83ff0a42130c9ea83f512a50cde4af837912f21b6c4b94335928225e417b833b12ce1d0400a8997066e0cd42f184ab096a255c1ff851d24ae241444e8123040e4bcc48783fd07ee100c41c8fc11e2e122c2398a1e921f0de44bc8a1b0db6284a485c2a9055d178e2f1833b12ce00544cb8411089a1114499851f113a401425589410676259c4bc8f61120a243c485947b1425243e4a0833b12ce25e41bc82f7002a265c6df8a1b11a2243a2f1c5e30676259c25a895692670cec4b384b5141524361bc8979002a265436e8984920b0de44bc80151209178e25585e2920b265436d89908bc725e44a0833b12ce160c44e900506f20bdc92b8015132e382c6864379897a178c44e83790676259c00a8997096e27f447bc4eb0a39178e25e89410676259c4bc90051ec2402c2f18ffb095a0bdc00a89970266048c3ae83790e8227fc24584b713fa13ac43e83fd13f51e5616e90e88bc70de400a84bd13110de600a891912f20cec4b38379113a401425b84ad134a08a44d545498676255c4b3437986f212dc19d8967002a265c28e852109d24b745054379896e12b44bc833b12ce15243ca8521113a178c47b896d128225e417b80150676259c290889d200a24149bc83792132278a47bc94112f20cec4b390051ec21ba44af45e38676)))) (q (q (ReplayFast.packedGroup 6 0x14448638a0913fd275e0fc89df2402275a4f0c51113fe1db24efc1f9160643bc58382e109d20b1c16289df0c46435c3a58b1b0d560a944d6883f1086211c80587a710ee278458a8c0d0e4a39ac58449e189422c44586841b0a41277e0fc89d79632252442388770a2e43fc29049c38a22258e173830b1305004e00989631629260e3bc8a03039d25d61528a5092c712944b1401389da2c3c009896292df1484864946892d308a441f496389d62c4a4a7c7752401004e0098fe516160bd44688b10802712dc00984e9129e0b9ca358b19163610e4290889d201640144fe8c0d160a2c24a348b1d0ef21d3c3a886bb0c3226344c0494f896e253c82086cf12b62c6c58390811615256e211843918dd253e58c88c912932c0c2938b0a846f0c2c3be823690f30bcc26084c50816207c43c82b31b4524d6a65851c9253278c44e49218eee278248ac2ed0c5e48b245ac0a32405198e18a82d888db27ac4d6400388da000a0abc6632575035614b823d2765008617694b68027035406f801305da0084822846d1c99008606f8021064e2ae46ce402185de008400982ed02ae054c4a48313061e22d448a8a171242085c2fe896912ea24a4497c4ff11c5248600980df15ba37aa48ac01305da1894a1848b581aa27940108a2d006e275c4f982dd052e0c6c41f9005116923f605d93f8814f0b744804021802641e400982ed11fa252200dd32f1f31004e06f80130042029c00d48b5942a47744e1449f884636a200dc9210036260c18980df01aa3674726904505d624bc24f8153280e4c6c48d401b9306037c00d802101ae067c4a7449f9b3a24f46ce80df093e260c06a8e4d122a22d482282db126a0c844238877141a25a249ac15502b20bc41e08934916b260c1898317129d127e24f8623116a4d9c6ce87750f0a12944ad48b58f0a127c27c86230eea260c06f80d51b3a39340ab8159116a0bac16c8313129f25d4490894f112624a245ac0d50a861554368875305b624f44b18975129e25bc49784231169260e6ce894981aa3c9a48ac0d512c51c2e4ef89cf053a272a24fd4071292330c48d40d594de037c6da8ab901aa493c24f8edd1292480417584bb09e6150c2aa862308920fac89d874a893f12ec24f89831229127e6da815502b2127c162828a893f260c25d84f30a8615543a786d1093e1c2a4c1c2eb1989245667989e7052e276206ac94f027e260c06f8db514b6006c01080d502ae056448a80bd1b7a374c805883f06420acc16d82d912d20c548a789289b6b1e2c3bb813f14b5256e49e896f125e256c80c89749b3b055c0a982e7041e000a52dc91512d225d44a78a5b2011285e21c8423142d363e4fe80bb2071347e05d8a509a1b0a7418f498382aa0564177828b130533ce152829f139528ae28792d693d720fc8059005139123f609288fc93bb04546ce49c9a1564d6495c49b7800624f24d1c4f92655260e17a82f1130523f618b904491e70bd47f54309863e494439340038612000c1628cc48fcf05540a98a2a8613000c184891500060c1c182830b0fce27744db89eb139223cca0389a291e705540a9818902ba3cea3f3ccf300060c14497893502861d04091800305de08f468687e71bb623cc47e4d0d80060bbc674892099e7000c183892891e708f4091874119d21f9c6ed814311e533160ac815304d1000e0ab815905ce000a62fcc5f1ce1330e0aa81531d8e39540db8ec280070b640a1800298f33d2c7b281b71d0d31c6398828c98bf06ec79d40038026006c01080a7000511b60ab815905ca50c423682d895bb18bc176943080ef0b94009815702a6008403b943095b705540a993be959b0a5c1574abd957a2b3478b83851e212b361bd837f1e252af67318e6106ee39924a4c9210126252255cc0130042029c0fc8dea94df051c49e49df85320a8c4ef470b8a9605542aa815905160a44188870a94d71e443a84a5b929e02f448a4a519c7e0aba505c6f30dde257ca3849e9852e4f9a26bc61309ae1dbc26984dd0ea20b242fd44d7858a0b3c3a884d70bf526064b987d88f071c0c4f4439d882e48e20b4c6550ee105960308abd08422ae2030c4350866106c567404b828605a416b8307221a079c17182d526f60e5c195826d04d205ac56c804b00c2054c39991371c2205940928483073a1e0c3be8a6b162a2c243718a6f17ca31c4297c2fb11a10e7689b84df09c604941ce448389be138c24e439d963a2b9458491cf093a2c521aec23503ea08ba0b4c169060e0b8c1958e19060e05a4815902703ce400c1ce8c79008241040a19125002e4cb20b4c30705c60cac3c6830705c60cac3bc816886b3045451d416985c6079c1078177060e409c241899f206e40ac99680cb065641146ee91c50af2330c4c0852d221a26240b481f50166099c2978a511f260d741ac803714b62b6c56e900915990d76317835c86b3148444e900b06b2317c6628501141604cc17d8d1e998b29646138cc517bd317e27e863f18be30ac52f8be7198b01ac2db8e8498bf228c3e6889d201604cc17d8d15154e317c0358e2886b3148444e8cc50f1241041ac8d0d141633cc5704d0d985244647554cf3a016282c99b8d2c998b30dc5058d8e94a314b4317835d120600dc56d8a51083a2b320b4c30705c6079c81b820f090605dc813899f20564cb406590451bba) (ReplayFast.packedGroup 6 0x24fc00388f5083e259427589550dc624dc50b8931054a14dc375c13b122d14de20f89650a6a24fc27684eb12d625544a58e63135a211c43b8e5d0a4114d60038009828623d2003c41f12ca001c49f84ed12963f944b5843906660cbc00493d520da22842904009883e259427589551fae25c417386db12ee0c2c9b74007883e25941978333107622149ea84fb092218544b58a0d11521ebc36184eb12aa13b44a58e630a6e00240038535144a09ec49b8a17064224c408b82f7054a1f8446986ea8c2b1b4c20f896509d62554276894b090a435c4b88e110dc6253c4d18775126e0b1c16282c90d961aec3b582950c2a251a41dc41f12ca13ac4aa84ed129620fc44e8a0d12d6188c86b936712e252f449846c3883e2594275895509da252c73184fb0fde0bd449b8a17126220ec4b886c32082380a73ac50506660cbc374931f0cd539ae197833121061012732c3330662048c43e488789f60ccc19793d5110e41b415e92ca9cc70b7416f89311c7e248a72fc3330662147472f889d056e0ad441c4db7884236da730c6ab2081397e1998331126a0af415f887c9cbb10844a84e5589ee258a727c74106660cc443e4e2786660cc43a085051071221e199832f110d331617f8e26883f107c6624e4385ce18640a94e1192ee38444ae4dd39bca177a20fc4b9128a04fc48b8951083e374a71fc6cf208138d634886b70bc1274e0219022883f107c4e94db78a120cbc1988db69c571dfc1b592231c55274e17a89d29c5b0d5c1aa800d238d274e05e8e04910f274c4434e2b8ca22442714c35706aa0034a214e27818a381270cc3151241384617b8333065e141436d931f2495383620b8d249c17142419783310c7e497a702c32f0662142c84b81329c074bec4914df5a83e36f26e9c14511e936de9bc863f244133ce31f89508fdf0ccc1978115092222343f78c0c89cb1b8c17d811509c933160a3893e98f30c444904c7185c6445a62fc315058e0b2414a8761047121e605f82f3084613f443c90df06460acc94e889c95b7424420549ff8fce25024fbc7370271243617b874103be0b7c48649f59f7e3ad40dd8f6c93c3079c163824b0422410c020802693bf277c7e8837b1fbd277e1c383811f8d276612291e892fb271c262897c93ab079c2f091b126fd274e1988333106901f6116807d217d0f761ee93f2939f0c3496949cb860a19fc96c819505a61b4c9a18230938f0c04211864911c1270e3139060936f0bcc86f466d89da19b24d5c2df28792696312869093070c2c17384f91305265e74481bb1ecd264e166904693230c5482a47318b321cc42ef4003800636da04bc003012d263e00189f4931b000c67949838006260a4b1c00312c5262600189c29303000c4f049738006277a4b6c0031301259e00189c692bf000c4ff49578006274a4a9c00313a9248600189208e67000c39947d780061f5a19dc0030675005600180149283000c4d5493d8006269249cc003132d1a8e00186a29237000c4c948fb8006264244bc003131d1f9e001898c8e6f000c4c441fb800607ea385c00312e5087e001821e8df3000c4b645e1800623ea2abc00312cd152e00186f88a87000c4af428d8006255a04cc003013109ae001895282b3000c44b4155800625020a9c003127101de0018556804f009c001c07702a60bac001415395b6246a001c077058a000c18c81551236054c0dc87e702b20aa4151870b18e2276203bc15302b209a4001891b00ee374c56d407780ee1e143f340778fce000c0aa891b02a606e40d9854b0a8605642f08adb0e621cdc151829d04d60a444e5400380ee050c00181551236054c0dc87e7139e24f439b891b02aa054c56d8c7904b2317a001ccc505d60b1400181551236054c0dc87e702b2273c49e8731051a1c2c56d493d923627dc1538ada80ef1f9c4db81551236054c0dc81b30a96150c49e80770e7a17826f9c6491be5193e27c864e8fcf1f9c48d4df1883623726f7c4ed1bd70b74a1e491ba80e246a37ac6f51b7137a62108643018a21e49fc48b9a1ca517c80582b311710b4616884df0edd376e9758f191fd20e1c7574dd385460aa44ec4dcf879a0c8a6e6c313278536fe0b7899a9b6f1e24173898e9b6b13e43a94daf8d2617c434a47878f0e45a26d4c177133d002e02980790015368e2d1822d22ed0e3e1c7836e9b3b1bc4126828e9ac715bc2b6874a909f00c4427420b841608241444cf3824e026416b4cef84522c72661d1bb07d531d66b18f4293eb0c340f3822f03420bb44fa8099024e4e6a4fac2ed061a079c16b90b713e931be28886f50ee60c543b64a0b854a24d204bc77314161b0c04b4949a8a213ac4a48b12815f02bc7674949863225224f9c2dd13e527ae16e89ea961f0be483849dd85f6277256ec4ff1b7d2ae6092915894df071c6774a5b87063a8a26bc77509ad05a618a8168945b0c148594a1785d646722b5c4f928d500f62b5803c92f30b3c4bc4a158c3a36ba501c1b31cb927ce14b931093d70bc49c44045a7e6011216ac2d525fd279e1668dee80e30a7c03849e58a0644d24f1c0931db5275e1808df08aab0bb463a41fb8ef607ea031c55500c525264eb8949107e211c8028877094a12dc58a851716361484a348b1d0eea43fc58c494985ea278c58d894920821b3ca338b0693c71b0c820894893bf)) (q (ReplayFast.packedGroup 6 0x3d6c4a98bb50c5e4d9c73a8a249fa7079c1768bab28f60c8c57c88a90f5e0abc7e98bc31cea0a7c6808b6e9fa71dcc9f780b1102a0f927dfc57d042d397e72f8bc09f632cb41e58b9e91fb3d6c5a288fd15f13e4e79087989f2316d492393710e45397e5c08a471cbe2d127b6c2df2051254e3b993ef12a64f743f386f328e521c604392f8902b1bbc3f343cb85be10e427680930c123e443e084c9079621c43d788151ed93e4616f889f115220343d78f6d840a0aec97d4205812618241024f67817e3d9632191429eb713b45cf4f338c56186c03b4f1b85ba24fa302c5b10c0a19d278cc4fd017e0e76321839c925b22a416e892c9b3341441284d239b32365c6914f17832e46ba144c2890d4a4d5278ac6090ce13c4e0768675248e3c84788c5b30f313c164fe900b113a1404276949c9dff005c8904ef5a0a24fc276dc67323ca1c8a751c33f078d3a6e43b83229d33174498a4e87a6762c5273dc2af1ceb2d6c1528bc29cd710f437b92d89ccb067c1748d011b8f4a2c6e34e6385e62d1272fccf31755397652380ad1c223b5a3c0c7811a25394e95784e69c9f02f45d548698f3e21a2723cbc3282e2f1271bc50115f133562da82a70e51200666a88009c4f071c73d4e11973e024c5964e0b8a0241bc4fe4d75887235d26dbc419017a36da455ce05200e2f144558baa9c0b2be46de8baa9c070bdc17a8c3e9bab2f148ee8baa80170ba410a4007800e002a3ccc0070f311ab600386ac8f47001c3d14869800e21a2456c007115914e600385388f3f001c3cf4797800e1e5a5fcc2f505e62fe22d2c2e50b49374e18981250c4e0ba40f3899d238a377405285e1221a288266ac0bb017a33526dbd03921551f2e2b68dd28f9302ec07587c90f96402c4359219222136163138e4692cb0c8c4b2416983ce0c4c09285150aa205a432a914105b2415435282890e21338ea1e8ce31b0e13f44db4cf38c8621e2662c63302cd283e179889d1152205c3d79293044d27e617981df13f216ea4f0c4ed135526b63858db890eb2fec43a91dc92ef108c2178d668ec737743b14971a2ca04e49dd825092d710e42178d7692cb147c27f8d8692c7108c4be495d8a1636124abc1951ca5255637c89e092a3142c32180c521ca42541ce494ba1ca0314324922a88df0044237494588664c5a49fc2f71ffe22ca49bc1e703a60fc431980b3073924c60fc8219208124ae1e6885e92470bdc16f8fff23b9247620a8649286d245e21088f58c7e50da466c5d71199234e14f8934911b1e349c04887859e47022d2c78f21c111963ba923280bf169402f42cb8a22119427b874b0ea21b2c16282cb13024c3c3b7483b85da07e41aa93f30af61d323f7c6c513b11f862e2854286e713dc0aa874a80bf0dcc02f819e8f3b1bdc95484db0dd645348a586510c9a150c80b80768dd70934507461598fe0efc17586c509aa134c30f861313b6087c16686a90ed219442a1446789ee1d3c3a582c70c521864385896d08ce1f9a29bc2e70ef21d3a29ac46b1c3d107e28580c514a10cce176870312be0a3431581791ba90cc632684d681ab40d406a432f8ec2255a15ac2a5144905063288782803b144423283171b7204e424e84a1075d002618b870723c1001e4a88007083e259400484ed129614d4211801d127e3f944b586151c150076003841f12ca108c00484eb12aa13b44a585351b6e14844b588a90c46435c3d7936712e2217c4984007883e259400484eb12aa13b44a58535000e257415a8917003a050215ac41f12ca0024275895509da252c29a800712ba0c0c15a893f003b398c4a88db712d6188c25090d726ce25144b8801d12610ad620f8965001213b44a585351fca25ac20f896509fe0cbc1988cf30eba23b43d58951084210120a0c8f5028224fa004c2b5001224fa15ac41f12ca14d427f874106660cc417b887d056a43a2004c5370246002229bc41f12ca14d427f8e4e8a6b001c4ae841f12ca0ccc197833112ee144429a89170246140429b893f06161bac3bc876d10fa126c71b46eb89d2258a29bc9770a6a245c003895d0a2214dc4b587751a2624ac4a8841f12ca001c4ae80c5198a4bcc20d84eb128a12844aa453792ee14d448b82f5083e2594280832f066225442108cc50a423814495889d115202cc18a90770f5e10142938633210a248a29ac9510a6a107c4b284230a6d14d6003895d083e2594290889d20ee14d4361c31721d5185643985208a6b02cc4a8832f0662124627e8406800f124449f8007001304f448b4007800e107c4b284fb024600244bb8e270f390026248893f000e107c4b284fb06660cbc28e889d110a4f543bc86d3092224fc1858007083e259427d876b0c66254473584230011124620f896509f612443f78937000e14d44bb831106660cbc732851d1cbe227444293d50da647841488931054a0a8c4b8891d0ee6066c0ce94531c6d14d63a08e648923001c20f8965122e12444bb8535108e21dc2c14537827623d2248c007083e259418b84fb06660cbc72f851d113a22149ea84910da609ec1f289370ee647844b882a5126114d648b8007083e25944bb874105ee221c73a86d3126e0c3c8f08f791261001e00388f5083e2594199832f0a6e4f5444687af0dd614d4361893e8a6f14d449f841f12ca13ac4aa86150a6e12dc4b845378a6a) (q (ReplayFast.packedGroup 6 0x15c74386d09ff747c498080610a4222a43d7851708aa003c32f90230c22261c7f040398a2e115403084ad0d863fcc1768513024a00e40f386630442015c7d5d21b093a1bf438193e91e6600441ab9125130e085c3f8c5730bbd163e7d58e8f07020dec7d990c51f4d015e663805684431844116833480af28945ca40398a2e115403084ad0d863fcc29088a90f5e227440b80b3062e0bb428981f3001e0d5c8928da303623f8402b8987157a179c6f285df0ada15cc0d985591e86085c01c81dd055e43d412b87f116c22cdc80f829f05e6089c110858f03213fce24d83ae9fc3331c1574da38c22226419a82d31b4608527eac35b0a4532be6978b9912fa32ba6e6c1e71b99356e3b994d080c3108c03084391ab53f4e8209023281d3f0627f80229f6301048924f158da60bdc59b8b610dba50f45a782b3277a48441484f138c4a51c2781c42f1c153aae51c86b314993a1e2bd8986855b3fbc7dd8f6b1fe23c741568eae9a6f34dc04e80269cf739ec2108415158d39ee567842d158539d616e89b69cc7140427e8a588cc7079c3314e5d85ea519a713c6890379386629d853f0a7a094487849df8a024fda2a6c54d13be456a2a6c5470a9a456a1d7cdb9075e067a709c985072d17de2fb93cc9a6710e46994ca1997a329414d8ca09c2305ac8014e05930e318269fc215042605e40bb8077129a43ac23592e48c4310e42178d3e8c2f0c5c30b862112be260433c8db89c0710b4a3e4df5852e24d22c9c2f7113a164c454462d89fa2b4a30ec62d0c3a01da69bcd37004d36de71389f49b2b1b1482049a9848a1c244d44d4b9a9602fc65f4d87940a14826b5c439084610bc6b547398e7209b26bcccbd252e32924c3ceab14b6261c7e04d7585ee0c04a2c4d6f884610bc6b749f7862627da6b3c5210fa203ba4efc25122c900d64ef80349a773abc78180e11dc134de4a691029a1f19046b54ce39d5e3f347ed837b198d325684583af20a91aa623586a899231b4ca524c7d855250e2636cd49252e343a617c16b25c10e2e2dc838a985b18948214bf985ba282a528c24b2785271e69b89c71961289e211842f1a6d27c627584ed18592756255845092d7108c2178d6c8bc7497496185e292cb2b242168ade92b34a5c36e829b242d22ae20a89f123b921ce21784fd1e3221cc94d47eb85364f12260c7c9025a0b9c8709381100222ac26087eb148d22ae358812c8fd72f1457c8b451c8e1faa260c7c909825304096862503f2145c1738e6706560b3c9e4937e8983291c28b87c903f213046e24801827a04b23e4c12d148e1e343bc8bc1178a04f457c80db175515568af917f0fad15262a48c6c8a1f1c2c13f44c19aea25ac6ca4321832a289a096c321025a13044b284bb249e1e2c90082eb148e2e042aa8e030a1d1556175924f14562fe4287cb2d1cea384c70244c192ca15545238321025a493c70887c91c0613042878801185e37d46b34801a49e384457c8db717551f2669d8c1d1a8636dc6a84555948e0c84096924f1c2202b451589651002404a287cc9117de36dc64a44c19af2361c61f8c9b012610648c1412d97822e045238965025a380c5d588ab0c7e2f12096c9651702291c09683210eee07e45d58b2d1eda2be2135c6b30e5104b65e08321148e04b45cf813f178a2eac4ea8af8825b2e7c19087770a1e1d545c08a4704d604b470c92cd05d60bb43198e7b086221144658f15165909ae25d8320825b13045e28b8117f2291c218832109e62f0c72e82ed04d625645a28af90ea22dbc05d85fd053e04b2260c32109e639742aa8bc4825b294415784c1107e21143e4900b0f9a232c0458091025a043478949d5817a142ca48863f27c9259609f832186422efa379c78505da1894a6093ef0d6e275226bc65509ae344c269827f0de61bbc7328543202d23f68df823291934fbc10f4321829225945c0832105ee291c59692fb108e21dc4bb8baa8643259447e8b811192291c5e28775129e490c05882db0c66067c0598c7d1cc60c8441f881722862d1263ecc7d10f232524bbc4230a41259646488fd148e25942b3814892cb2594176894f1789159e82080210afa0bb431190430082079c0928dd30626472c9e185670d42178450a807692cb2d144b18baa91fb2e045238ce311fa3d6c5cf842f13562cb247ecb8119c60bdc3aa88c9148e0bb43128f5b12ee2594a1b889d0c66402c47e802103ce410c0209125046a0c4c70248fd9eb623f47d8943d1cce3a1a7d8c4ff0eaa147ca1e889d1d0e40147b086d31362391a671cb811192338c5e287751cb9399610f94729cbf0b7c8744ce385da1894671802103ce410c020912529722f12671ca471cbe291c47e8bc312ee3d6c7328e8719c61dd41f294c10da61aac73a88d69ccb148445487af055e2f1414f83171cca2dba72fc9771eb6189417687851cce4fbca608e870d6e275447e81fb19c523f64bb88fc91932efc5e088c9148e2e0472f8b2d05be2f148008baa9cbf10e41768e5f09f207e4317879121b641345e28e87287a13ac5da4e8785ba2d6a72fcf5b178a245c5d541618c0e05841014e4f82be058443448c99782397c5238b811fa62cb47d882df11922be42808e4f201d232616f881511922f0c15794791cea0aa47438b6e902b1dcc05883e50cd220527e9ca471702397c7e984e909d6) (ReplayFast.packedGroup 6 0xcce01c8517029212b43c886c3066612b4002892f15622aac21687ca925f145c0a48039095a1e44361897d0667129482086cd001e24bc2558ff308aa0cca4bec4ad000a18843e5c4ab0a2e00e43c884a508a6052477681b10d864bbc2898005008a003c8928ff312fa05ac0eb87cb140d25f62f381bd1c0924e62888d1291fb079c17491c5042240bc346801702ee23f2438c2e92059185e288861b0c5626144af90c686d3290c51b90e514610d1e520833f147d01b617882f31505001601c82e90a2e0524289810100da00140f389f701e705dc9534005800a0d34079834700da07e401c8517029212ac03688710c4e03cc25285131c9a001427c90410d7a1b341b4849d09c2185c8b5940f0822148444e9005149e290c8ee8a368c2f25f430b80d70afe271a1b4c4ab0c4e125c49c8369076a035c4be49a9861e26a24e3c09d20c525f608082e921d634dc167902c9273189c03b909f142a00343408fd490e303cc438806c868f1b4c1a348718a2e12b450c410b8cc22852079c5170072052467a8517029200e477681b10d8601b42528005090a003c2558ff302ca115419986fd0e0618740858f371ed63c747578fbb1fb6165407943338a261274270862f1fa5042e3b08a15156d01b62528517029201b40858005069a0ccc36994a5149e145c01c806d19ea0522199c06d000a0ccc527834d10e2290a199c0390a2e04040a486c31b72003c892865106651ee654d842715391bb6565841515a5185e1748269225a0b348754347a94a293a199c617062e144c1748db90c9a34fa022c3550af60112036c517029200e40808513000a114c03689f71cf605dc2558521284e227c023886b010e291451f8a4314820cfc1a3406d895a145c0a4812b000a00e424284ab1206509c1998eaf1f763c7479b8fcd009a00c407d811922a61ee4537806d1fd206cc2f34333895605243c886c31dda3fcc0d8800f224a1bb437e870306663ccc0f5800a8ddb144c2428db9093a135449c87450dd924e6503944102d62b644c381bd14cd24be3b0897c8ff31b0c1f280b12776003c49c4005894a00123edd1e504491f4e17882f3194d058e21c892e800b145c0028148820f410436686bd0fd5001600289c700720ba40b18dd31b2a253c3e984eb0646227445490050f5e041a3e9cbbd12c62d0a0b1c0050072145c0b184ad14320c4c0f3812505d21b0c331910d01a2033c39b8da9254d058e00289c709fa00e425681630fb623dc45487af055e1f4c67c47db977233cc5a147d3853e002459c8cf316e5058e5e68cf31695001628b8149095a271c73b832328f600e41748125000a058c0f383130f4326746ee85e1046a18948174163938e39dc191947b095a001445487af113a401401c8cf5020f0abc1748ce31942258c7b08b4b0dba2ce2002c51311521ebc211803904a607cc242851708a63164189910d1af21e444fb8f37005205dc7a18f1d01f6041c3e987a10fb61fe4002844f02c535e601c88a90f5e316428b84230d86114c0688ab9019e36a405981e71f32228c3e682e901d6021c9044c5980720ba41578c5919c734041878dc7277931666718cf318b1338e5e6829f16e5271e28b814919c612b44e388a90f5e00e40928bb1055e410436686bd053e2dac122830f13520a3a67cc5171431338e2558ce299eb144c18b87750eda02c4517864d12bd338e5d48b9b085e00e428b8b8d08a20cfca138f8299432f4414f8b7698b32d2c55ec29f16712ade27c893c938f271c01c852108722ea455b948117652ade174894f175d271e55b852092fb28544af494d89fa0e9c20a840690e328dc48e8a408fd71f9c4b94039895600e2110c70725b100e601c8a3d0072088451f841b1485088628b919b007212b41a68517147228c45268a4305ba0a9428984fd126a1fd417882f3149e28ec51b86c30c22439c32a82208d3f12047e443d3a01a519a19ac4eb16fd00e628b803902910ab60528d368073129402b84ad0072144c09285170c4a0bb408583350a42227480282ad1712163c18793bd2776003c34f904109f20f4a34fc4ff1cee271c5bf8b3b11562df22c7cc6d12fa35e21e9d0230b1e0f4c169894d00ba0a2a2c7c0b310e20faa19ac4ad0072145c156833487a7084410a857d07a61a7a19ac10b0a4222a43d782af0b1e13ac19a8bbb10be2d622c7c521113a205c19a94a51bd63c5219acbd1054a2d8a156c2ed0eea3fcc4a790e7107611446718fba82170bb41898567004230b47d890ea80fb1fac62c4057884610d45c6403b8f0a07e201cc4a50a2e115403084ad00722de401d879110763f347578ddb06f63f6c845849b0b36269c156403b80ae07e4873803a80af145c03084ad007211547f986c316f20bb428980570076184419a807d1b45015e820862f260247ac4c3857f2046010c109403b8a2e0184256803908aa144c18b8ff30d862de417681250b1e00ec0f38fab0cc500ee030851708aa003c6508357130e2af46f285df0ae63d0c12b8cf719fa33d44398cf88073145c22a8061095a04ac24280390f2220ec79b8fcd1f763c7475780fb0076013408c87dd22a6429c3dc810b14de3fbc7f49301134d00e6256851708aa01847f980391076439c7ed8eaf1f9a0dec02b40398a2e115403084ad0d863fcc1768513024a00e4820930123d63fec33182210d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c17280450c5e4104108857d20a211aa022c013000a12b400f8019045a012c18381e705ca14443b0819709c60a440224197893a12ac64a401980960c1c0f382e5225e442415689c30c4e029404e8211032e060c29f801903430684428847305b1006699688d500320944894848305b1065e0f385e9032e093c2f042ada25e012c156904f20a24104235c4a50da10ab6884912f060e0b9423581a11132093412582ad13d911ae1728307225e44242a385a30cb6187423588d50f49151e0f393df0a8d196e897910900960c1c0f382e520c208440528547265a23540c180190f4a138c70c454783ce17a40cb87e7049f093c69b401f800a004c18381e705ca04242a390b70a46007c79989f4803f004c2a380050a46079c172804b095a44bc88483f10342196c340867d0cf208448dd84ab2846427c00f898a8cb7151c00980052212068489782e50212079c18390b713da0fc429185490cb6413c30d8211008246f23d2c5110ec212722a3c0050f1a00140098a0713ea02cc2a48109009604f418381e705ca145c9e18eff08a635ac9fa90b9041e1006128854720a223e402e88530956079c3d2909f130e12942908e77113a40142008999267a0bec68a4401984e30a42008c2a940f00143c68013000a44bc2a4810900960c1c0f382e52786414412891f713d9148e0d185228803100492649f583ce0b944fa47498e92186c73c4109800204244aac5fd230d214612681a312a920c626991668fef144430840138956001499080128b83085434781eb0b81004e002851700261e3422a4013800a1e34009401f803e3dca306c423086a319a00fc9b50ab23e3c2ce85e50ae63d0c0e08e828027396c0438005003e12b42f380611ee63e3c2ac8549027a004a2a4c7790009004e306854900264462306cc4f1b1e2f6a2c7c01315c915262c785491c161c74a0d8c548ab3071c741454998a6382c5f2401f800a4c8400f45238e120a421f3d1b503b1083631792b708aa0832155cb630217258c5ab407f80fe410431792b701521c24085815484b3114472d401f894a007a105cde50fe101fe28886110e0e02a40b692b70c1a45da00fc4ab000a1e3400f851708a9007e0028327095a0b9400f84ab1cb6029403f820d27ae189c1ad80a90e021c2403b81eb142a148c1088a2f09b2082a054c29101520a3a106d04109f218bc81183e70a46138426e8bd3093a1c04384807723d605bc0ed40a98496066c69b407f800a1e3400f8005095a396c05284ab05ca01fc3bc904109f218bc81183e709c2137424e93b902d6152203fd07b14dd007e002878d000a396c00f82751cee12ac19381b3095a0b9418c81f31206148445087a700fe16b4054820d0da61c0438487311e6615640b791271e8600a487a87f71062281c390872704b20aaa106c291051e167486182d3049a3ccc10840a98a2218446f2918910a101fe72d832705ca4e8c0ed81d9224602a40b7820d0412067403f90b700ee17ec3bc8660803f12ac00284ad0f1a005c1938ad90a8e2f4c5f385990b3a120c9c281d124e202a410493c3003e09425f3c32705ca4e8c0ed89af224602a4104801f27e12f4e8458a6e95b342243f84a6f8fe2166c0ec47f183b21fc40e84a2f83b207442b98850940f2d2c5e6806f17a127d68308fb1042100f64fa80bb007927d661d80bf1801271e29e8182936b50947b949a9884610e45d741bf93ea36dc74b81bf1ed1267602e81d89317261c586494783ce0b949249060925f04f4002403980722ff21f7c4d309ba0fba482c4e300891aa6109820f0c3a0b4c35448fd860e0b94897910911fa41448279175128d23f618381e7265a44bc00c8d988b1f2f9c5e9806f17c5041e10a8579041d03ce85b861c808b486c16c403d817a337201ccc3712c63122005c439085e333a002c4a5000a28f408381f90a2e0524005810700720ba4092803d03ce26741898ddd0bc2189447e403d800a289c73b84ad007200f4290889d200a2cec5c4945d0b1e1b4c4d8403d801633d401c400b800a28f428b8149007a002c01c81e705d20404079897c807b00143e5800b020e00e412981f3090a145c2298149025604044be81771e6e3d0c78e80fb095601147578fcd009a474401e400b800a28f408381f90a2e00140838149095a00e43108453001619845178fed0956241402287f99bb63abc7e685df0b36262a005c0b10d861fe4007912503d617c40054333818a277a177c42d00dd041e2528005147a0ccc01c8517125e041c6e98148820f0ccc497810703ce001401c82e91cee12b40108c2d0c4a05ac00b9187205e40ac99682ef06264bc4513851f113a402c8028b8918da36f4577492f820e24ba4bec51313ed24be28b879100721b1419990bb0a260c4c88690f713ed041e1998039020e079c28b81491c9a1b0c30b902e8667129400289c706660d345428ab5155a0c044da43338956145c25689c7007229bc82086cd0d7a0ccc3128149000a25f4290889d200a00e40928a07189a26a42c7892f1a69281e4be8521113a401450389b10b1e34d2537c333095a271c31284ab000a289c01c8517008a11446578149000a00e45038c4d0936261c6fd85990bc9281e290889d200a26c4626858f125f3194035892e938f1dd4199497d884610d4697492f9a96361a494c92906491f2e21184391a8d) (ReplayFast.packedGroup 6 0x30ae0058a8693171dd4198898b0dff14ec61546118dfe1c2c2a18610985719444b648e38842238a5edc4231ac92266198923329824fbc46484d318551e0680693a68c9b02c4328864d07ca1894a608d0f06e61a745ed86d08b4b0cc432a8d130a1e134c30f8d630d191536173878109a637420a5c5d90d261a546d7861f0a961cfc35b814b03b1093e362926e80231694a6086b70de2399c91984d909a60bb431288991dd21a54939912b049e165c16780110a99375616f8e029ba30cc43ba850f0c3e1d42235c4fd079a11aa6e3c2ed048a45943a14c2b8d6e1da4328807697b715f42b78bda945b479c32f85a31459276e20a8c2a8c370ba43b986c5077e4fbc30d89da9a1f1dd4a60833107ca02c42cf828c81330c5488681e705d252e492d80cb131a026440c8994866710541994743848a0c443a1828d0e0a06748594c0183da343a5facbf50fae30026d1c245061e049417491651b4536f63c290ee9b6f245c5ab4db3832a46ba6d4c6db07f1368e8b0854b23c136665be84878e820e9c31f904b249a101424382bd1069305620a858897ef19ac5fb92a51829363e20a8b409aaf19ac5764d49997a355c8ee8d489af34a9459d4d6fa54a37525ffcbff0c9230e26a5c4330a41270e4e194789a8f10845cd4d3f8f123c0269ac4510d2534ce3048db2925b13f4496846a9a5f0a7c5124d15a18e4e84119457b8aee15ec96346538ca64d12687c30d222d33e651d8093164530de20a8c3699eb10b42904ce3819633760668026800f02540034caf862a1444966865713021db437e865903ce0bb430b8f331b7e3be2650c527164132565668aec8c2f0bb418a81e7221a185c26c800105ae17f404f90030ea60e5c0bc86bd0fcd185e18a81e70c2e4714801809f02f2384a638c775127131b62718af498cf0b7c5734c659196491a62cc42d0c12491a62ac7f31651314e4c78c5181e21bca627c5110f0130de2168c36989b21dc40e4767885a1d9a61dd373252d1d5e27f92310ead30b6216842f15151f4621784fd0fa130ae2168bae985319246874bfd9fae39da5f3c09315cd2f9627e84ff18752f6e10980f70d292f4e0ed90a300692b66574927b16812a8e5d990e5160129be51b8093163d289e66d87f319d9138e27e846a80ff289c03f403d807a138a4b2cd3312c92476276891c94bf13e4721446b89da534a0b2c41508d50186030816494a735ac73d48c98ee62322190c30d064128861828c708de70bb461646f19cce1bca26bc77309ad130600284c08c2b1dcc30a46eb8de21baa3cec7750f39042606f810893b71dcc4ed4a038436280a50ac2f52235281e1898a208e670ba439949eda86a2d524e3c2ed0c4a1d4a4e1cffd252d26960628998933b1dd419882eb13160a3426a874d0c3e150c4af8e1e932f021401346ed9ade1bb24c5c2eb051a1d3a4aacb8508422df2497c4ed167d22ae3f98cb286870d141a1886891331e144d2485389fa140460c433385fe0cca1f0c3e1063d214636e83fa8fa3146c3e8865a8faf0bcc97d479f80de2eca354cb39159a2cda32dc0931ba1184617586cd0e9917a622694ac8bc7026481b4589a46247722a4d2310eb90ce627f83388a472b3c544864115a50ab627f88aa834313b41fd407f955610545564013870e1622002c00505ca01fc1838013065500660f381a0802700143c6800500fe079c172813d0096004c00c84ad055a42e431791390bd24b643eb899d09561cc2200c5110c221c1c834401980fe00140098523009604f418381e705ca15242f190b71e6641844fa821126960fc4020939c802701fc0028549002612b4025813d060e079c172862f055a418485c934b0802414426f801888030c1c0f382e520c23bd49a540138a92001403f804b027a0c1c0f3801305ca145c2298e7b0cb602cc4fa93f521723bfc16b820f08024f0a32dc30705ca44bc884904f20a207d44f691870cb50076383801c8cb70c1c0f382e520c247dc9f845e38002255416b45478bb60762271ca8f14be0314569424f8d2a1a442e29397049e19921b4ce27136901fe002801300fe04f4a25834d06d101fe002807f05ca3baa1b4c3690a3906b64cb8f7e80ff01fc009834d000a04f432d8a4f1462243c521407f800a01fc0098237035a28cc25585e7037908360e28f4e841713b417741ad85ca14442f186110e0e168c0d6879f0cbe23fc00689c682db1904a53407f895601fc009851702ca4eda054cfd7158901fe00293210956151c00285170416138c1728305033a02a437d807f041902a605480a502da076c8f586a889c7082c2a384e30b3a47ac82044e38a92082c2a380130a2e26bc271862f10a2059422a9131159e2a8c5458ae115be2a5c324829b1f6921468208c51094a47c2271c7890009082e00283270416004c002813d28960594271420b8a22076411b820a8f3f093c32f465b9516294c30eca890fe62a3a2a3c0131cf624bc73184e3869a147c1b4c89d20160da2241cae1085a2b2a0d5c1ab24ba16743464013802607e400984ab0a2e508c2288f9888d713f491c424f83d638f20cbc305216d03867788e8501c23b42022c0b7016a1e7a00fc7510e9a13dc9804013800a1e34009401983ce44a4128819709c60b62009c005095a004c00f8019027a011447c805d224218bc8304045800a12b4009801f0096)) (q (ReplayFast.packedGroup 6 0x2d743a083bf1e0212b487784bd09d242a45df8bb71726141422d833f175a27341d383612426388c4444113965e18e4236808d049e0094089829716e1044e305825309ae466410d80df16e2258437e86110ca6128c5db823d0a1a1d0409182dd13d60c6c41f88410f5e402c419882326d642ac0f082610226043408284750f2e0f8c3e1465396e2094c5df86e9022a212c41588290fda23ac6ec875f016618cc1198bad20fe516c2018f408c233c5c94a85d9235e1ff40cc84bd28a619ba305c4d7179511b60468025049e11b43058c83190232748358611053e194c64f850d198a0de2329cc710eea326487789dd192d182e012824f011a11b431c8b710c160b7c8328d7b1791182e5ae82eb179631c43ba865504fe054c5df8bad0b32169c1d386930466104422680b31726239c305446d88da2cba0a9c33104fe344c269815288db11b45b88bc91a0e18e2236c46d0c172f2c9218afa88db094c678823f17962c5c638877504fe0c7e0ae8dd702fe3cf211fcb7117962f2411e8c710eea0cc413f8bbf1a26498426980b32972194c1648152811b0094127808d096e1fbc6d98b2f176e2d7437e8b1705463cf44178f231e123dbc23b8f7a811b0094127813b20d616949c5878115f62f240468b5d040309148e4867f0da62c5c3b48792812b25a418f408d8f0204ec57d8b2f26d241ac2d2938b054a14344b08741061a217c50a846d107e21040ca900b200a4cf44068b1721561e4c0ee815d00a61b6436a879b040207fc11f860b0c06023404a88688f0316945e5424f849e2d1a3b4cffd1a191d0e5e490650dba4e9c41f90050f2618e237ec15b02ba4a5458b46f7824624345b846eb8276301a127c24f0c7304ec57d424f804a093c31c8b2e8d8316e413546398c722f2a337ce8d172518e66f98bac849f2d1c1278b2e8c2304ec5f8424f849e184231bc51106621dd43b487830dfa257c2a1874d0ade1a32308c775027618445ae861521de050457d8b7117922edc4ee8bbe8c2304ec57d8b71052e4e9c41f900b21ca2eb2127cb2f168e06bc3ce813b049d15d6198877506e6055430f8e4d0a85093e57d8b5d04472f245d682a50f0243920a0c775028226720d7c3310eea262c8a687050c2100960128ba082af16d492383f70cdd04c63a2826c804b2e0c098822302ae2f1c09d875515f606bc127802516e2473c2568bbe804b263c0598024849f1d543c8905b1efd055e09d8575178e0bb409d8afb0c6e143458b8b47127e055c16e829d16ba093c5b84637a0b6055c5a342238262088c5e386390c6d19863628f9e8c73185c09d8afb16e214348e78bbf09b62d7416e82972682059a26dc10109b518de5e381af835e4a345d64223827604c42ba8637044631046728d890a1619241d3804f082612f46ac422384462d1a31bc7550cc21e4431b8c4119ca243c6c44637968e19047d042b385a6221a111c13b15f6143417b8641127e4aec15982dd11da2d7440d822324e115d65a38bc720d6381c49f42118ee615d20bcc2ed03ce08448218315221a05e41cb86590cae261426c893c882f1dcc20b4617832a4ea430b93ae81a7034c1528c768c2f03340659385004d136e0f384da8bdf0c442f745ff89564cfc39445ef9b8e1d0c70a45e388524752098c131170516be176861b0d8a3bea2bac31512a6134c966876d0cae232226dcc2f0bc5031e0f3831505da263c07880cd018e410c08390b71e661f9c0d18990848718ec31b86ac826304ec57d8bc717962eb44a88b47062a090c0988caf177e136c5b882850c36254c5ae84d325aa27a226dc1e705da0c544c780f1019a031c0839043216e1f9c47d87d88263090c09d8afb178e25445a381311792136c96f8bbe89b7105c5b88b2f05be0c5409d8afb05ea3034511900b16ba20fc63f83bf1c3a0c6c269829d259a2c5c8c68a610fcd105e95486f72296136c26986590cae1bac03b86c10aea1d2a121c13b15f62f1c4a88b47062a142c20b83a705ea1dcc5e4813105da079c1218b71050a185c5ae8905159a20fc8059077026614e6059927d0c6610143d242438ee62f2417a8733131e2d7405982dd054a302a098c13b15f62f1c4a88b47062a142c20b82f512c206bc59792fb107e2104422900b104e20344658133026219d492386710c0a02cc06080c30b5a16bc58b86330c6e08d498a81dd16e2398c962829f021a144404a8d150f46090c29c41e3875218e42ff81e30bdd0a1657d8bbf17922dc4283829f022a1b8c14282b11429398e57d8bbf165e2dc49da85268e871d0c12281eb2489393638591a898af0aa462b4151829e05444194df78db637da721d2151c4d05de0bb80269c330cfc76f4d0d85520c72268c3a71c31101e1d3841306c23434203863309a138361d3863f1c1938f628192da9c4f13bc1d384131d453866277883692430bac4904d0d8a060e9c20994d886f3143417a86dd053e21b494180b311d623c411988290f5e061c1bc8282961f2c3c41f82f31a19384e209804e9c0b057476249cd939a0daa41bc74108b620dc9254947a25e4d2c9fa89469c070b94446490d852e08f44864d079a0e217a2d2c7750b493796422903b033d10161af84049bb70bb43a9936726fd3746176862b0ade1d4a6d7c2ed0c5636fa4e6c9cd1b5d29460f3830d14a136be2d0908b04650d9e2d785b306cd) (q (ReplayFast.packedGroup 6 0x5bc5d0424f811a0094127802102b6314c678813b0c9a13dc5c18025011a271c35581130cde30446218c35180e1424329466f96e22d74089850d004a02344e386ab1792194e16e86dd112a2394941464d811a093c09d802518a633c4010815b17062bec5ae811317920b742868b71176e1b7411e86b311d24a0a26bcc1f09ae30c2127cb83049e2e8226bc16f180d107e26b8b5c840313dc35d89c6804b02340128525040100960a1802484ff13dc6ed402582261d540468a19004908fe10982150afa0b3c389420182860092089c11302862e0a089c13b011a044c10081f90ee62f2a100c319011a00943c28e670de222641004113822608fc04682ed014618bc8218afb20ca2eb420f8b46847f023418c802517962e843ba824f2466134c68941138276044a100cd0b02de35f20abc7f71dda129498091f10cbd044e18c8113011a2f2c3ce877303f20092089c113011a07e45e58afb175a1dd406382f5178e22e45a34113863200945d08bcb0b4a093a046cb2f0276055c3268fe5170609fc046815705d6193492986bd0d9a13e4311904d02262dc411f8afb17922d1c2f08378822709fc17b82df02ae023432684f90c46413457d8bc90402044c5a3427f811a0bac0ab864d129e2f2a0a5c1150dd2366a04ac1530b4e08ca046cb2f02ae02540a5808d0c6e087c6518d0b1a0a37cc375408d828633ec0468d02829704ec1708157012a1e140a186530e82193427c8623089618dc9b4874b0d56052c6ba8ee91b8209fc6888cb918c608f40ef815d0f5109fe57d86f7168d052e04a864d02ae1e143119201058a0b1c31b844b0ca6050c0a58b83089609fc57d8b470dfa2c5c0ef82a3175a031432489d71dce3d543698f248ca7055c04a864d1796087e27c87850c461d2c35b9201058a19a4198821f1c6201da326c1431706050c0468ba0812b0254597431f8c461dd4198894f06e60b14328876b0b321a2a13fc7fd2661088e065930c812b050c5ae813b1706088c04a8b7115f62f246838bca847f1d0c5b84223844602540ab87750eaa33c457d8b47047e24e413f831f162d02565ae813b0c9a055c3298b8317922f2c9c58afb168e0a9417080948ca716945a3464d8276088e1118b8282b346141f581590ed918e63ba833107ca02c42cf837285971dd416546378f0a13e4311844b0cd238d43a545758eea0cc437f85748c530c0c8059005215602cc97492411c65182e4878d4488cf071c7a2415782862e0c0ab8bc687e30fc423386190c521aec3f3896c82af055c597422384462bea2ffc2eb209a29aa14ac24523d20bac14a45358da647221f8cda508ce0dcc365865912d9077628a86190c5218444a083e50fce1d148d441578c72055c83593a482af055c18c80250c9a0774142c2850c3218a43f5895f0d7a14d2142c4f92882369455b86cd0cb225ca0eed06b06320a146378cf117922d749b282f50636210c3d381dc850b0bd497d88430f4e31bc5e48eed094a2d745db82a503bb1acc2ff415782560c6401284f920d6055c1428319004a18dc305854519e1055e18c802520d6055c4ec86cf05d646ac0ad824525923e9418882f509f2478419786110e160ecca3781dd25f6210440684bf03fe021c70d4295a3921b34329415786320094326854502ae034c33f82c70529034e18c80d2852b065496c81d903a215cc329415785ea1934835831b107e402c3af88430f4e2114404815716ba0c64012866f01660b1c18c8025062213e41f885b502ba1ca40e586ab030e317c14a86110e950fc605982c907e22c5a0abc2f520d60c6c41f900b0ebe02cc0ab475f9b5a2574099415785ea41ac18d88430f4e2114465883f20160c64012864d0cde2efc17a81571b5919be2a28bc88ca713e41978a090e15055e27c8653175a055c58b4653832a38cc19782328c9b2d1c9358bac8a8b0c543b986690a8a225c163864d0fce282403b464d8ee61adc866463785ea0c6c41f900b27622dc22a2c5450cb23992142cc7f0509182e907926b26a6182a0abc5b502ae4dc439440d381a6315c68446118c3218a4385460b994649ac68245058c522ada24cc5b3083a19d2214c1df0fae20449bb43c588520f12209c32f0ed9093e012808d02de07865ae8b470c7250d45db82f31792189409181e129821aac5d683a70a1603141278b7120ca104c5df81411796192436e91dd1a4a23ac20887a723de1a52209cef321aa3762127c3a7286a2edc27782f3035e2f2c32488371a4a2efc20984ab172505be0468025049e05ba207c649074e384a127c6250f0a17a444c8b4717262f2c5d68413074e18e45d68509129505be0468025049e14141298cf109ae2dc411e923309ee2f245a38253298247c426984d50c4a0bb4678864d175a2bec1d380c5255a2efc31b863302de280c58b416f8a16031435582dd02de12644c0856f0d2a1044027416f82b605bc131895f1042127483b835f081d1416129824f19e200943ba84d79bbe0b745b88b4717922f2c08d901a849f0094127808c88db1b6c90b92a4849f18e45e482a5168e0b7412981e12466530427b91f108da093c5e5446da46613dca60862521ce4534385856f0d2a113425f424fa1f620fc80291dd175907863ba8bcb0227243c5d6408d804a093c046846d0226078223ac2cd07c70b4c124835c83c3135c3c28b711796) (ReplayFast.packedGroup 6 0x131474d476382761d8a3cdcb7d08362de23c1cd4311c6353a3c0c6e3154d1d8e005813d0ec51da643b886f15b51d8e51e8b890ec62dec43a8b7c8ec71d8c5c484ff170e28f428b8769000a2e0495288ef10ee07c45bf8b7d08464a6a3b4cb890eae28f23b1cb89147a1d5c0028b811b462d9433588ed0f561ba45be8649084602fc1fc8a1316fe1d7e25a8b788eaf2c944498b7c8eab1b6c5ba474b884602fc50283228e871b6c3748aa48e270c04447924b17991bfe27e841b0a311bf63218746801704ec00546f7885a51da375c6db0ead190627f86410c124aca34fc0a30c4e50bc45a466f8e2e0c6428b88f7168607c617581f08ca7245c5a0464d93b6351a316cbb908422ea230dc16b1169182e14f8c3a8b8313e431785fe8a631704423410b89fe0bcc085893f0f6614c2085cb3112462eba005c10b00162cda177c4b50d3d07c636790ef24a61e42005c00b021628da005c10b0016049417784c11696182c18b8d0f03e2148445487af12162d245828a251b8e2af2305c61b03e2182c290461ba86a2d045a68b43084636a2305c89d200a2b745a642ef96960bbc03a81f105d650ec154829f160a2ce41228d0124ce468c0cf407585d61dd44a7807483e310e40f842ef963e2d045a6842300e226ac59c84eb142e2d0a0f8c42319b1042e0858a3902162d5c43c8cf312c618cc5af8b630eea02c2085c10b00160bbc17981f109fa290a2d1c4fd084226da236c2f303e2103e27f862c85df0c64002812d09f60d3428e88a90f5e29344858319000a04b427d834d0a3a22748028add11521ebc09282af149e28cc14f83171b8e28ea0f8c34d21d20b7c51a41638db60ffa085c10b0982002c0b181f1135250ec154829f05de49d45b98cf316d50bbe5888cf3163107c65d88cf31799058e1798d0f02c60bbc55d8e6103e10bbea1d852105522274802924b23da2c720f8c43508462e345d98c3308da0aa458841639762258c5e8407587ca02c418b80ad05d604940d783310282375c3288763051a07c43a680751cb5042e179800b0632058c085840f1cee0bbc26c81410eea04b405884fb0c6643a443c853185be2ca2207ca17157650ec290829f11462dac5b48b230f9a196a085c2f3063250744b582ab0216437c252840e855713b45d2416385d6002c0b182ab05de253c26cc53109d61362298c531166233cc594453185e60b7c3eb90e9108e13f443b8a0d175d13665dc8cf317510bbe26c84eb05de2ea226cc2f309ae43a416f8b2912c62cd226bc4ff09fa2eca177c96317790aae1758517142e1b3c9b384b524a617f403084550a4250ec7ca88a3053e1c7c465867516e5058e175941d297e211c43b810b0d9e12d492980610a41042ea0e8097297e211c43b83231761025e2758bba80db1294096401b8dd219ac90388a48017006c260800b012e2a047338d951b46107c1a68a8700da2a0c5478c2d09ad025e005801b1472399c6ca841f069a292c52082ef149d002e00d84c1012e2cdc7338d951b46107c005892f195a2ce426b8b4c812f025c6798b5719e60c6420f8162812f13041558b5f0f0a042c04b42ab85e613047338d951b46107c5e78ba31ad62dcc27684d680370aac26c8a371472199c28b82eb146a1f5c41f9005111e293c3b99323003610b452044d98556136459b84390cce145c00d8b1f169a0b7c8008b4080370bac00d44d999e62d5c21c86670a2e0bac26c801b8ee64c8c00d44d999e60c640b1c16317650aae18c82ab09b22a2c54087ef0c2a12b41a6806d15062a3c09686e907fd13661558319069a28d425682df025a0bcc26844d78dd20fea155c2ab166e2d2458f8615051612f45a6892f198226aa155c4d90555025e5b193c1012e14c41f2821f169e2d5c31986d31cee135a155c3190556168c09645c190ee28022d1cb210fae211c43b8a01096e2d62155cd5b0555136617582f30632136430a8d5b0ee631fc598812d264613a416f84fb1ad6437a26cc319095a04b42d184e91e021e1426c45a389f60bcc2d18e5f1661168e27d82f30fde0a2c25e94230a3e437c44e82df200a15fe59a866b164513665e78963175d135e05f8423064622745078817240a09dc11244d189f643a220fc3170c35058e33385170a9e058c27485fd0bfd104e16f893e881f13ec09642d188422b4a145c785049f13e478041e98896028c3138cc31169071650f882d279d070e225938283833d0c95589bc82df03147b24135826a05bc0e081c31d6105be74981c51f7904d67a98f5d038e39ca089c98f205603344c6408d89b2137c20982d0804b023417681130eaa0094312816f0146410445a922f0896410c16781eb238607a4a1a8241051a15fc2e390590b8218cc2d190b3027603e40de80b3095631745f0813518e507a6012808d02de189422580a305da48bc0f490431fca00ec08980f9027603740f08cf117061d5420f41e1859e0b4c145416f82862e0c09d8afb011a00940b781e10e66399c3798087286a044c12784ab17922dc436e879317422edc5d68e431725093e089808d004a05bc733813b26d250d45e4850d05ee2e845db8bbf09a22eb20f0c1e1022632e409d860b15f50786012808d02de399c12981e1174105be5c1808d004a093c3c28625022617a42568e3b0de204ec26b816f1a06328c682840f19fd05be04680250de2)))) (q (q (ReplayFast.packedGroup 6 0xb3c162922f0981042e037800b0216052a40fc7d717ea47745f5410b82162be23e3c31f03e1042e085862326ce1e0c311936702821f1c2258be5103a12ac34f481d85e61eaa3e3c2f3000a2c0427f87ab98ce43a23c1c4eb15ed042e31193670282306c61284eb294e05046128649183101be3e38bc10f8e042c0a5800b0f062be47ad8b81173e1eac21685af00de2f123d5cf5b173e375459647838f8e042c0a5800b103a1eac28082eb0d8a49946da8d510bfa1e0a40ecc1d1b2a49945f7944f082630fa40dc9db17451e7e326879e90232df44878b888f8f12b4085466f8872382a085c66f1782052c085866f17021eae6f48baa8cdf042c0a5866f0f561f1a3f5c4eb17711f1e5d787c7018a2e8c27692f28f8f2ebc87280c520164bcc41f84eb0fae2ee471f8b308f57052c6f4850117621eac2528ba88f5713ac47b816d11522ecc3d78eed055e0a7c5b5466f970a042c0a584a50ca70cd44948b7c82af439421087b08217002c57c800b029619bc2b18afd094a042c4f8816d02ad17fe5768af3053e10b4a1d415795fe17fc326946d15d9042e08584a50a2e028c31790410b820904355815715ee2f6427582af1086211c3d38877064a30e45ef90d1181d042e57e84a5021627c40b686530bff3bb4580410b89f2042c77686528217145c2ff85fd02162c02329c653108e21dc29086a788422bd2329c7d717d20aba2b1c00b15dd14c628f90df11520b7c3d78a7d29aa29d21d8cbdd14ba108452c414b966e032603d800b01920ec40a5452f82861302293cc2d1855052e57484ad0fde2d340e78b4516720c0c0a543b1819201ec005814315d23e9451b8b390a5e2d020e7cfd71685032603d800b039e032215bc2f521b9073e6ca892f15d20adc2d78d95125e399c0e742b78a02399c6ca8cbb19621f0444e900b0d4e3e9425693fc819301ec25b800b00f6032457442b3968a2d348e78b388193032459d41cf9692194c5a640c9895a14c45a240918622197c3b5407b801601ec5748091296a073c0648b4a839f52d40d78141168a149c5a5409182862d2c3588091168a2d2451b8b4d087225ba048c4a50e4e02440e78a2719d5073e25280c98e4e2d34181930507fe1b4c47f8b38812314444c181cf028618cc0028b49167e2c7c21686090e8d01ee15b800b05662ba428b87ab0fd6338403d84ed09d6204466881f119bd01ee4e282f50a02048c333851d25e6081c44f8053021e04544358883195606bc50b8ced19be1d041ff925708b61b9c372887d00f617b41fe864b1182231c1d88797115a1f1c1a180c908f210bc048856307911fae28b87eb102224bc0f8872690230bac0fd894f19951fae3d582f50fd62d140b18b4c8fd706bc0fd852716891eae28b8cbd196e1eac44e8e7d140213b465a8cb10f6707ec0f847aba01640146069469194a06bc65f4337929e07c2159c2b700162ba45a58141094a140459d87270a3a227444f886b066e1eac3d98b4d0c4a12941758b4316720acc9178215167e021c5a084ab1c4e2cf23d9c2f5094a1c9c280851d11521ebc97d8b1e8f574c145a643378e4e001419b472789d62d0a19bc5010f56147215bc00b056e2ba4337850116761ecc49783370e4e2d1408a8b4b125e147445487af12162ce493a8b048f671c9c5a28b4b0c5e028c1208e3f16862c1463e8a008e4f2d143d98b45142e14c6393853116851ece393883f2016303459c466f801642ea293cb4313ba2ce21e6c3cd0a4d0ade0058ae916920adc33784a51996002c280851d113a1dee8028ad9169919be28b82b7094a17045a4877b1696140433787ab91521ebc393477b866a1a9e4558cbe856f2d2c2528eed0d4e1404665851d11521ebc44f889d104e14440918b3b12161c9c59c8b4128f20a7c59f8b05056e0ac41d39271106a061c83d8459257a392a353cb490d4e2d045a584210a4222a43d78b3b12161c9c31780a304822c12353ceed000a1a9c6598cdb194e34bc54446a78842148444e88a920161ebc3539337150a149c53946a78d4e32923b4d23128d11d8e16f84eb228d1c9e2938b1e8d4f149c63d407585d64802005c075001604f459d45b1a4fe1c9a205c4f91a7d01d603a800b075b04f45a842518d4e09420d8c12512e236ea0cdcf2b1f1a12347d14075827601d2040c05f22c636e203ac13d00ea002c3b1819b147a02041d6812d09f64d9c2fe87cb170a2df405f86430ed2233c3384081875a04b420584fb05d202040d885b115622ab455784210c864a6c45188cb207e29940b5910f03ad16c627d8b8516fe2df44d48b65017e21cc321929b0dc61da45bd889d0f66207446d9041044a1aac13b93ce8817107c5c3419b8ec6343c03ac13d0ec6002c03a82eb010228f45be80bf0fd50206092824513623d8c1e0819f01024c740cd80d680eb002c03a876283f71dd48774075875a07ec03a8a3c83f73e940fd877b0362173c6fc84bd00be1b1c90f826f105e1eaa1d6c005027a050400488110d850d9e210864309fa23dc44e88a3102e41dc465839d081a1d1c112903f0ce6102c02d85b10b660d9c1d6886110b60be445e8f650c1d204605987eb970a2df45928b650c86108427e82f91eca1da440e47d9970a2df437ec4210df91f0e51685f914411ece21180bf24091eae0de8f8518c11ea60ef84fd017e108c8a1881f103a) (ReplayFast.packedGroup 6 0x188c17592530d7a14142f08a09156e145c09e81f100ea015c25f8135088a066a02bc4a5010a39dc25581ad00ae2afa0d6c13d010a12ac115810112fa02b42529427008e05ec01481ad1cee0c4c875852111521ebc13c824904ce17841b482d5081e28f41578531053a0bdc5bb43d58ab23e3a16ac52111521ebc16a835e86d317942ce89b486bf3e9c7878e8f055e3edc23b806b1a610b56349868f0ab241d213cc2eb11cd08ae3068134835b145c4ea408585d600a492983130a2613e431185050d7a17845048077010a1a3c2cc859d0b3608c424e82d309c247f41f6419b8d1e16741b4408580520bac92986bd00ea04f42088689010a3bbc0de81358a42041e45487af0199021601480750d12111420882eb24a61af428285e1141201dc2c086ab0c4613e4080897d062643ac05984a50a261214333813d024a148444e9077010a2354115849d05b2099c083808700864be47c28a3e820f1164290889f1106227480283b923720cf40cd852111521ebc0668135020e1b220cdc34d08f22b5c56a92971541041e29088a30f9a03b497c806b0f7e216c45e8533269a07f423340cd96122c2c5818b1d05fa4bea042c1bd0b560d7c24b83a509222c42014c13d0a2e1e44014812d019a041c387851714a6114c7f8808520fe23a2083c2eb09f21d3c35e850521a6186403b81990a2e041c04288c100c102163878ff11ed63eec13c8084820f1af4282861900ee230422a40cd827a145c3c880cd027a00a428b879121de0bac189812509f2434c3a786bd033623fc08380cf01a204dc11783d907aa06b416c899504ce011a0d6c22b0359041e09e8106833704f428b879105d613e43a786bd21a600a409684fb0e1e43bc092819b026e08bc1d283d11f7639147208f371fe209ec245887d09d62db2117c2eb05aa139c2379346833704f401481078e1e04b4189822f0a2e1e440cd4029827a145c3c8812b04a61214289810113ee00a4255845500c23c7479b8eaf01f6013408c87d50fb903365298dc4810b1d545bb4027862a443417480a3004e0b5c331402785d2079c05180851032085408380cd004d0cde1758fe5066d257e5348b0292bb473c5c441ed977a473c5b640cb98ca228a04dc949161502160f680cb076a026c04240cd819a0f8a4adc4fb1c6d254e275862c92974c145e648b99892304c9828c468a0b14ec29e85048d933dc474081c71f1504c617590ef26ce04c4a22908d13cd170e8d0873689671b241a99333096611542e146c78d8e22e249ec773077d22e645c87e7016124e684e9192921b3fd47ef848d1e7108367cd820d1d1123fe883895b14d922e636386b90e5622e247dd33526591a06189812505a60a2446d42358d0e1a0449e81ef046923b6175862324a613e436686bd0bc2282434785c9127923a679b848d1fb508be83f822f0465239e189812505b208ac4da48e59402238e316852091b70b4c12487e70461233e531866b14e12326189812522ea0a3413648c1833217340ec460d8a2e183446048c7837a02ac46a882f074523068a28a6691731f9c6dc48ab845a442c6f048a581a2033c189812503b607641158171132916861719380845f08bc828904f0b4225e240cc1e705d2206224cc34f09310b465e7843905a1225e27d8439246245f23e1c6510bc919063bc90ee811b0c2c17184f90ef2023495f87c30c222702297c0a31b0901be297814100de052c00581431fca291c7ad8af91e062e7a297c06f0a5e002c0a5814115f22f04596926b1755148e2fe86fc828301bc2918641028605023e3cb23260a2cca0a0c00b02961f1c256814109da2c0457f945d260a1b4c47f8aec8c83052c29184ed0c823c0c199806f0286290a320c06f0a46052c0058143000a225c5738b0115fa0c043204897800a1de444ac3b9015a145c61b84531dc22f9c5184875974e2e949828b688a47148c0a5887500de4c2c7f2846c8a4701bc0a1852290df2f3c4878bae8a4721d40a5852310de129473b486f90de2b1c4948ac290df35ac705452380de21d4005814b10de1294439852291130bfc280813313321fb427588ef177a4aec5dc452385fe2fcc4cc80c5007a148c7ac487580de052c0058874910f478c03b487595e63f9443a84a50f06042a43acaf3160221be2888982905b13fc20d8588821705b457e406f80de052c005810b15f213b41998baa821701bc0858b9e80df12b403747c789da0ccc7818a428ac72c0448e8af488db2e6c4878ba680df11b42b1814b00de1f1c41691ed09da0ccc280851d11521ebc588890b176120b6276886e8f8f11b40a5810b0f8d207e80590e517351f1e2528e7705fe26640628b9a8ac71294085814b08da34e4416446d8016052c037810b0ac6050425289f105e62f9428e889d115240143d7881f23da2c0492b91dd17fe242c5ef410b80de0a2c236810b00de052c43a8517025a112c3e382eb129e0bfc4398887014603e40598998910f21cc437487588da2e021f3c3e70d2520ae21a8e0a88db12b4415810b00de052c28b814103e211b4439c4eb177a243c5d4446d82822fcc97980b308da112c43780a301f121be280851d11521ebc3eb92f310c30314594446d800a11b241bc2df228d20ae085814b106e0bfc28b81f110c213ac41548619a82243c6a64837828201ba416c2ff105726640628b7c9043)) (q (ReplayFast.packedGroup 6 0x7c69b18b7f066a07c45c38c71035e2e044ee8b64812b19543ba809528e506fe17587850d8a1d3c26a874d0e7e387c3f04007800e06fc3b18bb9177a42b45d441bf800e06fc5de8b7f1772050c52281ef81b62ea20dfc00709d606fc0f78b85179e050c1818a4b01562eba0f7c4eb03de050c5c482038fe62df20f7c5010012145c0f784390a3e228c4658149036b1b1417581b50f12102c2fe94450cea09b42d6824504921cfc256871483df293c3f98a42837f13ac003850103e2050c1838013037e2f3c47b81ef113906fe0df80130872148444e820303df4014805933d139207bc0cc828d1c41080e21c8521113a402c009933916ee4cdc5d941f197122e1c18183ff260a1b4c8e48b64837f13ac5278013149a29a4a0940078a02079400382f50ec62ee45dd92fb108e21dc3e08b9d050a0a54086cbb501c22db2003c1bd16fe002428b800701be06f40a4400789d60794280851d1146232c0df8143170a2e1c0038b8113ba2d9414a8a6916f631645854007828624ec28084eb0a3a227c435821b1dda0a145b28b7b05f62664103810d000e12ac5bc40078c120f142f183a7000d079618a87730d8a31fc49e8e1d09a61dbc9ff87e6837f28f40dec7790b41066e27f82f70f5506063f28b2882f71f945d741718872363209bcb23266e2ca209ac4fd15e904c6290851d08721faa094c0ab05f62db2022c04503c9041e27d8c0d022a1fa450a906d0ac25072070c2fb022a139426182068157108c05e89de80af045450a40298b1e0d32009c0090a2e0524183801326ce1b3c34b826f1c4209242bc92b127ea0d72009c5170012052408380131bf60eec8808009060e0bac119823105a64fd49a340138026041c094851700ad004e08380130a2e00240a481290d6212ac18382eb0656231c3e480ab08a62394282889d1142060480590050f4e00349fa8041005223ec35580e10262434451d413194ba51a457040e1826216d407041318fd622e4a3494148253004c004812928ae2c4c47b889d200a2c6c5849297163904a628b80090d62052202bc45500c2015a009c0090a2e0914944830d214a004c8e4412182523002083c0090a2e429444681018a2e00240a44013a27a068c93791ab25921a74239897e801304ec0048013020209bc2a88a11102a24f432b909282031ae436340cd8b721c82004c01305d60024066826904de092436687e70d0236e2066c01305d6041c004819f0a2e04040664107848a383a080c2eb01a2033c0b885c3133e12fc46088c8819b04f40098009025a490c175819f01a2033c28a83131156040435586cf0d9a1af447293270fce22840de8db90f4e1b4c0668b1a82030c4c0928e2104da26540bd88da819b1c94042cb09053e2c2a004d24305d6067c1898009050a12942558085015a3fcca138047019a05ec45585e711b6232438186590b55033625284ab010a509ca054085820225f203ac66b147500a65e8866b16e9004e1758013048a44f40d188c8802700a4009851700ea02b404283130f0a176478084bd09a611441f38138810b1b14139937d048e27dc269904d288a4234362827326fa487c16982470c62389439b85f3132d01d601486c505d6494c03a84bd00c101d601484b705d600a43628db50c32141427c9253049e004c1398517097a11549348521113e20342fe827306261cf439c826f05a60924123815b00ee1cdc4fb819909ba08e41f486330242021c3a389870406323a009c029096e04f4256812d00ea39dc00980850dda01fc17b84bd07fe1ba43dc4085896e39dc09684fb0a2e147c44e9005119e1b140428785077e4df4309861f049201dc2e28d9f037d021622984bd136a09bc861805787aa3dca009c075157601d401486c50e2e145c02b8dbd0f0a3c041df937d097a184c854861f0492114403b8fcd0b8a367c7f48f6b00263aba02bc52100ea02b401486c5027a145c229813111521ebc25e9427023e1cf402b4075827a00a436284ad025a0bac18981250a2e093c92984f90a0a4df46da82d30492091c1f18939026e1cdc259826f045e20bc1e884bd0e7a2394030898711521ebc02b834d14ee2b044d58aa880af03341ea835e805304f40148057010a04b438784fb00ea04d473b81f1027a00a402b80850e1e04d403a8e77025a13ec28f8107033504d618993670d9e09cc35f86970c3e170c169835c820f145c0148057010a1c3c03a80ad020e0bac25f8e5b0bb62292083c2eb062611442ed88c1114a1d649e8823480eb0bac03a92530a0a188c47686bd0bc211143448a09139a4c4c55b408585d60c4c28990eb020227dc06882731bce4fac35e82d3114a3bbc0cc822d095624643fd8543093a13842fd4057827a015c0968085020e1bb403f84fb15760d34981813483e314740cd842f10e9041e0428057027a04b4014852111521ebc08381f121de4d9c36786830d0e12d493b89cd07aa261c1578b7883e322a43d7889d200a39dc0f8866b16ca242c4d58c8483e32f444858b88833722748028a3d149e04d63358add1549021609e8057025a00a417583130a2e494c28281f10c461aac35e85e114122adc0428411026a08ac0d6833d097e171c0cd422b84560d3456a8aa1260a2b5a115c423175106b62758a0108b6467a0cdc83107460fac09c85a91bc606e209ac4fb020e23dc58940858052) (q (ReplayFast.packedGroup 6 0x108c1fc86d30db62e1c96c828f16160b1c0ae829500b23c8c95593e302fe36d43c2904f170a114c89842959e8612f42288a1d08a90a2e003813b09d604f413682dd09f6008c003813b09d604f4500889d200a22a43d7827104da527c442845b17662c7496c82af0da60a949ea8bd106c212f45cc426d84da2d42138c57f04f209c4142426d84da2c82142cb890cd62d9213ccb630cd62d3a139c26d04e32b342a08b7684db2d8c11589aa84d319ac7fe8acc84cf0a5c1528b7484932e045a28bc5165a248c5d542359b1e2cfa119cba71766389c5cc422b9472108c5ab41ed85364f3a0f2c64d103506fe21a842714ad045637487548217225c58040cb88722bb419c8b00811b08d494d401b822a006a009c609085a032c28c4007811a042c2748c7f021613ac2748013011a094c003806f09f6002c0648d3f1e021e140df8aef1602104c57e41bf896e2fb2085c25302160794009800700de13ec00582328217023408582e324c5042e0098253011a001c00580c91602042c0df945c83cb004c1298248837f1b4c0df4107921e2df2009c08d04a6001c03784fb0192004c08384e909d63c0463f878503ca07b450b8335177a104c3f541ed811a094c003806f096e07b20f2cb2b166a285c8e78b22820f004c0468253000e032417f806f090a041c6de8615037e1fbc36981ed1b3608ac08a8b64820f0794009808d04a6001c0378107019107ee6b888b31ae5041e17f84fb040e147408a88a90f5e1f5c5c28b6502da3e945c44013828602342058bfd0d8a0bac1298007019201bc9378012811b07ec276808d26ce17f40838253000e002c28b8aff15e612d419b8af115fa10cc2d989ee846b0d3c33a41fb84ce094c083800700de13ec00580c90a3a22a43d7823503f5099e12981070493001c0058ae6846b094c003800b020e023450b806f09f6147444e900517ee19045804107846a094c046810726ce17f450b86cf05d6001c06482ff024601bc24284c703e2091c0ef87d705be10a441f883302b609c2123cb2301c22cca11ac253011a041c50b800701920bfc03784fb0a3a081c45481150f5e08d43eb8b64846b023450b8b22820f050c129808d0c8252d450b8007019201bc083834d2196402c3f6889d11de14843898439179d041e17f848517e6081c3e2811502da2dda046c253000e01bc27d800b0192041c0468783103a2bba119c0c90a3a088e45487af03f71f5c577408d84a6001c037800b020e032457b878315fe2b9c500889d200a205c9528b0102861de4518822315fa07ec17c889515da02345794223828628c47f28af30fa22bd20fdcf6715e9041e12980070192041c0fd84eb066a2cac3eb883f201643945d441fb84a6001c037810701920bfc27d89990a3a031445487af03ca1f5c5be41e584a6001c06482ff10c22662083c143020d04060808173840e04545ba816316ed041e129800700de032408381731cee0d347f2808d017622220b9c253000e032417f899917e6031452141078026040626184eb012e13945b6401385fe081c5f9835880130bfc4cc8207018a045454f4007800e12dc08380070012004c0808ae705be2bfc28b8a17094a2bb457c82f1053e270c3718b01061207ec0b98afd0b6a2b920ded4391cf9040600983190201004e08380090026050c57740138026001c36790ef26ce1a5c71082cd049206f42a18679250d06f600393670bfa079487787c90012041c28b83b1096a11540de8c231842306460b84990a4106f650b864115fe2bd45788b010e1e27346fb4107800e12dc0038a17044608cc0de8107000e050c28b84a50f6620dc2768f5b055603845b442338446041c0038b3321de4d9c50b81fb0cf22c8c1bc8b34820f001c50b822305ea079400384b5020e4bec41f8847110a21dc290822f16e62f042b08bcc845f10cc2108b8c820f2ccc5918b2d053e041a111c007142e07940de814303e32e1c5b280e1170105ce0a186cf21de4d9c34b827304de38843c882cd0492091c0b987e706ba088c66e41e5894a001a0dec0070012145c0de94b5029106f600380090a2e079472481bc83cb06bc29041bd800e129487787c9113a402c60686cf1c421a5c1668a17037a19045b241bda67a2dda0d7c4b500c104365298520800f00240038ae70a02001c0d7810d095a1fbc1458615037e39dc369851d113a402c80287931936303464341b58606058a0d7c00716562cc4275810d03ca315459a410d8a02001c59588f711521ebc599810d166a06f4592890b160606bc59680e114d22c8a0d7ceed29aa2c8a086c007165613ac18183ff0a6a1f1a003c009000e1e0c086800926c62bbc0d78aff0c2a06fc6488b00835f00249b18aef05be06bc0cdc19b160106be9b18aef18e206bc4ad8aed05e2234a086c009000e1e0c0868aef00122bf40cd8b0103ca2bfc0da8af91cfa13ec45487ab0f5e0bc44858aed14d22b920daceed050a17fa086c00700121e0c0048afd028628c421c85211146232c08681e503690436183814300122bfc0de801316024c1499c8aec800f001c0f8810d095a1fbc1458615037e39dc369822b8a021474a52889d178a533c5bb410d800e07c417a82df04562eec0868bbd13862db4122830d14d24704589883f1a19043663881af021908ae003876303e34d8c0f884ad0fde18545c0895d16c9) (ReplayFast.packedGroup 6 0x762136c6230c71099627d834d0a3e22a43d7924300be005427a85150a2e12d422a814d04ca07743828da5281e05549af42659bae08841368aa8829b04941a9847f029a12044fb82651b6909b65498acd153508863fc8731130d045e03681c10276145c1f28775017312d405c40cda97a088205cc3af08aa3e247cb848d1e5101b609e81c1027601b405c80cd15760cf2066c0cd01722c9c59a84ed027a001c5908deb1649033609e8273027602e427d81c1000e0334184811706be09b45bd8b8709da19b436d889d1146517483b87cd16762df43af840713c62c2a136d019055626aa08bc2bd171103365aa8b5113c22d8a05cc0b9056a2cd40038b2103820b5480c90d7166502e609e833d000e02e42118b57019a108c5be901904e62ec2066c33d051602e613981c1056a0cf4003834f06b213ec095835f04ea0d9c49d8b870db6148425a889d11422de48029077110a1e9c440826d0c662df41b084950c8a191c24784cf08c2279405980b925d2045c58587e30d5a03321b3c2f71fd50d7e1ae947505090d7680c826916e90d665c490d705790d3e5b18b5105ee4bec41f900521ae2b745b0433d827a04ec0e08007096e0c22191ca4f149628d45208767146d0c265278a39147a406452642e382c62b4215ac13d027604ac00382b5135209cc171830916be2f3480c8b848613001c191830916424064599432396fa2e1c31f8e38861342b45ab82f9a0322ec2171d06716c60af68408bd0856b293c5258a35148642b451e4273896e0702136cd79170d09961638468845710bc5ed41c183820c24132822b038204ec522800b066e09ca132c22b038209b409d8b2b148a2d0c5d487d7108a1f34679865b1772087c5ce422b83820c240e0826d0276001c1158a4516b22eec1528a2524862ee2115c1c104da04ec522855116562ee41e588151739088654682f30fae519c53e41c1856a04ec09e826d04560884256800716a22e1c3598a3d16762c9436180b3090a13ac18b8b7d001e13f43e8836716f62e140e084f90eea0cc44d180b121ce260497191b51ac60752110c2b5027a001c1158b51164a0b8449d813b147a09b436180b309d62df427e84230646227c450882310d61e9c92182bd170a2e1c97c8d870d66023c04480931e422dec0e081b304ca08845b242658d6608f414d82650e52040c788422b82760ad413686c3016613ac115800b05c612b419b8323165208ac005813b04da0ad436180b305c612b4275833706460be45a090e70eea136219bc2dd11521ebc15794bf054a2d2a17cc4eb04ce0abc420884710ee0c8c5a087d316d623dc11e84cb099a33a2171c00b000e28d451b82f30fae20fc40b91430c661bd46dc87f71d562934369826711ad08ae09d826d09d60ad436182e30456490c6ad89a928761004133422b800e2c845ab822b05be13f486f82f108022d3a171c0071472290c9218d5b1496293419282cd854a50e215ac2b5059a0b5609e8b24859b04f416a800b056a0b34275826d027604b459d84fb1402227c45188830f9a0b8c5c386b32062040c082819f01662e1c49d851716fa196c24f874b16f6022479081c103661e641ba84be85c74f043b98b6501620be431987a916f90b5615a82cd04da04ec09e8b25000e0eb4275812b025a24ec500889d113e228c450888510d6220c3e688cb0f4e490c5c28439057a2e1c3599031035a040c082905d03da067c5be80b301da03ac790808901261e5c3d187dd10ae045c1a48361137107b635981ec857b490c5c2881516f634cc5be42b582760c640968a0111521ebc13682b500160b7456682af297e2ce415293c116950ad609d8319025a280445487af113e116c16684eb04da0b5456682bd164639ac9218b33056a2cc215ecacd02760c6409684fb04da527c97d82af057a0afc1528835074a145409282e317622dd458d83a727522e9496c84f91ca50b8e7358b6b074e20545b442d582760c640968a0111521ebc44f845b09f613ac1368515024a001c59092fb057a0afc1788835169e0e947358b5716c20e9c4858b55160e13e49d48e5325b10b3609d82d50276291c50088a90f5e0b3409d8a47140222a43d7826d000e28e4a4f8acd146628ec0ca84170522293475586d31df909b613682e3061304f45bf42e384da2ef409d8a4516560bdc97d884710ee09ce4bb8ba884db09cc136813b05aa04f45c4875716750b5609e8a3c859b28d43eb8a3684e709b4138800b05ba13ac26b90e884e30bcc17b8b4c84db13ac09d812b000e0c4c09e8271025a43ac26b826d04e60b348338a3d16fa0c8c44e88a1200a1e9c16a86d30e121bec380904b170e2e1435985430e4a1c8415385ad16163a6470b855685ab13ac5be832311461f342118b25016612b45c386b325b207046d88b7a83832df419188a10f4e228c3e68423164a001c585815d054e2f5c075872900d6021c2da8b79038211145c242cd800e04ec275813d04e204b413682dd04e6135c0118a4f17660c8c45487af293e0abc58e82a5123e2f42139c00709d604f4136812b04e62d948338a3d16fa0bf421183fb0dba0a762568b8684e713ac0038273146a2c8c5948dcf159909ce26b84eb04e6211c43b88f6852b293c145c423176509c609e831309d604ec09580070a2e280444e88a9200a1ebc138826d0516419c51e8b2516fa))))) (q (q (q (ReplayFast.packedGroup 6 0x26c02f8b7b170a14043e088a3119612d45c28b7b0c122de425b89a1170d017e0608b8512762c940038b510436095c04d805f12aa2df429088a31142202446587a7096e12945c381f1170252c41f88325161605bc0ae85b5054e111c33981cd0e52072c5bc863b00ca064c1214325862a255a02fc0c112aa030400a805e84af030412b430989c62eba15ecbc524f62eaa15bc4a515f10ad62768ba2817302e40cdc4ed15e502e6003801515d602e40cd429d968a40645a540c18136045c0608b31079a148414e84b517290a7620d8bae8183030414e82b50a42108459442b585ba0ada14ec3cd0a4212d411740c1800e328442388770182148208bc015022e1a9c57e4117802a001c29088a90f5e2bac57381170a822c02139c01515cd099617f80c50836277a12bc01515dd05be59282b516a1033617f8325189a05ba02bc29700ad03062108b568173005457e8af3022e33d204dc0b9013639dc00a8aef0a02147444e900b057a02e404d8b7b1cee005457785010a3a2274802900b019a02545c4825716162df4181925707fe162c280851d113a402c855936b00a61d04451886502462dfc49d8415074e38f420180c10c8a21f45c0845f08ba12b42558343170e0e2c5bc40cd8136005405c8aef16f62c945c28609019a1f6459d40cd8172026c73b850116f62c940668b0b16fe2df45928b7b0c12140428e889f10d60e9c1e28b79095612f49d781f084af2e244e4819504432d941429297053a2e02066c42d0c12147445188cb00262e1c33a84bd0b6e2de205cc09b1cee02e40d78e770a02147445487af05ea001c97d8b208173026c05c8015019a2bdc57982570a422804213822084af2b9c111809515d1033673b81dc812b52e41648094817302e404d8e77035e033205cc09b1cee00540ee82570171026e00a809b04ca0cd413988530a3a22748058aef08962df48728b3b05ab188c3ba86550d2109ce1328335002a2bbc280851d113a402c13982bd967643945be427384ca0cd4003801501362bbc280851d164a2e145a8854512aa09cc255844703e24ebc15ad23b161509ce5a88b7f170e1acc45087a716f216cc3948721054e0a6c3698b0b25b22d92132c09b019a099413982f505aa227445482bd20161ebc59490e5159a519c15a42d585ea140428e852111ee2ea410f841b012e2e3ca3384ab107e2ed480594b121ca2db42d28726857b22a43d78acd28ce1f5c15ac21f16ea16945a5427385ea06bc2758b2b25f6211c43b88e284cb026c066801504ae112c3c18ae715ea13f428e88a90f5e2b343eb862306621dd44d18aed15d21a542b7850e84af005457b8afd022e28046a5822195f212ac5784117802a2b9c45487af159a1f5c1578aed15d20a9420b8afe8143001c575409b802a028404d833525e2147444e900b200a2e2457792b921560fdc5be409b8142045c066817505ea06bc2758bbd1656088441f8acd28ce527c3eb8b6d012e026c6d987268443402c80290ab25720fdc5d441dd802a066a0e0cdb315d9045e050811712aa05d44a981af85ba451a0bac0150f06066a08bc0070142033467e842119ed033600a80b9800e2d64590876315d5028600a80cd0a42227480280b9022e2e2457792b90c66001c29088a10f4e112c5bf8623029a03e43478691014216b439e85d1170e061435987291e86095c785414d964a112c0e1888b1615045e29088a90f5e0b74a04852111521ebc5668015015e2b9c57687d7275e2ba2066c015019a017e290889d200a017a066c0b90a4222a43d7801505ba50243c18ae713562c0205cc00716a2148445487af002a001c6508aea815f527c572406d96ae2d7c9268b6280bf2e245be8b8524f62bba00ac13d0029011e8578a4c802b01b40cf80150a2a070409284f7008e0cc43ba863901620f9430f859f0bee1a8a023c0470016145c09d8015038212d4228800714a63dcc02f87fd09023c347a1405f80da070425285170276005425a84511002294c02380b900be002c25b944d0a420cdc5bc4047838213dc03684a5096e12d40cf80150276490c066804701620cbc2cf8657045a0b1c1b986310782375a023c1c1027601b400a819f096a12dc28a84a5019a490c52980cf015a13dc28b8451024a001c46f80470ffa11fc2408f4309ce0edc29e93570be61cc43a982c7243a44c463a80af1895011e0e084a5096e237c036819f01a2020400a813b14a602b428b84b508a2001c29088a90f5e045c92a8737008e06bc0a681750ae6261c8988b791ac2242c634414d800e05320d7c0070af205361108b79055e2d4c1528b96822f375c1108fe116f103369218a530a2e11441f28db90cb2195c1168a2f02aa26d42f391051635005609e81c1094a033403681c104da26a40e0806d0276001c28b8015001609b40cf84b5001e11547b9913f1f323c2c12b825b137a1d147ca401580da045c02f81c104da00541dc8515027611c40928517096a11540a681af03ba1c146d283eb1dc6055427083d6835f001c6eb8221198e3cb47878e8f1f4e03ec018832c822f0704036826d027606bc09d88010a2e070409d806d04da02e2066c06d0276070413681af038201b4136801502760d3440084fb000e045c0cf80b30a3e227445188a9102e232c3d78265001603345568a8515662ac43218225207e19cc0c38a650b5a) (ReplayFast.packedGroup 6 0x162c80590ab016e1d04170889f02460c0ca49936b0fca121431a8bb109d6146444f888302de0ce436a85b3023a02343ee86071159077621a84eb0a3222843d388a311962f445e78b4d0d6616cc39486730e420a9c14d86330da62c744e78b76839b10d42808519113a40145b1830300d9072e575843509d62bfc5808afd09fe05b406585b30a322ba444e88a1200a1e9c4e5826b054e2b920e2c05f000613ac0e08015000e145c0ac81c506161de44c4851109f21db422b8903015a1b4c77080471462140428c88a10f4e28e435987210b66292a0e2c4eb289628c428e88a10f4e28e45278a4d14964c140b685b3147628dc13592d1054e28ca0c2cb3d2846382a004c66f1679000e00181c1095a017c173888d0f1e13ac18c801521c21ac4a27851d113a401408f800917e60aca08fd0671aae2be2004ca47001228da085c14b14722bac7818b54803733e45b4400380be1e24173801b09d6070400a84ad25fa1ac4195944f060e072c0e280030216076a001c05f0a2e0b9c3c4832b060e1ac400387fd006a174c2e581850006010422b811f064500d601a81d8838b513c28e889d200a001c9f181c50e76083458a88cf15ca2fcc58241cb973228fc5ca8af125ea2cf20e2c5170e9e071427c8902838b1d3c9f084f908ad042e3c485170b961cec001845712064f8201ad4190069006e02f878905ce13ac0e08015000e12b497e86b106560c1c0a5801b14aa30240858c048383050c02f401b96c62d645ad801b169d056e21785211146232c44f886b0126182462c83c925f2359c30289a102b505d619f92a282df1acc22f810308f9056e05b884e829f10bc049851d11461f3444f880d0c12004c10280ef01d64dd40a780b70f31056628b84be829b1b4c96741358d660a6c0e2412f8d663af204dc4ff0135035606a8924822f13ec50540f594a64202078ca011ac9030e1538f90818317b4325880b118902e61538262815f0574153911481370bdc49a405f80be005485d405f802a026c577805f016602bc5bd80b901822df427684150666277c59d82fb0b4a2d92060c09b1712005404d8aef060602bc5bd84ed00be02cc5be841513bd02e602f809b002a2bbc05780b916f62e1421684ed0a02048c0598b7d074e1f044ef812f113a0afc17d907710722d944a68165091218cc3fb8b8081732e145bd80b317120c0c7068b7c815f026c003805f017203045c4844b063e087c05740c1802a026c577805f016642ac3f688ef017214045be91dd1676030431b814c818342ac805889d0a0212d447b8b7e8173026c02f8b25002a2bbc5c280b9171202cc003895516fa49ac59d84f90182030c0ca931501e203d40e8815b0ffa15cc4de83e90676184426e90c6818715145b281f105f6129419a89de818303d40b740b9816640245be40af8896188c3ba8331129e268c162930101e2056204dc0c1013600545738af3017202bc1118af3000e2bac57a84e3115216943d78c94815f026c00a8007056e005404d80b915e60cdc00a800715d62bd427188a90f5e02bc56681c08173005405c809b802a42ec04d80c18a02017c05982f50266402c41f80071ef2328204dc015022e04d4225801515ce026c0608ae90fae211c43b88f7063e2bda060c44b05a9026e00a8ae71602026c12b8ae8813703040ba405f802a145c02f8148812b1fcc53c405f83ba030c0e6805f01362df407e8b7b09da0ccc04a8b3a81fb112c18f40c383ba072c00a81cd25e2026c5bd8b8916fa0c0c3a084ed024611c42718415074e22744ef83fb1072402c80280c30d364dac24580fd1702118c25187dd170e4a5c08e41cb802a07340e58aef10222cea0e5c1dd0136017c00a81cd25e22e240e584b5029b2e1c0038b510f360534290889d200a18a4192d29716c9077600a8aef039b0d3c19281dd039a017c04d835309da14040038359066606bc5ab435989da001c11a851f11521ebc2ba86a886a72c9c59f87d7103e20fa1a7c1dd039a00545738af304472ba41118c6c867b13b419984e312562d2a19bcaf30ac62ba2192c1dd002a073404d84b7000e135c15b8325065a0b7419784ed04910cbe2368b3e865b052c4878b5685f313b419941dd80be02540ee84b501350ade5758af316022bd457f846b10bd077604d81cd03ba12dc17c832d09da0aac5c58b9b056e2e9a196c1af05f30bd4280800716422d545b18b5316c20b7c27694a524ae064c49a82a90da618cc8248b0683bb00540cd81dc839b017c04d844b063e0732124c2f50a02147449a889d054a402c5d890e51695073617c81cd00be092404d429d853a052a124c501000e0cb425b8325065e052c5a5901909420922196c501000e435c192832f065a2cf2197c0070a020c944878bb116ae40642528248865b052c5a082b716950c965a68b6317662f44062897485f3073400a8ae715d22c0412bc92315e9073604d84b50136017c060844b0396073412b84a51721095e0608257094a2f145d58bc3056f106c3fa4257800e2c845ab841b11e507360038485139a07345cc8b5320322e5a0e6c007039a37c4101c2f9176507365b18b5716c2106c4b741cb896e026a0c9c50116c62d5c5a7841b0b26147a060c0151602001c575863715fe406415b405f81822e140608b2500be095c0608b3b24d62df2032c4ed0405017e0608b2504ae)) (q (ReplayFast.packedGroup 6 0x6644e4402980be000c003802916a62c345ca8fd705ce13dc2f38b9725324b02014c1c1006a140402f8003002a001c05c80690bce032c022811d005228cc58c866f0a3a10e417384f70b662c1444e88a3119619d42fe87530ea21aac3bc8cef014104760ae85b9054e3d42022cbcd008a2c6a065c5170ffa4aac0be914902fe3c8c006853b26c212941b8890308ae261a05cc1c1006a001c5af8a39160e10cc0358d87017a2d5a050cb1d12b22c2204ac633072d01162db9056806b000c25a801515e2025402f80450382000c00a82e70f1a3f9427b832b015a500c0df874f257e3b84240868500690256003801515d60704022805f002a001c173878d1fca4f8c05694031d8a05745724069896e000a022c003096a005457e805f05ce000c27b80450ef21d442fe85370d96070400a83b11caa35747eb938115d21bf424087f9184d011602f801500062bc457e804508663f5c57f8521113a40145f28b01252e22cc57689cb15d1011602f8003002a001c7eb82e709ee179c94c8aeb15fe4b04572403fa016048c18190ab008a20ca001c03f00062caa01fc06900be070401f800300a613ac51a8bf3163d01a604a803f0a0213ac00181c100d22cc428e88a10f4e2ccc3598cd5146a2c0c33780a1163e4b443e340a180be0b9c2758b35146a1de43379381163d01a60018068812b00fc001805f0286025451a805f046e13ac5988b2d0cde280458f889d082e402c09b409580be050c001803f012a2cd42758180812b13ac048ca7f012a29ea034c007164100fe001827280270a9c9fd40098a021da2001c0130006017c00a8af7001200fc7f28e7700d208ac7058ba91686153409440699fca39dc3c682e717762ef45ce8303085e0fec36e90e116d900fe00380030012017c00982e7007e1de45dc843900d213a473b85370ea24c042fe8a5f13f61d1a034c05f0ef20b9c00a800315ee002433793811685004e001805f002a0b9c00480131fca16fc57b8e77173a3c0c0e740138012017c001801515ee01a411b801280d3005402f800300122bdc01f850117722ed421c80692016227428f8bfd0a8a2ea493581ce80d327f460681cf082e2db201fc0030012005457b8013977a07bc5dc40098006070452240038012000c0e08013007e017c7f280ad0f1a13ac00a8bf300a62cfc537842f1dc23fdc3ac405385ce223201fc0130382002402f8fe505ce13ac5208a430666223451b40138382000c004801300be3f94056878d06ea13ac00a80b9280237246e5803f0d6612ac579891315f213ec22d81ad1d7e3b747608e5910fa0d1408182a7009a0eac3cc403f802a006e25e8afe8027017c17384eb002a001c0508a3917e622340a540098012017c17384eb002a004c57e8bf3169205ec0348bce8027001c00a805f000600fc004801306ea13ac21c801b0a0219bc28f889d113e228443b880d1046220c3d380cb0d6605bc66a8053023a3eb404884ab168902463bc84390a0213ac28f889f110605bc33782e105ce04d48188b39020a053c59f84f921a614dc30c86112602024208ec14d1699014e802900b024610e417087410606506c7ac833926d642aca3481510daa1b6431a8053016a04743ee8797115a023c0b0414d80be048c17082e7163a4e040668b7705f60a6c11e929f1c024ad40fb82c2819b4c540a692d88197002400d84eb0cde017c01f8b4b1f5a0024275801b007e2f443f28bb08037002421c8007002a017c01f801305c20b9c2758aff00362ba40ef80cb0ef2148444f880d040a2bcc57a852321a5032e2a78b0080370b9c03484eb08721acc58084ff2536032c44e88a1200a1e9c66a89cb15c9004e5af84eb15d62d84009866f0295004e1738013160e4e043bc8b63260a4b445a740138872140428f88a10f4e228c465889d05ce004c9238b550bfa434c6da87790d562d8c11490d1169d00260e08a4b038202e402f82e709d6006c3bc93810011006e280801b11ed02e60e08015146100fe25e8002803722748028a4f24f6290a004ca37019a290a001c00309d6070402f8015003628fc0048fe505ce2bc444681848013001c00a8b53147e017c17384eb172e2bc45ca86b30a02002421c8519113e220c0b7803f173201a63bc9380807f10e42808519113e208c44e900520160024183894305c242ac3c992b9067202d405b858b0daa18d45b38e4f23824b4411d80b91619006e02f82e7000613ac0e080150a2e006c3c68fe5015a02340e28435039a20ac0ee803f08a23b8425f8093189e2cfa01fc43509d6140428c889f1106227480588a30246000c02f800703960b840ac848502ea1d0418190ab26d6524c05a80b702de0ce408e87dd0f2e057c082834100d200fa0eec0ad008e38645d2417597a22e9c359809302e90736a008e1915e5072e5b18b61260a43845a741c580be3f943c68517068e290421384511f9902367f2878d0af60d52033c15d054e3d5a00dc0030382017c0038517038a10d40338779097e51844c484f908ae02b477080470126006c5aa829b1f75019e27584350006017c00a80070396048c280882b0a32227444f88a32016220c0e682e102b212140ee8741060642ac9b59493016a02dc0468bcd169205bc19c811d16e61f7496887971632057c0828067068200fe047803e811b10d427585010a32227480292b90f26) (q (ReplayFast.packedGroup 6 0x2e6419f8f8680cb2cec5a682710a91015e26b8e77167e2e9c2c48b9a809f04ec575832d16c500060a18000804f1b8c2d884e28003009c000825300ae04ec577800300ca013c59d407b8d561acc3a984f716fd013e5c28b7d12aa24a432184c5009d0196176850103ce084418a80c7122a07c44828b7d12aa2d945bd8caf074e138c17d84ed113a277c83b8538804f015c09d8aef170a2e2401381071675009e0018b8903ce24540328b7a8003015c09d8aef170a01ec0138b7b16a2000c000814b12a22df2013cb510006009c0a58e3f0ca501ee02b8b5100ae2e2409d8aef0a022e1400185170b822dec10587c11676227408990050441015e02b813b15fa01ec001851705da027c27687eb1746028c820862f03f2410c10c80ff1691027e001809f023a2d2407f8135174503fe17a81f90ee62ebc5e683d321c9027e5e7809f10de2d2204fc2dd03ce24545d18309113a164c84c8b7280af01ec04f81af09da0b74001805701fe049c094892e824f06bc2758127045e12d43164127800607e43b9805705ea049c6f490811761049e2498b4a81ff13ac27685010a2e03fc82081f9043221cc5a14057800613b428082dd03ce245473b8127174e031c5b48057094a3d6a093c00303ce245427685011736079c48a82dd201218fc0598167131e0a5c5b4411d85ea140416e81e70422031c48a826703ca0f8207fcb3f127e2e9a04fc09f09da03fc08e807b000607e409d877315ea2bfc2109080823b027c27680ff0006145c82081f9027608643c1409f80f6027c16e813b15d2168c57a40ff82762bca04fc00303ce04ec04f89150335027e001813b03ce2454579809f1602031c57a892d15d901ee08e80ff05ea2d7c001807b1746049c0a5813585f22eba093c4ed000600040898bcf16e6473c5e084ad129501ee17480a30c5e365471f904300f61fac4d28bae823b03fc0938135029625445ab80ff0a02049c3e088a90f5e04d40a584ed0416254444e900b0006047409d8067181a04dc3cf8bb116d6242c2f78b10826f16bc551413581fe0bd428081270f8222748059077200a13b421693f90166000c17681e7131e04d45a78c0d16b604dc5b0929716c60c5493e8caf120a2d5c31987a5074e101209bc003200a08440364135800613b421693f90166263c28087c111521ebc17a8517000204dc3c890ef020214043e088a90f5e227480284ed00060af426d8134826f000c00093f90166263c3308135826a1fcc588844f16d504d658e844f16ed049e001811d16aa049c0a581299bd22e6a093c0030002044c5d38b69239e2e7c2528e77095a21d208ec2ed0a02028c3179043029637a45ab8d951c7e09045d88ba9162231f447b40ff82762bf457580ff00be019c27d8003023a2bcc10587c1160222a42d787af15fe242c1578ae5053e49d4576411d8146365471f862f15fe2bdc12088f715ea2b9445184210c864e4a07fc00303ce2454000819b1602027e48b8af480030c5404f910d02f2338c2fe862b08ea0004813404f8a16013a065c44b0d3d03263ba8152817307a40e1409f813e2062055c485028101ee129807a8143049c5284091824a3732037c785113101a60a58ca2802707cc009406784a601ba030c0ff04a1017e12980c8808f00ac7c9403385da44aa00ac2d30511000e00184f700be004c0348989165a000c25a81c100be0b9c00184f700d21de43a885370d760c2c023851708a200542a186510ed616643494015808e145c0e0845100be000c05682e709ee01a43bc87511caa137c29b86cb0616262400a85011fae004c03380610c62511473e8ee10be217d41b5889d09023c747578fed0ed60b647ed90771f761fe4019828910b216346458c8d191e3dac1ce88ae80d3005402f82e70026011c0e08b3501221e340348a79121e4e0453940698606019c0344091966a0c0c033809100d302ac594406789da2c9a00ac01500262b9a023c0131652004c02f8003038228d47f28b311fae005457384f501b62cd44c48779165a091c1f88157163d00d65d38f05169900a65a580091689004e00184b50052070402f8013147e1e347f280ad1716024c76b40138052004c02f81c10006145c173878d1fca13dc3a792bf0d76150c2e481d913a234d2009c0690052070402f80071fca019c21a8013160e2d5403580931acd004e0338435000613dc02f82e70f1a1d3c3558fe5000e4f8c01a80470a42014c44e88a120161e9c4fe80131609011e0568b1b008e3812033c05f0f1a001c17393e3147229340338a32808b12dc5e6402980be00a40e080350006001c0228b53172a28fc1708fd7172e02843588b9881434bd459e830725a209f45b3404580be00a40e08035000600540348045014202e452584350a422274805900513fa2d243588bcf252e4b445b940b989ee10cc2d985211146232c05c877920be4afa05cc4330a4222748028501017249ec45992970ef64b445b540b98866148445087a71146232c44e900b0b6613dc1738471149e056c4fe89450cea2e9c5a686330bfa0c1c504875302aa1aac0cc87210e5208c4369829b234e2dda050cbcd01421ac45e840a1949a036c5d8404580be00a40e08035000611c40038b5f14722d8421982e709ee16cc0ad852116aa2274451900b200a232c4fe89450cea052c31985fd14121d4c358815516c6) (ReplayFast.packedGroup 6 0x400d804f83ce3144a5c401b8012000c000801b09d2119200dc00300120004037801b00ae013c5d88265172d013e00d80570012000c000804f00ca02648f68b5704ca2d4a04cc2ed0c4a1dd43a686950d2215bc3e1406585ea14045fc405782960b74124404f85ea1404004813b00060004208844b01ee147c9fc8107018e22a404c87af28ce052c0628b5704821a144d7401b801204ec000800315fe2bc457a8ae90dfe0bcc45487af28ce242c5758ae502d603fc45a8af28013050c00d800900ae2e1a00dc0090276000c000804f0036047408084ed065e14bc43987268037013c004801b097a2f4200dc001009e1134001801b013e02e405180ab00c902e602784bd0006027c00d82f7009e00245d88ba5082a138c1fd889d213204542558e46815703e41c985db1ca249b48da91b6813f006c0278009013e052c48784bd1761027e00d8001009e11340018253013e0cbc45a80a3017203e42ed80b3236e42ac31991b2813f006c0278009097a0cf45d8401b809e002409d801a809f002404f804f0156000400180dd0136028c06586f30251037602780090006000406e810183ce245437882aa81bb0b7412982f7009e02ac27684d702760004001832f0c4e22d4051844b019642d405c80f9076a02cc06e8c0b10da46bc369829104cd013e004804f013f015c5e8404f815600040018127013e013c0f3810100ca48bc3138e110c2e0b6c0c98b5282030024080805717490406093809f00ae013c004813b00062e5c0898bc309b62d82027c067009d027e09380ab09ae000c000809f01960404094c009029612dc4878bb0813f02ac26b800302020cbc09d810700ae027a093c2dd228e02aa080d1cf0e820bd409194a51332081c28e92570916227443e909907fa2daa055c0090276015c57f409b89da27b473b4009828604ec001800916fa2e24577890f1676079c04d889d09c624545bd409ba00a426419240098e2e04ec00080030012026c08084ed023a04dc055411d824e066a080c09b0002002438b813b000604cc17a80ab023a2d8ca1a8c53020212ac5e2411d8006000409d8009013604cc05581e705ea1c5c0b1811d05d230cc917814d09562eac20a8c531c8e0fea08ec2f50e2e2d5c09b8c53082a21445a740ab85ea026c09d8129023a02ac027413396020bdc0b184ab15f1026e0008009089a135c38b813b0006094c16e82a5013613b409982f5181602cc07c80a3174e0cbc80c814082670adc093c52f0f05026e15282dd09ae04ec04d82f51269026e04d8b0080131c5c09d80030002049c0998135001213b409b40098006000409d8127026604d438b8009026f079c48a8021029a05ac5aa40098006000409d8127026604d438b83b9001204dc5cc8b6309b6044a09bc3b90006000409d8127026604d438b8583260a227484c8b67169e47b408940098772000c000813b024e0bd40998135026e1c5c5c88bab178a106c0048112826f1c5c001817302c61ccc5b1413583ce0bd4a33884710ee04dc09a84ed028224545d3414185ea519c41f81e71a0e4cf484c882116d104d617a82a505ba04d209bc7170406148480c841b173104ce00180010276049c17a84d70252402c08e8133090a02cc033804f054a04dc276832f0146112c07c413785ba0bd409ac4d7126904a617a8001000620fc44e9467009e052c033890b1cfa13b44a4861b08d9047638b900b200a04746b78aa2824f000c5788af51602106c29087f5113a40148ee929702822ba207fc4ed0006000457a86ff113e21ac07f91ed15d503fe12982ed0c4a1dd43a8874d09a613dc57b823f010e389a04cc4ed0002000c0a180ff16fa2c2c37f85b911421e9c09d812703ce02645a882a704d604dc5bf412795de13b45be86ff11421e9c44e90770b722cec062894d06c2019c5c08b51054e09ac5bf8625059503fe0008003027603fc0f380990eea00ca07fc42709da049c28082f50a3222a43d794670296242c07f412789da2b9457a8c7d0dfd0026001861706722bb40048b6f0fea136c5a7409f824e027c0944127884e13b426b8127026a2ec457a800900ce1fd4027414d83ce314c09b8e7710e9044e27680030226079c000814d17661bfc44f886b0de604dc04382331779053621384ed09ae000c0a78bb115ea0ce428c814d16d5053e21384ed0006079c26b80010de6314c09b80870a32227c4358e2717760ce45b6414da13222720a0caed0e662baa09bc62504fd044e0838113167e2e9c5cd8af30602106c4168649018a0872089c107022604a404f81431711027e2768143013d04d62768c148253050c59d4113820e109c2768127026a04a4089882d009e0cdc5d8800900cd04d65d98265160104a60838001000604a4a1a804e8253109c6f7412782962d2c3fa8b4c823b2d2c5a6924b1689044e21384ed09ae146445088a90f4e1ebc089811d163a2c441568b12823b0b74940411396962c145a182a50d81041e59e8b8d15e20be45c540ff9622099457240c7967e2e6c1328af2813f20b45be40658c4e22d405c80a32389015e000814300060bb4312803b21b61e142f48e7700ae3ba48d785d90822422c5e9868d16f21d945cc405789ae000c31282ed0f0a1d3435b90db10764fbc01d8e771cce1bc401981eb00ee171434a868d082218cc02b8065013e0c042a4409f977a)))) (q (q (ReplayFast.packedGroup 6 0x6e51b8027007a017400d80a900c605b40634063802a293a02ec501002a01745658a951e362b1a02ec50109da017410581af152d017600a8a99090639d201ec01515c62b7c1058ac8804f04045238015004e2a3c293896e804f0d3417f8101148e00540b1803d1331006e00a8ab515622aac1058a84802b005400d8027000e0ba40008005022a05a40054027802a006c01392430015009e0008003002a006c3ba806f08ca07e400484e90215005600a807f0102001c18a910d0116032400084c103ce0ba4013812501ae377404280b911521ebc5b98b85089e2c62013c081000e005403f8315221a022c06480010982018c5b9802700ba0432042c2b51cf9009e45487af113a402c6068c21089e2f8a00ac01500fe02040038315221a022c06480010982079c17485af004e04946ee80b9010a034206bc1e7062a1454886862f10e227da042c8a90f5e0abc042844f053e2c6a042cb7511521ebc4858084804f0204003801500fe0004260802701a1017671f88e4804f001c064800100c616bc18a910d0116130427d81e700ba18bc82085051b4a2adc43886bd0fce009c05981a51a6d018e0f382e9062a05ac81b80b913364d2c0318ddc80bb001c00084c1113a22a480587af00ba3034a15405d91521ebc44e900b000e0004260942b01ae13b402e91db1a2d035e06b890b01fe2a9206bca6328f6316a068ce7d141a0d32013c89d1152402c3d78dab28550056040807f000e079c1748315022a04946ee8ab9221a022c0648001000a16bc05c80270c5e141443887e70e6e00546dc4027800e00042608b7b170e2d945be8b0b0b6a0a8401340b985d205ac3ef8f331335022e1748121048a46ac944817681030004001801b16be01fc068854500362d8403f808101a2006c51c84390172145ca1d852105520a7c45187cd01ae410404886a10c5e15140cf80b3011603ac368808705dd035e5ea80f3180502e600d82f50171034600d8b5f010201fc00d800304222d8406884390036000c0648101025a13ec290943b113a0aa414f9077169e2d5c5aa8937160d034600d8a38817323445ab408ba08218bc17681e70afa407410b4081803603245a8407f8002006c005810680fb27f421c87b080bb13b45628ac9142e038454e401b80ba000c037801a80bb0454129801b00060004023c3170ee64f04176821107ca1bbc05c401b8002000c083807d00ba09b400d8bcd0036041c03e805d04da1454023862f05da15ac82086bb00fe03dc3558bb119e62d2c6d287e702aa36e44a0819f0fbe1b4c1338b7501662c6c4f989eb036e212203fc01b1499017600180c900362e1c16e8101025a0aac73e88a90f5e2b34a5f805c80fb006c0648b8700fa000c27c801b08ca2f3400d84c1149a13ec16e8097120210e417982f10a3e22a43d7805c80fb032400d8b87020e000c00d80c9020204b452684fb012e01f45e68775248625ac058851f0c6622740cf8bb120ee02cc43c816519a101f60648101025a13ec16e801b012e199c4b28e7d136e22a43d78acd00bb0abc1518b4b16ea03cc58d4047803603245c3401b8002006c08a804700ba000c136807d1352420203ec4c1054a0d340de405d8006011c00d84f708ca03d2023c01b022a01fc023800304da03243e5826d01922e1429088a10f4e410435d86ab05da15ac31785150192335402e8da50fce05546dc89410fbe01f202ec4c120821aac1298081053603245b2852111461f3400282ed0ad618bc1368517033e02cc0758087271a0ecc1da805d0e16069c06b40818a4222843d38cd511461f3444e881701921c9439486d30dc61b7c2d98db90c662cec84d8d8701d6089479092e7118501fe00d84f700fe1194001407f8192006c08a8047170a0324080812d0c42148444e90770a2e067c2298b7d00fe2cec068808111ba1d7a03fcf1916f5011e0648a3c80370004062807f008e0454045924300061dd416e846503f213a400d8234811713ec0458a0102622912045c2cd008d01fe8408047808e032451e800308720bb45c2894f00fd011e0628115019213ec290889d20ee28f400182ed008e1dd44a79243016218cc5bd8b3b264a2df2023c0c904a6148400182ed11421e9c2428115024a011c82086ab23e24c0402e8663170a1a8466a86d11b5e2c2a02ed0410c5e13e417693230cbe36e44d9870b033e37442be912d00ba0f040eb82d32271011e0648521113e28f445087a711461f34441833516fe2e1449d8b7b0d6604bc0b78cd5033e02cc1b18d870116011a08ac001020d03ce6d780f2822742dc6d787e703a5041e06490ba8203001400140ffa8f6347207ec24b13ed03de211817081e7074c0ca833a81bb079c172906105ae03ca065c1e7128d032683c8002818f2e8c5258b491e0a2bf2062c4c1000502e628a81b0802b00544c940ab8b3a0a42051c54b052100469e3801080af015c723409f8f022b8a04cc2c728a901962758427067e146c44f888308f611e412f825b1e8647cc7d34057822a2f443718b76809f0a7459d401b85e6045a004c2ed0c4a1dd400f80c88003000c000813b0286002400d8aef16fa140402788f709c62dfc07e8b7a809f227480590e5009e2cea00dc0090006000400d844d05da1894198877508ca1d34348869509a615bc32885db051a01dc9bf869d059e1db200dc0090006) (q (ReplayFast.packedGroup 6 0x2c00a82a51216289458e8bcf1b5e074c10085e0806b002c00181e7000a00545c48fd729762f445e780a90a42228c465804525b219fc3528034808b005413f938f163900d696c922503a5006e02280350036004c0318269001628ec5b684eb00be01fc5b9406389fe0194031889c80cb28045bf8a451fca04c2031c00b0006079c2428015200a0a14183933d00c9006e0098035008a006c16e901900060bdc27f8fc1069a025c01d90dd0261006e01a800b008a121402e808100060ee410d8b7f00c6199c2b3801b15dd018e00181f9002a145c2928790806b029c031801305ba00d427d806705e237d2031c0c500c6029c0228003208207e4176803509f6147445487af0016005403e8567143a2c0472e8bd080fb0c6400580150a2e1e445e7872b144a0a8c96c807c814f01140538013006a005427d80670a3a2274450900b0f4e30345c480150006241c5e881ed027a30f2053c045014e004a054c01505a1029e0058015090a2e2402ec2e7002a000c0f38907208218bc980937f1b7e463c19086d0808b39dc02284ff0a3a22a43d7805d012b0b7491e407f80061bc41ae405d808a39dc27f851d113a4014009866b00fe39dc02284ff0a3a004c02e889d200a000c045c00b061a079c0508e030de61bc40108b8700820254440405d9cee011427f851d113a4014335805d00ff2d94005800303ce39dc27f851d113a0c1c99e900502020054032c13d023d0176022805d1cee011427f851d11421e9c44e90050016000c09e92fd04522bdc0058afd15fe2204359863319aa074c572405d9cee13fc28e889f113a41dc8028a3d170a18846cc8b7a808b39dc00580150006004c27d851d11521ebc02e8045159a019c03286f30de200845e88041121644949d7807c80cf00545bb40658a2e114c03384bd00fe004c27d8015177a2e9c22d806480ff00545cc407d802a2c72033c51708a6005437680450f2243045e8405d802a41f4001800b1c0639dc00984fb0a3a22843d3889d201600546068b7725fa2f440058015177a1acc066807c809f18cc014403d8db6030a014c625138e079c0e9937e8017002c009c00300021302005c013027a00f402e800b090a00a4033804e80bb000401e805d00160214001405d805224bc529805d150a2a2c47a8a88801700f4014872716760bdc009800b05ba134201ec02900790176014892f00b9017e27f82f7014d017627f80290026002c59d82f7014e2d2201fc9a90a4100a602e808b007e02a406f80030982004c0058029108e21dc01f866d09fe0c0441f90050eba406416e893f12c6017c05a80030982005403f90d7040502d66148f131ad9017e06f84c1140236046c1803b00bd02a64b18b7c81170204009800b007e022c00080030982406427f82dd127e292c01d8a4c81170004521891d1481021600a8517126102060008a3c80bf19b4078403f80be004c0058003000200fc0408013001600548c58bd1052a4202040c2dd05e6130427d803521d101f600a8b1d19aa2f3a02fc0130016000400184c1007e0b7417984fb004e43a202ec13d002500fe009813d0089009e00a84ed174d004e000802700262ba2013c013004e00fc4b18af4807f004c5184027807e004e013801300ba0314033805f2976000a033cf130005017e242804f0079017600180270a02004c26094bb1e2650d402e805f13fa02ec3f6886d11de1b6c0338a1b05ba2d82033c0151a91017e26094bb1e2650d402e890f05fe0d34171405d8a020054031804514360b745b14045802a2e22013c0130a2e009c01ccfe5029100d600a84eb1779009e73b81010026005428b80030982009c02280350606058c01c8b4a806b005401a40459cee2fca013c013146e000c2608e770202005428b8063004e00e63c280110291009e17f81631499004e00a8013004e00e4022802700262ba421c9475111d011600a8013160100fe00a8b0080530b74a5f40279462004e009805f00ce0bfc013802913fa1fb4477803f249601144fe900b113a28045dc403f802a2f3a014ca4b004f004c02f807d00be0bfc033800705d2009c03191cf069a058c51d88bb1499009e033805f0a02018c45988ef10ee28045224013804e004c5a4401b86061d04280812309d6116c3f283ff1332495c43e86e7016a0302009c0c5005200fc00d8027002610e44b780db0006462c66d4029807e006c013801301b600a42758cd28053000c21c83030296140405384851676241c014403f807a009e009801b13fa1fb4477802712c64bd401f805d00ff000c260918b0e2501762758d80807f2fcc00d4027802a2f3c03e801b80362a2c1a680150c39006e00d890f159e0d340b6401b802a2b841a6801512522b4a009c01b004e00f40098ccf01b63322009c101168a19b444e900b26d6149c18184ed13be23841fd858b0dca122c05a80b7029600fc009805c807f13b418185010f29004e276830302c6004c7eb8b4a8027004c09184ed0a0219b444e874110fa0ea4805936b021e227c441814b1686249c01f405d802613b41818163197a12dc09184ed0a0219b444e874110fa0ea4805936b021e227c441814b137632d401fc34308f606b4082825504ba00fa01ec0151699009e08089fd0fda23bc805889d01763c142808015004e4bd44368d770db628046bf84b703f5009e7828015174d) (ReplayFast.packedGroup 6 0x1c403d40e9877623e2057cda11b2e34aa049c5b5054e1c8a02ac03f02d605940af80c700960574170880f102620340578807104a218c41e87ad108202e402a816904c1015635786b509de012c0ae80c301260414081847702c20114035842b23b20e340e483c701d2180c2ca8055075621a20b5c15f018e012c0ae82e102ca203c40688251082098c0b4c2b90b7502be4078807015e12dc05b40af809602bc25a804482cb057c063804b02ba0b8404981ff0576154c420884510461f343dd89e3008a05840b1c4b50171058635984bd016d057e063815b0546012a0adc013007d046e05a8093018103ce04980c88017002c01f408581e60214717811a82b315ac35d89fe82af4c5c33985b50f3105460a8898714b613c20a9c49b0722423a0a8c98702a20e141bb8ea482a33a741bf8fc2829f21348b9891080f301e4434410d85820ac4499822681930434573813f01910436064810d164a05445998b290a16057c51a80bd201e0b740a7415182a22cd40ad8b3102be055a0a8c15902be28d40a8815282bf051406441538192054c58f83151241054e0868b2502a603220adc15b02b32c840868b250192051472e81591469056e06484a901922cb40ad81451469056e283810d164a0bd40ad8b350db6492c8e7886d11e22c8c05d87af163e242c4af415b821a2c940648a2b163e054e50d8d1f05b60a7c0a94159907e402c8ed8b2882af28d406d8b2882a731e459141518a162ca20a7d291164104360a380c881af045c14c80d68217042c36e810c829b0ed4876414b85ca47fa0a0c0c7026a00fc15280b68117224c045413b861a065490e81e1049a4a8474c85e0826f15c42bb8694826b004c05a4133921e025a097d001018900961c2812e800300040124131800252ca097c001088501260008048825300046e04127800235a2091c001233104860008a28823f0004220411d800232a208dc0011a31045e0008d26822b0004694410f80023482086c0011b21042e0008d92820f00045df410180022bea07fc001182103de0008c0681eb000462140f3800234f2078c001190103860008d0281af000468440d58002342a069c001192503460008c88819b000462e40c980022cba063c001170503160008bca818700044b040c180022e8205cc001176d02de0008bc8816b000452440a9800231aa053c00118ed027e000843e8137000421d409780022eb204ac0011a35022e0008d44810b0004666408180022d1a03fc00119ad01f60008cb880f70004673407580022f1a039c001186901b60008d8a80cf00046aa406580023112031d195001d017e000805d0dd22f2a02ec00116e1013e000834a8097000458b404580022e4a01fc00116b900f60008145004900de92688f10f5e16ea01ac3df23e900a60008c89272233ea013c0012469008e00080d31aa633ec1538c6280370b7406a401583da49445664013800200da005c29b0235001e1ba8072800b1d0c04f40038a06190c05f84251eca0e743388225207e19cc91b840d0c7a156c307805b117e0642000c003000a002c00380131ba6079c0008313024a0ba43d040138046004c00a866b11de21dc29089a90051005601180270006001c00581e7000a006c02580150a2e2dcc2e08b6909da245c5b54029804e008c00180070016079c00080050036004c02580150a2e0d345258a3b0b821ba437b8a40804f008c00180070016079c00080050036004c02580150a2e2d945c28a3d0b820bf4374843903422dea011c003000e002c0f38001000a006c00984fb00960ba400a851717122ddc05480910b82009c28f88a90f5e113c1578b1d053e05ac6d78bd12006083c362942d08e9006e1748d00800b000c00080070016012c85d40038002001400580031c06001400a801b16c62d4417b80130006002c3788b6102c613a4275809b138e2d6401486ab0c162d3a002c01b000a00d47eb8b6114722d7c21c8521113a401400d801516c6004ca348022806b006c5a88b5f002a2d8c0028003010a2d542768db6804704f45754005804613fc00d8b5909d628e45af84390a3e2274802800b002a000c009800504f200d402e8b5105ee01b201ac01b09fe13ac51c8b5f0872147c44e90050026227c83b8b55090e2d5a011c01b002a2d8a00dc001003600d4011803d1fae000c002800b2976079c0098307063204f4022804f113a00fa027c00b002a401499e811e807b006c01a802300060bb4009800b007a1bc4312835d170e01ec4ac8b64807b00f40098003002a02146b58521113a22a480287af012a0a1201ec01309fe0d3428e889d200a01d2014c2ed09ee00a2011c00b0006079c176800500364954009803509ee008c7eb94bb0e6a04f4022803d208218bc89c81d30aaa4eba01ec00305da004c0058d6b0a42227445188a10452232c3d38afd15fe066c01e86eb27b62b92022c34d149a06d4518402380060bb400d84f70016008c014d041010a15ac35d85e10051008e0118003002600d400d84f7008a406425b82f705da002c155805f24ae013c5e640458006004c27f8b7b09da10bc336889d113e401483b808b1b322e12011c03509fe0d3451e82dd004500d600d8015149e004c022889d115200d480590050f5e2ddc5668c0d20fa0a12022c0150516148201ac0350006005452788a90f5e011425b8bd0808b))) (q (ReplayFast.packedGroup 6 0x15402d80010065016e2e285cf00221e1432792010d6e0b24443405580221e14346873b0f0d00ce05680b5014a057c76440298f0a493c0fc805480231e14333805f09760004005879d0fde016c2eb85c50bb219dc9d692fd0052004437880330bf21992014c05b0f0a1cec3274011816a016486280ad014a00447658ecf1da63b0c1de80291d920a8c054405b80be1e1402d869480cb0544022405b8cce12ec005861f0c26152c31286230002017c3c2873f0d6e02d405680a512ce07d47668ed51da23b1c7678ec900b60df4458405f8cce017c295800a80bf017c33d878500ca13cc033875080cb017c3c280652402019e16382c50e5e0a3a032c001278d017e33d84bd0f0a193c3c3805580021142022c04500aa12ec5cb4055808a04fc578805505d6017c5cc877718f243bc5b38b8f13ba12a45c8405f808a051451f814716f2017c5ca8055027e2bc497a8b3d00ca23c43d782af12160a7c5868a6916cd019602f8b95008a04fc5788145147e4bd459e850d028e2de402a92830da61b748e48b6680bf011409f8af1028e2de40a28a3f249e03247b68b8c80ab01140a38b7916a604fc57881451cba20fc8058a3f23b62e32027c68f00e9006600c8135004500ee17390e0803301b40628055003201b4027813d0286019c183801f020200ec0d9805d010a199c01f926d053237fc47e91b50195013e0a1801900da007c09e803b00ce02d402a807b0f1e01d402780ff022a4bd408e404f8076050c05a805500ce04f400c806d003e01ec3c78075009e00ec0a180b500aa019c09e801900da007c03d878f00ea06cc0c4808b01ee019402f82991ded022e0c481b301764bd4879829901a901ee0d980d701ea045c03d80bb031243ca00cc0550ef20062038c2e5273245c42b680e88033031404581e7027a050c18280b505ca040493681a300e2006408481970df227d48978633244e02f404b40198346079c18282e50296037404e801880e304f40a180b5020201c403a403b80da012c01d808b8102031409e8133020100ee09e803b00ff03149688100807701540a1813d007601fc042c0750f1e02da03fc13d0286040405a8073818a01c606d809680db1de402a406b80ba00fc08094b1016d01a627b80b880cf050c09a4055808e0154024405f81ee0a647af40558cce0b94870800a808f050c05a401f8e2e02d4023801e80a7199c0054047827a00ee38b80b50026040402e80c5007e01cc0938d07047a0a6c3c9886d018e23ac05d882901020a0c183827d030e0b8493680c8804f107c0234017a3b6025a007c05d03120202005c0d100ea003c00580270c4a005c3c68e03035601740258dc3010100e601f82dd018d005e007804b001e01d4068800b002604a406f80270c4a005c10986f31d9246ec8fd8f771ede0f0c04240178252005c01c802103524efa01cc1290c4a0bb48dd80410412472c0c1918104fe14fc29d87850eea1c347848f7d1ede3dec23b806c804f004c06f804b004e004405680a5019214a402c945b22a1009e0648013014a037c056878d05ce4f8c0258529007d0046070805501e1002e03a80d1001e002c7f28f268017188c7f280130252019c005878500762874334821f0c9e0b1416481230d6e031400885e1141201dc2e2868b0822111402580df004e0c6c42288090f9a20fc413805d008a01ac07680ef016643ac11c812d030e169c37481c91f3a0a0c0fe823d01e10046094804b010201740c481ab1ebd002e27c801124861194005401180263f9403381290022159c157883f200a025c03880c48023048c0948027063620fc802805d018a017c36e80b6801f034403a80110072004c0078053248601a4039c05d016e1b74062406d8216043a034cfe5001e014c9218567004e037c0a0806702460c7441f900500be0312033cfe5018d009e01380c680bf1d6c284809680a73f9400784f90016119400fc0c70026007c16e803e803f037c0a0809700ba040c05b400b9fca037c0a0801300161dd413680b107ca268c06393010c661a7438886c3016602044fc80c88017037c0a08067018a0abc41f90050026009c038809500fe002c036400f81be17643c2801f1fca087c01d8a1d058a093c3118069001e43ac096805303ae061c02f4053801a1ff4020805280d3037c2ec8785003e193c7f2821f0076093c97181d7030e12b4096805f80be03140409011012d014e83183ef029900e606880df00ea00e4008401f8c461e142ec86690c9e1adc2ab401181a201d4079801301be05243c682e700a61ac419582cf00d252ec31282152982005c008801f23e24224332854722650046358878d095a0042034c0df01b202b40528069097a0962034c0df01b23ae4764808b00d202fc039406f8eea0bb4312806f08ca530426984f7047d029606f80a480d3047403d829b00d103ce0688075027a031c06080fd02b6037c04b805d052e2b3441f9077020a02b40798ec8820b1bc4037808117f6031207ec13d02b6031c06f814101fa017405b82dd012e040e9ad80c481fb03043ba80b10ca21454198825301fa021c07982ed0c4a530448d823e81fb01740698419012d034e6f28acc81a3000405a40a581e6046c069408b817602f403f407d83ce0244176862f2082084412680fd1b4a05640528fbf0da1019e068807d0116019a038d1dd023a) (q (ReplayFast.packedGroup 6 0x6c02e8029001a031c000801f00ea4eac0cf8515028202cc4fc86330eea2422014c03d0052007c00880748053003406380b5018a0bdc00f80750036017416f80b70282406418e81071082208c016830f012e03d4284808128ca04ec369804b094a057405c86b304c608ec147401f801a199c00f8001016a04c400680c7005a067c0598031010200a404b403180360174016819f080202d400680c7003e02dc152801b00ba00b40cf80b3012e0abc42287cd23f2030405a800d018e02dc152819f0166145404b84250f9e021c15788430f4e21144658667009200c486392d90c6640fc0254031816e003406386d30e0a237c308923f141202e44d68155272900b60068148803f00f405a800d018e0b7c00f8097025e006c9e0805c803f0034793401b801a031c13a800b0116000401f80b5052e006c05b80a3018a00dc04b401b801a031c13a800b011600fc5668845119620fc413907720160a5c11e8001016a199c17880c30e2e04c400f821b062a006c914884b0502041c36986e10dae14443b88633012e005c6d384250d86181c3008673016622b42da80a50ffe215200dc00d0002052400f821b04ea002c333800d000202d438b8131018e022c01f8acd10861e9c42288cb0f9a0a5c061812b033e025c059842501da1f3c790808f0112006c3cb87a302ae1f743ff82430c76046437189f30126063a00dc08b007e0034063811101f6041c00d84a50d6602e200fc00d018e022c01f8acd107e0a5c16f808103be007c6fe920a803f0034063803f052e3802006c047027a00b406f800d006202dc019801f0ef20122018c031027a040403a80490efa01ca018c00d00a500b6016813d020100b6006800b0102199c97a80490ef20312006c13d0202000401880b500ea01243bc80c5001a4bd40168080801b04f40188001016a01243c480b700ea16d4045803f054e06cc3bc80c502024bd40408f7500e2032402c800c80871fdc083403b9d5e02f47ed40358b6a3b6a006c15d001900ce09a806b016e041c627801e80631e3401d402d80fe012a012ce9f01763a9a011cfcb1fb202f47564019815e03dc36d8d2c801b00647a2800d00460e541cd8e711e823cfc028855f0062009425c8d5f0f6a41cc07483b90002157c2c38293116e526c0784023a07a008a012ce7100321c6c7a24023801a006425584bd1ce23d0c7a28f3d03b6071c053871d0e3e3d3c7a68f4b22be1d148d6804e801b00647a2800d1e8602c4738400d8a5600647a2800d1e82035c738400d9bda008c79f800d079e0f6c24b8803003207540dc8f3b1e8a3c1c78f8f3d22ae09dc7a580cd22d6054c148402380323d140228e70801b39c478f80191e8a035c02280b1009a3d0479f8f4312f63c1c7a5802d01f615740118e29006a0f741ab8355095212b424d8ec31e8e003429d8f4d234a0e3c2c287190d323d2477281210bd601e2011c0191e8a12c425b84a5100606e40ea80a70e3203fa00cce710046010c7a080191e860e8405e8f3f1e0e3cf40198f4b04de0092019c3a10902022c39d9301134e00040468140804b096c01f4023810600667a7852d00863d0406a80190bba1734012839f1e7e00c402880751e9e03440728431084a3b9401180e310b641cc07485650ad23d1c3a28f4a80473d3c6f685910b1a16547a68f491e761d8411691b50f22197414385f90065006600c8ec301ce40f40684019a07a00940218f4101aa3d3c39e80431e8212ac78f8f3d0116008c0a183290f9200642468f4d0b321cb48b78db4804b010c7a080d5073e3cfc33385db004a3b9407780f91e920fcc44d885d10fe026c1de8f470d063d3a00cc0ad00323cf207cc0431e8203542ed839f1e7e0094772803100a2236433b8f3b1e8e15941de80e910ae1ef400381bb1e7903be2c685951e92236479d40258cce035402880e507ea00940778f4710f619dc87c8f490b1a038a021c399008639c407e81031e86036c07c8f3f0ae2447425384af119a0416006835a81ff21347a640fd873203e407e85e681f30e6407f40838a563d0a021c0f91dca040c7a180fd1e3e0e64738804301b603941dc8f3f22f644747838667020a06cc04183f71e9103e62cd839906dd010e0598f431ce2036c0728f3f016a475c02180f8820b19f47a7410381fa040c3448f4e82070e642f380ffa116074207ec73d1e9d000e179800281ef1b8c05740f5818a224c04b40f3a4460a4200bc017020103c61ba85bc81df0dd408f40e986ea0d22071c37506c9026e1ba809a808b0e1c02240e1883a011206ec4370089036e1c2804481b30e0c02240d78702011206ac37f0089032e1be8044817b0dec02240bb86ee0112058c389008900de17b8036813f0e7c04f4027807a009a012c03100490026108800880db01b404540a98c5e1d22052c40d09921022051c0110ee6012204fc4b1218901de6d287df00ed02765098044812b0a94548407b9db201ec7048eba8117000409a408586c20112041c09f0f6e2242002c005148d01ee07280e31cad01b617580678f164802032c0c702ce031202fc13706b5016e09284e7010604e202ac3a300c900ce193832905b100a617987d7137e3d92008c667002212ec005401189764bf400081490022189400086230c26187c18780a31b3a150c0ce803280231e1400892fd0d221a342eb85d90052) (ReplayFast.packedGroup 6 0x1f00061b4c0168035003e00040158003002e0112001c01f004200d4000802b006e006c002800700060072003c01f005200ec0124005803600d401b80070076000400d8037006a008401e801f000a001c0078803052200ac01d800b001a0044004871d00963f42008c27b00760032004caa501ba34aa003c005002a006c01e812d003e008401a8058800b007c01e8021005e00d4000802b006e006c00c80030022001400380dd00125084a1993f51a75004600b804d0085000e2cd8010800300d400f803d0006000401580210036291c0118ad1010a3e32001c023006e000c06f802f0042396c00993f500bd008e015801b00a200840118027008e1c3c01940278036200c079402380360d42001c01b006e00f4010802b007202b4a24864f009201b44e991f126020db4162805522ba246434e8023013200fc02b4001803600dc01a801f0042000c000803124460104013403180620152000c00100a5009e01a80270036200c38b82910067015c0144031a18a013a001c0210006193a016c035003601441a89223005100767f18ff101aa3ada001c035006e006c00e802d0e2e3f94024806d00660b1c162930106d6463c01e802f051e002438b9301231e0dac4e9902327ea00c4001807b000900c681193f513a6396c51e829f012900760168035003600c400e404b81b6036475a4025804a3f9c75980d51fb90116010804e8017012c005804501623cba029c3510011013e02d804f00a6035475a405b9fd23f6c06b8eae80b3243401288e900a7032c02740138026014c05d80db1d01014e73f80d51f01014600d8037007700ec1b6853b0209009e01b8e2c804b009c75380b11fb1008e011802501b603547e2404f9fbe02c4754404d8b2e0042025ce6d1cd203647374001813e0002024c0670001011e0a780008087244400040419c56000201fc867000100ee85e80008073493c00040378962000201ac4b9000100ce3c5800080631dfc000402f827e0002016c449000100ae25d8000805300a40158ead01b23aca015c04501b63f9a014cfcf1d3e02c47e540278196035c75640218a5a000200fc52b000100462f380110bbd00767cc8e89016203547cd83511f1900662f380110031006e25480008033005c05585de802f179c00890528013002400c4015828e0002008c0110ae2175400a80172116004e0098f82803300ec7e64015802a14ac06840178ba214ec2e985d50fe100562e885d523bd004e74180bd1f1100462e880110a7600542b885d1002201d42ea8012802b42f403a40138a5a0022008c001028a175406e80e11485003e7e68eaf008a3fa2006c00f001a036c06c8e90801f3e9c74780451f65003674580b11f51002e79a80db1e61002600480bb01aa3a82004cea901b63f1a003c0191a45000e7dc8e9501aa3eba000c0010006031400680b5002600e401f801b0192031c04b90010a1201d40058011016e050442f8065107e18cc324900b0102005c0f380a10de600840208a06800700b4003805d0622006c064812500120bb4001808103ce044a001c015001e030405a801b0192004c0068007033e002400e80750862028c05b81b3016600e401f80c701860bcca5f883f1082211440b88230f9a232c0f18363109218f43028f21000636e43198225021a00bc0c88263100a1ab2001c0b5001a004c01c80c7297e2114465883f20ee205c00d80c9000e01740cf8015001e007403a80a3016e1c1c0838003012d00763ba806f00c6449200ac00d016a028c0a0400f8036032405a8013000e0174006801d018e0bb44a782af108a232c41f9077102e028c05b90410012025c00791f12602005200ec51500f9005604b807500ba003406380810cbe000c021400f80360324176894f00ea028c05b862f2082017400680c7003a1b2c35d810700ee000c0404009801e002403a800d018e02d4009803f00960a8c15788430f4e2114465801b0192030421882ed004e02dc92380350bfa1aac35980690ea5003e0048075016a003c2128096801f02d40048075001a031c009803f00960a8c15788430f4e2114465800700ba006c064843d016e398401a40098eea001c02e93ab016e003406380b5002600fc02582a3055e210c3d3883f20ee067c05985150622439c484876d020e18cc3698097013a48fc0b14007816a004c003808100360324004800d018e02d4009803f001e041c51181010036032401380b5000e020400d80c9001a031c009803f001e041c5118101012e01d421280490a2a049418a81e704ea02dc00a82ed0122034c05c8061010e13dc02d801e801f001c0408315003603240f3800d018e02d4009803f159a21143e682750a22003c09286c3012e02cc067800900ea012421282ed01d62414043801f81520852007c00d018e02d4009803f159a20fc8058016800f025c00680c7016a004c01f8acd107e205c80580bf002e003c003804a801f003406380b5043609d40098039161e003c3ed400784ea02d400680c7002600fc00d80c30366002c05f8acd108a232c3e6883f20ee205c17892370c8610941128ff901da03ac33880a5031606342ad802b01ae001c45387b50f7a428435690f513d5006e00d808b007d006e014801f00ea0034063801b0102490c080803d006202d200dc00d018e000405a801b020200c67b680968037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37836 : (runProg 6 (evenMask 217) (s37836,get4 s37836 0) p37836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h88 h103 h108 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1117 u24 24),Z4576,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1995,Z5234,Z1995,Z1995⟩,⟨Z2738,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z232 65),Z3699,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,Z4813,Z1381,Z1381⟩,⟨(R u108 Z2176 108),Z5438,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2874,(R (R (R Z6820 u24 24) u68 68) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3996,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1568 29),(R (R Z5072 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z5614,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3041,Z7137,Z3041,Z3041⟩⟩,⟨⟨Z932,Z4204,Z932,Z932⟩,⟨Z1828,(R (R Z5142 u14 14) u78 78),Z1828,Z1828⟩,⟨Z2575,(R Z5819 u103 103),Z2575,Z2575⟩,⟨Z3299,(R (R Z7643 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1169 u24 24),Z4664,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2038,Z5264,Z2038,Z2038⟩,⟨Z2773,(R (R Z6530 u64 64) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z286,Z3760,Z286,Z286⟩,⟨Z1422,Z4842,Z1422,Z1422⟩,⟨(R u108 Z2270 108),Z5510,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u113 Z2928 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,(R (R Z4130 u14 14) u78 78),Z618,Z618⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5089 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5688,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R Z7320 u24 24) u75 75) u88 88),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z979,Z4296,Z979,Z979⟩,⟨(R u108 Z1861 108),(R (R Z5160 u14 14) u78 78),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2613 113),Z5870,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3326,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),(R (R Z4759 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2055,Z5303,Z2055,Z2055⟩,⟨Z2796,(R Z6625 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z315,Z3820,Z315,Z315⟩,⟨(R u29 Z1477 29),Z4867,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5542,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z2983 126),(R (R Z6931 u64 64) u75 75),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4148 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1727,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1727,Z1727⟩,⟨(R u113 Z2509 113),(R Z5725 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7503 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1003,(R Z4392 u103 103),Z1003,Z1003⟩,⟨Z1940,(R (R Z5179 u14 14) u78 78),Z1940,Z1940⟩,⟨Z2653,Z6070,Z2653,Z2653⟩,⟨Z3382,Z7733,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,Z4785,Z1328,Z1328⟩,⟨(R u45 Z2096 45),Z5363,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2837 u103 103),(R (R Z6754 u68 68) u74 74),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u29 Z1505 29),Z4900,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5574,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3008,(R Z7015 u64 64),Z3008,Z3008⟩⟩,⟨⟨Z901,(R (R Z4169 u14 14) u78 78),Z901,Z901⟩,⟨Z1770,(R (R Z5124 u14 14) u78 78),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z5783,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3242,(R (R Z7570 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u29 Z1050 29),Z4476,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1966,Z5203,Z1966,Z1966⟩,⟨Z2676,(R Z6262 u75 75),Z2676,Z2676⟩,⟨Z3428,Z7792,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R Z4592 u103 103),Z1127,Z1127⟩,⟨Z2000,Z5243,Z2000,Z2000⟩,⟨Z2750,(R (R Z6470 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z250,Z3719,Z250,Z250⟩,⟨Z1404,(R Z4818 u103 103),Z1404,Z1404⟩,⟨Z2204,Z5459,Z2204,Z2204⟩,⟨Z2883,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4020 u103 103),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1582 93),(R (R Z5076 u14 14) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2396 45),Z5644,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3045,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z941,Z4216,Z941,Z941⟩,⟨Z1837,(R (R Z5147 u14 14) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z5828 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u126 Z3303 126),(R (R Z7652 u24 24) u88 88),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R Z1173 u24 24),Z4697,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2042,Z5273,Z2042,Z2042⟩,⟨(R u126 Z2777 126),Z6554,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3764,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1431,Z4849,Z1431,Z1431⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5527,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z2942 u125 125),(R (R Z6855 u64 64) u68 68),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4134 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1648 80),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5701,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R (R Z7335 u24 24) u75 75) u88 88),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z983,Z4320,Z983,Z983⟩,⟨(R u45 Z1879 45),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2617 113),(R Z5978 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3334,(R Z7691 u92 92),Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u93 Z1287 93),(R (R Z4763 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,Z5309,Z2070,Z2070⟩,⟨Z2807,Z6690,Z2807,Z2807⟩⟩,⟨⟨Z323,Z3826,Z323,Z323⟩,⟨(R u93 Z1486 93),Z4873,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),(R Z5551 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2988,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1735,(R (R Z5111 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R Z5729 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u126 Z3198 126),(R (R Z7508 u24 24) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z1010 u24 24),Z4418,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1947,(R (R Z5184 u14 14) u78 78),Z1947,Z1947⟩,⟨Z2661,(R Z6097 u64 64),Z2661,Z2661⟩,⟨Z3392,Z7742,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z154,Z3668,Z154,Z154⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4791 u103 103),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2116 109),Z5378,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R (R Z6769 u68 68) u75 75),Z2841,Z2841⟩⟩,⟨⟨(R Z376 u24 24),Z3882,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u93 Z1531 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z5580,Z2329,Z2329⟩,⟨Z3018,(R (R Z7095 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z908,(R (R Z4174 u14 14) u78 78),Z908,Z908⟩,⟨Z1811,(R (R Z5129 u14 14) u78 78),Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R Z5791 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u125 125),(R (R Z7587 u64 64) u92 92),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z1076 93),Z4504,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5210,Z1972,Z1972⟩,⟨Z2680,(R (R Z6290 u64 64) u75 75),Z2680,Z2680⟩,⟨Z3463,(R Z7807 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1143 u88 88),(R Z4624 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z5253,Z2030,Z2030⟩,⟨(R Z2760 u62 62),(R (R Z6486 u24 24) u88 88),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z260,Z3735,Z260,Z260⟩,⟨(R (R Z1410 u75 75) u92 92),Z4826,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R Z2211 u44 44),Z5475,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2890 u88 88),(R (R Z6833 u68 68) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,⟨(R u93 Z1592 93),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2420 109),Z5658,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,(R Z7248 u74 74),Z3049,Z3049⟩⟩,⟨⟨Z960,Z4232,Z960,Z960⟩,⟨(R u108 Z1846 108),(R (R Z5151 u14 14) u78 78),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2589 49),Z5844,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3315,(R (R Z7662 u24 24) u88 88),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),(R (R Z4751 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,Z5280,Z2046,Z2046⟩,⟨Z2783,Z6578,Z2783,Z2783⟩⟩,⟨⟨(R Z299 u78 78),Z3774,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1469 29),Z4855,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5533,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2961,(R Z6869 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4139 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5098 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z5710,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3083,(R Z7356 u75 75),Z3083,Z3083⟩⟩,⟨⟨Z988,(R Z4338 u103 103),Z988,Z988⟩,⟨Z1894,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1894,Z1894⟩,⟨Z2639,Z6030,Z2639,Z2639⟩,⟨Z3341,(R (R Z7704 u64 64) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1304,Z4768,Z1304,Z1304⟩,⟨(R Z2078 u103 103),Z5335,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2818,(R Z6706 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨(R u93 Z1491 93),(R Z4880 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z5556,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2996,(R (R Z6976 u24 24) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5116 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z5742,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7516 u92 92),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4432,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1953,(R (R Z5191 u14 14) u78 78),Z1953,Z1953⟩,⟨Z2667,(R (R Z6122 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3399,(R Z7758 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3679,Z164,Z164⟩,⟨(R Z1358 u74 74),Z4798,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2136,(R Z5394 u103 103),Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6794 u24 24) u68 68) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z3886,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1554 29),(R (R Z5063 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z5593,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,(R (R Z7112 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z923,(R (R Z4179 u14 14) u78 78),Z923,Z923⟩,⟨Z1815,(R (R Z5133 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z5798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3263 u125 125),(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z1091,(R Z4524 u103 103),Z1091,Z1091⟩,⟨Z1976,Z5217,Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z6406 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3488,(R Z7817 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z4636 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2034,(R Z5260 u103 103),Z2034,Z2034⟩,⟨(R u126 Z2768 126),(R Z6502 u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z276,Z3741,Z276,Z276⟩,⟨Z1415,Z4837,Z1415,Z1415⟩,⟨(R u108 Z2220 108),Z5494,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u49 Z2895 49),(R Z6839 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4124 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1606,(R (R Z5084 u14 14) u78 78),Z1606,Z1606⟩,⟨(R (R Z2456 u44 44) u64 64),Z5675,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3054,(R Z7259 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z969,Z4254,Z969,Z969⟩,⟨(R u108 Z1852 108),(R (R Z5156 u14 14) u78 78),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2603 113),Z5859,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R (R Z4755 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2050,(R Z5289 u103 103),Z2050,Z2050⟩,⟨Z2791,Z6606,Z2791,Z2791⟩⟩,⟨⟨Z307,Z3800,Z307,Z307⟩,⟨(R u29 Z1473 29),(R Z4860 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5537,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2976,(R (R Z6889 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z776 u75 75),(R (R Z4144 u14 14) u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5103 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z5718,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u108 Z3090 108),(R (R Z7387 u64 64) u75 75),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z993,Z4372,Z993,Z993⟩,⟨Z1924,(R (R Z5174 u14 14) u78 78),Z1924,Z1924⟩,⟨Z2648,(R (R Z6054 u24 24) u88 88),Z2648,Z2648⟩,⟨Z3355,(R Z7710 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,(R Z4776 u103 103),Z1322,Z1322⟩,⟨Z2083,Z5352,Z2083,Z2083⟩,⟨Z2831,(R (R Z6730 u64 64) u68 68),Z2831,Z2831⟩⟩,⟨⟨(R Z350 u103 103),Z3861,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4890,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),(R Z5562 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3004,(R Z6984 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4165 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R (R Z5120 u14 14) u78 78),Z1761,Z1761⟩,⟨Z2522,Z5757,Z2522,Z2522⟩,⟨(R Z3233 u64 64),Z7533,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4458,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1960,Z5197,Z1960,Z1960⟩,⟨Z2672,(R Z6238 u75 75),Z2672,Z2672⟩,⟨Z3418,Z7774,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3688,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,(R Z4805 u103 103),Z1369,Z1369⟩,⟨(R Z2157 u44 44),Z5411,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2868,(R Z6809 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3984,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1564 29),(R (R Z5067 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5601,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3034,(R Z7120 u92 92),Z3034,Z3034⟩⟩,⟨⟨Z927,(R (R Z4188 u14 14) u78 78),Z927,Z927⟩,⟨Z1821,(R (R Z5138 u14 14) u78 78),Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z5806,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u126 Z3294 126),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z1105,Z4556,Z1105,Z1105⟩,⟨Z1989,Z5229,Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6442,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1118 u24 24),Z4580,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1996,Z5235,Z1996,Z1996⟩,⟨Z2744,(R (R Z6454 u24 24) u88 88),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z4814,Z1382,Z1382⟩,⟨(R Z2187 u74 74),Z5449,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2877,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,⟨(R u29 Z1569 29),(R (R Z5073 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2393 45),Z5620,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3042,(R Z7151 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z933,Z4206,Z933,Z933⟩,⟨Z1830,(R (R Z5143 u14 14) u78 78),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z5820 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3300,(R (R Z7644 u24 24) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1170 u24 24),Z4680,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2039,Z5265,Z2039,Z2039⟩,⟨(R u126 Z2774 126),Z6533,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z289,Z3761,Z289,Z289⟩,⟨Z1424,Z4845,Z1424,Z1424⟩,⟨(R u108 Z2271 108),Z5516,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u113 Z2933 113),(R Z6848 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4131 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5090 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5694,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3074 u64 64),(R Z7323 u75 75),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z980,Z4310,Z980,Z980⟩,⟨(R Z1867 u68 68),(R (R Z5161 u14 14) u78 78),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2614 113),Z5879,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3327,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2056,Z5304,Z2056,Z2056⟩,⟨Z2797,(R Z6626 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨(R u29 Z1483 29),(R Z4868 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5543 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z2984 126),(R (R Z6947 u24 24) u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4149 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1729,(R (R Z5108 u14 14) u78 78),Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R Z5726 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7504 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1004,Z4402,Z1004,Z1004⟩,⟨Z1943,(R (R Z5180 u14 14) u78 78),Z1943,Z1943⟩,⟨Z2654,Z6078,Z2654,Z2654⟩,⟨Z3384,Z7735,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3654,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1329,Z4787,Z1329,Z1329⟩,⟨Z2107,Z5368,Z2107,Z2107⟩,⟨(R Z2838 u103 103),(R (R Z6755 u68 68) u74 74),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨(R u93 Z1527 93),Z4902,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z5576,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,(R (R (R Z7041 u24 24) u74 74) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z904,(R (R Z4170 u14 14) u78 78),Z904,Z904⟩,⟨Z1787,(R (R Z5126 u14 14) u78 78),Z1787,Z1787⟩,⟨(R u49 Z2527 49),Z5785,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3243,(R (R Z7572 u24 24) u88 88),Z3243,Z3243⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4484 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1967,Z5204,Z1967,Z1967⟩,⟨Z2677,(R Z6270 u75 75),Z2677,Z2677⟩,⟨Z3430,(R Z7796 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,Z4596,Z1138,Z1138⟩,⟨Z2001,Z5247,Z2001,Z2001⟩,⟨Z2753,(R (R Z6474 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z251,Z3722,Z251,Z251⟩,⟨(R (R Z1407 u75 75) u92 92),Z4822,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2205,Z5464,Z2205,Z2205⟩,⟨Z2887,(R (R Z6829 u68 68) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R Z483 u12 12),Z4028,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1583 93),(R (R Z5077 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2397 45),Z5646,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3046,(R (R (R Z7230 u24 24) u74 74) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z953,Z4220,Z953,Z953⟩,⟨(R Z1839 u44 44),(R (R Z5148 u14 14) u78 78),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2586 49),(R Z5829 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u126 Z3304 126),(R (R Z7654 u24 24) u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,Z4700,Z1186,Z1186⟩,⟨Z2043,Z5276,Z2043,Z2043⟩,⟨(R u126 Z2778 126),Z6562,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z296,Z3765,Z296,Z296⟩,⟨(R Z1434 u12 12),Z4850,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5529,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2946,(R Z6857 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4135 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5095 u14 14) u78 78),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5702,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3079,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z984,Z4328,Z984,Z984⟩,⟨(R u45 Z1880 45),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2626,(R (R (R Z5982 u24 24) u68 68) u88 88),Z2626,Z2626⟩,⟨Z3335,(R Z7697 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R (R Z4764 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2072,Z5323,Z2072,Z2072⟩,⟨Z2810,Z6694,Z2810,Z2810⟩⟩,⟨⟨Z329,Z3829,Z329,Z329⟩,⟨(R u93 Z1487 93),Z4875,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2304 45),Z5552,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 Z2989 126),(R (R Z6972 u24 24) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4155 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R Z5112 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R Z5731 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7509 u24 24) u88 88),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z1011 u24 24),Z4422,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1948,(R (R Z5186 u14 14) u78 78),Z1948,Z1948⟩,⟨Z2663,(R Z6099 u64 64),Z2663,Z2663⟩,⟨Z3393,Z7746,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨(R Z1355 u92 92),Z4794,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2121 109),Z5385,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z6770 u68 68) u75 75),Z2846,Z2846⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3883,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5060 u14 14) u78 78),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z5581,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3021,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3021,Z3021⟩⟩,⟨⟨Z920,(R (R Z4175 u14 14) u78 78),Z920,Z920⟩,⟨(R Z1812 u103 103),(R (R (R Z5130 u14 14) u78 78) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),(R Z5792 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3259 u125 125),(R Z7611 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z1077 93),Z4510,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R Z5214 u103 103),Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,(R Z7811 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u88 88),(R Z4628 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2031,Z5254,Z2031,Z2031⟩,⟨(R u126 Z2762 126),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z263,Z3737,Z263,Z263⟩,⟨(R (R Z1411 u75 75) u92 92),Z4828,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R Z2212 u44 44),Z5476,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2891 u88 88),(R (R Z6834 u68 68) u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z529,(R (R Z4121 u14 14) u78 78),Z529,Z529⟩,⟨(R u93 Z1593 93),(R (R Z5081 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5669,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3050,(R Z7249 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z962,Z4240,Z962,Z962⟩,⟨Z1847,(R (R Z5152 u14 14) u78 78),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z5846,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3317,(R (R Z7663 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1197 u88 88),(R (R Z4752 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z5286 u103 103),Z2047,Z2047⟩,⟨Z2787,Z6594,Z2787,Z2787⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u29 Z1470 29),Z4856,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2282 108),(R Z5534 u103 103),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2962,(R Z6872 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4140 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5099 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),Z5714,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3084 108),(R (R Z7361 u64 64) u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z989,(R Z4340 u103 103),Z989,Z989⟩,⟨(R u109 Z1905 109),(R (R (R Z5171 u14 14) u78 78) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2645,(R Z6038 u75 75),Z2645,Z2645⟩,⟨Z3351,(R Z7706 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z4770,Z1307,Z1307⟩,⟨(R Z2080 u103 103),Z5337,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2820,(R Z6710 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨(R u93 Z1493 93),(R Z4882 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z5559 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R (R Z6977 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R (R Z5117 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z5744,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7517 u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4440 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1954,Z5194,Z1954,Z1954⟩,⟨Z2669,(R Z6166 u64 64),Z2669,Z2669⟩,⟨Z3412,(R Z7768 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3680,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4799,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2145,Z5403,Z2145,Z2145⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6801 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z383,(R (R Z3978 u14 14) u78 78),Z383,Z383⟩,⟨(R u29 Z1555 29),(R (R Z5064 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5598,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3030,(R (R Z7113 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨Z924,(R (R Z4180 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1817 u103 103),(R (R Z5134 u14 14) u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z5801,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u126 Z3291 126),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1095,Z4534,Z1095,Z1095⟩,⟨Z1983,Z5219,Z1983,Z1983⟩,⟨(R u113 Z2713 113),Z6414,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3489,(R Z7839 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R Z4640 u103 103),Z1148,Z1148⟩,⟨Z2035,Z5261,Z2035,Z2035⟩,⟨(R u126 Z2769 126),(R Z6510 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z277,Z3756,Z277,Z277⟩,⟨Z1417,Z4839,Z1417,Z1417⟩,⟨(R u108 Z2223 108),Z5498,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u49 Z2907 49),(R Z6840 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4126 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5085 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5682 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3056,(R (R Z7264 u64 64) u74 74),Z3056,Z3056⟩⟩,⟨⟨Z970,Z4265,Z970,Z970⟩,⟨(R u108 Z1855 108),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2604 113),Z5863,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R (R Z4756 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2051,(R Z5291 u103 103),Z2051,Z2051⟩,⟨Z2793,Z6614,Z2793,Z2793⟩⟩,⟨⟨Z308,Z3801,Z308,Z308⟩,⟨(R u29 Z1474 29),Z4863,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5538,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 Z2978 126),(R Z6890 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4145 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5104 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z5719,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u108 Z3092 108),(R (R Z7489 u24 24) u88 88),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z997,Z4377,Z997,Z997⟩,⟨Z1930,(R (R Z5175 u14 14) u78 78),Z1930,Z1930⟩,⟨Z2650,(R Z6058 u92 92),Z2650,Z2650⟩,⟨Z3357,(R (R Z7711 u64 64) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z4779,Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z5355 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2834 u103 103),(R (R (R Z6736 u24 24) u68 68) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),Z3863,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1500,Z4894,Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R Z5563 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3005,(R Z6987 u92 92),Z3005,Z3005⟩⟩,⟨⟨Z883,(R (R Z4166 u14 14) u78 78),Z883,Z883⟩,⟨Z1762,(R (R Z5121 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z5764 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),(R Z7538 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4460,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1961,Z5198,Z1961,Z1961⟩,⟨Z2673,(R Z6242 u75 75),Z2673,Z2673⟩,⟨Z3422,(R Z7775 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3689,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1370,Z4809,Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z5419,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2869,(R (R Z6817 u64 64) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z408 1),Z3986,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1565 29),(R (R Z5068 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z5603,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3035,(R Z7126 u92 92),Z3035,Z3035⟩⟩,⟨⟨Z929,Z4194,Z929,Z929⟩,⟨Z1822,(R (R Z5139 u14 14) u78 78),Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z5807,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3295,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3295,Z3295⟩⟩,⟨⟨Z1112,(R Z4560 u103 103),Z1112,Z1112⟩,⟨Z1990,Z5230,Z1990,Z1990⟩,⟨(R Z2731 u125 125),(R Z6446 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1119 u24 24),Z4588,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1998,Z5241,Z1998,Z1998⟩,⟨Z2746,(R (R Z6458 u24 24) u88 88),Z2746,Z2746⟩⟩,⟨⟨Z244,Z3716,Z244,Z244⟩,⟨Z1383,Z4815,Z1383,Z1383⟩,⟨Z2189,Z5451,Z2189,Z2189⟩,⟨Z2878,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,⟨(R u93 Z1580 93),(R (R Z5074 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),(R Z5627 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,(R Z7162 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z934,Z4208,Z934,Z934⟩,⟨Z1831,(R (R Z5144 u14 14) u78 78),Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z5823 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u126 Z3301 126),(R (R Z7646 u24 24) u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1171 u24 24),Z4692,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2040,Z5267,Z2040,Z2040⟩,⟨(R u126 Z2775 126),Z6538,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨Z1426,Z4846,Z1426,Z1426⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5521,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2934 113),(R Z6850 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4132 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5091 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5698,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z981,Z4314,Z981,Z981⟩,⟨Z1871,(R (R Z5162 u14 14) u78 78),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R Z5907 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3328,(R Z7688 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R (R Z4761 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,Z5306,Z2068,Z2068⟩,⟨Z2801,(R Z6627 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z320,Z3824,Z320,Z320⟩,⟨(R u93 Z1484 93),Z4869,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5547,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z2985 126),(R Z6958 u64 64),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4151 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1730,(R (R Z5109 u14 14) u78 78),Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R Z5727 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 Z3195 126),(R (R Z7506 u24 24) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1005,Z4409,Z1005,Z1005⟩,⟨Z1945,(R (R Z5182 u14 14) u78 78),Z1945,Z1945⟩,⟨Z2659,Z6090,Z2659,Z2659⟩,⟨Z3385,Z7739,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z151,Z3656,Z151,Z151⟩,⟨Z1330,Z4788,Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z5372,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2839 u103 103),(R (R Z6756 u68 68) u74 74),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R u93 Z1528 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z5577,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3011,(R (R Z7083 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z906,(R (R Z4171 u14 14) u78 78),Z906,Z906⟩,⟨Z1788,(R (R Z5127 u14 14) u78 78),Z1788,Z1788⟩,⟨(R u49 Z2528 49),(R Z5789 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3245,(R (R Z7575 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z1065,Z4494,Z1065,Z1065⟩,⟨Z1969,Z5205,Z1969,Z1969⟩,⟨Z2678,(R Z6278 u75 75),Z2678,Z2678⟩,⟨Z3460,Z7804,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨Z2002,Z5248,Z2002,Z2002⟩,⟨(R Z2758 u62 62),(R (R Z6478 u24 24) u88 88),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z257,Z3724,Z257,Z257⟩,⟨(R Z1408 u92 92),Z4823,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2209,(R Z5465 u103 103),Z2209,Z2209⟩,⟨(R Z2888 u88 88),(R (R Z6830 u68 68) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,⟨(R u93 Z1590 93),(R (R Z5078 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z5653,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3047,(R (R (R Z7235 u24 24) u74 74) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z954,(R Z4224 u103 103),Z954,Z954⟩,⟨(R Z1840 u44 44),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2587 49),(R Z5832 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u126 Z3305 126),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z4706,Z1193,Z1193⟩,⟨Z2044,Z5278,Z2044,Z2044⟩,⟨Z2779,(R Z6566 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),Z3767,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1437 u12 12),(R Z4851 u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5531,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2950,(R Z6861 u68 68),Z2950,Z2950⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4136 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5096 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5704,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3080,(R (R Z7345 u75 75) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z985,Z4334,Z985,Z985⟩,⟨(R u45 Z1885 45),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2628,(R (R Z5986 u68 68) u92 92),Z2628,Z2628⟩,⟨Z3337,(R Z7699 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z4765 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2075,Z5326,Z2075,Z2075⟩,⟨Z2815,(R Z6698 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,⟨(R u93 Z1489 93),(R Z4878 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z5554,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u126 Z2990 126),(R (R Z6973 u24 24) u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4156 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z5114 u14 14) u78 78),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z5737,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7510 u24 24) u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z1015 u24 24),Z4424,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1950,(R (R Z5187 u14 14) u78 78),Z1950,Z1950⟩,⟨Z2664,Z6114,Z2664,Z2664⟩,⟨Z3395,(R Z7747 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4795,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2122 109),(R Z5392 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),(R (R Z6771 u68 68) u75 75),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3884,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5061 u14 14) u78 78),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2331 45),Z5585,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R (R Z7108 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨Z921,(R (R Z4176 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1813 u103 103),(R (R Z5131 u14 14) u78 78),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R Z5793 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3260 u125 125),(R Z7622 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u93 Z1082 93),Z4516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,Z5215,Z1974,Z1974⟩,⟨(R u49 Z2693 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3465,(R Z7814 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1145 u88 88),(R Z4630 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z5255,Z2032,Z2032⟩,⟨Z2763,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z266,Z3738,Z266,Z266⟩,⟨(R Z1412 u75 75),Z4829,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2214 u44 44),(R Z5482 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2892 u88 88),(R (R Z6837 u68 68) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z531,(R (R Z4122 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1594 93),(R (R Z5082 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z5671,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3051,(R (R Z7256 u64 64) u74 74),Z3051,Z3051⟩⟩,⟨⟨Z967,Z4244,Z967,Z967⟩,⟨(R u108 Z1849 108),(R (R Z5153 u14 14) u78 78),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2591 49),Z5853,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3318,(R (R Z7664 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R (R Z4753 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,(R Z5287 u103 103),Z2048,Z2048⟩,⟨Z2789,(R Z6598 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z302,Z3794,Z302,Z302⟩,⟨(R u29 Z1471 29),Z4858,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5535,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2966,(R (R Z6873 u64 64) u68 68),Z2966,Z2966⟩⟩,⟨⟨Z750,(R (R Z4142 u14 14) u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5101 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z5716,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u108 Z3086 108),(R Z7371 u75 75),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z991,Z4356,Z991,Z991⟩,⟨(R u109 Z1906 109),(R (R Z5172 u14 14) u78 78),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2646,Z6046,Z2646,Z2646⟩,⟨Z3352,(R Z7708 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1317,Z4771,Z1317,Z1317⟩,⟨(R Z2081 u103 103),Z5339,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2822,(R (R (R Z6719 u24 24) u68 68) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z348 u103 103),Z3857,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1494 93),Z4886,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z5560 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3000,(R (R Z6980 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4163 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R (R Z5118 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z5746,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,(R Z7518 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4444,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1956,Z5195,Z1956,Z1956⟩,⟨Z2670,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2670,Z2670⟩,⟨Z3413,Z7770,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3684,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1360,Z4801,Z1360,Z1360⟩,⟨Z2146,Z5408,Z2146,Z2146⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6805 u64 64) u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z3979 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,(R (R Z7114 u24 24) u88 88),Z3031,Z3031⟩⟩,⟨⟨Z925,(R (R Z4186 u14 14) u78 78),Z925,Z925⟩,⟨Z1818,(R (R Z5135 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u126 Z3292 126),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1101,Z4540,Z1101,Z1101⟩,⟨Z1984,Z5221,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z6426,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3491,(R Z7842 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3542,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1161,(R Z4648 u103 103),Z1161,Z1161⟩,⟨Z2036,Z5262,Z2036,Z2036⟩,⟨Z2770,(R Z6518 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨Z1418,Z4840,Z1418,Z1418⟩,⟨(R Z2241 u75 75),Z5500,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u113 Z2921 113),(R Z6842 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4127 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5087 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5684 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3061,(R (R Z7271 u64 64) u74 74),Z3061,Z3061⟩⟩,⟨⟨Z971,(R Z4284 u103 103),Z971,Z971⟩,⟨Z1856,(R (R Z5158 u14 14) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z5865,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3324,(R (R Z7680 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),(R (R Z4757 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2053,Z5297,Z2053,Z2053⟩,⟨Z2794,Z6618,Z2794,Z2794⟩⟩,⟨⟨Z309,Z3811,Z309,Z309⟩,⟨(R u29 Z1475 29),Z4864,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5539,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u126 Z2979 126),(R Z6907 u74 74),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4146 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1712,(R (R Z5105 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z5720,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u108 Z3095 108),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z998,Z4384,Z998,Z998⟩,⟨Z1936,(R (R Z5177 u14 14) u78 78),Z1936,Z1936⟩,⟨Z2651,Z6062,Z2651,Z2651⟩,⟨Z3359,(R Z7718 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1326,Z4780,Z1326,Z1326⟩,⟨(R u45 Z2089 45),Z5358,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2835,(R (R Z6737 u68 68) u92 92),Z2835,Z2835⟩⟩,⟨⟨(R Z352 u103 103),Z3864,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1501 29),Z4897,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z5565 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3006,(R (R Z6991 u64 64) u92 92),Z3006,Z3006⟩⟩,⟨⟨Z894,(R (R Z4167 u14 14) u78 78),Z894,Z894⟩,⟨Z1763,(R (R Z5122 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R Z5767 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),Z7552,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1042,Z4466,Z1042,Z1042⟩,⟨Z1962,Z5199,Z1962,Z1962⟩,⟨Z2674,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2674,Z2674⟩,⟨Z3424,Z7785,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z4810,Z1375,Z1375⟩,⟨(R Z2159 u44 44),Z5425,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2871,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z421 1),Z3990,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1566 29),(R (R Z5069 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2384 45),Z5604,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3037,(R (R Z7127 u64 64) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z930,Z4196,Z930,Z930⟩,⟨Z1824,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z5810,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3297,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3297,Z3297⟩⟩,⟨⟨Z1114,Z4564,Z1114,Z1114⟩,⟨Z1993,Z5231,Z1993,Z1993⟩,⟨Z2734,(R (R (R Z6449 u24 24) u88 88) u92 92),Z2734,Z2734⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1121 u24 24),(R Z4590 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1999,Z5242,Z1999,Z1999⟩,⟨Z2747,(R (R Z6462 u24 24) u88 88),Z2747,Z2747⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨Z1401,Z4817,Z1401,Z1401⟩,⟨Z2203,Z5453,Z2203,Z2203⟩,⟨Z2880,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4016,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1581 93),(R (R Z5075 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5633,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3044,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4212,Z936,Z936⟩,⟨Z1834,(R (R Z5145 u14 14) u78 78),Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z5827 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u126 Z3302 126),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1172 u24 24),Z4696,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,(R Z5269 u103 103),Z2041,Z2041⟩,⟨Z2776,Z6546,Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),Z3763,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1428,Z4848,Z1428,Z1428⟩,⟨(R u108 Z2274 108),(R Z5524 u103 103),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2939 113),(R Z6854 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4133 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1642 80),(R (R Z5093 u14 14) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u108 Z2473 108),Z5699,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7334 u24 24) u75 75) u88 88),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z982,Z4316,Z982,Z982⟩,⟨(R u45 Z1873 45),(R (R Z5164 u14 14) u78 78),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z5947,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3333,(R Z7689 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3618,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1286 93),(R (R Z4762 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,Z5307,Z2069,Z2069⟩,⟨Z2804,Z6666,Z2804,Z2804⟩⟩,⟨⟨Z321,Z3825,Z321,Z321⟩,⟨(R u93 Z1485 93),Z4872,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z5550,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R (R Z6959 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4152 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1734,(R (R Z5110 u14 14) u78 78),Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R Z5728 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3197 126),(R (R Z7507 u24 24) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z1009,Z4412,Z1009,Z1009⟩,⟨Z1946,(R (R Z5183 u14 14) u78 78),Z1946,Z1946⟩,⟨Z2660,Z6094,Z2660,Z2660⟩,⟨Z3390,(R Z7740 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z153,Z3663,Z153,Z153⟩,⟨Z1342,Z4789,Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R Z5374 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R (R Z6766 u68 68) u75 75),Z2840,Z2840⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5058 u14 14) u78 78),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5578,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3016,(R Z7084 u92 92),Z3016,Z3016⟩⟩,⟨⟨Z907,(R (R Z4172 u14 14) u78 78),Z907,Z907⟩,⟨Z1789,(R (R Z5128 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R Z5790 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3254,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z1070 93),Z4502,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z5207,Z1971,Z1971⟩,⟨Z2679,(R Z6286 u75 75),Z2679,Z2679⟩,⟨Z3462,Z7806,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1142 u88 88),Z4618,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2003,(R Z5250 u103 103),Z2003,Z2003⟩,⟨(R Z2759 u62 62),(R (R Z6482 u24 24) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z259,Z3733,Z259,Z259⟩,⟨(R (R Z1409 u75 75) u92 92),Z4825,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2210 u44 44),Z5469,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2889 u88 88),(R (R Z6831 u68 68) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,⟨(R u93 Z1591 93),(R (R Z5079 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R Z5655 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,(R (R Z7240 u74 74) u92 92),Z3048,Z3048⟩⟩,⟨⟨Z959,Z4228,Z959,Z959⟩,⟨Z1845,(R (R Z5150 u14 14) u78 78),Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R Z5834 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3308,(R (R Z7661 u24 24) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),Z4708,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2045,Z5279,Z2045,Z2045⟩,⟨(R u126 Z2780 126),Z6570,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1468 29),Z4852,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2280 108),Z5532,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2956,(R (R Z6862 u64 64) u68 68),Z2956,Z2956⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4138 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5097 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2481 80),(R Z5709 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3081 108),(R Z7354 u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z986,Z4336,Z986,Z986⟩,⟨(R u45 Z1886 45),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2633,(R Z6006 u68 68),Z2633,Z2633⟩,⟨Z3339,(R Z7703 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z4767 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2077 u103 103),Z5330,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2817,Z6702,Z2817,Z2817⟩⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,⟨(R u93 Z1490 93),(R Z4879 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5555,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z2991 126),(R (R Z6974 u24 24) u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R (R Z5115 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5739,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z1019,Z4426,Z1019,Z1019⟩,⟨Z1951,(R (R Z5189 u14 14) u78 78),Z1951,Z1951⟩,⟨Z2665,Z6118,Z2665,Z2665⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3677,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4796,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨Z2133,(R Z5393 u103 103),Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6773 u68 68) u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3885,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1553,(R (R Z5062 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3026,(R (R Z7110 u24 24) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z922,(R (R Z4178 u14 14) u78 78),Z922,Z922⟩,⟨(R Z1814 u103 103),(R (R Z5132 u14 14) u78 78),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5795 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3261 u125 125),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u93 Z1083 93),Z4520,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z5216,Z1975,Z1975⟩,⟨Z2705,(R (R Z6402 u24 24) u88 88),Z2705,Z2705⟩,⟨Z3467,(R Z7816 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z4634 u103 103),Z1146,Z1146⟩,⟨Z2033,Z5258,Z2033,Z2033⟩,⟨Z2764,(R (R (R Z6491 u24 24) u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z270,Z3739,Z270,Z270⟩,⟨Z1414,Z4834,Z1414,Z1414⟩,⟨(R u108 Z2217 108),Z5489,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2893,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4123 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1595 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R Z5672 u103 103),Z2435,Z2435⟩,⟨Z3052,(R Z7257 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z968,Z4252,Z968,Z968⟩,⟨Z1850,(R (R Z5154 u14 14) u78 78),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z5857,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,(R (R Z7665 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R (R Z4754 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2049,(R Z5288 u103 103),Z2049,Z2049⟩,⟨Z2790,(R Z6599 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z305,Z3799,Z305,Z305⟩,⟨(R u29 Z1472 29),Z4859,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5536,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u126 Z2973 126),(R (R Z6883 u64 64) u68 68),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4143 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5102 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),(R Z5717 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3089,(R (R Z7376 u64 64) u75 75),Z3089,Z3089⟩⟩,⟨⟨Z992,Z4366,Z992,Z992⟩,⟨(R Z1920 u103 103),(R (R Z5173 u14 14) u78 78),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2647,Z6050,Z2647,Z2647⟩,⟨Z3353,(R Z7709 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z4775,Z1321,Z1321⟩,⟨Z2082,Z5347,Z2082,Z2082⟩,⟨Z2828,(R (R Z6720 u68 68) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R Z349 u103 103),Z3860,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1496 93),Z4888,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z5561 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3003,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4164 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z5751,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3232 u64 64),(R (R Z7521 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4450,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1957,Z5196,Z1957,Z1957⟩,⟨Z2671,(R Z6194 u74 74),Z2671,Z2671⟩,⟨Z3417,Z7772,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3686,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1368,Z4803,Z1368,Z1368⟩,⟨Z2156,Z5409,Z2156,Z2156⟩,⟨Z2867,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z3980 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1557 29),(R (R Z5066 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5600 u103 103),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3032,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨Z926,(R (R Z4187 u14 14) u78 78),Z926,Z926⟩,⟨Z1819,(R (R Z5137 u14 14) u78 78),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u126 Z3293 126),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z1102,Z4542,Z1102,Z1102⟩,⟨Z1987,Z5223,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z6434,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z2037,Z5263,Z2037,Z2037⟩,⟨(R u126 Z2771 126),(R Z6526 u92 92),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z285,Z3759,Z285,Z285⟩,⟨Z1420,(R Z4841 u103 103),Z1420,Z1420⟩,⟨(R u108 Z2269 108),Z5502,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u113 Z2927 113),(R Z6846 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4128 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5088 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5686 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3067,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z972,Z4294,Z972,Z972⟩,⟨(R u108 Z1858 108),(R (R Z5159 u14 14) u78 78),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),Z5867,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3325,(R (R Z7683 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z61,Z3614,Z61,Z61⟩,⟨(R u29 Z1260 29),(R (R Z4758 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2054,Z5302,Z2054,Z2054⟩,⟨Z2795,Z6622,Z2795,Z2795⟩⟩,⟨⟨Z310,Z3817,Z310,Z310⟩,⟨(R u29 Z1476 29),Z4865,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2289 108),Z5541,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2982,(R (R Z6916 u64 64) u74 74),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4147 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1723,(R (R Z5106 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z5721,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3100 u92 92),(R (R Z7502 u24 24) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z999,Z4386,Z999,Z999⟩,⟨Z1937,(R (R Z5178 u14 14) u78 78),Z1937,Z1937⟩,⟨Z2652,Z6066,Z2652,Z2652⟩,⟨Z3375,(R (R Z7722 u64 64) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z4783,Z1327,Z1327⟩,⟨(R u45 Z2090 45),Z5362,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2836 u103 103),(R Z6740 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u29 Z1502 29),Z4898,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5569,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3007,(R Z7000 u64 64),Z3007,Z3007⟩⟩,⟨⟨Z900,(R (R Z4168 u14 14) u78 78),Z900,Z900⟩,⟨Z1765,(R (R Z5123 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,(R Z5200 u103 103),Z1963,Z1963⟩,⟨Z2675,(R Z6258 u75 75),Z2675,Z2675⟩,⟨Z3427,(R Z7786 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3691,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z4812,Z1380,Z1380⟩,⟨(R u108 Z2164 108),Z5434,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2872,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z452 65),Z3992,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1567 29),(R (R Z5070 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z5612,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,Z7129,Z3038,Z3038⟩⟩,⟨⟨Z931,Z4200,Z931,Z931⟩,⟨Z1825,(R (R Z5141 u14 14) u78 78),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z5811,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3298,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3298,Z3298⟩⟩,⟨⟨(R Z1116 u24 24),Z4568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1994,Z5232,Z1994,Z1994⟩,⟨Z2737,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2737,Z2737⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37836 ok37836)
