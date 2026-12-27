import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s30176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 1753174) (lf 15369412773) (lf 15369412773)) (node (lf 17114325175) (lf 698140415144149006) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143286557491204) (lf 3473717) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 7822284264148849655836) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1130494776941264932) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 8707655926492527198244) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 138550008840236) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757064) (lf 891820488761327684) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107217) (lf 9445804919216218685488) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 138549069316126) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9372081008709192351820) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1153059509289091182) (lf 6510321749) (lf 6510321749)) (node (lf 17248985321) (lf 140753461313646) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 7084252369413516525592) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 1130531059349127182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 8560027921910960783380) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 7527055295275178770462) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 792724804284579878) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 129753378816036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 9298023803242437673012) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 1153059506470518852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107209818288) (lf 140749837434936) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101165338640520) (lf 105564793733166) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 101164197019656) (lf 14832803997) (lf 14832803997)) (lf 2072701))) (node (node (node (lf 11074183301) (lf 3277077) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 7896071238244798824472) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 10403086356) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 127553281785876) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 3375445) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 1130537658029604902) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 114360350015526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9298059838636526469184) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 16846028880) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 8707908145663846449220) (lf 16443662549) (lf 16443662549))) (node (node (lf 990895282651873420) (lf 131953475846196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107765) (lf 1130538755527983112) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 78074720927756) (lf 17114587295) (lf 17114587295)) (lf 115457138711704186634616894))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 1130504671606538262) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908965) (lf 108861718052886) (lf 1908965) (lf 1908965))) (node (node (lf 783713206178758790) (lf 3178857) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 8855220876281263800364) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 1071953478740197424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913457) (lf 8781541988576371720240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615582834823) (lf 116558702215196) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 9371954901322555981888) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827037) (lf 16846323828) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 127557308317776) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813785) (lf 123158187999296) (lf 6509813785) (lf 6509813785)) (node (lf 4362592311) (lf 936833944040112140) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 9445615748240659480588) (lf 942183) (lf 942183)) (lf 70927023611969)))) (node (node (node (node (lf 155655) (lf 141304224555201) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 2080894) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 1130494775464869902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3473719) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 9298023790048298139676) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 891802896575283236) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 8707691955289546227748) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 3277175) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 7084369475098456277038) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 13154607172) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 9076680890955053170744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759301641) (lf 100067101294636) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515673) (lf 138553498501216) (lf 1515673) (lf 1515673)) (node (lf 6241820749) (lf 9445372551661757775880) (lf 6241820749) (lf 6241820749)) (lf 140753999134952))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 7084261376612771282968) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620096901296) (lf 1107970730014720014) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 9445525680646158417940) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9371729702649489375262) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167996939) (lf 891803996086911014) (lf 5167996939) (lf 5167996939)) (node (lf 8855504637150434525356) (lf 96768163708966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 3473791) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 7527136373262611120182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 16845946950) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 8560181070686570725444) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 116559910174766) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 1130511267736879112) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (lf 114852675792889672658288700))) (node (node (node (lf 1105927) (lf 3473693) (lf 1105927) (lf 1105927)) (node (lf 15637881009) (lf 9371810764144247308312) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 1071941933398343700) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 9445777882225291624468) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3408215) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 8855355976573503766558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 1130504673351368752) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144046262788374758) (lf 140748629475366) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 9371864829330008408128) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1071971070926241872) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 114362497499206) (lf 16980549813) (lf 16980549813))) (node (node (lf 86441664369572064459407374) (lf 109963377180726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 1130484879725854732) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695248) (lf 90169349013516) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 140204310388959))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 6641602571436743295004) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117661167575174) (lf 1130512368188047382) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449976939) (lf 9445624760937472376854) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3309929) (lf 95668115988614) (lf 95668115988614)) (node (lf 132504104607919) (lf 9297969755648862617644) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 1107982275759226928) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 8781587024572645507120) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 112163608428616) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 17181925504) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 135253889826896) (lf 17114783927) (lf 17114783927))) (node (node (lf 6510092317) (lf 112163608428616) (lf 6510092317) (lf 6510092317)) (node (lf 4228309039) (lf 1044920335097200652) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 114358605185036) (lf 1925349) (lf 1925349)) (lf 70926084087873)))) (node (node (node (node (lf 1138821) (lf 141303419248833) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 139652204838996) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 70922862534705) (lf 1130511268139532302) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 3277113) (lf 13490004101) (lf 13490004101)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1044925283906158628) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 107763145932836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371656237074) (lf 3219847) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864341) (lf 7822284274044454305838) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1130533261996294212) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 8707755016679445807160) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410057) (lf 1409068) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558540946620442) (lf 9372026976508780085344) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 82472499068936) (lf 6241755165) (lf 6241755165)) (lf 140753999036600))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 7527046284777389129752) (lf 11879637129) (lf 11879637129)) (node (lf 55531042086981) (lf 747682760227078164) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887652997285959254020) (lf 3227975) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524510351) (lf 7527091324072197799966) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772246155) (lf 11141341222) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 107763280150566) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 86871619387416) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 1071965573368102982) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1130517864806744072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 129751499767816) (lf 8523604055) (lf 8523604055)) (lf 9445872513900345131228))) (node (node (node (lf 4764803079) (lf 3490079) (lf 4764803079) (lf 4764803079)) (node (lf 1044936280432230564) (lf 131951596797976) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026937276696404100) (lf 1130538756333289492) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282160193960349040712) (lf 7305658333195195957270) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 131951999451166) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 1130512369932877872) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144046262788341934) (lf 8707691961886615994416) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 131954281152576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 1130538760359821392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 130855172161606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999886538786652302) (lf 123157516910646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 91268860657676) (lf 123709958095056) (lf 123709958095056)) (lf 9445881521099197104318))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 95667980976156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1044920335768289302) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 130851950936086) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174817457) (lf 8855301941074556616748) (lf 16174817457) (lf 16174817457)) (node (lf 1513271052884082760) (lf 1130512370469748792) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084153425) (lf 127555160834096) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6715326495144419672198) (lf 100066161770526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 131955086458956) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 1099005862830047336) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 129757942218856) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1315079681447600132) (lf 139651399532616) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341871) (lf 1071941932861472780) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (lf 141304359002305)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 1130517865209397262) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547813) (lf 8781713106670514438158) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3522875) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 6420241643651337650206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107132035209) (lf 1071946881670430756) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091565) (lf 108862657576996) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 138550143057966) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130537660042870852) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 8707800052675719594040) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715094446217) (lf 138550008840236) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 91268592222216) (lf 16980386013) (lf 16980386013)) (lf 2072827))) (node (node (node (lf 13221568645) (lf 3211535) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 7084369463003828371480) (lf 15637733513) (lf 15637733513)) (node (lf 11953940565910847266820) (lf 882790749048438804) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257831) (lf 9445624759837960749076) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3391821) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015240155279) (lf 7527136360068471586846) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 1130533259983028262) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 8560181054193896308774) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309074) (lf 100065759117336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 116560447045686) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1107994370387132486) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 130855037943876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127663780156267462668) (lf 112162266251316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130531058946473992) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 8707908112678497615880) (lf 17114603743) (lf 17114603743)) (lf 9335178535360133824700))) (node (node (node (lf 2617434119) (lf 3227941) (lf 2617434119) (lf 2617434119)) (node (lf 1044936280432214152) (lf 9372026936926361485336) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47833655336967) (lf 747682760361295894) (lf 47833655336967) (lf 47833655336967)) (node (lf 16175145191) (lf 7231952421693516349462) (lf 16175145191) (lf 16175145191))) (node (node (lf 1215997189164187654) (lf 3490145) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1369155862660497452) (lf 8855401012569777553438) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130306960629957) (lf 16845766704) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946257) (lf 7674737344151785357360) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118207768879251) (lf 105563585773596) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 9298113881832055013440) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 16846258284) (lf 761939) (lf 761939)) (node (lf 65427854778423) (lf 8707908146763358076998) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 2080612377) (lf 109964048269376) (lf 2080612377) (lf 2080612377)) (node (lf 16980091053) (lf 882790748511567884) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652176) (lf 9445525676248111906828) (lf 140752589652176) (lf 140752589652176)) (lf 70927023841377))) (node (node (node (lf 40133852209157) (lf 3211569) (lf 40133852209157) (lf 40133852209157)) (node (lf 90671650296583557193433100) (lf 7527091322972686172188) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 1130537656955863062) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 91270471270436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3375473) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 1071957876786708536) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225898279995991998988336) (lf 135251742343216) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7896026205551489900678) (lf 1294366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 9298113888429124780108) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 1130534364192292972) (lf 2056395) (lf 2056395)) (node (lf 16577896633) (lf 130857722298476) (lf 16577896633) (lf 16577896633))) (node (node (lf 12148121765) (lf 131955086458956) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 1107970729880502284) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 9445795892225754628108) (lf 7852597349) (lf 7852597349)) (lf 141304358904033))))) (node (node (node (node (node (lf 90117) (lf 17249050817) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 1835104) (lf 15369281669) (lf 15369281669)) (node (lf 12819226783) (lf 738675560569667598) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 96766553096206) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989885655097350) (lf 3359031) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 97318390292621) (lf 7896071240443822080028) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 792723704772952100) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 7231952429390097743908) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944596496403) (lf 3309941) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 8855392013067104190508) (lf 16308920467) (lf 16308920467)) (node (lf 131956429430988) (lf 1130512371275055172) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107185) (lf 7305793459875714990136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301653) (lf 139648580960286) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 138552693194836) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 76974940848136) (lf 6510321741) (lf 6510321741)) (node (lf 17248985273) (lf 140753863966836) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 7526974227183351070744) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 1071941932995690510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 7674638249566820237332) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 95668115193886) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476249747592) (lf 1130504672680280102) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 130852890460196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657349) (lf 3383707) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 9371864822732938641460) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 936857584546742342) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464106941382832) (lf 9445777902016500924472) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101165338624136) (lf 109962840309806) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056383) (lf 1130493675550572552) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 107761266884616) (lf 16980353229) (lf 16980353229)) (lf 70926889558125))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (node (lf 15637880997) (lf 8265006119719660945432) (lf 15637880997) (lf 15637880997)) (node (lf 125908377215173) (lf 16845537300) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 112160789856286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 1107976778201088038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 127554489745446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 17044108140563) (lf 116558433779736) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 112163071557696) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1044949473161969744) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 8781713136357328388164) (lf 16443662517) (lf 16443662517))) (node (node (lf 8117414155484147122316) (lf 138550545711156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1153006725885853704) (lf 4094009373) (lf 4094009373)) (node (lf 1144037465621446814) (lf 6051198665889813790732) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 115457138711704186097745982))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 882790749182656534) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175145161) (lf 8560181045397803286550) (lf 16175145161) (lf 16175145161))) (node (node (lf 86871016292486) (lf 3211625) (lf 86871016292486) (lf 86871016292486)) (node (lf 132503030849709) (lf 7084360466799689891884) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 1130534360165761072) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202545) (lf 9445624775231123537968) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118207768879239) (lf 123155772080156) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 9298239982621621616704) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 16510050422) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 129756331606096) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092319) (lf 131954281152576) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 1130517865075179532) (lf 4362592303) (lf 4362592303)) (node (lf 942187) (lf 108861046964236) (lf 942187) (lf 942187)) (lf 70926889525345)))) (node (node (node (node (lf 155659) (lf 17248952545) (lf 155659) (lf 155659)) (node (lf 1324087980348203014) (lf 123159530176596) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1581121) (lf 792718756098211854) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9445615749340171108366) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3178809) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577765) (lf 7527172387765978988572) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 1130512369127571492) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639757) (lf 9076626836764408348708) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801155093) (lf 3342711) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 7379517380278345973806) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 16845930564) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 9445615772429915291704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677893641) (lf 105564659515436) (lf 1677893641) (lf 1677893641)) (node (lf 499763) (lf 138554572243056) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 81372987424776) (lf 8389369941) (lf 8389369941)) (lf 1153056760913526968))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 7526983234382605828120) (lf 11208532105) (lf 11208532105)) (node (lf 1613893) (lf 1130538755930636302) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 7674674278363839266836) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 3342661) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486246156249423882) (lf 1130512369261789222) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 9298240007368015970476) (lf 7231952430489609371686) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1044943975603830854) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 9002902928456405270596) (lf 16443662547) (lf 16443662547))) (node (node (lf 221203) (lf 117659421818926) (lf 221203) (lf 221203)) (node (lf 1400987) (lf 891797947497889800) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 114358336749576) (lf 6510338135) (lf 6510338135)) (lf 114852675792889672121417788))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 15637815433) (lf 112160387203096) (lf 15637815433) (lf 15637815433)) (node (lf 1026937276964864197) (lf 1130534358286712852) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129454243913) (lf 9445795896623801139220) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 918828892453707914) (lf 3424599) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 882802294390292528) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762366017710) (lf 8707908129171172032550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 138548666662936) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 1130534362313244752) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547861) (lf 8707800060372300988486) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014031999119) (lf 112162400469046) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 9445471633052583362572) (lf 141302345490641) (lf 141302345490641)) (lf 9445881521099734106334))) (node (node (node (lf 13355835527) (lf 3326247) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 126457260597382) (lf 936833944711200790) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040960235) (lf 114359276273686) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3342697) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953460909) (lf 9297978762848117375020) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 1153018272033013808) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 9002947953457562779696) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 7822338331533634011208) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1130533264412213352) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 140751448047696) (lf 16577781975) (lf 16577781975))) (node (node (lf 6510092313) (lf 1638472) (lf 6510092313) (lf 6510092313)) (node (lf 4228309023) (lf 1130531059214909452) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 8707800028486463782924) (lf 1990885) (lf 1990885)) (lf 17249067261)))) (node (node (node (node (lf 1204357) (lf 9482770506746634698944) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 131956428636256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8657575993) (lf 891797947900542990) (lf 8657575993) (lf 8657575993)) (node (lf 15906676933) (lf 130851414065166) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490135177) (lf 3359035) (lf 13490135177) (lf 13490135177)) (node (lf 6936768500368374268044) (lf 131951865233436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 1130531060825522212) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 8560172045895129923620) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 8855301942174068244526) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1071964473856475204) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 8781541992974418231352) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564861) (lf 9372081019704308629600) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (lf 140753864818872))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 94568200896536) (lf 15637815463) (lf 15637815463)) (node (lf 46734412128261) (lf 1130494775867523092) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3293511) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221931) (lf 8855256897381701435422) (lf 131403519221931) (lf 131403519221931)) (node (lf 128656552321162) (lf 16845684774) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826572574767) (lf 8707745999584586399782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 8855337975369133785142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1130534361642156102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16309182643) (lf 8707800059272789360708) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 130851011411976) (lf 6376054815) (lf 6376054815)) (lf 9445872513900345131196))) (node (node (node (lf 1543626759) (lf 3244321) (lf 1543626759) (lf 1543626759)) (node (lf 1044931881714614408) (lf 138548666662936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026937276964839556) (lf 1153006726691160084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1621353597059760200) (lf 7674638250666331865110) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750411) (lf 3318163) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695688749) (lf 138549069316126) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 936845489918836784) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 9445561724836340236336) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546404981246148614) (lf 95667980976156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 138551351017536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 15570526312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 134153707094086) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459926) (lf 131953610063926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 1130494775330652172) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 8707610877302113878028) (lf 140752589668572) (lf 140752589668572)) (lf 9408965512754617893054))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 7527082315773431414812) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 1130531059885998102) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 140747555733526) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 9298023798844391161900) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756684) (lf 936849887965347896) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 70926084153393) (lf 129754184122416) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7895918115861830975622) (lf 105563719991326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515703) (lf 138552156323916) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 130857453863016) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1315106070263595045) (lf 1671244) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 8523341855) (lf 1130534357749841932) (lf 8523341855) (lf 8523341855)) (node (lf 133056612319460) (lf 130851279847436) (lf 133056612319460) (lf 133056612319460)) (lf 17249067249)))) (node (node (node (node (lf 80273610948740) (lf 3293443) (lf 80273610948740) (lf 80273610948740)) (node (lf 12282290311) (lf 139654083887216) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 10403037198) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 3350935) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747652) (lf 1130534359360454692) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057627309) (lf 8560181053094384680996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235091) (lf 3473789) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 9371900848231422787630) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1107993270875504708) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 9445669815625443835960) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 1130480481410842632) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 9445480638052814864392) (lf 15101304989) (lf 15101304989)) (lf 2089211))) (node (node (node (lf 10000375941) (lf 3244303) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 7527136356769936703512) (lf 12416589989) (lf 12416589989)) (node (lf 11953940565911115702276) (lf 891797948303196180) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577847527) (lf 114359142055956) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3457357) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458762415) (lf 105563719991326) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 1071947981182058534) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 8707755006783841157158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230218758660702340) (lf 105563317338136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508503) (lf 131953610063926) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 1130538759688732742) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 134153572876356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 846763051944411276) (lf 1474612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389140541) (lf 1130533257969762312) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 9445795890026731372552) (lf 15101321375) (lf 15101321375)) (lf 2089087))) (node (node (node (lf 4764917767) (lf 3260709) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558448218118) (lf 1130494776001740822) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1908967) (lf 101165136543766) (lf 1908967) (lf 1908967))) (node (node (lf 1215997190170861574) (lf 3514795) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369155863667154990) (lf 9372026940224896368670) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121509793800333) (lf 1044931880975925296) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946225) (lf 108863462883376) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 87421443301511) (lf 109961632350236) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 9371900858127027437632) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 15973179502) (lf 761931) (lf 761931)) (node (lf 13798732086116386390070) (lf 8781695123058330501190) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 4362330141) (lf 112163071557696) (lf 4362330141) (lf 4362330141)) (node (lf 16980091037) (lf 1130511268005314572) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 7305793435686459179020) (lf 843877) (lf 843877)) (lf 70927023841345))) (node (node (node (lf 1188963496369373188) (lf 3244337) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90673421238059478307651620) (lf 7379562406379015110684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 1130538756467507222) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 6789194542823244169252) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161207443) (lf 3408241) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9298077842039919706156) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 1130534360702631992) (lf 132506252353741) (lf 132506252353741)) (node (lf 111225898279995991730552880) (lf 140749300564016) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7896026205551422750854) (lf 116558836432926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 9371900864724097204300) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 1130537662727225452) (lf 1663131) (lf 1663131)) (node (lf 17249001705) (lf 134156257230956) (lf 17249001705) (lf 17249001705))) (node (node (lf 11611185285) (lf 138552156323916) (lf 11611185285) (lf 11611185285)) (node (lf 17114341567) (lf 1130538755796418572) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 9445831921022773657612) (lf 7047258181) (lf 7047258181)) (lf 141304358904001))))) (node (node (node (node (node (lf 155653) (lf 141304224686305) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1966192) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1130493675953225742) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 8707655914397899292686) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989885655097348) (lf 3408183) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130303739125901) (lf 8265006121918684200988) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 828752501791981604) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091627) (lf 7305739405685070168100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509587) (lf 3162487) (lf 46731190509587) (lf 46731190509587)) (node (lf 1089971177462849682) (lf 9298239971626505338924) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131956429430984) (lf 936856485035114564) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192074449) (lf 107764488110136) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910025) (lf 95669054717996) (lf 1677910025) (lf 1677910025)) (node (lf 1581241) (lf 139652204838996) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 9445363544462503018504) (lf 8389402717) (lf 8389402717)) (node (lf 16443580601) (lf 140753998184566) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 85772107743256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620231151792) (lf 1130534357884059662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 96766955749396) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 8855220868584682405918) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249731208) (lf 882796796832153638) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298240007368016167116) (lf 140748495257636) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339658901) (lf 3408255) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130517868967493702) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818463007429755056) (lf 9445795916415010439224) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 112161863598126) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 1130494775062216712) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 8707745983091911983112) (lf 14832738461) (lf 14832738461)) (lf 114852675792889672658419804))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 8855301930079440338968) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 1044920335634071572) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 130851816718356) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3424597) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 7822338308443889827870) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 1130538757541249062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 129753513033766) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238247673875) (lf 117657945423896) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 7822338327135587500096) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1130531063778312272) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549861) (lf 9445795923012080205892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 698136016963354636) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 8707529812508821061644) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718))) (node (node (node (lf 13355786375) (lf 3227943) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 1130511268676403222) (lf 127008023044231) (lf 127008023044231)) (node (lf 1974505) (lf 8707754997987748134934) (lf 1974505) (lf 1974505))) (node (node (lf 95667109314694) (lf 3228009) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953460911) (lf 7527082324569524437036) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 1098975076504469552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 114361021104176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 131951865233436) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 9372026958916594040896) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 16846340214) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 130855843250256) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362313753) (lf 138551351017536) (lf 4362313753) (lf 4362313753)) (node (lf 4362592287) (lf 10403020812) (lf 4362592287) (lf 4362592287)) (node (lf 1594336947366314084) (lf 8707754992490189996044) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 70926889525313)))) (node (node (node (node (lf 1161938600137375748) (lf 17248952513) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1324114369164197927) (lf 131955623329876) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8657575999) (lf 828747553117241358) (lf 8657575999) (lf 8657575999)) (node (lf 15638241477) (lf 108861181181966) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3211577) (lf 10268778629) (lf 10268778629)) (node (lf 103915728511117) (lf 8855355975473992138780) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035271) (lf 11007123492) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 9445561718239270469668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 7822239238048180518958) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1044942876092203076) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 108863999754296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410069) (lf 109962706092076) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 139654889193596) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (lf 140753999134904))) (node (node (node (lf 2483200005) (lf 3260681) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 86871619387416) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 1153006726288506894) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 101165002326036) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3162439) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 98966650126366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 936839992360697894) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 9445561719338782097446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 1130531063107223622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 9076689904751377694788) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 123156980039726) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 8707800026287440527368) (lf 8523620447) (lf 8523620447)) (lf 114852565098911132447113276))) (node (node (node (lf 1543577607) (lf 3522845) (lf 1543577607) (lf 1543577607)) (node (lf 15637880969) (lf 7822338305145354944536) (lf 15637880969) (lf 15637880969)) (node (lf 954875284611965060) (lf 1098963531162615828) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13282160193960349040712) (lf 9445804903823055896596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046286980775231620) (lf 3490135) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 1130511270421233712) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 7674674293757002055728) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832447000599) (lf 139648178307096) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 117660629778496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 1098992668690514000) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547829) (lf 127556637229126) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 1490998) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 738675560435449868) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 7231871351402665394188) (lf 141302345474257) (lf 141302345474257)) (lf 9445881521099734106302))) (node (node (node (lf 11208417415) (lf 3375405) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 94568469331996) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035945575462789254) (lf 10403102742) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726091) (lf 127553416003606) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 105564659515436) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 882806692436803640) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186161) (lf 9076734929752535203888) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 9445795929609149972560) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089473536032792) (lf 117661166649416) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8523341879) (lf 1062934733606715404) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 9002947933666353479692) (lf 1925351) (lf 1925351)) (lf 141304359002353)))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (node (lf 8657575985) (lf 1130512367651176462) (lf 8657575985) (lf 8657575985)) (node (lf 15906676901) (lf 140747018862606) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 3391803) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 138548935098396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1062939682415673380) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 8707745998485074772004) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 9371810776238875213870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130534361507938372) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 9445624779629170049080) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101715094462613) (lf 123156845821996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 9372081028500401651824) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 9445471630853560107016) (lf 15101305045) (lf 15101305045)) (lf 1024123))) (node (node (node (lf 10000343173) (lf 3244301) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 95667712540696) (lf 12416508041) (lf 12416508041)) (node (lf 11953868503918762827780) (lf 792718756500865044) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16577798375) (lf 9445615752638705991700) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524477583) (lf 9297978755151535980574) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1044926383417786406) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 9445615762534310641702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6641530511650192507012) (lf 95667712540696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1098987171132375110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 127556503011396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 16845438984) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 135249057988616) (lf 8523603999) (lf 8523603999)) (lf 9445872513900345000124))) (node (node (node (lf 2617368583) (lf 3178789) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279761125512) (lf 139648178307096) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 1153002877058244628) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800392) (lf 96767089967126) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 139648580960286) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 1130517867491098672) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 107763951239216) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 16846225512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260759) (lf 135253218738246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459918) (lf 138550679928886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 792718755963994124) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942032) (lf 9445480640251838119948) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 2105473))) (node (node (node (lf 1122313) (lf 3506479) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 98966515908636) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 1130533258909286422) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 8781713111068560949270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 12349300792) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129454063665) (lf 130853695766576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551489900690) (lf 109961766567966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 139651667968076) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1108013062084804712) (lf 2056403) (lf 2056403)) (node (lf 17249001717) (lf 135255500439656) (lf 17249001717) (lf 17249001717))) (node (node (lf 1315106069726666756) (lf 116561923440716) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575607) (lf 1098963530625744908) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 140746884644876) (lf 1876069) (lf 1876069)) (lf 17249067233)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 139654889193596) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 16845488142) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041038983332) (lf 6125057704176870785044) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 9297933719155262193694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936859236700815496) (lf 1130537657895387172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590605) (lf 114360215797796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 7527136372163099492404) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 1130538759554515012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014896) (lf 127555697705016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84122707067016) (lf 98967723868206) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564851) (lf 698139315229851656) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 96766150443016) (lf 14832804045) (lf 14832804045)) (lf 2056435))) (node (node (node (lf 11074117765) (lf 3391763) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 105563317338136) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 1130512368053829652) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 8707800032884510294036) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3490125) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 8265006123018195828766) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 1130534359494672422) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 8781541983078813581350) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7822230220957683957892) (lf 109961363914776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 1153059506604736582) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 135253084520516) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 1071941932593037320) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 9445804897225986129928) (lf 17114587351) (lf 17114587351)) (lf 70927023792239))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504451858438) (lf 792718756635082774) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16175145189) (lf 9445561710542689075222) (lf 16175145189) (lf 16175145189))) (node (node (lf 96217938911371) (lf 3195235) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155863667154988) (lf 7084333445201925619756) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130305886822541) (lf 1130531061630828592) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084202601) (lf 8560181059691454447664) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 100615985504407) (lf 112160655638556) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 8855446067257749012544) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 16846274670) (lf 778315) (lf 778315)) (node (lf 13798700558169410289718) (lf 8781713137456840015942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6509813789) (lf 1572928) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808193998979228) (lf 891797947766325260) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876645) (lf 107761535320076) (lf 876645) (lf 876645)) (lf 70927023743073))) (node (node (node (lf 9740205143286557491204) (lf 3391797) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 7527136358968959959068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 1153059503383511062) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 7305703376888051138596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 3482023) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 1130538758749208632) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 9003074054247129382960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9371909871923351961676) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 1130537662861443182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001657) (lf 135255768875116) (lf 17249001657) (lf 17249001657))) (node (node (lf 15369347237) (lf 139651667968076) (lf 15369347237) (lf 15369347237)) (node (lf 12819292335) (lf 1153006726154289164) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 6789140487533087719438) (lf 7047258149) (lf 7047258149)) (lf 141304358772929))))) (node (node (node (node (node (lf 90119) (lf 141304224686273) (lf 90119) (lf 90119)) (node (lf 1026919682631049348) (lf 2064508) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325151) (lf 747682759824424974) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 9445561706144642564110) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778631) (lf 3424567) (lf 10268778631) (lf 10268778631)) (node (lf 103915728511141) (lf 8855301932278463594524) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 882795697320525860) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 101166076067876) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 9372026947921477763116) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 1130517868833275972) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419363537) (lf 8707746009480191049784) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410071) (lf 98967589650476) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 139652339056726) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 78074452492296) (lf 6510321693) (lf 6510321693)) (node (lf 17248886969) (lf 8781713156148537688168) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8264843990133075312664) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231119024) (lf 1098963530759962638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 8707655917696434176020) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 9297942726354516951070) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 1130511269750145062) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368016167084) (lf 8707908128071660404772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 7379562420672666271798) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 13288824902) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 108864805060676) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 1425454) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 882790748243132424) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 9445615746041636225032) (lf 16980353181) (lf 16980353181)) (lf 114852675792889672658419772))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 9298023787849274884120) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 1130531059751780372) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 140747421515796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3359063) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781442908838841073806) (lf 7896125284738862252062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 1153012774474874918) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 130853024677926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830433718291) (lf 123155503644696) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968418967) (lf 9298077853035035983936) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1130533262801600592) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549845) (lf 9445831951809099235396) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563215) (lf 105565330604086) (lf 2080563215) (lf 2080563215)) (node (lf 8389107741) (lf 698139315498287116) (lf 8389107741) (lf 8389107741)) (node (lf 8657838161) (lf 6789140486433576091660) (lf 8657838161) (lf 8657838161)) (lf 141304358953199))) (node (node (node (lf 10134610055) (lf 3260711) (lf 10134610055) (lf 10134610055)) (node (lf 15771984011) (lf 9371657643955939688476) (lf 15771984011) (lf 15771984011)) (node (lf 126458200129735) (lf 891797948437413910) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908937) (lf 8781541974282720559126) (lf 1908937) (lf 1908937))) (node (node (lf 95668115988618) (lf 3260777) (lf 95668115988618) (lf 95668115988618)) (node (lf 16174686383) (lf 8855247897879028072492) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 1130537658700693552) (lf 1712209) (lf 1712209)) (node (lf 70926084186217) (lf 8707800048277673082928) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 9372081002112122585152) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 17181139072) (lf 2056413) (lf 2056413)) (node (lf 17114783959) (lf 134154378182736) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509797401) (lf 139650862661696) (lf 6509797401) (lf 6509797401)) (node (lf 8523358271) (lf 16845471756) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 9445624755439914237964) (lf 1892581) (lf 1892581)) (lf 70926889394241)))) (node (node (node (node (lf 1106053) (lf 17248821441) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 138552693194836) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4362543153) (lf 882790748645785614) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 127552879132686) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3227961) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577741) (lf 9298077833243826683932) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614601) (lf 16845668388) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 7305793448880598712356) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 9371765740242601426990) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1130531062973005892) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347153) (lf 8560181064089500958776) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759285257) (lf 112161729380396) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 9298240000213807661152) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 7305586267904576503816) (lf 8389369933) (lf 8389369933)) (lf 135256306679992))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 8264852997332330070040) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692805) (lf 738675560972320788) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798631) (lf 9445561709443177447444) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 8855247890182446678046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 7305793449980110340134) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 9371810780636921724982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 1130533262130511942) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 9445624786226239815748) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 131953073193006) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 936833943771676680) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079)) (lf 141304224719085))) (node (node (node (lf 2617319431) (lf 3359007) (lf 2617319431) (lf 2617319431)) (node (lf 828759099600830600) (lf 9371864807339775852568) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026932878649892996) (lf 1107970730417373204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621357445551800420) (lf 90170020102166) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 117658348077086) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 891809493645049904) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374702) (lf 101166881374256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650327059) (lf 86871887822876) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 1130537660848177232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443416757) (lf 129755660517446) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 116560447045686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123837) (lf 1130493675819008012) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 7305658327697637818380) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881521099733975230))) (node (node (node (lf 13355901063) (lf 3391789) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 9297933718055750565916) (lf 24741897609229) (lf 24741897609229)) (node (lf 126458200121478) (lf 16845553686) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726059) (lf 129752439291926) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 891813891691561016) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 9445669811227397324848) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 117661435084876) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 16577650871) (lf 9445831958406169002064) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 131954818023496) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1130533258238197772) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (lf 141304359002337)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 139653010145376) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 936833944174329870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 8707908115977032499214) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3473723) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 139648446742556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 1130533259848810532) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 9445615761434799013924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 117659421818926) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 1098986071620747332) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132506789224625) (lf 114361557975096) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462601) (lf 131952938975276) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 130852286586990) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 7305658325498614562824) (lf 15101305037) (lf 15101305037)) (lf 1040507))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 15637880999) (lf 98966247473176) (lf 15637880999) (lf 15637880999)) (node (lf 11953940561512800755716) (lf 1130500273425743892) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257863) (lf 108861583835156) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3293515) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221927) (lf 9371765731446508404766) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 1130531060959739942) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 108862791794726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822122132367603810436) (lf 98966247473176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 1130537660177088582) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 129755526299716) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 105565196386356) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 140746616209416) (lf 15101321431) (lf 15101321431)) (lf 9445872513899808129212))) (node (node (node (lf 4764852231) (lf 3195173) (lf 4764852231) (lf 4764852231)) (node (lf 1044936280432230536) (lf 9371909843336049639448) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687899719) (lf 738675561106538518) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621357445551784008) (lf 8707655918795945803798) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1215988393071165446) (lf 3408225) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 62126769446957) (lf 8855392005370522796062) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306155323533) (lf 11812429872) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 8707746005082144538672) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 8855392024062220468288) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 15838961772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 140750776959046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 139650191573046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 828747552983023628) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668560) (lf 96766418878476) (lf 140752589668560) (lf 140752589668560)) (lf 70927023841393))) (node (node (node (lf 40133852209159) (lf 3178801) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926403915789) (lf 7084369465202851627036) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 1130534358420930582) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 6789149506826970382372) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8855337969871575646252) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 16845832248) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926083956785) (lf 134152230699056) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7896026202252887867526) (lf 112160789856286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 8855392030659290234956) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (node (lf 16577896681) (lf 140753058660456) (lf 16577896681) (lf 16577896681))) (node (node (lf 1315106070263537668) (lf 123158993305676) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575599) (lf 1130537656284774412) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 8781713105571002810380) (lf 7315726437) (lf 7315726437)) (lf 17249067201)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 5829873772398985314328) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 1044920335231418382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 6715398556030482104350) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 1130538757407031332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 127554355527716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 105565196386356) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 1153029267149291588) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8892402629997261095088) (lf 130854232637496) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101165338640532) (lf 100067235512366) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 1130485978969063432) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 9445525674049088651272) (lf 16980353237) (lf 16980353237)) (lf 2056427))) (node (node (node (lf 13221601413) (lf 3195157) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 7822284261949826400280) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 936833944576983060) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 9002947938064399990804) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3244369) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971407) (lf 8855301933377975222302) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 1098969578946330662) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 9445624769733565399078) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230220957885309060) (lf 112160387203096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 13959913552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549875) (lf 140750642741316) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651873428) (lf 123157382692916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 1130534357481406472) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 9445831918823750402056) (lf 14967038111) (lf 14967038111)) (lf 115457138711704186634747966))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 1468229559387742214) (lf 1130500273559961622) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132506789388489) (lf 107762206408726) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702701) (lf 7527055302971760164908) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132676) (lf 1130533260654116912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 8707755012281399296048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171548823) (lf 1277980) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 9298167925027583557696) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 104576584825608356753915930) (lf 16375832692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 9445804931310846591046) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330137) (lf 116561118134336) (lf 4362330137) (lf 4362330137)) (node (lf 1564735) (lf 1130512367516958732) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 8707745985290935238668) (lf 942181) (lf 942181)) (lf 70927023743041))) (node (node (node (lf 1188989884648439812) (lf 3424565) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238057828838834188) (lf 105563585773596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874309) (lf 747687708499165220) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 96768029491236) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 1153022670079524920) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419363565) (lf 9445795912016963928112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910037) (lf 131951999451166) (lf 1677910037) (lf 1677910037)) (node (lf 1515701) (lf 9298239989218691383372) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 1130538762373087342) (lf 1810525) (lf 1810525)) (node (lf 16577798329) (lf 140753327095916) (lf 16577798329) (lf 16577798329))) (node (node (lf 12148056197) (lf 1736788) (lf 12148056197) (lf 12148056197)) (node (lf 12819292319) (lf 698139315632504846) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637)) (lf 17249050865))))))
set_option maxRecDepth 524288 in
private def p30176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194236435186a20e741a95101806642f287fc339042241ec32a50fd81aa43ee432883b920e20ea87cc013001e05c287bc00f02e543d61079089010143ce31380590421060e0778183066e08440a98867108723d4421433380d611aa197c333072a0cba878c59521df16dc2e850ed82be16fc2a850eb824e16842984b2189ee439a571d0eb16420f1457150eb87760ed41db8ae882f3159c2b084010f9d05d60bc801702e940be3b4902ea1d303cc09a50d189fa4342873c5950ba11abe00c80b91f551aae35785e90d55439648d887191fa21c2871c1bd01e63eaa870c6250ca5437e3ba8530a1bb096c15750db8c36081a86cc5250af9435e04e80c483ab0e641c985bb03a943561ff84030449434e1fe834aa1a3202c2eb50cf81e605ca866c5e70bd21b2a7b2cf651ec21b5c7b14f9b855e1e5c7cd50b7913623aa437d0b710dd432e8548656a193189c02e90c7a152194a862c02904ee07d2861c0f30275430604e80e4a17f027407050bd813a032285dc3b10e631cc418250b98ade0ec285bc91712493eee0d78fbb0af942d63218224a167203c2eb50b181ca097c04e829aa15f16542cb84528bb30e1421345d78bb215842eb50ad925a22661c888a1113142ae19f890d924e221e4868886a153238482f845a838306b40e050a7870a107a852c5bb0ba1428e04e80c6a14306cc0d680c6a13f143c39a48ff922223fa84ec09d01c5426e3e386c8a133097c00d507980a241e284bc33904214256318845aa127017422e490191ea2402848c39907560a4a847c043026d423631f85f2a1170844844c6cf104d421e15089a6a10b01fc42bc85721072444414508191ca21ee483887aa0ff194483ec20f20f71b3c4704877921e21da83cc45b00fe41de456890f104d41d600b801901c541ce2428479175941c628e906f9232231648688c4a0db00e4228506b93c625940ed897ea0d317cc3ce872f0af9419e1f18416a0cb0eec3d350638b0a1e92830c85520bf243c456505d8ad215ec270505b800e02ca82cc1b714491e9e3ca87a6a0af018404a505585861b323d2c7950f4925164a2893902a224c2829c79507821e9a827c79d209d41462fd847f086d413e395857ca09b0c342fe802d03ed412e02c8337041e41261af8861121e222a823c0f3026d41160e98407080603a2067c5c1080e1f42065c0cb0022033a7d1c3ff1f453e4e33184f90e492d861fd879b0ebe1fdc3e7455b878a1a043d541d3835e074a262c5b916c11306260855b09892e4e2c085c897231e642cf87470f712e3e2c786791f252d863cd87fd16bb0fec3e847b78f6e2d845ae87d716bd1ede3db8b910fb62e3a3dbc7df0fca2e4a214c5a30f6d04fe3cc87b50f6e1ca430885f2827304e4009813e884f10a41c98426a087010c22648198c8211aa40bc00d1032205a820c671096540fe05084cb019140e60379038a07b1e6c3af87cf0ad61cd281dcf9111a93f361708fcca073152c7fc5037880a1f4a81ac60d089540ce37086210ca940c62fe81f4a05f10043e645278e1603a2291c5230a4e15f2816c6210dba1952815c48d205318dc2365027808604ea812d0111119408e48788e0a04309ac179500b835a402a80fc0f302ed1f4e3cd87d2912323d4448501d808a006a80dc50d0af94066244885e89b3184c26c84529207134c3898500907f244441f48f1921e23c240ec81d1205405e6128c230af9405630d8045089d404e46988a8a023244442b500f891a217e31b846a903f207c42f40a78366029a806c0a501c5402e2be839b0385402632282c4a00f07ec00d50058f36089431f86430fa5400e322846aa00303cc0b84fff89ee1742425c59b109504c61eb81be823f04c408f801a9ffb046c095801a837f16840df4ffb8b3a14ba7fcc64108dd3fde322846e9fd706b47f54ff58c8a0892453c8a7106b241c41a4ff3879e10927f4c1ad1fd1210647a884091db241c4764ff18b2e13827f7c7990f6d3fb648888a4918f248c46348cd922e21ba465c8db1199208641088ca9fbb06b47ee4feb8b4a3fa61e681c09fcf22a4469885c818716940614fe582be06827eec5a71fb93f8e1c286670f211f363cd87cc9fc3229448888e29fbf06bc0d980e29fbb0f6c0e04fdb8cd61a9a7ecc2e51f953f5e49086f890ff21fc48689189fab09741624fd38bde17c43644fd18bce17a4364482390462472490c921124623e27dac3c31f693f3e7c889129f9b0f2c20f4fcb8706107a7e4c3a505993f1e05f81c09f8b097414c4fc3895e15f27d3c7951f4d3ea61f08fa8908f245c4234fc19f5e105a7dfc1f907a20a4a7dec0df03a93eee07d81d290fb245c43e4fb98a1614fa7dbc67b04f93ed62c9867b0f553ece17c8fb184ba0f441d84faf922a22727d6c3d3024a3e327d5c1c1037a0f4c09d4fa985ee0cfa7d3c5930f513e9609681a29f4706bc0ae81d29f43185c22846d190aa1b3e487886081d31b3c2f686d081cf039c00a80e8913f24b420b8825904a227a7cdcf9b0f853e7e0438f9d82c206827cdc92910e723f44394f9981e6006a7cbc1af03a93e5628685309f271be43d588fb122b245c48a484f9246213a428c92b11b621427c8c92312410dde1bb8f8f8792107a061c1ad0186212e1eb81c09047208c42541bf835a049c0df4f8d835a06fa7c5c09303453e2633a83ab0af9) (ReplayFast.packedGroup 6 0x3445144f39d3a036c01c89eb00c211a47498e9b08fe3a3a06dc0611d3a43d4234913b049608e41268e7b1cee37f4742863100aa0a8410790ff01b62194239883b112a3a0c06c860d0132113c6e384b509ba3a2437784f3228544ee89d89ea89e7078c279517f80aa45fa8dac627041d43ee2fd865081b70154150820f21f6036a88ed095223a44928d9c4bb20a146c63c987290f213a4e23c84731d2546be02b90fea35b17e432b518f8c26113a517c6250dea28ba753c6f50dde3a9a87ad0f513d544fe4068426a1eb43d411c913aa1eb44fc87a8e9ca3172044213518387fe46062dd8f96a2f3203c21350f586aa018473f8dff081e43d289fd13f13d545563fa85d6a29f166c0de513f849644ee0308469220a3a72890c5970ba9441674c84791d3d43fe84a863105424482521ce9908e63a42517c45b20be238432a4a27948628bc0ed8a26a1eb39fc1288e7920520a8402a8e990c62450c10786ef10ca21a4750883b1166036422d809908e6372418e8e90a1c71914236507f8c4e43fa7e3c04f21e93ef623e91049f6f06b48714b8f8f2a2e3a7d5c1ad1f553ed6313907e9f5317dc8bc4f898c4e4602491c627231d245e0d7918a922318a48c1490f809e45a2484c79f1f11241e1e28fb691fb012c8bf48f58672453a0a9c6db02a5237e027912291b7016489f48d980ba44ea469c05d22a9156e3ca855a91a316947e347ad8f2a1eb20dcc1a70371233e1ab8fa8839306a40e448bf88063ef23dfc7970f7d1f163cb87c48f831e5c3e048a18f2a3ed23d4c7950f511eae3ca87aa8f871e5c3e1484d9142213245ec8db11b122ee46d88bc8957234c255481b91a6206a459c8d3116522e647e88ba902b245c40a40f1922e03c245bc917117120f6491883c9107248c441489791ea242244ac907117d214e483885290672444419400d921e00322f2c8df0bc9157e468855e907b233c2af44ab916e12aa1c8c8970721205644a839081e320f4078400d902a003240dc81b001945260d69148a35718f4233513780ae44da852c59b2149449602e9124a13f1e7484f50c58c02431284ac05d212910a63cc84289f9b0fdc7e64b5d8f362d72425c1ad109503fe0d880fe8e6b1e7439a47cb8f361f2a3e7c79b0f9d1f463cd87d0837706b40dd41bd835a06f20e1c1ad038519d63cf86748f6b1e643da47b38f321eca3d8c7990f6107460d781d083af06bc0eb41cf835e073a3dcc7990f713e9e1e38fa6a2e719048b940cf8f36033a7fac0711fe946a673f8e79210e37fa8d3c4d5089d0e961d2839f06994696286854ca347055400d51a18c9e177435c519f8e8e204a8c6c5fb053b189c8c68210852f0a5c1cb829ca33b0194237519b8a7211a28ccc09901b1465e03290238c7a11aa7d9c623231a43ca457c66b0d4922b6457845a8573189415c902321c10c76309831c91370ff47d9486b913621aa430c5630a990ae643088ad0422117419a853902ed0ac615c82b0a0fb40cc151907ca0ff0a8c370907ea32b05dc00c80e4a06f16f481b519388160d828c8c63b0cd617ca8c7d097231b41ec32950c78bf61894863518ba1aa073a357c5a50d5d230e48b88c2a313413c2be90d981f6145a07bc0f70af914a629490d8a30f189c26d51858c4a116a8c1d137055644821a4c06d069242d2418c89b1062020a8c0c6f30ca945fe3139122a2fb17ec31086e10ca1426e335909aa16f20c485b8650a2f742dc41851798dd619428bbd08900f515062a38540a2eb18dc238846aa2e701bc2a5846c830701640c151718b3a14c28b7c63722db0194235514f809e18bc8a7516b8c06146c39e51698672412484b4837921e20da479c90711e5054e13a85ff097e054a8b3c87705b1459600c80ea91ef1ae4435889b11ed224e49188930721458e430890f104e020a8b0c63708cd457e33085f2a2bb4224105515b87f61fec21242b385660ec28acc6090cd61bf435451578be21b328aac3372249454e01a8094a2a318dc248846aa29f425c39388dd8eba237443545378ede0d42299c5330ac614da8a6c76f0aa5452e06c883b116145262d081bca28f17a436651458ae615b42a65143841e0b6c43bc87710c145061cb82c2a27f176c26dc33704210c7601f84da85630ac41d84317863a0c5c1d848b580a222d404041538cd21a0a077c0ef02a544f614f80e4a2770cf48839125223b447445951398c1200fc24484db89ba113a266c4db099a15f22a0c5410af944de314845aa26b05940d051338ebe17ca898c6fd2255237644d890a9153244446e85e4903b20744544905921e2412897c04f212f18bc84b40858cd61aa2041c08300020212896c025087122d6418889b116a4252895c66b0d9906560ca901ea2531bf431986cca10709941d848a5a1062292893c62f067a0842892c6310421422e0c483372116020a891c2a1041d4486459911d041d411e01d9046a23f101c2e081d291d723a4329428d91d621aa141c28d05060ec2457cfed115d44764698868a23715b426f51198be21b2a88bc28f09ba032288ac5f70ca5444e418889b116a116a888d05f11c11556151820e8aa7154c2b58554a21f01c4801510d8a1a1542885c7290c2e17ca884c04d02a6001404050f3867a43ca475c89b11d6193a883c62d0a761172882d0e100a223a4881c081105f234c41743538c82)) (q (ReplayFast.packedGroup 6 0x1d243da527b8e8e1ed293cd0ad0f8949de1fb82c8a4eb166c8e052738eae1f02938c80f24d149be17b8892a4db16dc2e9526b877a1624057810d037149a62ca85d2a4cf232c49552658c8245b2931c043231d49860db8e32a4bf17c43524f8f87ea0d8c7c7525d842a0b0a92dc59b1fd12bfe57f8b71015e2a4a728c59b0381365e03784689b1f0fd41b684229b1b39446c7805d00b636326c7ce511b2e01646c74e51809a013c0288e50a19f181c8f34e778326433a248c4911ced40968fd830f20494966025807aa4af063c8f288570105495641386cf11a53e660338f98a4a703cc80e52518c62083a927d08523cd493607a83049ff301a47fc516580ce45940bd524b8322020a924c023210a489a923c04f00fd48469088868a48b0fa41c8c2af10e60e42921c5b90f9d49060359022a397146c8e5523f804a3ef291ec8d3066e412291dc82f11d248e63138652a46f14e42335235829e205a154c5fd0046189c0258829104e4044367903103ee23f48da821105ee0ef415382a92467224c436827ca2af17bc8ab441988320ec20f8c30d03e1485630d9214a4631814189807b10ae07da917c5bf1f2d1cb63968304a45b00ec295801b08a602e409e522b807e1132914c01f2441489e2fe91e6a44b186c0228452a447475c041522180fe475e41791d6a43f21ec16c521d8c4a11f4011921b8bfa483a339c67304d14866012808085b717f431086e105b6479a90bc01f009601fa90ac04508a1484e4749211905e01fa907d0b700fd483625a843691d720bc475520b855646d2904c487234d481e3109078a197188436f90caa40b183424991a69d13010c74451a7807e469a2afc4c31172157a2aac62b0aa940660389018a40718ac46f51fb861e47ea900c06f10bd47fe25a91fd8c0e10da8f6c63723d947be315801f23dd47ee30281f689e7181c27951f98c5247de00f9078a3eb12b433a5025a04a0d7a8f9c067222d47c6315804f23df0aac03f9089041d47b62468332a0ef1224227407d809644dc83b807ca3d71bd423c8650a3d3225427851e7805209c40fa51e5805e0c340fb44db80b2136a8f1c17d23c3103c1b051d9806211d48ec81f6a1030b648408654a3bf15842a851dd8bce11aa8edc15901fd0b6e80882daa3b3404447190e0a3af23a432a51d58ad617428e9c1b712a14746186904d204a0d828e4c0550542189c8a149ed806e0a5a49ec9ed127a052c4ba51a985a224ca8c6c39f053145460329150a30f0cdc8c6514b824a0f4c2d28f8ca27b0af4072511d910a0cfa1d2c6cf222e449400c83a4a22f18c402e86cf227a083a458c62508f2116c458905f112a23848d44ff985823a8e31f82249d0f18948544dff8e7e17ca029c0531bfd3a161b6841e9cfb0ec4142c28505bb19bc16e4a2f80ae44dc152914a8c9b0be4194426584ca17ca16dc8e30c99036e295845280a70b6c02b8e9d00a6036c2388239046239fc5178e9e91cb0a944d345c78bda1a9216dc0db1d0a445c16d8e7c89eb19cc16ec09f04d10b6e74e805301b60b6c11a8e8685b71bd4238840f0caa239443d889505b60b7427884f5054a09ac25a84b90b8e3a8c7508ea50dfe3fe44f151179d32124474f4ff990061aaa73ece7d00a53fde25b883c9cfb018c1188ff71cf93ece1fc8424914f1d3c296402b8bfe026401582750166229c21b4e9b8a5a04ea745c5a523813a1674c848b1d213a0e20083b09cf33f4c3b94e4f8b321ec2710c5f90c99387e02c91868caf18f4237405381b6199c0298e9e81db1654297405380a6036c74e84711bfe39e473f80d7a2fe1bd407640539d3e37fc06b80db1cf2195c02982471d0617ec313808b08e2194c7d988e11d16417c84a8ff91d09014e0298471066e46347484657848e11c42458e8700a6461c43488b3212a3a6206bc0d71bfd03b6367865681af393c06d80ed01ae126a70ec4071b8717047cb46e98bf6194a06bc0ed01ae036c74f8e790116024c04884711d3a3a6c74c9095223a417c19a88e102ee006488b8ea10bee1ba432840ed81ae036c0458093012211c42458e9d1d3e39e402a86271d2217ec8c6833502ee194c00c80f311c603b470f8fed005e4142451c59709bd03b625a84b901920a3c75040d781b603b423880931d3239e406b8dc8907719ac88540d780aa026484a911d11620cd441d8175038a035a076c24701b6022c04980911d3a122c07643a5866a05da076c0ed02e605dc00d83ff20723e5c1d2856d014d03b607680f31d22472470e8dc31c42015404c802b11454726748802f1cf2372474f80552391048609080fea39f17e432951b3805646ca8e6c6f50ca9472e3018438a35313c432884b52351472604c88a2a38f17ec7da51c58072470e306844e9d37189c3188e9aa3830f347c651bf87f2073a8d4c5f5089d036e06d89eaa20b0cdc88e491785f603fa06dcdff1cf63a7406d8e4f038e44144bc81cf080646a40318639122d46a6882824b235146f617f80fea37707a44af51b98b4a06f2451c8a3236546de2ed8436a2771674297857309c143fe2b685d0a1eb0dd41a85029889e113430b85308caf238432ac6570bb61952749c5bb03a13a262958fa09cf701942344e7780ca40a26fec5c103ad371e25780a694873224645857c89e712ec21b40db93d60184279902901b600e45218e9c9147) (ReplayFast.packedGroup 6 0x741cc83ab053215ec0d8856903662a6c646901d008207fc12184e50a6a29ac25f8ced194a30e40c7804f00f6209c36790970eee346a535c1ad14d62b942b48577188204342978af88a6b15a42bd84e5073206b42bb87b90a6a2b9c5728a6b15f62be439d810d18992b9e25f84b919da345c61c870506222b7e573867915d12296452807e953708b46464a31836606bc47bc2c101d500ae25f802a8bff12fc4c740d387560e840698fdf0591054e1a190f881c306c40d7817d031e06046428c57068605c2069c5ff191a2f941cc83ab05324e342ff80d3178e1b6c862885911da21ec47b8153036606bc0708bc7271a010c0d981af01d60e641d58299035a474c5ff40ef809a060407740e181c2303a47bc2a505b1034e5e38c990c022fc400e90c510b2217441a882f2026034c01c8043177a31242bd85710ad215dc0d981af03164964477c0eb202d034e5f8801d0af606b42b481af09ca344c25f8adf14d62a6c21b843b01a62ef401a808d1892042451840d38af615c42b4857708ee120424180b31a6235246b680d323da405a2ffd38d07320eac14c857b036206b42b481b3203a010427285ff1a262fc462484bf04ea1a4e0db8a6a8bff15a42bd81b303624074272938d07320eac14c8041006e00740ff86930bfe23ba43bc2a30c56013c16c8877041d23be0d981b1203a34222ffc275035a12fc2ff815315be29ac57288ef0546404c21b843b021a30c45ce822d09063112349c6db0cd200dc0d981b1203a2f645cc85ff11ee2f441168be90c421a4a47bc2a30c56013c47b820e978f32545e38bec992b09c413a8c94a7334e6415282a119754e662bd85710ad215dc60382a3202d4e5e0d981af01d54e5665282a1181d12e69ca84bd09722f629cacbe1097e34129c9c7810f9d4e4602886250bf623ac03f538fa022238c327538d836206cc00d4bc784e62f32349c1b3036240745ec801d006e01045cc8bc709061944474882f0d26063c1148bd68d2706cc0d7925901c62f12343c6870d2617ca9c5c6130c2214b29c4c7ff07b6169c9b58fef0e7e4e02338c79f0ce215f29c3cfdd00764d129c2c1e903d624ba0b6c16902da006a9c1c32726b94e0634886850be54dfe1ff85bf02de074a9bec4a5093a18dc237537b87fe05740e753798b7e057c0e853778b7e057c0e953758172006a9b9c3ff02d6073a9b8c0bf03854dbe2b9856d0aa14db64ac81dd12e502163808084a6d70f6c3da53698a16147a97dc5a725f54d162d39344a6cf04941975357876e0b449ab53658b4e0f6c3ff87b4a6c7184435393618be21d429afc5a707b61ffc7f7535d8c32081a9a3c5a7268d4d6e20282cb8ece16f43e742c785960e7c1635359824e452298ec3d32639156e2c1929d0ab54d5e12d827ca6ab08541a8534b8d864d2a9a9c4bf1e154d46093852ea69f058c0d0534d8b721fd49a5c4050fa14d262cd8faca68f04949a245d58b3216e43f785d4a68b0f6c7c6534387b63f7426b8428a6830fec3fe9328a62f166498b518b85e2462a99fc383227d4cf628a80fea27f0bc489f533b870e4ce640184229fb30fdc7ec52bd8ffa0f3c2cc92bd0f694cde1e788091b1d4cd61fb83cd26670e1c4078422a6130e1c9845331879e3fba997c2e5083d4c0e1fb930290a316d41f9875710a14cb62cd932b8ffa4c82994c3c906f2108a993c2d304b619f4057827ca5d34ba448c53258d664c8e1f985b50f854c862dc85d2a63f0fec3f88422a63b04940dd531b8cf24c662768fd6a5fb0f0c935873b109a247c97e531790123fba88cc5ef22314c562c787aaa467096c91953138e5e145a988c2d32551243648687c490a305443e28851039121b6449886d04f54c3e1bd8422a61b1da43e7530b901a4a3a411d2fd104606e22aec59524d9130e261855d0b914c261e68422a60f201c1788426a60b186430a87b8a6070b94212530187ee0ba421252ff84b60b4c13e52fd8d02163c3d652fb87b63fba97cc5b90fea174a97bc58f0ab54bd61ed81bea5e71df42a952f18e764b1a977c6190f1d4bb62db85d4a5d7200493e52e9918a147a34ac22121a51a2634a86890be54b9e1f387c09d0b0fd47425179870e45e2940c80d25014b961e0873b0f514b8e933853ea5c30f2c95b92a6a5bf1acc5c752dd83f20bec19452db9006109a96cc2ef22b54afe1ec92bea5af07e419452d58d661f0a969c56d09c512de41e88c5096e1472968c61308a14b3e20b8faf0f554b3648687c0a59704b429852c98b36212c7c6803b016e045c00d52c7878221fc3d452bf8b324afa962c617089d4b0e2dc85d0a583144407f52bf900a4a8295ec3fb0b72108c3bc87cea5770e0c04381a0a5730fec1e587f1084a4ade7ee85a7051e3fba95ac12506594ace286854ea5630bbc957c80d254d4ab61c382eb084d4aae2cc926ca5531acc7eb525f8bd6497a953c387084d4a9640792a38a02175a444c87311114a8634c8feea53f2034212529d923a22f42e4529b870a44fa94cc7d50bb14a5e1fd87f70849400603790009faf3f5c3e14e798c7639e294ac3f506de107a949c5bb1f454a46872827a855b21cc15652798f2e1d5c17b9278a51f0fd41b78422a51b1904233487f90fe0c52945c39f05294a2605481b8a50f0fec3fe8424a50b203c940528382663e32940c37b084d49fe7e787a8a4fb))) (q (q (ReplayFast.packedGroup 6 0x9ac00f857b036215a40d9901d09c245646898d43a72210da622c27104d615ec0d885690366322480e84e122b234c42aa8bb7845a32a2082ccd7097a0b6c9c1810501552a2e66b8271097a0b6c9c180ab02060416028804f195208b46444103803e01fa055c57b036206b42b481b317d22edc6a18d2b003e11ec028939b020609c4648901d09c2127c6868a8b0156006c0208c45020a10d6414807e820b3fb440b81050869040e5f48bb71a8634ac9cd805108f6007c03f8829106602b4081539b80a211ec00f81b1036612ec686901d19224e4e92793918bb641e29c1c2db23a6354a924c73f0f6913ce24084f2a43b1cfc39a520f9a12120469f51d38cce217a87dc07f2112155285bc043187d402661f818f19e5400e02791770aa9358e39f87350ef61ed2279d0cf1fce13ca6a6c271130912f616d84bd1aa532165e88cbb19522ba460344bd87320eac61884bc989b007c0128bd8897b313400384bd1766199c1d583a11a9a32141644d4d9a9a0e641d090a69a9b001c3868cd71a2f345c68d898b05a6278a68dc2d105aa265a68bc985135e0b5c4d04cff8c5241e2642d1ed15ce27aa25ec70d0c1215a42bb84d30926498c25e844a98af1e1c3c287b4989b001c3358701189a321462b4c958046007c5e64c858c121a9c31983990ae20e842b486c90fd61ed43bb87ce98af0b6c6a94c5380824e0a626c3ab073230c614981b30362401a573cd0908ee349a16dc007075606c41cc81b305b62b9c6188c4d203a0a4c54d4c4d88e2408c4758bab08ea2e9a618cbb3177a0b6a60dcc1b090612146824c1b975e11fc5d34bbd890a34fa573c2db08e2335c5738bbd08fa2f94582864917d92c162bd85710ad215dc5218b051a612ef65738cd717322ef45d08b058dc218842fe938f244d2b9e16d8bb3036606c480e88eb890634223b8c3ab074206cc0d780eb20120cca16dc7711766335c16d81b30362407400d804118822c14418cd5b22fa34223b8c007176620c416d8c1b0ee206cc0d8901d1a1217ec3248d270c7a408c00d909b15ce01046b18cf51882188c0c788eb01051dc633586150ae20e84693863d0be611bc36487710f9d306e16d81b3036240746848bb317ca007c9c84a9b8c262a6a16dccd717662f9416d8c8c97db400c1294bc7893e27aa5b5c01f160f189483c48319766335c5838be50c9215ec0d881ad0ad215dc0d98d3f05b6323480e801b1a1213842528041236612ec2978c4111562a2c5b5810910610b6e92482db009e012c6ad8cb11462306a5cec05124392c1e00387010daa335c5d981b103662f946ad862105b6323480e801b1a12010487d8c41160b23a44178afb8316020a578c05d1f692ba604c8a2e95cf001c30a866b074e15dc250863d0be6426c3c1873495cb010c8744a9b89a60212535c1b10366024400d4a698c261a4a43cc5fb0bfa332c0228c828f47188c329469389a6113a2ffc75f27261cd229ac5ed0d5912fe0fd8046897b1aac3a3853089731b5c327433190ae01ea003c00719ad034e25d898e800f001c6ab402b809a060403d4007a71a0e641d58299000e15a401c80350af613945f2827501a612fc0158c4081a700e46844007800e2eca056c099016500ae0d68692800f2f94069938d003a0e641d58299000e02b4198802b0162040e7ef8c1e8163014437585f708fa1894907402b80a209d400e8099097200ac68680450086324462290c510aa216442e800d106a20bc058810300f500ae23b802a89731bac2fb847d0c4a42dc90b4331803a0cc413a8d2b0dd612e4414886310f20b6414f84bd008630ec9cb8c1322fe49646548181031e18fc1128c67068633ba25ec57b0ad213942ff8d00897317dc2bd81b10ae215a42bb81b31fda40448628a43203a340425f8483086d0cc62bd85690c7a11ac238848709ca0cc47ef82750bfe303a198c02b1a1a1bac8eb9216815b001c13a938d003a0e641d582990af615a42718ae9097a12e46a180450dd63a74913885510b2217443d882f05b20a7c9cb8c1700962b9c92c400784ea034c9c6801d07320eac14c857b035a15a41d3853503de18048f3885510ba20bc53587a309c6001c028924f00f611dc23d8d051a9a010c1988c3f062629a457280ad02060032003c57b0ad2138c30091e710ba20bc42c883510aa09d400e839907560a6454d8471000e01ec573c01d035a263c4a884bd097202b4021800d020630fa003c007009602cc25e8ae6953718048f3885d105e216441a8275249e485c00380b3097a12e460b8d23091249023d1c5350c02479c42e882f01a64e3400e81b3035e403c3d1924f242e014402788f7982623dc65447a38e0a15a41cc8a6b0f7218048f3885d105e09d400e83ab0532349c028847700f634246af80430f4631046b3818f0f0e33d23d1c6ed0f462c12535c27507320eac14c83a115362ba438287810f0a108467a8a6b1acd2ba613a839907560a642bd856909c6263a56fcd2708f634fa54dc601003a0e641d58299097a2a6c0218adf08e2124c244924f00a2348a56fc4bd04ea2b7c69f4ae7982e49046914adf896a40d41cc857107421c143c087850e9e1ddc5c884210f9e2b7c5738cff0dda2c1457887db160d2b9e535830d18a52a6e25f827507320e8425c87050f021e142108d1f19da29ae376841115e114d60698275271a) (ReplayFast.packedGroup 6 0x3396041921727291bc61d0800700d60eac03882c300de355c6508c0b19b62f5462e8cd30c4e007c24291f1242e33844148827105e19ac31e8fed0d9e23a48d990f3199633a48858ce50bf2194436a86f10d961f1c675539b89a640529cbccad0542305a642cc85194145ae14784d70195207640e916aa72b06145e5539389ae42829c1c1d912f12c5e1cc85690d561aa430887b48aaf15c40a085770aae0e841d582c31816333c6508ce119d20aac29d8b16a3f318ec36651678112006a8aec29f0d9e083a894c01f242e0264006c00d104d42de1508189066e457492c50858e2e1402809c48313d5402623b89ea9ac706c40d980710035353630380311a8742140fa44bd857a039a0a7c5d1070612f2006c8370d9e082c06a814f0019347e68f8a7f14be077c5124d1f9a3e2aec0ec8a3c9a3f07940ed8a2c99e70a844d24c5780d64e5a622c1dd15711dc62fb8650897b06b40d78771035a06bc25e4c3192fa07644b14bd999a635242aa8cac8b27164c1e387aa975f336c23e8cce8d271a4c4ee4bab92be264405789f2974f4e644d34a6b829631b2349c69312c51dc6349894f03c6258a349c1e903b625f224ac47b23f10b6e84d813e81570a8c8b38554812306bc0734007815629ac1d58399186202ac0d881b305b602ac66b8007012209c46464091836206b40d981af12d6254400d81d9011a24ca003c9eb0d26001c055809101a60eac1d08ba705920b143b88494974f001c055809101a60eac1d08fdf20460b0c24ac23909291a4e00380ab0122335c1cc83a1272e2f1434982a505422fc45e88701046a107c68b4693836206b40d981af12a625b40ec801b011a24d225ed36d13c112565ec8be908ea2f72082cd091aa611d469340d38c2600e424a8692812302ac082809119ae0eac0d88399036608d41158293174e006c74e8cf307320e9c01a8c3f06520c344c340918af615a405581051742138466b83ab03620e640d683a703662eac11c823504560a4c00d803501220234194898d01a611fc25e8c3912a224cc0838986975702ac0828ba117b208e45f4847f271a02444f540d39922034c6864ba797c209c474e44bd897a2f625b4c37502ca1dbc1a741059fbe0412220c57b0ae215a42bb8bdd04e2290a082c3ab088204140558cd7000e0e841618b69174e4e645d58baf179a489c42e9013174246cc9ca4bcd983e0a8465a4baf98fe0a846014bab8cd644a25d3c3a107560b0c4d34ba1836206cc01c801a96d30e841d582c316d2335a5ccc7eb0f692da65e890871789034e13880d2931b27a44ad80af131912f61388c86888302ac0d881b305b700dc00d41f188ea27aa082cfdf195a2f840558cd7075606c41cc83a103660b0c60b82a1003600dc1498d4d1d3902ae66b83ab074212f40828b691a9202ac1628cad0546269a055c4bd020a2ebc9c18d2300a2110466b8be105b602ac0d881b317323a74138823719e607c400d80511742010c23b8d0483e333cc61f9009066207c25d0c27100fe493c4148607202234140f890b69733335c25e82db270608b40554b69800e19ac66b82db097a4e0c05586fd0c661b341d583a116d22db67ef82c296d3001c66b82db097a4e0c0558aff87560e6457f822d05252bfe37e866b0c12358c353462d8c6241e2082cb69020a11060d881b3192a4074626410596d24e0c2208bdd08f6335c25e8105096a001c16d80ab0c120e642b490790c3e18a43168bf117f219ac37e909b027e1a92220ccd705b612f49c180ab020a12ec57f8b9916d2340423d800716da1bf42204b6d897a4e0c24e8b6c973312d4003860919ae1b5437286f71a26347c33586330d921fac3524aff96d2007c66b84bd020a12d416d93830156001c1d581b1073206b40d9901d052645645cc8aff0dca13ac64c8d3100a24e4a5ccc1b3036240742bd85710ad215dc5d08a4304e22b7c5cc4ba1836606c480e847b173209c46224b998cc62bd25b4c105036206cc5cc84bb174e40745e68ba0820b12f49c1857b036215a40d9810518ae2e8480e84e1175606cc0d8901d174e11cc24e8b6898af04145e6c399075607bc1498b9919ae09c44c844f3873215a462b824e820b12f49c18adf19ae12f416d9383015604145ee8051036206cc2798bcd203a31345ec8a8b80fe20a47f68d4289e70144003860919ae0eac1cc81ef00460a4c03f88271056417c44a84f117e219ac37e86a71ac642545e8410599ae0b6c25e93830156001c2bd83ab073215a400f8a8b03de13cc149810509c234048ac8441a3f2344a082c10515160e641d581ef0526263c0d881b300360e641d581ef052611044c64a8b99ae12f416d93830156001c2bd83ab073215c42b4857715160a4c5218c4580a2007c30491f900fe3264413866b0dfa417c9ce4a8b820a007c66b84bd000e0b6c9c180ab0af606c42b481b3203a1384622822d1952013c03f8829104e20cc36780ad0aaa2a2a622c0510af612f42b481b3036240742708105003e335c16d93830156001c03f91f9105220cc0568a8b845a06c40d988ef200e4562477c57b075615c41d085690aee06cc0d782c511dd13c637284f0820b2a2c413905f0d9e20a466b827104d612f400382db270602ac3048105188a47e49cd8c990cd61bf49cec6a71ac6425463f4d63873215a41d385771ac642329cdd1f91fda)) (q (ReplayFast.packedGroup 6 0x1cc03a8d57035a06cc066829104a5035e001807300ea355c0d681b3003a00940118021029e358c37a809109ba0334135829118fe035c840849f053e315a048cc87187218541488207063e095a001c07300ea355c0018091034a00740128023086a139c16c81ad036603341488879190d10d646c8d56834b355c0d681b3086a207c0639393018a20ec13582911156069474e483b896a20ec41b481f903e139c03a8d5710f3128c18e481f89ce01d45e344359aae003c01f803d10f2207c25a84351fda20ec6808837190e22b637a8b9c90f300f4007857b0ae215a42bb826b086a40448188b07148510d621a81b3035e0144027804b11ed207e0d680ca812302446674343896a135c26e8cd320a2332a0a7c1ad0366053a048c0511aae06b40d9814f1aae06b40d98091018e4e4c06284b509ba334c13582911996414464188ab034b207c81840918c4a06b401e8c83012200fc66588790c4a12d445684368123032c135903120c2116a001c073036206b40d78091034a000c5838d310c421b8446f917d0bf6238c4748fed105e10e403f80830a320124026817d18ce05c41a18cef031e411c61d48df9aae06c40d98d01007e006c220804924352366850883789ae137468240039aae06c40d9801d000600940118837088228bc24f887b80d2006a220c57b035a15c42b485770366290c2208d00906f06b40d98d130882326224fc1ad0366303c2208c02834b01cc6ab81ad0366309c0a7c01d093d02460398d57035a06cc048804f0c4e053c6678ce11222302c0d29079093f00940118ccb1906110626e82a9852203320d2c00f1fbd053e048804f00e602a40d2814f172e1104007801d007a01fc64c82a911dd11066ab9393029e34c403a8d57035a06cc6a486f5173a326414880cd05b327ac26e849e829f189c027907c812301cc03a8d57035a06cc6508ca9197601443708b9d18fe1854148803d04ae081c066832109ae32fc65685f9219501ce003807300d232c4003807300d202446ab814f05b2110403380490c4e21ec00f8bd517ba2f2c41b8bf115e2422c2fc8bd70ef22fd243dc627000e012403f88270d9e46d443d82a320f2333a43dc62720f234c2220c0070092336c5f48cb51ada007c87d4091829e355c04882d9953631ac46f8d2a812301cc0488d570cd6001c0338069029e012416c844117ba32a4633801f00fe209c36791b521e60a7c8fc8d388883001c024814f00e601a40338d570cd6024416c8399035a0e840d78b6b17aa20dc31d909b17fa1bcc212906a85b334ac5f48cb518e2007c31888d900fe35d4413915d23f102466ab866b000e01cc0338069029e012436a870115d22fe42208091053e31ac0038049029e01cc03480670daa11042f582d917d22f4441b8625236a1ca43678bf511c2388216cc6d5000e01cc034814f009201d42bd81ad0ad2007c03f882710561b3c43d82531922138424f89e912b602bc16c8cdb236a3282648c00700e601a400780751aae325480a8c9104ad32560a780750945324634d837f040d2fe6003807300d201d46ab85f30c2a094a574cd570e021b5431d8ae91a562f746548c671a4634e400f8485242243ca574c837003e2ba46358cb518e223646ba4ae988fa488241bcbe917962f445fc847d11b102460488072888334ac5ee8d2301b3007c242922080e7053c00380491aae11040398d2b199e304c5ee809911be485c413882f0d9e20dc474917f1952036414f82a51a6218fc895870115d12ebe60f8baf027d307e2b883a1074e15dc39a87af0f9d2ba666791cd1a45237e2428d2308e2120c9cd8d0080e7001c024807308fa189446f806d23ee189423e8bc52226339246fc47d11be007c5ea8bc5235e2f4246fc47d160d20ee2fd843680e7001c0248cdb17d2307c00f8c6b00fe209c367807318e201b465a863111bd01ce6ab8cdb183e2fa40038c6b15d235b43358049003e01fc413905f088218540a780750282441c0398d750c7e423441d829f0ebe1b4a5d7c66b0f8e1bfc365483b98d6012400f807f104e20dc8cc4441829e001c0248d57192a2a6c03f8829202220ec2204b05842e0b0a220cd2b199e11048188c88907732546ab814f15362c1c003807504a6087c0368049192a355c0a78a9b00fe209c82f88292022336c6488be9183e31c4867924f15d2441c68686051ada35d441d8d70953742445d78c6b1a562f7424284831a46340454d8b0498d711f46a94c29980644dc64c4c27975e333c66d920719c1053e003807500e2053c1294c23890e29a2378c62b0aaa083c1558c0a829f0e84003806b075601c4161806f0092355c0a788eb177a1bc46708ccb1942302c66d8bd5090647ba378c6f1184e308c60f8c07238e303a613cce5104e20bc36788e917c223f49018d6c97c332d465d917d19492ef6243939a91d719ac31e87010d991bc66ab8471273623ac6a9414f80ea001c0388257074201ac1d582c30de2053c5de8d52829f01ac03780710092053c5f48c71183e32d45e69128829f0124038806f00d600340a78ba6801b305c6358be1195a339400f8099054200320a7cd570cd6185431e85f300d601bc03880490dea053c6038c01178a189c00f807f104e20bc36788e921e6194461485f90e52309a0a7c06f00e215c42b481af19ca209c367917f18b2071c0c2814f1261) (q (ReplayFast.packedGroup 6 0x48421d3c1ad0366326468980231a9a01fc1358829019a3fb48ff4237835a06cc372823704d6033425a83a70aaa47a443243a798fe329401188a523f908de0558c7f1a9a3292006c0d719ae01cc6ab800307560e84003800d046e10d46b1806b074e0b0c8489159174d10d60398cd701ae001c00682370092355c001860917ba007c03f88270d9e10d40348ca90aaa34c433586fd0c66116a21ac3ab0742304c3168d31059223921d3c07319ae035c003800d046e01246ab80030c120eac1d08d6300de01ac83b82c3189a01fc4148243074e2f445e58bc5216e2f5a1d3c3a707420d2c0d78435194a316460384bb013225dc91a89ca886b13c421a8c6309123002278cced181a122625d8cf2886b0e841d38355066e42dc1a58c0f0976272a006c0491a46358c037806b001908de25a800719ae01cc6ab80030c120eac1d08489086a18dc6b1806b0586268c9cc866b0dfa1b2c11b85f2886b001c02480d719ae000c6ab8bdd0686007c03f882b112a10d2244d05d01ae000c2448d26886b13c469840d781ae007c5f280d7004610d4646445b8d921a9441885f2886b355c001807301ae0aa422a8075035a06cc14880cd09ba207a154c023004a06b40d9807d189a321c26b82a881af20dc21a805100e6000c06b822d107601fc413905f1852014403f88291fda355c0d681b320f2116c314826b019a12d426e91fd1a2520ee0d881b310f520de21a8d570006182433586fd106e1a9435384b509ba09ac148883b00a22a2c64348379aae10d403988369077014403f882920224e440fa4837835a06cc06386a301890b6e31986fd05b520c633583990ad2307c3e3813e886b001c6ab8003086a18b403380690c1218cc33585f30dfa014403f882720be1b3c36686c9053e494462c91070ebe330a316c6330cd61bf41d583a115fe415221ac05100fe209c82f86cf19ae000c316843520f2176c3148bf1249e08b4614462d800e01a406b45ff8c5218c465d443588aa32149cc925081af18b406b43438c1219ac37e86330be61b2411bc57107420e9c2bb85fe834b355c0d681b3018e031425a826b0522320c3038091886e3f9c0fa407d892629a2039ccd7001e001c01e803b007e0074001807301220d0c21a8831046e0694028883b10f2063c03e8081106e209c82f8c2880fb344c03e8c0e90f3003c003803b003a33fc624483b99fe33e241bc153031e440c42e41a59a0230ec64481a519dd116e41488272022417c22d85db0c5207d464c4831801e001c0d7909c903f12744f544f383d2078c50f449f83ba288221ac00f000e00fc57343438006024431c800f000e355c304866b0dfa0d0c8464091812201cc00780071aae000c3048435001e001c01f8ca5195211dc00e80d799fe32ea048c00f000e00fc0398ae7041200f46ab80030c1201d4048866b0dfa13cc06b44358cd61bf431985f30687035c16dc66b073215a436482db183d024600e804f00fe209c367905f0aaa42546984073801e001c001807500e608240488637007e342401f920f009e00f400e8d5700fe20a44138fed0d9e15541a18437191a356c25a8d4d04d645621a1c03d1aae176c303820f19320a7c30483990ad219ac37e85f30d962ebc06bc6a501821a9a039c003001e001c01e8073196200fc06b82371a12323467a81a58c0e495a0a9c60723c90386070893702122552070c10d021624ba06bc00f000e00ec6204091801e001c01e81b10ae215dc0d7902b049e0e243bf837302e21542039c00f22ea000e03a8d5700e6000c238831d1aa611f42418c1b1a020b64007803d17d9021625a91b68007000c6a9402b8c0e00940d681b300fe3534414826b1fda4834066400380e601d46ab81ad0366000c06b802b003a009401180211ac620dc04880cd086a0a4474e402b81ae000c0398d57010a054c01583431ac600fc684402b80e6000c04280e11ac600fc01d803d1996344c370802a81c301cc00180d7010a054c6ab81b10366069480e84351d3a35246698cad0bfa03820d2cca51fbe013c0d2807e886b184c90441a599964e640d241539aae20dc00790a0810b035c00180731aae02140a9800f009201ac9c98cd3103e32b20a9c08501ae000c6ab815306870d0c656804f086a127c7ef881f982e484447e449f9aae0d0e1d583a1068510d66ab83ab0742334c1a1cb6d11d5054e04285fb0856035c039807502a6334c16c803d04a50b669c98d5682a73f7c9cc8153009601fc0d2c827105e1b3c47491b517c1054e603815301c3013c7da408580e6000c6b1803d0076191403885fb01ae355c0708085186a30bc61f917d09ae31243358a310e022ffc02587a31a9a313c135909b162d02160018d6300e600ec01e85fb01c2035c6ab81ad15f620a47f690111076472c0d280851d3a40c413580ca810b355c6468d5f206218441358084834b335c215883082a715ec2b885690aee3f7c80b40e1801e238c4748fed202220bc21c808318820694070402b835e321c61c85fd1a26188432888e311d24044417904d010600ac676817d02a6318a0d2c10b03ed035e06b8073007e139c03a814f894a27aa06bc0d7000601cc6ab81b10366358c0a784b509ba069416c807f1052209c7f686cf0686414465288fd003601ac24f42d9836206cc024801a834b000c6b1807503de094a0a7c0031ac6) (ReplayFast.packedGroup 6 0x21c44244c0fa17e003c85e4c0d9f2e02745d74c0b8b823e8a603c3b11f2e300e0518bae98030474097801a96bb16745ae4bff895e2eba5fcd00500d2370a5fac5e7228d2db622f876916d910fe21f84a497e3037400d4bed8946134c2504be983a63eec0bb4be185f22f625eec58b0f590bf617e8734903b20744554bd9842a0d325ebc6670f1d2f560fc832e97a31d9c81b4bcd85be0a525e5c2fb00352a6e2ce843d153614b244ac5a507a6225441b8f8d10621abc5e3c11d003509a625684af04d12f167c68bc50381099613283b0978b00ec0644bb783823e3401d90bc975f074c7cb8ba780ce03925cbc03f08a52db62e0840708be074c7cb876700ce46525b5c01902ed1296252919d09352d7621e84de962f117c8fc80ce960f170420387d295ff1b1c2f9462d8b4218b257dc6c305c61c72578c3ff07612ba6438935695cf098433a4adf87a6225254dc57309bd2a2e33c931494d704b42994a69887a14ca111c5f30eda088c1a6476d8ec61db42f94a4387a63e3235ec6bd0d8217ca518c3f1262128be0169230943f185c91649ab809e42da3b8c6270ee124f630391d8922318948f548fd88ea431a357c0110d5d23de1f892d491e316ac7dc47a38bf21e8a477c3cf267523ae286935091cb0f4c95a48df87b24ada46cc04f241506ae02a912281e306ac07846a385be1a8a314c5b50c5117fe1f685fe88830f5422048d180ba494245fc58b25c922ce1e7931e915700bc8e548a580c239da44ac5a1250521ee02d910690f30fe48c0483b9f82414a41bc1ad11a120c60d788be86370f340df429d8c2a0a720d2c31b0349036e30b80da90570f3c98b48278b4e4daa40fc49723891ca603890e28de3011486d46e587f62d748c887ce8d730fe49bb46a3880a1b1c10c8fd48d3716ec2e9463983824e1c064462d9f1a070404e811e8c530fcc3e04603842a434a2ffc5b124e517762dc84010f9d176e2cb84fb0b9d15ee1eb92c88ad31b0c2abc7f3019d13c65f38be50af912ee4038ff289130ff492e445f8b82101c3e7445b8ac215ac3a792ca88831d243d94437879e0fe499d44358ece1e321d3c0430a524b421d0c6a308510d0e20286c30f990b6e3b2913285b3101c2e080cf0f9e1afc89942a9880e37f214ec03d0522081a11bd0d503a5069607a872c820b013c8da40db8086036a06bc49722dd033603080f3032605da055c63d0d9102460ec81e112c5022e007846a810b10f4252402b89a61aaa006c3370539001e26986a48007000c5d98237271a022c66b800d000e0e8403183ab00be0b0c042802b00ca15c42bb80610a9e355c0d78bcd012202ac043893c815731641508c008123041406980ab08f2349a042c0650ae215dc030854f035e26ac4b6808714d624d2015c00d000e355c1a180850742018c1d5805f058601946678ca10bfe00aa042c00700be0e8403183ab05862e9a006c2371aae15c42bb9393034a0c74006938d00ca018c02f80610a9e014c04881050c6618d4042855718d902460d981ad018a09ac85084b51aae0694066809101ad00366ab8237063a0aa4006938c8123181c048400d846e42846ab81b3035a031434781a5001a0194031805f020a10d404280cc8553355c11c82a90686017c0428cd685534e3411bc00f0066001a0d2c1ad03660a4406240d79a0232948d78c0e812300c404840cd9906332c01881a481574e5c6694085a7320eac1d082c5134d01ce018860703e900ae667805d19c206bc02f806118161bc462e82ab10d22a8c459808708be052c51a400d835a06cc062869b018d000e6ab800300e600340158ae700fa2b7a015ccd700e6000c6ab83ab0742358c015800700d60b0c1d38ba68057003423880030056012442f402b801a11c46ab831d000600ac8f6920e8057355c0398d6300060eac1d082c3074e00342388d57063a483c6ab80731ac6000c66b8075035a06cc26b80cd04d60a4412787871962356c0558d5b0dc6359a006c003001a00ac24689ea8057355c0018073001a0aa403e870d01ae335c3048d0105b2001c024807f1052209c7f686cf005601a465485551a6219ac31986c90be61b34418829f0d4a0214107402b8ae2035c2b4857b0aee355c0018073001a01f468082d917ba335c1548007009201fc4149011219e290c41386cf0c5a34c43788bb6801b035c66b8073000606bc00682371a4610dc1168c8900460b6c69886e50882340401580490096427460944419aae06c40d681b309ba006c066804900d209ac03f8c1310560a9490f42db846e035c6ab8003001a10dc31c86090cd61bf416d80750856207a21bccd701ae08dc00680731aae000c30481ad036632a4027845b03de0a442208243019a009467784b500fe20a44138fed0d9e10dc2aa90970c0634c469c8d350cd618cc39485f288b708dc06b8ca9009e335c00680731aae000c3048c89004601fc41386cf0aaa34c433586fd0c6600ac16dcd0109ba1a9416d85f2886b0eac1d09054846f01cc0d981b1003600340018d57227201cc6b18cd7075606b41d081b3009201bc03582c3074e4e6411b82910486033425a845b004a01fc41488271fda1b3c478843717b210d42ed8781041e331c65d85dd0dee1ae222dcc63194a344c676862b211510d601284370bb6180c1078cbe874f18dc8984237874e08dc6828bd9004a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8476352c785563bd295bc91525ed4ad64b582d112d94a666eb82771cfd02c600f80b0a52f4bdc4c04b798b0a160c2c08b78a5074a0c0f081eb12e54a0e498927d83c624ea93dc3b7077626625b5c01516d549ce00b800f027907262d98151039140de3a0903690df4bfc43788f6a157167c855525d835e486c0eb52579ffa068a141c2831f65494647b924f9f9e2a2a924cfcf0f5548d630893610d4908860b0822106a148c63048fda91d71684475522d8b420702910c615040d487e37882070c2a137a90dc0f9076142ee1e683fb232933a633990ba8723096c1c8434787b633a21a2c0bd024606ea07cc34701f10a0e22f83cd19ca101c2e081d3068a333c70e80cf035a1e6c07c83b10ce60a0c0dd82cb032934e60088d38a423065c0e9520f8022003c071520d8d3e482e3a287b2a413128428250d58d16435207cc0f90e61481e86792a6a407433c2ec51ff871206828f4d345022e47a49bd41bd8b4a048c0de507d82ae41f244fc89f0bfd47f61dd8357117e3ebe7d79066a0ef096c83b51f782a222628f8c16300be068246fc8df1f651f161f687c48f4f16fc886426f877a09bc18783090f4d10861e783f5084147be1e7910aa3d70ed418a41bd817e06f28f4d38717e147960ae819e851f0a3c17951d987761eaa43fc03f21791eb643f87aca38b1d848e251cb8ec21dac34451c79faa32d28e2c76b0d0d46de320906897ff15b45ff51b582164da28d9c383260d46be12d83bd10293ece1e68fb2a3470bc42ec47ad87821eb28cec65b0f21180e1b98602843f196c043821f04a9170e2e1857ca3334d149c3813a85bb4bec41383db0f3206b41fc8ce51fba4d14212836b034a0b9417582dca32b0e1421143a187b20e828c8c3d9249107f60fe8292a2b71674272915b09c545f60fe8250a2eb0e243328256a0f341e41d8516f8032005c072515d8ece44328adc43d0a090cfe1ac833ea28f0f2c1759296a27307f43508296a26f1ccc28a8304a2670c041a65131891e0252486c3ed121a0d02894c52f0a621d2c227430386060ec2891c73b0b16042c96340858cce0212853c3f707960b7c85347c58b621f1288cc3c11515444e3b787908843200c210510b8b3e49ea0fdc1fb01820a5a063c033018d3f2e1fc8fcaa20f0bac1fc83cb214d440e0a68898a1f70bfc1a750e38d2e1ec286dc757119d435616d869d8b461a72869c3971fbd41be128906f04ad433e06782bd1c39432e178915a8d3b1a746ffc7450f6110a62d184290f6a1a2c34e8dfea18f0fd4210c36b084142de31b85f2a1571d1c3d844bb85e212ea850c38510060f3c672509b85e24a62848c66704ad422e3fb87cea1070bc494d50818fe6321283ec2ff0c0541e6288850f060919ce15f8672a0ef0fa435985b124f141be01b935ca0d70e3c184827891330fb43ab90ab0bfd1e9e44c891f0f4d41863a5874115fd182e3058750a0bb1d2c3c95055806a04d2829c1550609414602f80e4a08f06941d850378e9617ca815c3d524f933ce1ea8cf30845406e3f68c3ea02f0fdc17484baa00b0f541bd933895ff1b1457f4ca19faa32840644ffb8c7e1b227f9c3b704f904de00781369fcf0cb4020832a9fbf0b24162806921393f5600a800f01913ed617388129f630f241fb932e9d47098c05c8dc69cef143434ac43d1ff505ae0b586949c43184435342c780da0b1a6fed0e50f4d370e30a86a69aeb086416347c58eae1f126b8c2f90e9a1d0c1114d6d8f3e420a6b1c5ed0d4d059e0b581670035357e452824e9ab7168c5ccc3d50e922e626a6c59d203535262038c0c9a73003c0724cf399e6209a339c0a30ce533a62d392fb19d219ac0674d358e921fac4134c178b4a0f4c60b41ff8a2a15f2097c12f03fd2f1e56f83d3035a16948a588370d5e2f1c5214d3188024c32695c3c504fa43943d64af185f22bc2691c25104b2018c112426984d20ec216ec2dd0761344e01a813698bb04a462e4d0d8fee3212682c7f7265134063318792855f0fc435982ae99ff0fe47cb4cf98d7e1f3267ac80d084533ce1919344979b09745e64cef85120ca2676c05f00c60b0a675c1610d2933a622f80cf0c7604fa672c3f908451b2e31f86ca99c315b405b80a685fb144c3b0874305f9336e067877d160d335e17c834a99a710b479f4ccf83a6019c7cb4ccb87a204bc05e81ba9987244c7c885fe997f43040e74cbba0de1e9265ac0330129319e88c8c6686330c641d84cb19e4239cc656c1891b6d32a633382548ce3145c3384ca580c205da650c01302ed301e2e08c0699330fdc1758376992b3bd477886d71de532462388652991b09641288063216932260318ea2990f08741a64c858ed2117a641c5b111ed2fe62e0840717f131fe1dd87a898e31d249b24c6d82be067a635c74f025a0cba633c63b0ee5318e3f5876902f21ed216cc0cf0d760b620ffc1ff065131760ff832e98b30e7c14d4c578d2e10a2627c03f0a5d313602f80670339118e3338792822b058c2318552822310b42604005822a00140884c498ac615cc272471d8cca1c72620c12d05f6309a61fc6c3019d30ee2b092d29873049496b4c358f3e09841d84c2f82b6468a0f7c1ef0e6e0cba614c7f3205d309e0aa92c0983f14348754c1b83620bec7d84bf181be2fc2102c20502520cba60bc12f26e1304e0f783289093) (ReplayFast.packedGroup 6 0x914125823922e63b2479f8f831d4a3bec7398031066e01648fd88550d9e15541058f810542490470a40278ef6009c06b80eb1d91044e122822d1b3503ae11c901927b1035e3bd802701ae359c9ec881f0cc211c401c84510b3a092c12280eb278e1ddc7c18f571d4a3bec18786050662215442d86cf1122449446983351ce6044c2988f950a22478c652411382260332198c1f323ce09cc6fa831d1efd044e3bd87771f06091475293c7061e146433086350ec2044c2a48e73030e1782089c331103d035e3bd8d670ef61ddc0758f83022611c48b98e73278e198431a80d71b6e3a940c49215202a14642f083111c8e119c3b0854706630cc42f945e1866e0d7c44585e10d9e236a089d3c70ef611c48b98e73066e1984187860501ae044c22885190bc232b41af45e1911a222c47f86cf0bc10cc625685288227007402193d7204903ae33086350165009e3308635004e02ce3ce879f0be5009e3bd8d6708e2009c059802708e218d404540b3805219843bb863508a2113c26884c70a524f22014c5472519009e9028665278e19843bf87770ef600a401382450496034c14b80b31bf6379c6e58dd91bf23754187860504e607cc42a86cf11a2109c68d898a8167009c90280d3048a092c14b93c70efe1dec77d840f084e3dfc7528277131501f618791fb10b622448f040278ef61ddc33093c70052481403e81131d92013c6fa801f22ee044c3bd92051bea1ddc33093c70cca01f40148ec9009e02cc01383350ed24494108820b0c560a7c0748f5e8167007c764804f1f0611c490a8ea5015b0cc48fd402782261dec9028df5003e1ddc33093c70cca01f40148ec90e7a134c26384b5009e3e0c31a8449004e01ec414882d1066404444891fb1d4a08fc77d91e1060e081c13583ab015a02cc04b87c911a2234c6b48e731c2a0a7c2948067039a03aa3e4c04f1a7a3afc29487c91fa61dcc0748549053e39a419b820a804f14643bd87771f064f1c723804f003e3dfc03d8311003e20a480891fb1d4a009c11f8efa8e7b11c428041138ef636da013c02704ea20cc41f8113001602ca2f1d049224901f63bd85e3278d00a69028471047208b41198ea51f0628bc0218451089e01f428c84b50052178e0c88db6805300a401191fb10b2217441a882f0bc61a0e028807a8bc7008c7718de704e2416c03d4029861e18146cf8d851b764314138802910b2216c81288ed106a240419a80ad0e7a36242f18ff90d061b6c6de4a2fa7ae36dc7ab8e4700a228ba75fcee31d7e400c7af53d99b6e3d5c23d8f6aa7af36dc0c78e46a79f4f3c7ab53d5804a3b2477d89ab1ce54f4e6db8f3f09023daa9e8cdb708ee3cfa9e7cf3f08e63daa9e6c05f01294f2e3b085f2a7933e5423353c78ef61dfc790439187d20e42849c6312125178639e85e109b538ae3eb8b5486270c4c71553c58b2e49b29e1c5970ba548b61e6922c96ef15cc2b2852c96072c0c3408b76a78316dc95953bf8ad6173a4f7c9ef09d227e27b7c59d0a5927a627789e89e373a747b7830f1e3504de00b8136a77b11dc0c48f5722e639ca9ddc3c9270a108a9dcc5950a5a4ede2b585d2a76b0f3c3d9483b876a0b5c33d883aa76716547ca53b1870e203468053af8022003c0479256a2070bdc88153ad8806170470e93ab83a605545f8538d8e924e329d4c2d7082d43563f590ab21aa117a9d3c6970fda1ec29d2c69726d54e8e1e7880718ad4e861ab8416a3df200c8f7539f880a1f329b5c7ff21554b1e2c3895ea15b1e5c12d90ad11ed49e645f873b25d148361c484628d5f06b435751a187724daa83ec3d9241907261f581c89d8f0dc483e4c5d86fa3172672c3cd19c9309e08d8c2687570eac001867707320a6215cc05d05710e9603383a49d530fb493c4e138c424682584c3ed16112c3e1f383e307c22c3a701cda308fe36ba700cea91c02384c1518e029d533b1c9638ea8a73b0f143d4514d82ca45329b5c3c326d531ae1c08c6aa3b704648ed53998c2e114a9cbc5ad0b5e260a9cad2f713154e4e20483b088db01bc23653918c8a17ca9a8c03f089d2e5e26e8b9684cf099c33a533ba676368c9a88daea71b0f543dc5385873a0e4c19553718032004c064536d8b4e1ee29b5c3c715e54d9e29584e0812317140485361a1ae138a090c51102414d5e2418f3095e306bc578429185224d9a600cc011f19450e1519142a6774cec79a84771e994d4623a8da8a67711f42418f26a3b714548ed53398b0616044fa5297a52e25aa058cd2917ce2ed46ac80b11aa94cbe2d38fdd013a18e298fc62b20954c5e96489daa62b16b42ad51438c56450a966c60d08a10d061f692cd06814c46912832aa61b266c4d982d113cd0246048893103ce253a048c09125ff077449752e5930607844a64bcb87a62f2c600832c86930df40968f8a846f190c1a482369a571a0412d8d2a82430bec09051db85f6476a29ac5e70a692a3e2c285870b062a3a4ecc5850b0627ea4adc9d903d2256a622c39d01fd296e7a48f6108fa36aa279c4f3188a29f2279c1e303d2297224fc4f3093e13cc51481e714b513ce0f584f2893f078424f52d78c26112a5cbc613172d4b561dc83b7077629ba741c79b05f23a0a969c19303a524ee9c2895903ce24ea66bc06700d2335a965d36d03d2078c4a752c9934a0b444c74ec7854a)) (q (ReplayFast.packedGroup 6 0x1b3c4708869105e219c44885e7047e00dc44688650daa0bb423b8a2694c300dc0c4847d06be207c18386f0944f00dc32a8bb903120d7c040801d860e0074103488d973e31cc63b847d205a473c63e877518f12196432847122092196432888d177e35bc476c47d13d522363cd888d08ee2cd2446c6b308ee2cca432cb0b08ef355423e8bb4845700dc12b865b006e095c30780b2841b2ed469484771a1500de115823d048200dc23888ed041a2194932888c91e7342c23f8d40911b0ea41d1834b0f3a15bc3cd8575145e153c37487730c7633dc6948479196633646ae885d11e61b8444648f380ba234c62f855518ed21964768037048208f41158a7b041a00dc238856f0aea154473d46938382136e96586928547127c51382a303be076454242a3957a0794530420d90ca00dc23884db22e623b4120823d045609143cf879d0f1e18642f9861f0c7a33646ae86e11966336467b8d651aba342c19c82a30bf60a3410648658456090401b847109b645cc476823d11fe187c31e8cb319b233dc6b28d5d06721b84151820d10ca1b3c47988e11c25136e11e822b048200dc26d88ec95bb039c05344db89b629ee51786e91a5211e46598cd919ee359442e805d212e17dc375828c89b71ba447f84db19b11ba669484751a15136e2f3863b1a520eb41d182c508e20e6c23a8479196633dc6a08d5d1a160a8c06991a710ba107c14c8be7081e09d456e44618de61b846c04037848a355468286cf048208f43cf879b19b200dc604862718de016426d90f3041e155467d8cfd053e2f9201bc22b047a090466c86e911c63fb4230861f0c4e00da230c23d1a0a3364367879d0f361184604917f041e084414f833514f632b4320854b0ee532b682f86cf0aaa084419a820f053e1e743cd8cad0ee618ec84a8d32995b1e7c3cd853908ba346a53dc335048233dc68286cf0aaa417c120823d073615bc1d18567212e30ac6bf8d19083e34ec20790930a7203348b28c511f1a32b40498a7b181a06dc5fd4cada0be424c29c83a4981308ac6594037845600dc3cf879d0ace15d447f85f3194e18641008cc1115632b4619446188c240e46044d1b97ca34ca604c22b048208f466c8c0907360e8c20f8ca3881e2772230c22b08c232cc02e8d28981333c402e8ca288c308ac1208461181232ca68cc241048a1e7c3ce863d25de17ca604ccf706723592230c3a9074608ac120834d047a341466c86cf0f3e0eb43cd84610586267c604917f05462cc46124c098f3e1e6c60482a5166232f2230c22b1a0a1b3c230820d19651186115823d19b21e7c3cd829f08c233141518d7f166318f43694461845632cc115823d0482341466c82a3053e0ea41d1834d00c2241459880930f3e1e743cd80e516d614e4230875d0be61b4c39386191af92cc6115824107520e8c1a68b309a0b08f466c822b0482238437488ec995b064c0798e9a97cb18ec36948ff8f3e1e7430d85f291db09146aa46e9806e1e7c3ce88ed0dd2186c2f9861f0c7a3ea432a90330dea35e46118d4a8dd31e7c3ce88ff0be6187c31e86e92066345247fc6150c3223fc3138cb919821bac8d648ff9f52473c6bd48ed91da23fc69485491a1528be31286271955240632a86d501d123fe3cf879d0c3617cc30f863b11fe3ea465c865501a61bd465748ff9a52017467b8fa910ba359437a907e91db23b48198d3291db18948198fa91af2152468a80d3239a352a42ecd5901a6350241fccb319b245fc60e481f9a5a343c23b8bb88e7b17ec2fc8d188c63485427b9224835718c40d586d100e51c1e382870709f6032c6f74707903e13ec0658d8309f61c14385870709fa465c41f873d019627ac02f885d1115236e01b8250911b17dc146488b9bc611d46ee485da02a00e4227844d012a185c2ca8251033220a69db85308e7b20fc27e919709f6032c41487010e0e1b5439e8dc1111a00e4227888b0bea37946e9862510b9223646d84751b9a22346f048db9bce373c446c4152391222e2fb91971116373c313885c911718946e8885d851a45fa41fc4fd232e13ec06587050e0e20fc4f5485780ae461241fcde308ea377401c844f0c2e08d43c9483384e63722414c70b1bad207e27d80cb0e0a13f440f89eb08fa37ba40fc4fb01961c1427e873d1bc618f48118467002a003c8208def090616dc6ee8be717ca113422785290f93185c9d9473d89fa27aa31ac3731ff118ae5b58bae8c0b1f8497345e18bc2286434089f88bc319f433d89fa8a9317ec23a90e08a8f0f340dd433187960bbc212423387aa16649754113880e341206bc3fb211501f62dd83f903a5009e3bd80d7004e08e47644027804e11c49e3877b00fa3cfc9de8db680fb1dec013811301ae01f41198ec882274f447ab407d8ef61ddc9e3802701ae4f449e9833123da151c0898dbf1b3e3654018807c8a8f009470a8f831d92496411688291d4a40448fd43319e8e3ad46d38f2f045a47b474b8e0b00464964075c85723f5035e3bd8777278e009c06b8665041211c479f8f831ed603ac9e88db71eae00949de917323da39cc70a833727aa082e812823f1d4903ae122824b1d4a3bec01891fb10aa1b3c07591731eae18c446881ab053e385407385010a0a07349e140eba3f621543678e7311a60cdc02c8f57041647b41508e1481af11c427393d3279e) (ReplayFast.packedGroup 6 0xa2401080b111d220bc06c8103809e003411d82890042020c474882f020623842aa917f020a0a7c68a8c1117b602740ca90f318ca019c14e91171a050a763cf879b1661065668a879f0f362f9468e40d9804a491a058c73d2471020e313804f199a00942fd807f19ce194c2fd88e311d23fb4417912d1156083428c8c3702fa010418f813b01e6061462f407f8bf61e743cc83210c321d4428c84391fc248e2010c00d0476336402782890c4e00341218555016203646a586f500fe0c8418f8d7d189617e4010865122f6491a03fc04f0aaa45fc612861b0c4e08443cf8579075e15bc2b381951afe46dc69991d70206020c5f9829d1af21dc4470905f2126053463b806700fd0656027855522fe309447f875321e6191c63b806b00fe48a45f9407f809e0a7404e8d79203a1dc407988e9189620bc010807e81b302c4144917f11fe041414f8627009e0844006863b067614d408185df01b214ac3d181950c1e0a748e68be28c1f47346a341958c361e7c3cc832103f235ec5fb84dd0d590366144800d0c4e013c108917f016223fc31d833b020a0a7c29a85df21e60cd4470905f212614e4144800d047631bc41f8067032a036403f45df809e040c19a8c2b1aa22fec37a807f010600840be8c51063e0a747be877111c2417c8498539029a31ec033901e8a6b1e6c41788e912010cee47f863b0c7a45fc60a8d3b1a4a43cc37a8c6923ae019c027810300fe2f7c010809d24a630f2058c04f0aaa0a248bf88ff020a0a7c19d88e9105e040c6ae863d0c7602c460a8d3b17be43cc04e8ba718d102c647f8289009e155419d88e11aba18ec31e8105053e003412180370f3603a4380917f1aca02c460e90f3013a47cc637433b809e155447f8289001a090c19d863b1ab90cee295804f0aaa23fc29a863d067514d647f8647177a35e2295c6eb0ee10cee47f8105053e1e6c480864685730c7c378428b8f3e0eb41d1879b0c7a490416186d2851300341218d54845708ac6aa400d845600346aa422b8c1e196c05940458f3e1e7485b400d801a117200ec8e9105e492a006c00d1a16120c2fd801d105e23a491c8cb2803b33dc659804f03220832006ccf7006e192412b801d08ba0114006822b01e632cc144828b051b17e46b0428b803e11f491c8fbd11d205f441782b9242e019c60e4045845614ac0224289806e192412b828b11fe1e642fb85f917ee35ec14484dd0a690a2e00e845d196611f4864422b9966063c11580d98042310a022c47d00a2115447f861f0c36011432480370f3a1e6422992150ea2128c27c830703f20c9c26a80d919660a2c0c7c18f18850a2e0408fc7105a0a7c448919305e508ae23e88b481b3007c0108bc8803b00dc5da88ff006e192412b879904560a3419d8cab1a5e013c145801d0a6a1c4c26e8d2501b22f7a19dc28d006e192412b861b0f3e15e41d7856f0ace46dc6ac801d0e221e42146ccf7006e192412b822b1a5223fc2b7861b0ace1e7c2bc83af236e17dc30f8d6519660a34897422b8daa007421585490dae3562006ccf7045608fc01b800d08ba0cec65b8c73009e18bc897818910d220bc3818d0f004a0204238881f121e0c1c38485df26ba081c6b985e7246e23d2384c00f0082311c8cd81828e0708fc65b912f10d220bc0c485df0de20c1c48745df847e32dc027828900f62faa19dc22b001a1c0c659833b003a188c22e804f225e21a4367882f11c212e463a8189121e0c1c2ef820d1a21177e00e86f105122fbc03dc01f00f50cee311845d0daa0bb419d86550c9e1214241847d0bbe17dc3848339225e219c44b875b0f7a219468387191a4121963788307121e06246374709995e329c6558bbd19710cee47088e711d21b3c448882f225e316c026833b03120d7c10683070de2329a381c00d0c4608ac22e8753047e289c44682ed10ca316c65e804d03121c2c3848703195e32e424285f70ca21e2c4748c53105e30cc010808090cb289c027907f09062192446ca27003a248c2fb8c75111a32e2491c6230c9e23843678923225e29ec65e49239966013c4914a278c461b5400e8a271972316c65e85f714f6194c470905f10f6298253dc47d14c302ac6554a278daa0074311804f212e1b3c470888d18ee31d488a847d015631a200ec79f0f320072446c04f212e21a4417818901060624027909710d220bc106886588fa1522055c79f0f3602aa2a4cd291a16357431e88fe88bb00dc5da401d8516370a006c22b047e00dc00e8bb5196600343208d64841b120c90c400d8f3e1e7447f85f30bea08346aa804f001a31ba106cd550906342a00ec22b047e0ea41d1834b006e007447f820d1b1a11742a48bb9174a461c5d4454988ba2234432445d8f3a1e6c6398c7b18d2319451787730a7211748888548911b0cdc0c4888d11a6387c696488d8f3a1e6c4338869108620bc88480810a7200943b98d1c90cb32dc62d8cab194e06242fd923e803b32cc01b822b047e007431d8d77178231ec69d847d1c3e06248b1401d8c3e00dc6c6822b047e0ea41d1834b0c8e007419b8b9f18e631a423e8e871119007630f82110d9e238443388910bce08fc01b879f0f3234a44468865053e0b7c17386a7003a29845dc8bbf177612e62fb84b8803b187c01b801d177244545dd401d8bce187c0c48fc7003a0d7a432c61f0422))) (q (q (ReplayFast.packedGroup 6 0xac15c8ba71ad21e0c3be828d1aca2ef42ba856f0a9a001c18e88e311c2404436783a5191632ac913917f21e62f7c60a8c690066017c59a43a5a0be1b3c167887b196620fc6378197074910769138bd2857308d45da910f045f27ac23e8d28805733646b48037092a0ae420e87190efa08bc4f5802b048e2ed2015c627000e0e6c027847d0046120c6b28d291a1600346ae802b11b2083c8798c1d053e31bc03382f3120642c2015c79910c61b3c80888e103ea12e4135802b1ab117de14f9020845f08bc6594495800e323a15cc783051900de4f58ba71aaa00dc66c824705710c7691c86530c46331215ccbb5090a35020c4d2270c4e4e3a01bc9eb174e00dc16783ad07460624031806500be0ae41619087063a30820c4cbb1031200da18ecc1908f2305215cccb7195611e4657418980720ae2082c5670aea40a2028c56f07462ea201bc2cf176220b45d38d69000e2f54028831d006e3a747538c93192e2e8c645848515ee17dc488871f11c2094c82f88570c7e301201bc189006e041447188e12022417c8188001004646145d64105a39a351c69286eb0c4a04120c4cd451ad62ee4696860108f6062218ec051059e20b43cf87990c260c7435386ff0dde35145dc8beb1a5a12546b746ef806e2bd2028c2cf105a001c3cf879900a2184c18e86a70daa1bfc3778e9d1746322c5e7849519351bbe1388beb17362e745ef4051859e001c4558bdb00a2325c6b588ad1a5d01465ed8ba5007e001c13986ef1926322c02888b08c7f1e7c3cd863f05821b4a5edc007174609cc5dd4bd5974e2f52455c8ab1a8d2f568878bbc974b001c5ea8ba5192d2f56139827117dd20b600383ad07360a4c18e882c9793019404a4bb1974e2ec46aa4bc1974e355223fc47f13d52efe04e803b1f312ef6167800704a52ec647989ea9753025490890be974f1e1c6b44ba584ea2f3a5cfc61700412cd60cb80949667001c1284b31806a01840c9809496170e4c7c64abd8a1a14b2542c299052a02748034823878e02bc4114a7b802643da3dec76f0f7929ae277853511ed29862dc87ca91bf200c46f4a2785d63f2a4f7c5ad11ed27a61e58fd892c70fe419849478fb24bda491c2e5083d243e1bd8fb092032034331879091ff0fc485648fd87064b6a47ac67b146123a61e68e8491cf19f451848b9900e468a45ac80d1f6522ae0038e9d04e63352416c3ad1059121e24386a48217162c285810b24f1225e6389198911b4924991486587964a1a416c0070529207e401928e883f0f3420f47bd86e64d52295c52b019d1e8e1fd87a28f6727bc27689e88f471fdc98447718fce31fa3adc40705951cf634b92fa8e131d2440188268e071d3c53546f38d324d7a368c69726bd18e62d383db25f6315c31c46cb87b21a643d946c987b24a8231cc6990c711ab640386992661070e1ed81c2865b0f241964655880e4dda328ca8b0cf2246c45c84c08c8b0e1c0d1461b880e2eba307c3c11f8222fa196c2f906c60cb2302c3f9261d177e1bf8bd48a9316b43024535a0761722295c77b160d121e06186a688e316dc2a644618ea21e4a100c2011db511762db854e88730fe491743af8b760cee2cd85d286431dd4067431f88064dda164c5611f190ae61c48094856f1b44826429d88ea3b52145c3cb25b10a261388df0845716f42be42038806074a002c1b7031a0012100cef90a7639520cac66b0cde0b220c7c5e70bda1aa2040c04d0101062602880231a8504162fe86508103008c0c480808207065c65240d9879a4c02058c3c50cf616143d5400da21e0032055c70b0f3e1e6c15b86ca81070244618894680ff24ec4a389e103ca258a01bd073176211f4692401d9a52355423c885c801b1e7c3cd863d05161c2c3644007801a0074238910f000e34a200ec007001a08a4116845d006e33c4696801d000e00dc006822719a208b4696879f0f361b543708ffb1a6500de00680210c2a191422e8229044e08b401b8cdd1992337c00e879f0f361b5436b86c919c500de00680210402080c30c86150c8a020c01b845d045208b43cf879b015608ac058801d18c2013403f8654803b007432a40ab8f3e159c3cd85750a5a355405580b18daa1bac37086c91af102ae67b922302fa430c0c740839a1600de003800d0c3634a4010c79f0f3a4e42003c037176a08ac00682270f3e1e74312847d0042186c84680830f3e1e6488a86550daa02ac05890331a96001c6bc40b18f3e1e6466f800719a902ae37a86df19c5020e23e862500a242a203fc0252425008602888fd1a150036659845d001a08ec14480210d9e238403f847d01060a2414690e0810733643c18f891ad101fe01086cf11c2218c7f68289001a08ec03f8083085633646a08549090a40ca03fc07f0107020c66c873d0c4e48e432784830dc21522041c79d0f320c8430c87510a32342c2fd8483225901fe273807f0bee020c66c878301561954238939b1ab101fe313807f19b21e0c055864e80ff189c06c807f0162121c66840d999224e6a058c07f08e2121c2958d2e80ff186c1d6839b0ace15d490a91a70a620a6415c4021809e0a24006823b0042120c23e807e81571b543798461015634f2041c5f70bf235ec6a78bbd1a6d01fe66c85550a910086144800d0476008404180b10f0601fc0818f891a4101fe012807e8163) (ReplayFast.packedGroup 6 0x202c9364bbd9002393a46dc8db04ad1aa69b8919885930b240e940eb8be21aa2040c0eb01012ee60389022869f1d8c180834e8b1b1634086851e9763167c3a387ff26d61a4434287b50f120e5432c909f0be52eb6330905c814302842659040804f1e34013879297531d1c9b24ba787b64db25d2c013001e05da523c7e10fb2291a374c7f318520dd43b486bb0d7e40dc3c641f58fd61ba43a381f497370da45cd45e387ee178a300c48f0c01208e2c888228c0b0f24302462186b2440a25cc62109712af62ca92ec93df1f744f746c78fda1b1a37ec6fd246114de1ba85368e33167c38c45dd8b7e1772349c4050d2515560098554899f165455e42b98fea0ae2055c4cf015509de247919681631f8c058426f84ee09ba5d1cccf17d122568a5889484470ff41114b9f877a41da5cecb6b19412e6e1fe8d70966b16c47544b3387a6300257bc38b20d52bd6178929e95cb0dd488942d98fe60b62517c7eb221524f61fd87f70595248e6069358827f1fbc09f491186ae0bdc8f549058fb217fa481c7f505950d961b28be091ff202c2ed48f385ee448a3b8c5850ee123866db8e730302391a46cc5a3274d22c62d687c28387169c0e148ad8fae23da455c5850fb24e72454c2f711fd06460c88da1031a362a0c8c191031638b243dc87b030a062c70d487b9b1605fc6c8485d8322061472d438d9236247c43888251fe60e3420b4651885a194242bc39b1f1920fe0a088989033165497c47fd8fea1d6a3e9c757067d0c5639b83148fa30dcc5eb47cf8b2a173a3cec4f70b9d14de0b285368e3f200495547198e8e3e52388c48b0a991c3e2de915c8dff13dc2eb46ef812632a219fc2f7067d1ba63b2875f27024daa363c6850d8e1f442b0856d1fde0e5c33a46c787260e7c7f785650ce91a4e36187d28cdb27ac335c4ef140917862f0898f132e19e44cc46698e06405463546538806460230dc5c10c3518fe3b286c7273d11de20184768c5b0b44833461f8fea10722fdc5b71002174a298c3cd0b3639442988f8c8bf33e5c667862c8bc70e1449145dd8a2a05a42a845558032005c5e5453180fa2efc43c44f18702067a24ac5b90ffa0fec3e7447d8a622b9429644778b7646047cc81d2827f16e42cc87cf027e1f4220ec59b26410eb68fd872710aa24143ae43a98b7203a2047c08f22cd0e963da856105b61f3a106c5fb009e48ec106434b87b2464483e8fef063b1a342f9413f8c763fbc335813e85731da42ee428d80d611a203dd04f0a461d42025c04b00f507d6885936b072a0e4c81e87cd03e71afc9c041898b6e4692082c03f172e114c30b87b8815719b405084b280eb11ac2f684b280a316f43b387ca806f142c015c58b24f1008601c844c803b0b947da400d93d600ac01b8189001a00dc01580210e6e001c2fc8c8f00a2443c3248d290c4a11dc23c801d1a8201d480888e30c9e12e43758d5d0156336203acd2908f2192423b8007191e07cc31f8104804333dc03a8bb51ac200840c4d10f0dd104161188cd88043001c64785fd0c921e7c3ce86171d12008484685f3188600746ae861f209a1b5c9c7407588fa120c6b08d29173e342a015c0370c920034003802b04a9014e2699262805735a40068037005606244f582f105da0b9c38c8711073615bc1d1856711e600e42e880751f2e136c0e08f8d16623a240298095037e045c9ba904280eb159c2b785d100720e6c1d1805f00ea2cc40e990c10d2501d62bc839b0ace3e349b0810480a7001c2b7857500ca017c2a7807500a5062601b8649001a2cca015c0370c920034003802b04a10176932854e805700dc0068d6900ba1254015800707520e6c598832919ee32cc621904d061a2154367818906721dd46b2418999660e8c1d491251a5245cc1a689b4805712543cf85790ade0e8c2b38799075215d41a58cf7196631bc19b8e1f10c640448268c431d12342c039826b1c42356486284f103a627ac01586e9038e019484e8c1c80bb001c647800d006e35a40c486490f3a159c3cc879b0aea33dc65980510c4e1e3c8b98d2900ba24f4685803920ae05f40c985e30a62310c19a845125a241348e885e71ab22154808840b0ee61b3c4718813041e12e4877829f0a4e35720c4c00d006e0624032864910321e3a0c4c00d00eb33dc0288cb31a5231bc0c3923c80a333dc1878d60808b183402240379aaa1e743cf865b22bd00ae559867b156900365e082b900560b3c0038ba7001a01d4129400d857200ac01b8ba71ad2014400680070f061df41468bbd0c020c740fa8bfb198a062464f41f5801a0c7414680070c46193c47181f520221074640431d8dc235720fac62300ca0a3400688e311c24044367917f21e60e945d2831d075a489c0fa8bf3000215521d6c00719363274334872711510e961d682cf0736001c149879f0f321c3c1d286a723ce179c1998c048c0301941c48cb4874b15e42b785670aea13c218ec00718ea325c0cb9227196a2fba028c02b05720b3c01b8d69063a18043c1828d176a1ba451784e7000e00e40698051191632ac69786eb0c9e238c47090110d9e489c8bf8bdf182a135485e40518dd200e451782cf000e15e42b785670aea323c65983a50dd6193c47188e120221b3c91388d1107e13c414f805f00a118fe0038c8f04e60e92300c82d0dd10e9642e86e8863b)) (q (ReplayFast.packedGroup 6 0x45c2b2833104be2b72664c97b12da25bc4c1897f1a162602542d099076113c640192e08663006c047934e862f0a0c4ee82e383c625e214dc12523b64c7405b801b02c613c2141c1af0b7e4dfc54283d701860a0c201825d1f2e074c06e8cc902da02f466581bb17ee01042b3829305360ec4171925f24990a0e54283d71a7a324c1fc8d3b0faa108c1988317050635866a78a1d0fc6286a6a7c7d90fba286269dcd3b127a282269dcc93140e353c2df83f90186114c6498b7926fe323c69d837b083e0b3c4d389f307e228143598cd89a7734ec4d48d5193ea26f450683c1249e27ba69dc5ad1aba354469d899c9abb272c47989b89a7716b46a88d3b138135464798bd709da274a6a7c6b912810c5e2df83f903a605a466781af199642646068fe90a8e159c18b4d3d9a7a352e4ee8d4783d625026a2c0b7014e15945fb48f386b223ca69ecd3d1509350e6a08bd38fce2f4a6a0c9e70fb22d4a2eec34526f2057c2a985dd21da01ac2b1801b013a2fda69ec34526f2057c2df838918da06848f881170126006c04e8bf70ac6153c93285509a7727bc276853498730f5c61c4a85950a100c9bb8d3792be34ce0f38940950b441c49d815f0caa0e240d0809312b62a146998d3b03d2254c4b4896512c21f842d68d369a7726844f389e313be16b43ee8d3793de13bc81d8b929a67057c2df92b31a6349948864a8582be0e240d0808d26f247c40cf9377073e0e4c17680e5003202745428fbf23961e9c09e45c383d2277210fc387268a045c2d38fe9179e087c64f40eb834a49345d385eb01d502ae05585c2843308641294d2d802e003c09d418f8b4e063a16ec80305b91d963bc86468d8f1fb436186c7269615841a187650ebe34b49c08dfe9a5f41f416d4d2d85b64e7a61ecba918792bee05e801a8523169c092874907024e3414881c288531fac067845f0d3a1cba0c7cd2d080a0f6c0d687991a6a1fac214882725f61cfc3a2818f15fe099481781a5060a4dc40e1442987b61fac413869d08521cfc57d4d2d8fd641f41a5919115f72bfc3b2939e8e5f1d7c57f46a38e5e436218ec69f06391a2635186c3080a19943f98afb0f9a1d7c34446438c861dca10bc217010e45d2670c40304ba0f5c1a282c918fa2fc46178ce11f2d0b260aa8117059134a61e493329a4b165c2e584f718c53486030817a9a3b028c83c857c944f0f2c5134d1b85c63f7a68cc3931819345604791fe868b0f5c1a24d0fa1ca241a685c9ef1a0f3f3c45f4be9816e2fa2682c2e9255d17963fd934a895712ac2f24d039036179267ec2ed22f90a1e1408287076133ee2f785f10d9b1b345834cbd824602f42a344778b3611da252c3cb1979126e24d8641094933de9159043229d00ee1e9803a99e32fc475148b585d222d261acc3524ba45bc1824ce786fe1e4a671c3fb0fee4c3a66fc3cd219533761c28e5c99b316b43f1931a98f31fdc63c4cd58b32200434d4cd188064eac329403b8b3639447c6803b1829333633d886e982b0ffc60a809d230133269a28bbf1fb90dae1fa836b083d1ab62d386ac998b202c34d4cc1901e4a3a65ec2ef101a431a3b4c6410ed132e630b844a8ed311bc81c806b055105e63b48d310ad60c040bc902f0d7e1aec9c08dff0be50c06180921c874b0bf4220874907024e043b5878c83e72e6422083d50e92158c2b086910d0a0e9416d839d0e6a07cc3e54cb78cca1e4a5d8cbb10d221a14659c76b279532be35d86c68f731a7c3dc470f82be1c3a648c3f90b7e324421c4cad810e006a0b0c161193d075e2df816d03ad32ae3318791238a3e4a654c56b0a2204ac653cbf11f2d32860448fdd193f02e405f801a993b06fc1c9937699370d5c3074c4d813a067462680330035325e04781a2992716fc21c83f91fba4d14648cbbf03a5323e40682ef1f65322e0af812509e1245e97b82d11f5d047628a8169023a245a640c6bf00a12fa66178be898ff049c0df81bd26b20e5405c8c27185e006c1c98c4d039d31f62018bf1039d17e608f914888a70f341fc85f8820b0f6c2d381050386010c06d84530c262e9a63dc80d0c092fa61fc8be9238131e6302828295eb0f341fc8af498ef447c7ee9345177e387263ad343216531ce407833a8fdf166440485d28bab17543f7934298df16dc8864c699ffa006c224852e8d7b1cfc35e4c65807e3e82631c00d0af90e8640083a098c3119c23485e7001e113a62fc44f099d1fe63fc841c88ef0f5c42580b71f1a02f423b4c438b32310a62dc44d0896003c8ee4c518e7641c2625c5012149311e876854f0ed60cca621c8050ba530f67ee9371112d2f2601c8bc8986f1fd40674c339012166434d4c3189fa30ae40285d68f3b165c3ce4c298b2e3ffa612c3371d6d100604981a0827f100409f4c2187aa1d246314c1d97e2075a60cc4c701ee409a490c6990fda4bea37dc6fb12424c8a60ac5bb02ce074a608c4d325ad30261db93a8980b0f6c9974c018cee1f5497d4bfb9ea214ec7384bf787ae07025f9c2f725e12fbe1ce8fc894c31fd4530405980b2449a5f5c9db12ba076c4bb4be98ac2074a5f3c5a321c52f961f88f9a97c7166c8774be1a70a4b4c19742af84b60aba5efc3c525ee1a049484bdb8b6e23fa5ebc585253a22fa5eac5a1023e3e525e9c7e114392f3e40183cf08512f2e2d187b89783) (q (ReplayFast.packedGroup 6 0x1f7456048bb95760ddc2f188ba946b24544a34a2b872a2f624c2c1e703c2299a45dc1e703c2297a1bbcd4b127a0dda21cc43914560774511443983ce078452e437786ee22ec21c89a491770ddc4fe443986ee352c6648a4b087203449bf85bf0b5a079c4ae8ebf1926114c12d89fb13ea1f646ae8c7b13f23a6c1698be486ef0ddc4d983771f32352c6858a351f120a0c2d68f9b135e261464987dd0ab626c21bbcf991a960ddc45d843901a22954141894913de24a443982af126522ee1bb8a5506ee3e647da85ad06ee3e6414189331f5e34ea1bbcd4b1f523e6445d8c931ac2352c7cc8fa911760ddc6498283143a286c734899b1d2e2e3a1bbcc931a9e0fc42d685bf08a64dfc64983f90506178450284ed0d6628c47eb88f3059e0dda45dcfb115a9130e2c188bd1176130a56ac1e115a93ec67cc8fb10fba34ea7d8c5ad03c23e641418d3b1f5e25aa7d4cf991a963ea452a8d4b1f323ea47d88fb58fba25227d8c5ad050624cc7d789489f53079c0f08fa908720344141896512a225a435987dd04b60b4c2d68be49f5f13b44734fa98b06298c53384ed13de1f742d685349f37079c4a94f99a106352a7cac9690fb2259a479c9991312261c47989929f2707844bc4f8989da26ba7afc3cd26153d1e12d926e9df31f645294ee39322156c5034a9d8cf219f454e4aeb8cf219f45754dd992d202bc4cd4dcf89da2522697c7d724a1029e84c80a69a4b1f5469244338fca10ca192c7ed1bb10c66192831899c71fac697418f8d8e063a640c3d125b930e61be8c388fa70e247c5421785ce085a1d2c7ff07490abe16982ae8103008c04043ed87da1f4a3dbcb650f6d2f261f28dce83e71fac0f947638fe63202180c763060105e63f6817897530f24671448b89162f221b2c3fd06c901ee30b807a84df1e54137438d876e0e3241dc7e510751f4e0a687d29053165441448979752225a44ac1ad11293b061f183e713653afe141898e9a0707ac0f18a2c886719e48ec4431886610c46814bb197624daa75ac16d03a518b61db862c922f0eec48b4b8f878a0b4c5c74ea9a0564dc409d46a99fba0f6c2d3902b22160a0c3544ea783ce29fa74dc9f913fa1acc4d24e97940a269c3598a0895c71acc5a844b1896207ac4ed89e513ce4c544c544b1929625344999315127d099e4f986811321070e17e874d0be501062588266807b081c020803d03852a2696a8a8915c53a1e37884a089071aa47ee420d8906083220cc77d0aa108ae20c822a9d0b19e45074a858e622a12734ca1b09da27f2189c30f062508ae3cd822a9597158488d4a4f949e07845654e5b8a1a397472d80949cbb00e401a852e9cb7018403292b29c77135414b4e1b9bfe1542709c1a301b612825bfc7d916fd382e01c93989bff48042a645c78bce171a2bbc577083137ee7fa90b50aa5379e1c2919c88c346c42304cef99de06ea6f2ce3b1b5606047354d458ef61282305c5631b0a40042a64575a09e182a20cc575226e0ec2053c01b15f6029a12fc25f1a890a0600383cb050210626f0ca070fce2772544c3c1077e2a2267ec665071233f26eccc81195e17ca5cac9dd0fd228125b2cb650fd21f843f38b9497171f9c5c54c1d96a21f745aa4b6596ca1f643ee8b6296cb2d943f18b66965b16fc0af8c1c964f2cb4594842d164d37562de934a93930f841f1899e89d3272427489ca9ba314342a6806f2219373e1f383e1156d37362c385811521372e2a8854d02c6408a3d3c7a70e6b1dac39a4c4782be16fc6234dc98ea21e226dec039231d1ee62e28dbc83ff06c40ff43d987b21d143dc469f8d3e02ec00d410781c225844a181071379370e50284ed13e536fe76083371e2d36f628387b31ed536ee1eb8f8c9b4f2c1c92082a89b37058c0ac8d9a9b3f095491284a09b372bec7ee4d7f8b4e1dac6bf834a9b2b281435989a69b1b453488785369b170d5c4e74d8993be279445f89b68d431a844754d858ac6477a6c1c6750be51a869628c1e8d1f1a8434785f28d3f1a7c00d4d818b0a160450743a78a0a13841d384e286471e2419187908633001c18c4b0987ce0fc45844d7f8ec21dd418e4c1d880630726bec5130aa135ee03a857c9af30f043d447358a1a40dc65984471edd1a7e84c8dc68d1b2e9c34f868d19661cd42f9431d863a2e9a39ac5130e690a6e0b1829a95f702dc57d4d7780ca44c258ecb47168a22fc58e4d7384ba0b7c1494d71873e333c84c4d6f8b7e100c7cb81d302d22fc26b4c915117e2d2a6b2c779104d0a0e1418d65062f07744af428b82c64aea141c283062e0a2c2f19282862f0a2c4f483169acb0a0c4bc4d51803604543be83309a7b078c4ee429b82b2006a145c283062e0a6c69e828b1a761f7449e92e485171ab414592e50fb2252c0f089809a7b0a6c18b92b1127a13c46b04d3b92fe07844a44d0b92da078449a429b85060a6c4bc8ccb83c22502664c93f03c225da56ec93703c225ba14dc317197a0a6c56e4b9389da281256ec3170636030c49e92b109e22b7450889a91aa2283a56ec283062e24f495884f1272e030c56e89a5136226744d784ed17ad2b7618b838717ee0a0c18d893d256213c46649397197a030c5028ccb17262b743d94ccb925624749928a1d117e27125c9c8bd17252b7656e80b706612fde0ac8117033d2b7665e854717ee) (ReplayFast.packedGroup 6 0x2abe5578efe9563104c7684aaf881e3c92555c11903452a3608889ea825302a498e411189d6044208cc1190252006a53ec5b718e529e6080928894973f3c45649858faa49b22fcc59b1781047e28685950b7620c432980dd1ade047c62785f892c71a0497b8ae9123518ae2dd911f080e0ae43fe862a91bf16fc75a48cb8b7649c243ac3fd042a0dcc3b6913289630e5c1318bc4893f232c43a448394a628f43f28a5088a71fd49ad44398ece2982140c58f0865059e1c288b2825f0a0424180a317520b82051c281090612ec1708c7906ee280405182e1050205d40b3812f0fee2cdc1ac8cdc82cf05340a58ab0825f078455540a385c21e6c1408439130a07ac70e845307a60be457880a313b6059c1b1812e88a70b844c2843918ee07ac2e0828106ee28044dc89db13f6042c22989f488730b8414081eb03ce10e46868a7c85c30a045ba828105c2120e0f589da85c30b844b1828106ee292c1fc84b116de120c0f38a79151a200c30287dd093d120e46f8482949f200c3024a4b92c60a041bb84b11496293c3ee81e11591293e2d6828103c2293c21c4a4b83c22b1a258c7b705c30a040f589db0502258c52585ad06ee0b842588b6f139617fc310814d0eae249c4dc882115be3ee44fa4a739f9e02c2170c28116e629cc140896309620f3452585ad0b0a2abc6e185c911ae245405882e1131d2abe2c285ad134a22b449588bd1b861722539c28112c62dc2527cab10bfe18840a68757124e2aac4108adf1f722b12525c7dd16fd29162ff814d1489258e4b1828113f9258e4b187d509760a043ec8a4b13f5258e4b184bb0ffe292e3798b8e92c707ac1408a4b16922e044b18b2318f6293a4b1c37705022df40858b7b09760ddc5278c8f1ebe258a527c281149d292e25d828114962d0c63d8cc894970a041bb8a01137218844e58f5f13b526161408cc889770a04258449f8c4229ca18cc31904c6006a140c1eb05021f5424f83ed0976292c4c283471839261625d8281130a127c25d8b5094973a9c25dc4bb079e0fb41fc82810faa4652441c9690fba259225dc3ed093e0a0425d8c791ac112ee24f828103ce25943f18a9487db0fb404884bb25060fec95c8482897702441f682810976220c4c2c7e316a5220e24f83ed01222d4425dc2810faa42ea1f6d2e50502127c4c28a4b05020ddc25d8a010b061f743ea88270e6e0f6c0f0870923de2abc56b91b51182220c94783ed15e92616140849f03c226143ee81e714c52bd655987dd156d1a661e4928e89773584140449f893e10c4941849f0b8a337c041449f8d32127c25d8af51d360a025b6c14d0eae3ee24b1c3cd07f216849168bb7173a073a25bc913096e246225dc699093e0a040f08c3d17b1127e24f8ea707f212ec14081e71f29127e24f909b05011a6614087d50d32079c4b18b6d0de625625b6c2810faa1a644b18d4095bb1cec8da469985021f542e28add0d324bec0414add850207845ec46cb8e9e1e4a140c1eb05011b2616a8a188d7f32bc3f686c90d96158483e8ce30e7e1f2c35f85f2917717042038c031c3910c63f9856916d90a067c989dd050231e421844a5829a052c4b8416782ce447a140c1eb13ba2824218828103c20b744bc4281850212942d68b931dc512961bb8a01094a31ec1bb8a01117629661e6880d251e273245dc5ff0c4224944c392b713850a061bb8a01094a16b42c18c8f11762e4c2e48c99050129562ff8a458eae4b8a140cadf079a06b446a88d71f22230c2ff855b1f1e0d8c17c8ce519de0a04080832b0e6e4da44d489ef141922ee1bb8a01094a323c2d68583172617242f188d51f2222ec4d889ef143122ee46b891511aa3e4445d89af223226722adcb3b13de267a252c1e1079a16b44c084a5252e25ac489855b1f2213b42ff897f12e20fd45228add06c633d2522c2f1148912962c181e10b5a12942e484ed12fe0bbc522928115b929161e68621252a25c2252c8d51f2217fc4b8836f094a3f344bf89ef1a1522ee4f78a048f6f0f3c40f443183ce257a170c2e1252903c607884308eb716ac5c346a9900640aa258c1e712b90dde25887d511760ddc35487b70eb61ef63de87e90fba29223deca590fc229123dbc4b106ee1aa449e8a510fba2952354c5c5117612c41bb87bd0f6e1f54354893a8f6f1f543ad87b68f7b22ec1bb84b1127a1ef46498a090fba079c4b247bd86ee12c449e8d608e3b0b9c38e437789621f541bb8dd50f7a29543de8ea909621f8451e4ea98f7a12c41bb90170faa375477c8a548f7b0a0c25887d506ee37543de893b1d3730f46a14d4f8fc227723dec4b10faa0ddc6ea88bb05d23ecc0f390171f2912c64a084b1127a07ac4ee44b183d612c21dbc3b7076a261a258c8bb06ee079c2588dc313ba22d44af44b191760ddc6b781e705061714258850312be4e1c35585e11eda178c40944b191760ddc6b782830f7a4e1c45a84b08f7b171403f82e9253505be0b787bc945b140c7b648bb9a9e22ec5164d5d885a3cda6a7c1e3117628f41bb88bb0bc64bfa6a5c51324392f964c187dd12fd2f664c187d913012e3e1ed85a71fba4e1c9a2910b1d511b0617386c11ae92b564c587e11335120e8f7900509052b0610a825494cf4e544f24a5d929e02bc4b54a4b83c2292a45dc1eb03c222ea525ca4b0fc21fa456d4a4b957e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ca3ecce6b0a763d22391cdcf127d1c8664a84bb89761b6c3708f7089773de43758f7288672bfc5834195832a38820ebd0fd042504a61318dc6823b100c08e8c1717e23a8c0eb40838252269c05e843317520f24041853901224b943848adf1296250c6c087d90976203494786bb928a19be366893889771f6404885ab1a76320c492892b122a22f405885c91266373c0618cc88867020c93e80831a0628a21d2c7e709da10ca041c5c501064a0c5d482e1079212ec0f085ab15be260c1d2897b17b22034285928f148a25c21d2c97f0122260406183a487df17ac2f38772852319bc353427f96ba19b2094ca010522269c05e81290d761c840ee83ef035212d41bb837907920a0c49e81ef268e0c6c092931d1ac202a43918a1b1432265c3cb827e8e47358414184b50bc216bc1bb84ed0e460bd44cd899313de249445b87d315191c8e4cc8a31143907be441896512a207bc4b4427f84b609fa390c283127a2f944bf84ed272e25ac473898284ff4bdc1e2868104fd1aee25a933f06ed04a614889a70d761c8499f81dd0e4625749a381288e47452c18b412993f227ec4ae8ebf02520bd2390cccb0d7702f44bc43ed8e421c8c32c8686874b25ac7f580a905eb096c1698d0f01610a461488a0084ff244c48d889310e20bd4609827e85fb0fb4520429185fa0a444d380bd06ee0e940e189dd17a6277435d81e306ee0e949658283263a26044b580a912c51aee5a181e315850bf605e894683870bf43f987670ec6014435d81c30be619743c449d997162d4246dc7e30fd22d4a148c291017a2b3c0f18b4c852302f41488b5103c62b42148c9a7017a27744a381e30522236c16a85c505060bcc28186ab0bc23b9a148c2d5052207a452f48db89da2b0a148c37707021d2446d80e90b8a0a4417985031b863a5c774494983ba29fa4a3d28322964b2a46dc7eb086919364d891ef1351159e4d087e1136513be2c280b109de4a72143cfad0ace04940d6837907920fd417c88e9050e193225dc7090ce212ea05ec0bd134d22ee2ff899e8c6717040d786328f7b06bc1a283d705923e8c6678d491ae22a140dd83b1160e49342f582d922ad1cce399830484c31e6c0d78b1704c230d23b8d0c31a5a32fa32fcd39279902f605e89ba86c7094446d922080d301a49b941138ed2195c58340bd817a0d8c0898770887f197c21f436386c62ea405e4363817a170420381af1c3a447c66788bb22de0d8c0bb8e8307a624ea1b1c377178e24ea0f7c2d3128d02f60f78363017a1dc45048a2707f24ca43ea8c7b086e28144f78925122a26444508a068ee307bc4ee441f9b7e39aa05ec9dd017a2a5c51380bd18f60fe447789d8817b0de47d6914b024a4c7405e856116fa33fa1b1cd3303de0d8c3ea860503de34cc1b1841f144229243de8c71148d107e0f78d3306c61f54170841f07aa168c62b8770883f07bc6998d4106c7277452789dd07f20dec1b1894d07e2289463d841f059e252c4a486b313de3364492893f122a030c05889328af313942b58c0c86c70f240978a0912be31ec56f8579178e28041b18e97139a2ba44ff4a358af20dda1b1c3f906c6335c9b949d992ca259c4a88a7313dd263e4b28967016225422bcc5a5238232440e042698af209a2319c7eb0b4618ca051c0a3146d251e2d686b30cfa4c62472ca3512491dc63ea902b16c9186e25d834705c107be0f78d470c3626ea366c7570bfe499c478461ba68e46ea0f7c9a71a8e07bc4dd81e9070202f44af41ef83de26ea13cd11f02aa387432a85c10f3606bc2d28c7f0c3602942be85170bd617bc2f8875f05b21b320f7cd4708160e040f791bb22964c747d689d90ac2303498e80a922960e7420388e5143a266c98689fd0e6e34aa0f7cd47070207a45218b7f140246ec092931d1f5a02a42b08fa303de3eb42b08fa31402281c4e68991128e3f3c48241efa4f627ec964898f1396096c4828925119a245413c81ef0ee12dfe645895e948707a48a5895e817b049498e8a43017a02dc2b08c2f03a241440cd4b7da202068a219d29d08652dee0f589368623389c18683111d024d7477e426f877a0fbc1374673835e1e6c20380cf08be3874339911e868316d40a8875706812dd617b83e9235e44725b9c7f30d861c8a5b8c1a318a61e4a40ac59d18d109b61f985b503521e543e1888d124a09b440a4b6fa256179c7ed486d82ae43ea185c3c10e76162c185850b25d109be12d867b0f2a09ec184826f11110c2e39d8bdc84f71e54436830b1bfa09ea07fc39501fd2db6009800f02f51f4681b87d08ce719cc90d4b379c0636aa591c043089d1d468ab8bf50ea12ba657492670f892bd65d290e895e3003c09a4ae98b622db20d2c1a51cf90b6e2d187ff0d2e1ec439f8c5707261a7465782db19f217ca17fc2ff02364b02564c6850d224e046598d4a92230dd489a48cf87864c9a44ec50b1489222616992328f9b143423e46718b461aa2319c45f019e1d7c8fc86330ce11a2e81c878e8c671fac34e8a2f0e8e42ac1ca8393207a1a2c16d85f30f9a18cc3c443658eda0d9201ec3db0b4e4c1401e4881988e4de213ec91104b60b44440887d10e2227413e8c010c590e3e467888921b90ab62da83f102a21d5c3e2890d12520e3c156489f87ce227a563c2f706ae47da562c6b305aa3c02558c4151561) (ReplayFast.packedGroup 6 0xdde63b8b82855f09e417e806918ee03240828c0b16f231e42b48a0f13ea2ce45a583c107c20d5c4c9868106f24b3a13cc105023a2c920e4cb4b122e2bf2082c2fd00d231e4605810518ee02f44ee89a7140e264415789cc820b0bf40348655140216ac2c080c9223e050470e8c7718f215a46e185c911aa231c4788753160e0af46e185c50a061aac2d5832d13ba17845eb8ee713320b5c50c40c981fe09e2034c9ff141201a406481c9020a280417e937926ee0e4c5db856326fe1ae458480bd0b5a43b43a987c1124a245445f8a0683930bf40348c0526f228049bd93450202282428585ad0b020724492892b118622f428f85c90e6e4d946e140c99412032418f8a01020b142c1968a07117e00ac48981011f2217fc4e680eb86ea4792064c2fd063e28042858069141216b42c0811d268a4e1c08291e9019203ac46088c30282064c7c888c711ae14f42e4845509ce1274274406985fa169407f806926f24ddc8b783930382327c02f83891fc901a603482fd1402142c07f80bd085204041bb442981fe06f42d291b91f1a02e41c98c2f039e32fc02f838903350b260748d1705e6204c040ce971e0101a617e81bd14124d147ee81170172327c617806914024de402f806b1fca154c9798d6480d301a421b89dc80d303fc05e83b507ce102c28581bd1fba02e46179345022e327c080811d007a16b42c086d11a2e0bcc18c8069124a24ac49688c3117a209428f85c9082e1cdc336866b06aa328404040698a92156c3a9837500d20d4207fc1bd01d605546788c2e81d7100c63e81d3022e0b242b580fe8193100c0d78799268a4e1c7ee91e907b60404064851f04c61cdc1d8936501d50f5647285fe87871fdc903437985ae283217ec9ff12be170c35c8a010a160bf405e810d005603c217ec95f05fa170c35c8a010b5610dc6828dc306f20cb21c8c6b914010cae08e8a7486330d5c44f42fd9b9a04744af81a703d20bf46058319132626f44ef89cf078610dc17b8a0f0f2a302c4e78e1d01a21fdc95380cf059e433c358839113510c664af82fd0caa28042d5911f02aa05046058e1d0b8207a40d3811d0a160cac18c83d50bca1fec05e8d3908be043409e87530056315429f899913aa26c446482f707d246ba1eac9b713ca0434015432b8caa280488f8155023a0cac21b850b07aa0cb608e89ba8657280428589b7021a00ac4f284290c650bf64ff82fd12be0cac19686b91402341405e850b07ab04341bbc02b140d0cb60f481a7023a0be46c4898b136e46844f2879712260434015850b14024dfc18f89c716123d1c4d0432b83d24e8c4ee42fd93fe257c196811d03d227741bb84e70d72280428583f9140e0bf40ae832b0cee164c48c88c513761cec2c643778d72280408e85ab0b92235c48a837706f32f5c5034377938627044508986865b257c21b85c28633101c88f85c10f3606bc2d1901b11b22ffc8c442af85a247f20e2ca93055e29b20b5c94303c225ea08ec16b0b0e16042c181c5023a04bc5118adf149904760b5811d15be4b1a08ec1c502d616042c292c7023a1c2450741c582d615fc7d692c682d705ac0e2811d025e250208ec93b15be0c1c0419283112a0cb408e8c170b52170400b80df26e6280463e8141063228f44f389c7113a277a18cc1eb128619bc4a641c5863207148a5931d1f5a15841c08307017a100c7cb91010eb50d9e2f08f6c863305ac18392cb017a0d9c18c843318ba4eb21b3c74f18ba1a2a18cc16b060e4b2c05e840326ee0d9c17c8a0107020c642ff8757124e20841bb88f10282073c06e80df0e990dde4ef81e912c10cae0e9893f12890c664e381e912ad0be64b481e913cd05ae5d483070656020c0e283c906ee28d418c8a0115be05ac4a08a0913fe22744e6416b86f606bc1fb83c905f235b45cd855502d50dde69b832b87920c1c0e28fd901790bf64c88a05140202c44898f91054728240e4c5ff139907160e2897881e310dc503405782a2142c3ca85af035213b433c85c90986157c46a88d7123a12a4253884f118e22dc5459063039223c429e811109820e2c39c881d0eb2015c07841c59a7a07840e2894083df1c8c2e441c5838a0c5c8a5933f0d5604942e285e10fa61ecc2838f62838b07bc69a81c503de0bf41ea81e303ba16bc2e282a30e922e6451787eb1ab607cc610896307021584540843509e62a1c53b8a8309da05442e488d5118e23c43a9878b22b21f2a17ec3fb11661fc41bc8cf3012107be0f181e1038a0c1c0f78671128e4d1c56f8083147629241bb8a3f06560bf451c86cd82a21b32338c1ef03c625220f7c1dd06f64014338870907be0fdc983895d03de269a46dc7f326951d0e2c2858714dd0b1e03382c688671d0c219475b81ba037c555436785f205741b38ceb26f603743a6c119033d1abe7cb8263217113a650485ff09d1007612c8255003a239a345c4031882116c65346158126199c0d0868b17d90da65a485ff16510d9646d89d886571d245d381ad07aa0ff417c8369065635b430a836481033b3c72a8d9d1cfe020477b432d8b4a1abc59943198b5a1d6a0b5c3c9080606bc17c816b065a0cac7f38318810b139c042866c88671d3421949638fd61102219c43315fe033a4a8c47b1e9925160e781d321ae30ea49fcc3b007e2b2a473c6430f2110ce3a687430eea)) (q (ReplayFast.packedGroup 6 0x17043499061010a19b20e6c4070f3606bc3748ce90aad072616c87f3175903e600e84070f3606bc08e80f88237072400e811b023a04ac1ee911f080e1e6c0d780f981f2301a0e4c01d02361da409585c111b604741ee801d080e17043cd80690b8a447c2ce81af02b6055407c80eb1ada0ec42b982631ffa30bc22485330eee38848ad84df0066482208dc12b003a2804034811d0b8a117c0e487f3160e0f74203879b035e2dbc1798d1722ae073410482a9023645bc69c830521ae0dd41a8915b043a12b43e8420982ba414a0e6c3b104d213d48ad41c9803a2c1c034906103924eb2095c01d21aa01a208dcda70a0a3b64776853b1ca503ae2ce857d095e205200ec01d072203ac034801d1402327408d8a8f023a2a242df815f221a1d4c50485ad26ee0f7c50387c1124a245413387aa823701a400e8a010a1a057c2df80eb023a17142cf8bb10e8e1c642818dc30a5a04ac08d86f1165a3a7405e82f31a2e3bbc7758419061e3b32075c069003a28042ce81af0b7e057c286854f221a1e9c3cf84ad0a8100765048069003a06fc1ca8c270726049c9ac831b023a07344c3898b01d609e41488988839b28240e6820900390b2617b8357113109e662681ce841301a497a81bf0726049c9ac831b023a03ac104827904e608942b589cd03a60a4617b8357107d09e64ed8a671986271a139c1270fa5089609385a121d614bc3a59350841326e44e183d5136907360348c7f003907160f489b6803b007499f8194803b0714034831b0b8a4bd4409801d140a01a497a85e10d5617144f984ed1459071600e8dc30b8a140c0ca83f911de1aac06585e1175637aa0dccdd913f906562e1895e803b01a463f801d26f606e47d1856d06da057403485190b8a0bf40d0819521ae456c33b80930cda282450289910b5628c432684ef1345007600e89cc837300744af81e9138e0ffc0ae80690b8a0dd417e81951a2e0bcc164874704f1021621e859d14d232a4296401d866a01a408e85c5038a0e1c17e801d04124d74042843d019b024c33382551fea1282042c209038a0fe400e8bff017a1714034838705fa23bc04285870b3a0474282866d019a06e48df819f21ae4d9a0dcc38705fa4d742828e9d001a1d2c1df83f911de30bc0e680a903720c3478b41cd8b3a06bc14884e1039a148a104c01d038a0fe45ff85c500d20e1c17e88ef066a167410491bf03a6068486b856b00be456c7b7938b01a610f4353866d0bda089420f4209803a02f40e283f917fe1714034838705fa23bc042859d185e09cc7e5839b041210f4296856b181a18548ad42afa0723512104c3bf0b0e16740d7811d0b8a1414336921f1d3a033410481cd013a0e9c1898e3f036e37b2139c5c500d207141c382fd185e0fe400e8bff017a23bc042859d04e610f430a85790a5909ce1df83f90b0e0cd42ce81af023a171400685050cda487c78d841b019a08240e68d1c84133e5c2b591711ede040422381b901520a42066c845109a3e4448f85ff1322286c4508a1c803b171403481c5070e0bf41fc88ef066a14e408e819502aa30bc5f8826302523e5c054856b04e61d049ae82e5254e49dc16187810d62082400e8069032a050419a85ab0a720cb417b80cd13361d5c486427380d202142c385ab22e23dbc080843d0cda0b947e583b30372211c46b85c8838b021403485c5038a467c1578d1705e609ca157c06908060abc0e780df01ba3ff41bc42af823a01a40e2874707ba171419a837707120bf20e2c1c5010a02f40f481a705f2278c4c58b9f134109e62e28bff03a6073c2b590d71ede456c21e84d30cda3b92139c0e91e0207a417c8ae31341071603481c9066a14e42e282af04f20714409920d0712009c4ad41c580d2072420180850b0e05546178bf102523e5c054856b22e23dbc08084dd17220ecc0dc88451f2217fc17c408580d21714195808514e209cc1fc88ef070e2ffc54b82fd0bfe2494494891510e6071421491bf0e6e0c64617442988521d0c6bc8a6e885322ac54a41c581a2071218cc59d0b8a3e5c2b5852d0852111c148d15b0522371a139cd1714fe0ed418c82f8810b01a419583350a7204742e28403010a23bc1c382fd032a10d4157935d019a29b20cacc7d0236067a066c2af080617140aa80cd17e23e5c0ca856b0d2a14143368e9d05ca12741868f1904e63b3224ece3d04e6388a21ac5c500d202141c382fd080623bc19583350b3a14e408e81a10346056c0aa8c2f17e204a42578f970ad610a43a0935d143e065426f85050cce00720cac2e5032910a60a082f7023a3dbc378843d09aa19b474e8f67061e22644b442fd8022003c0958449275e495c2828033227502160348335023a02143a383dd05fa0ddc63e811b06f30e240cf4377880606bc0aa8c2f17e21cb435742fd823a01a43a383dd0e96100c2ce81af0b8a0044009800f0256112440a872d0ae635b435384df0fa61412042c069066a14e40e48085055f0abc63e811b0a2245c2157c40302aa03345f891710ad63e5a042c0690392021413ccc7d02360672042c0690392100c19582f7023a05040aa8c2f17e204a47cb80850ad63dbc37884d51d3a09e444c82f884f30c3c7b341c98256112429941058a1a2202064c3b5063101a613c82fd00d203240828c0b055e0ddc63c89f5167226a45a583570391) (ReplayFast.packedGroup 6 0xb2c37980cf21362b549c486591fba4d143ea8639013e4bec34288270e8a1cf460283db0f3206b42b3834326f6072407b89dc86871f540fa8409208d09e613c8638864b033c84d82fd9a9e0be216dc5ab0b5a295a16cc46107de1e42165c0cf2136350a13cc019112d07d61ba876d0f2107264eb87e1138d033e0fa80cf0faa07243f481e303d225fc1a38964839307244ee41f58392033c1b241cd96ee456a0e4c1c90fc6059c50341c9819e281206ccf9b1269033e84d89dd0faa072461f89a7019e072416c86910faa0b6c17e8c3f02f227245fc8279140207d435f83470b8a03640f4839081b303648d441c9819e1b1c35f8179134e078c0e68971259603de9b2873704f9036616c865d071e0b3c39281c909fd033e06784312506033e2e287d5060e036416582d92102117c0678bf9223e38743a986b119fa0504068836713b903661c4866506ee1a241a186c30c7e1c7410b82e70ebe1a1c23780f709fe024c06c41c985b219941c48093064a07246cf43778ece1e42192c5e709f210fa165cd3d06ed069620481a484f31d8c165839d072609e4564920b0649073e2348d9700d6073a1c8c45f019e387488f87530d6203440a08a9114da29c4478849f21b90e3e3b4845e86ef2aec3f38ad284fb0d5c1da8fdd268a02a4080827c86e30dcc3c843678fce103420a8b1916020e3c59e4225844a4d62196caa5154e0a04550432b96122c541f48b2e8233006408c40518ece372c028411986fa046464043218cf20d5c96743198b1e0e92189c7df15890c162d88a448607162c5f94221876a088217ec17d0c350ba61e68a3485c317ac43a42898b162b7213cc7611a95020e183808281fb03f4399427582fa0b82097c17d025d08362688c188237158430540eb8fae4b7a00ec2fd03ba007408d831b12bd03667438258811f023c7ce801a819b3f44103401d932227fc0758289041a046c08e83872762203433184610c2e186400e83cd01b2363c066401d841a03ac08d93b10512203408e83870cc6118430c86110bd2179c39b8581081600740be8275078a1ea448c88c505d2280449e82790b020f149d887370f52244c7c8838712021d4c18983030c5207744b44303929e4bf44bb42e98b02142c7908f771d4a474428f4279927a198c40684f919561c6c17486d284eb007414482a881d703ac182820d0642046c3d183870b5e06a419688bf12263e441818a1b0c521d4c13a8a0117ee0c6404986670bc61f4c488878f01b6314c06642758b02142c01b8bd7020209e413a4303865a22fc4898f91078a1e5408d87a30b5e0cac50080930bc6244418188ad134d0c0e0d489b30606275a1a8c9fd115a2692195c03702021f4a190c289140d0c5e05482f512d903ae144830501d6007418b811a863306f47f580b906610c5e3d1898112fe4e5c4c188bf12263e4447b85e312d90c1618b82fd803a25e2144c20d0236047401e8803070e0f3c477881f07ee024c7f186671f162dc412a9273216900f64018387079e00f47ee930925f6207c1fb8b970199083608d933f0419087e4c08a1d0d9a2752106c20d043e047400e811b0f4627ac17e8581272e0a243368bd68513046c3d1828885fb270c18289c08513287450c82fd0bc626c213ace8b13f1087e08d91b30236200c08e803d043e1ee2106c20d267e046a106c11b003a083413a893d13d60a241548305a72e13ba154c98103ba259a144c97f03ba259213ac20d04ea007450085ab13d60a240ee896509de259a144ca010b560aa44c0420d84ea046c47e811b10060f3c3dc85a30f6a2f3c1c38f2102fa04741068de70cb63a943208f77061a3d5c7238e8903e23cfa13ac01d023a0c4a132c265253209d441942659d420a247794227860a0992106c6f1044e08f411f8f3f1d9236dc1068f76862725bc0ee895486070fac7a342ff870e068217ec5ad14d627aa13cd2f712261e547fb827885530aa42778ad915ae0afe08680368553298c2778a6484f3314497b4269824e1434112914884cf0a6c8ff422187c24e82104c371158107364c581e312d5065626a852e82570e4c869411b93ba0074171411382ae0bfa07cd26b1092233a07bc66516e503ae00e811d1559037609e81b101ed02161ba822107fa21b400d406986223b4200ec01d00d2037404283870391021600e80dd010a10dc2e285031b861aac3fb836681bb007420385c100d20374491819481bb007403480dd024e4eb49ac803f01f1037600e856900d2007438780851b861714281811b01be01a408e80eb07ba0074089812b0126037c06e8ffd080e1e6c0d781a326fa336c2228443057e006c1818afe8257037c03480dd1ffa007409593ad007203e629980f920c22c1a095c0df00d203747fe801d023a068c1ee86730f0e296c4ad40eb803a02142e2901b0a06370c075411b9c3a0072075c7eb1ed5021600e808500d217140d7879b0b82101c667911f02aa03ac2878573070e046c3fb83c3175a1b94606915a810b01a400e85c1080e04ac387808482574d6407f8c0c82370b643f98389175903e68308320810b0074034811d02560f7408d80850412099c07c82a922de0732133c069003a04ac08d80850ad20826273866d087a126c29587770dfa2a6a042c11b0256007422f87f300d200740428b0709ce101c3368b6f17fe2d72042cb07080e))) (q (q (ReplayFast.packedGroup 6 0x202418d803c812300745014083900a4bec34288270c220f6c3cc81ad27121cfc32c81f5249a4e4a02bc05701061e8c5c680910147202463a4083803a020c02b89e70baa00da02bc0570162015c8d980a2807b13c401e40a389e2028a058c7a31719028e18d83070f460244404803d807a4a8a048c01d142d020e5af861f16cd015e5aa861f006f2d3c00ec05703d6250402b81e912be015c067801d03c600dc6708978806f015c0f4895f019e007409889ff0106033c00e83d701ae024405e8283140222fc01b891302023e447c689050ac23e8c4e6409180ae07a44af8091019e081400e4091810602f402b80cf003a0a0c50081e90816035c05192c712a6259416a80910192256c4ab815d06ea1002051c0cf00ae028c760801d050628042d5813101864ce46e18e970a6a22c2041c2e300af015c6998083019e007495889dc8107033c00e80b10106071406c4083819e015c00e82831402020c06c80bd057e16ac1e38587036a028c2e282f91342278c4ef89ef1a5e024449289db12b6211c48a843d0b263e9c33b8737039a29e453440d980ae07744bc40918b56033c535408380ae020c0f3894b036a24ec8508090816327a44ee408380ae277407881b50552033c00e82eb11f9015e4af80570bc6277202bc9dd01b2015c8418083014602c41fc8261017a28041e085ab128209d40e48bff01ae04444d380a3019e0fc474b88b08223161406789251256245445e87ab0b9219dc273827e8163028c69d80b104ea07840618feb062e25aa058cd3b01061e84051893501620a0c06182db1992044469783c1126d04765778b5711ea2c4202bc95f13ba033c06c801d05062804098834500ae047405e812f020200dc4ff412f97d2151a02bc9dd067e015c4ee80cf003a036495880cf003a030c0988283140216ac0518e69025e27e44bb835113ea1b3449289cb122a0a1c45f89b8825f033c00e80c3014639a40988283140216ac2c284ed141a25fc28581a90d9a04bc1654057819e00744ee92b1019e007406180d9050628042d585850146015c4fc853506a1015e067801d0262277406c8283140216ac051816b134e015c5068a1112f626f433c8d2f0d660fc414392a90716273c1a082a110a1015e06c80cf003a04c40b589a713ba0a0c50085ab0b0a172446a8f9100ae22b40f983a480af033c06c801d050628044ee85850146286c4c189c5050e4c7402b837682d7033c00e8283140216ac05183c1068e28345088d2f135104be3ca88bf0e7612da06cc39101b205ac54a839101b205ac067821f2746201c097892f255a007210fc39101b225640b5c16b04f2087c45a821f04c2280406780bd06320c944a5421f8146033c4c081e11296007418d828305de283c50088e9043d09e65a9816b819e09e44ee411d819e338400e40d98722257c50389dd05ba0e3c69d816b14020a0c3db85e3019e04749a281011fba02a42d680d912de25b4498897112d627bc1ac82f7077a21bc492867710fa0c545d340d9819e04742d681a903c2036449b893512720ef4454416b871e033c1d380c3023a1edc1d881e112721b348f7816a8763033c4b789310c4225c21d3c539019e04bc8f787b70d76250a1d2c0cf0bfe156a13cc6ad100e007413c4391814628744b489e7071e25340f082dd13050e3e06784f100390dde05189d686cf47bc50343658ffe09e219fc0cf13d20072192c62114b10c6606792b100390ba60ae90f484c31ae417442058de6281a0e4c3f90b4a0f347f591c1106e1dc20e2c0cf144e0072088c0cf025e028c4a640d79412028e06785c501ae0444051811d038a15a40e484db263a4a0a0e2c261017a0c920bbc3d715f63f12088c2610f36033c051811d022206bc2e08407017a447c70e88311836226c5f8828302ee0e0421982048223033c051811d01ae171414184db250628040619347022216ac0f1897713020c644bf41118b8a136c067811d25064c7405b80a9050628042d5934701860f4419f8b79024a278c4f289df13b619e427685c909860e0446b891d116e1e94088873713d6155464b40a384c2035c06781c506ca028c00e8b7b04c2035c4db40a384c202f406780c319c2028a1b2c26101ae0d920e2c1c512a90d964db81e312dd0bf64ea82811395098613091bb05f90d1e2d580cf17ad098617e832504c2351a19fc1bf25050c9617182fd81ae277217ac3971b8d098620385c1060e1e6c067801d19c21ef20f7ca0d05ae264a0e4c25d080a1b0c68d40d785ea035c3fb920281b3033c00e893281af059c17a80bd0b8207bc0be808303920fec3fb893d18f2321406b8b61140203643a981e712ae0fa40a6833f110a24544c783cb04c10bd67c981ee84c3170413041efa28e07ba02bc0a900ad0b2e59d81f3850e27020f7c0cf003a2502058c0cf003a24c4067801d129616142d789331a7602c417a891d015222f47f581ee83931fec8d140cf864a07cc0e482cb019e31c417e41f3839207ca192c2cb172907ce1658d42819f0b2c06789b70fc227120e4c2cb039207cc6f042cb864a0b2c0e4909b0faa18145f243438eae14fa192c1c921360c9438482cb03ba220a192d09b1ac20b2e5d481c9819e26ea07bc65b03e9033e06780f714121f7450240f7819e1f54192909b01ee09e46a140f7864a0b2c9c486f30faa1cf460286c1064a) (ReplayFast.packedGroup 6 0x175c9a181bd01860cec2b68375006e0ff4949861f0b3614e476382151f3e015c00d914f1ca2098c08083950c060d3445280cd01c60824330877708a2139433b80f1004e03ac3ed80f78fbe2862013c9eb004e28743f28a1a81e303ac0788b530fae0c2c5ab40f196ce0c2c5ad40eb804e27aa071c23f16e1033616280cd049d023e04880cf06ea00dc951808f06ea085404986ef0cce2dc2067c091019e02ac1398110819f024401b8539019e06f406183752526166c0d68ec71f3e015c00d914f1ca212bc1ca80f6819f02440678cf701b220043ea8375006e0ff4949861f0b3614e410a8f9f0af611a435584b101e204fc0758bb701c60af41ca8041069a0b8411187750ef61872075c5b1059a1ac407583e70f86249448a83b50bc2047450340eb81d62d4c1e08abb111a162c2c78b44827f08f411f812fa67627aa078c59b096208541fe8489058a483c5db909d1fa20e548a782071abe180a067c09106ea00dc04780cf1ca20e54078411d917e1eac2c789f4819f02442cd803706ea023c25892930a723f5484e80ce81d7044c07588bf12263e449918abf153a2ae2089cb6315e619f45a3408f8af6212c1a280b7002e023a088c501044a15ac87340f787fa0854301834d114a1dec98982551a4a487a078c37507fa085437780930c060d3437882ae80af3b1c02b40d98122187c50440cf86ea0ff410a80930cce0b3432b8d9e81630e2465b40a39a0213fa01bc091269200dc4dd406999861ea201ec42d1e0900de01b8091252614c42cd803d019e1a6c30f8cc501061f5468b80b1024e2c4458d80c9161900f6048859b006e14c4949853900d2028c06c803d0d3633143ea8d170162049c5c280c9167103ae581867b0cf22be201ec0d9014614e401b803d012201a42cd853125261a6c66287d51a2e22fc8fe891316763e446418b3e81b3028c29c8037007a0244034859b0a621a6c66287d5214a139c06780b1024e2d6c2d8811c819f02442cd80370d361f5401e850b019e02c206bc393176d02c62cd85bb229e34647c640a3806e020c04840698ff201a204dc01d07c60f0450989f713a21f9416a858f0641020e852859b198a15ec42580b70106005c0ad8d148107030c2804069a23e05542038e1d0f36166c2dd81ad181a2ebc9ac80a50afa4c4c67d8516807b007401b803d136233544d6403d806e02442cd8cc5007a02442cd80372526335434d861f13aa1b243ea80c9143900f601b80910a6233544f24037807a00dc03480830136202c86885d709f60cec2b5822519ee187c4bd80a312ea334c4bb409b80d2026a041c069006e102c01e87a1060e020c093809b0c3e453c09880b101524ad417980d715522a9454c80c90cf62a7c1ba80ab03460cb4355803306220e3206bc127229e02a430f80b102620f044c1897f12d616c4666408380d2020c55140b18fca1f6c56d4083807a00dc034809b0c3e260c4bd80a3010625fa04dc01d12f901a604d809100d2202c868833b0bae15ac27d822480d300f401b80910c3e01a43f287db143501a604d803d006e0244098840b05e6345c093914f0c3e1e8429c80690156282406489cc8157049c055914e80d30c1c35585e126e2303c7ea8e05038e395c0bd8375034600cc03440ab86ea02c204dc037007a02f4051809b134d028e3ed8a088137026c05e89ff007a142c39d858b117e246446280a3101643442eb84fb13d6147421689f2814700f445f89131f2200dc1f285b30816028c68b860f140a06a447b826f1335028e285859b07ae033c7c6409b803a02f401b83e50b6606a401e83c10f2a282c4d68a170a16162c3ed88bf1226246c48f8f91107a21c441288ad264618a42ff8a130d6a1adc3aa89d10146265412d82d10c5a224c1848af717be09ec04d867f0955028e1ba850b07ae0bb405180ab15f606ec067c101005502ae1eb811702ae02ac0dd40bd803a187c50140579f3e327a01bc03d0f420c1c29c8057006e27741e6831b265a20446c7917921660e1c38b82d8806f015c84180368163044c0b0819e8147021c05140ab87ae3e340cd8563010e46f457d40a3843645d202bc057007a028c4b9896d12fe0c6c996897b130616c445687d71a0d028e02b803d014626bc4d083cd06364cb44d489b30fae22fc40789131b1e3e4445d40a38b6606a402b803d078227741e6925b265a02a48bc880f21660b3c6c784e70146282474b899104b62cd44e987d71999028e99680c3141227cc0758a04810722fc2d88a4a80af007401e83c113c226b44be8a13063616cc3d18a0b142e1cec2c588ad0fae49fa01ec01d0146015c01e840b060e26b404189b08147281c0518057007a102c18380838c3e20147ee934525f60a1404140a3803a2e2400e8057007a25f40d480a3142e1e5c9b2935f0ffe4e2437987450d0a265407b89d102a21d5c1ab8b748147007449087ed132a209c39b817904fa274202bca07134e00f404883db1ca2102c02b880125f60a3c19d83a90626281202bd34507b639443cc840b035a015c400882725f6187c0d2405787b604fc504403d93ba00f48d98a06807b277401e80570146281a02bc01d13ba00f402b8a150b4a470408b8feb06361eec29c88030f3206b441392fb01561cac28b403d80ae2774048803d079a260450c89b10352203c6c789d5173e4ab44cc403d860e)) (q (ReplayFast.packedGroup 6 0xe0409e41c58aca43fa0e0cd8521dd06fe5588aae837b119c946863d14c106a6400910a834b023c329808d0eb5066e1e68cc0832b0fdc74b40eb89a603aa0c7c37f0f2105e67ae86eb1eb505de7588f39055638220b5c67b078a0f8416b835b259d0596407869882c3203c302415b85ca269a0abc5e71ac505462f0882b012104fe0a5814d156504c601385d30b6e2802095c35905ee1cec3d641278a620242092c3bb259d048e24c9084823b125c836400186721c9c1d6875d0002242c4359096803b00740f641178b2a16dc55e850d276614bc41684c700f504562db927082270f1c1e0895482233ddc79f84751ead03fe04e80c681ef1b5c73640f18b6e30a2075c609115d035e2cc88010b9d033e3fa80cf080a490a067c72f269903363b682e881730e4c8c640b7806e009c1be8c39024a280417d931d068a02dc57d829b010e066a044c69717ce2b2c6328c3a810b02e40138a01012216dc2cd85d30faa17e430f8037076e26ec042806d013630a46c68bc901122734066835705ee25fc506860f0606162c1678d1704da0404358914f02563e32042c0910b36009c50090ef0c3e17e401b80ab137602e42db85d30faa029c280808501922f2450280cd85ae27fc64d89cc81932444247914c8173281c055c01d004e28042d385fb1405026e0138a010b6e16942e9937902be4ddc18f916f0726026c728406d824e307c28681bf26b239dc0418395017201b40cb933d102a1de40328552814f009c500937901ae4dda04dcc9f00d64bcc8f84085806e009c50081ad183e06fc9ac88eb088a0e6c81f807a810706f40ce91b901720a6a038c5a5193e006c17a81c080db1684093850d26b239743508bf7033e058c64f406989aa48aa02bcb3700ae3d842408f3480af12149ab4037804e280401b838717ee27a402b406787ae426457d829280af32f435c828b0036039c12f4037804e28040618345006e16dc2cd90ef0af6174c00a8017101601c201bc0271402015c67083d7037e00dc3a987671afe00744df89e1142a285c4be8a0b0fb6341c31440378712009c500805700da00dc1a2806707ae06fc5fb8069016e06ec080801d137e27844e88357013501a614d801b0662154c0d0846522d900de0338d9b268a3f742a9936f022e2bec034803680db009c500805700ce338412e834507ae063c2de840517a215dc6e58551022a0a6c036825e80cf0d141eb876f02ca02146c280b70381015e1c480271402015c0618d7f0ede029c041806723964ddc1cf937922de0f5c8f88afb05da0a62053c34501ce097c1c4802714020a6c5fb8cad034101c66a8850080af009c50085dd01ce009c500834504be0a6c2a98d8526de0f5c7c6805700ca01c204dc01d137e278450a8a1713a2282c3ed830280e30d140138a0104be099a036c25d07ae009c50081ad080a1a245e89075213a403436284bd058205dc0fe85370d4a1694115406982c601ac2a94067803a26fc4d689e10136285202bc123022e029a01bc5a707b2005c232807100ca0d2c02b8bef006e1a3202bc5a706960f64379879907ae06b47e9831d044e1e0c3c082bb04ad00de39f87af15ce17ca013c01d004e4d2450140279376024401b93350122187c01b8539004e202c02b806705ce0e2433280b120de46c44734067804e015c048880b006e0dd417382150cca41bc05840578122009c01b82170af5009e048861f0b36009c02b869b0676175c2b5806901864d0c0368067019e02ac3ed80c8815703dc066406d8b36049c0ca935880cf2d545a98b2b00da019a034c05701224a8c1398091004e015c95180370a7201a2036c7d716a101a61c4806c80af009c048861f0b3600dc3ea880100ae03fc06180ab024e4d6407187370f06067c0a080eb00d20b244e640698122187c01387d5100200dc02b80ff018602ac0df83b326b2166c09380e30e6e1e0c0cf81a300c2327c288839b035a14bc26685a901d605045a98b2b0eae17fc03489270ab2208429f40eb96aa2f2450e8b3f06ae286c41d899a81c745c4299856b09aa1742055c09100ae030c40087d5004e187c06780ab019300dc07f89cd05ee0d5c8fb89788157024430f80270faa200402b80c3019e2d4c59580678bfe35a449240578712024440087d5004e187c29c80570156312c0788cf701d6019c06680e30202178406440e381c6453a064c11106ae032418181ee82230c2c4e740678d56044403389131f2217fc1b48b3b164e2bac79b41118d562d040898b471aba2d62078c12726b2038e7ea80e281d7024402b8801004e187c067c0cf13cd038e8a7819f26e205ea067c089143902ae0488037004e14e4139806c811f16ec668406d8fa6024c3338123022e0684036817b17e2194a036c06d00de367a044c9d7143628444cd835707c21cec41d4057812215ec043805680cf022458e4057812215ec0d0806d00ce050409880570b36212c054803704ba20043ea80270c3e0b7c16182c707be1ac404780ab09ce17442d480cf141102ae05585b1019f1f0c4928927122a221c86d82fd167503364ea8ac7130102ae1da89f113fa287450d86511421023e048813110021f5430f8b550b621f0c49289151b11022645f911916ad015e048857b0112068401b806d05be4242013c091019e0cec2b58027024e02ac3e98224804f033c048808f0dfe) (q (ReplayFast.packedGroup 6 0x3cc46d590091e910d1e2a0928c868b1f542e68c628683077c566433f84f20cc218ccb230a5200562f38319002a11aa198ce41030239b2196cd3f04f2354a195cdb1050a3d3a194d08900950c967b88f4f11da36c2191cdb106433cdc8098f70863b36c479b90091e9d0c6e1438f36863317a422384b2862f3ddc13c8f6a862b3cfc7b582871b6d0c4e72f81871e0904462b0856302210c4600f8fbc861705d45b583f90b762eba184c4c70a510c063a78ce685fb3bc476a81f11db50bee1c9914085f3024c90683890f22068481c8e1284bb0ff412e8cec85eb1f647b442ef9c1238340f88e0e85d337740f88de2804f009c500403f807e135485142e79eea07c479e42e398de0242170c091157a16dc890903485bb0e244a042db813a42746b780e485b3097c4bc42d38bae0242168cc2901210b362db8d4c8597179c8b6405380a61172164c059067a2372163c1d912810b0e55b87d71569079e17b83bd03cd019e01a80f300c2064c0338134858316dc2ca85d30a1a4ecc29786170f061dd40c88711089e3a2472e81908263166c09842bf9cda397c8098d9085770f2c6c742af9b0a49b2156c03904450aa693682a78ac63614932845c84c309844bd42a18b6e153c97985630ba50a769308ddc85333d4c7b3827f1e750a3e2ca912880bb16dc0f0805d038101e603c89ea851710bc4f54287890227aa03bc07713d50a1623d89ea850711e44f5427f88e627aa13ec45913d509ee22b89ea84f312144f542758c9627aa12ac2551e9903d607980f482a319dc0a8416b8fca05aa0d2c37d034909a60368268843f1e6c10f40eb8e0a03aa0dec0510379021620580848233005c08c4273961e0caa137c5450d450476306811c846708cc048426d8b36453c01a8faa84cf39ec8b0805684c7183459141c3802e2bc2028c09108a610e43fa80510ece1574936915503d236140379023201e1e2438f90d10ea101460288090831f44342868dfe8237030c17940518b7a1d9c3fa82b90ffa063c19186670386173c02980510235070e3b387f5031e0c8c0e18667278a14020c7c7670fea240c1ce839306fe063c1948245032109864b081db13bd097e4ee825b83b6257a12bc7611af90956736853b1ee9093e2cb82970c62138a0d8c1b10b2e15f42dd9074847f162c65d852082e303cc407866702e2064c1c2824f20aa1b2c6894171847e05c425081bf09ee036a0b8c80f01e640e40378791070e0dbc1bd824f02e2232c09c423f901e1e4c1c3836f06f608fc127c12714fa066c0ba423f82722bd42ca87cc83d316dc0f440a9a4b602a42cd92751402095412781330d524a14167823f0d6621443e28ae9055a249450782a7119a241c1758992847f203c11f424f9376095414f8a0102fa093a12ac80f079a4c0c12a8a0102fa2674127c24f0c4109560ad9284849f049c19a817512821f5499691a3070a03a474b8120847f468c502417380c232948c181728323068c0c88940844b06740664185831636ca0a7ce71030a36ca02bc057029d087627589ea800f001c80a9215098e35320facf9703a62e8c0fa8bbf10ad07d65b58ba50189078e5d29056837f128c0f1415d885a27aa088ce1b0f21028e4078090807b00f46e440898f1a15d43c8407f847e4eea029c563277d00f6051838900fe02442cc87ff257e08cc97c85fb0bae06fc8d887910c8600f43898362807b0574048805301121ffc0df87930e8a112c2cc85fb0f224a3466a92bf26be20ac0fa898d03d627fc08889dd0826076c01e895c83eb032c0f9c1f313d506fe04887ff0b32174c2b685d7037e197432c870d03df16640f7408982ba02443ff93a509f602242ed41ef977a3fbc39f83971b0507ae52e8976814722e41b280a282bb30c404840cd90f62502051cd1f012216ec621407f8ffe028c348868503d601fc2cc80a30ffe1c3432c9381277e0c0203fc7b70ffe01fc9c4865906ca009c5728a0080ff136c051807f06ea1a1434883ff02ba03341a7821d2701028e3ff8225037e028c34e8c57072a0e4c1cb91f5049d028e3db935f0ffe09547f7859903de028c3a2866503ea01fa12ac1ef0ffe08940518745072a0e4c127c3730be61db464340a3837e1ffc332871b26be2ef49da807f06ea028a0f7c1ef0457166404841ef812206fc3ff8fef072e07ba112c73f0602158c3d841ef8cea15b42e941eb8eda0dc20dfc09118561c049af81bf012213ec95f84fd0e0e26343ff8599215608ac3a2844b044a1104382870b03d649b48d541eba676322483783890272041c0f541bf84561d14112870126be1ffc85587050e161084048859909f64afc27e87070896263412781ef06e64c5c4ee81bf081e10549a9424f978246aa115c701044f2ef404842258e8a1af2029c8010e8e42ac41493b900a6175a111c44f0f9211320f1c1e313d5079e12d82d3248907562cd914f1f1a32d402f81d483c7296c0f181e71b51087e3cc821b001908161028c5e843728140fec1fd0fca1f7c50e4217934207944a9421582fe38ba104c9df03ca2582102c4cf00864eca0f5ce3703d639020fece2b13c907ce4458dee83df3bc414e8eda83db32d44f640018c5e00020f5c4751c6507a643085d283cf11e46d741e3890a2542090cf1f030e39c207ac0db01ea048498841e18ac647520eec39318b107362da8d2e8393) (ReplayFast.packedGroup 6 0x4f04048405380a60242157c2af012110fe22e8090851f0a3c04840ed81da0242166c2cd012110f6995809082e305c404840f181e20242136c26d012105ce0b98090836306c4048424f849e024221ccbdb0121017602e8090886f3fc4048443591460242219c79d012107a60f480908447088c048443197c60242102c205012107560ea8090885f455404841ef83de02420e0c1c1012110b63e78090837b06f404841a9835202420cdc19b01210e861d08090807700ec0484429986e02420f0c1e1012107160e280908847261404841a5834a024206bc0d70121108638f8090819f033c04840e381c6024220fc5f90121045e08b80908137026c048441d8c56024208fc11f0121106e6628090882b11dc048440d9a4a0242204cc7301210cee19d8090880f1fbc0484405a58602421ffc8ff01210ff655e809087f71a6c04842b9857202421fcc49501210fd620e80908313062404843a9875202421f8c6ff01210fae3298090875f0ebc04843e9899e02421f1d275012101f603e809087bf18c404843dba77202421ecc87901210f5e9a4809087ab4cdc04843d1a1de02421e7ce5101210f2692d8090878f49b404843c58aba02421e1d26901210f069518090877f4a4c04843bda2f202421dbce9301210ed68a78090876743c404843b1964202421d6d0af01210e9e8688090874b42cc048439d898a02421cdc5b701210e562ca8090872316e4048438f901602421c6c5bb01210e2e27d809086fb2004048437b8fea02421bbc5d301210dbe2e8809086cf173c04843598b9a0242196c5cb01210c2e2cd809085ef165c04842f19daa404c6ce42c7812216dc55e877b031d0b0e00d88df02da311215dc471012108762f3845083b34be4048418b831636c20e6d00f228903d607a8940822b024408a8940832b024408a8941214e11dc0ca41b585ea1bd45024113822627ca097c4a1025d03d642e80f4832b27740b0c1df12f10546032806125e5053600791c2827f057c959412b829a0b0c09f40f581ea3642093c2df1ae9044e10e8a04821349cc23540f9865a2eca070cd1705f9034605489cd01220384407881923de034450281b513e64a3c1e580cb02a21aac07c8a090fae06546fc40f986ce038605489cd01c203445028091101e0ae407c933705e20aec9b181510212044c4e2810d1421044e0da80cb140e06dc3eb8df8821303e41fa809126660e545b48a0101a2203c15d83b3266e0bc439b9179057228144f983770b62281c697815a81f3038406881b50272041c04882b9140a203c4f9928f0f6e0f2c06581510d5637147258dd90fae0c2a070c127046602440b080d1140a02a440789f313aa25c41e382c701224d0499489d707ee07344cf40d1812202a48c5836f139902a68418091101e038495180d101f228148f7855d140202a408482f9128104260ec8983130225bc3eb862081530244938856b0b2a0dec05488a681c303844ff40f981c2024446589fe81c3024440780e105ee2502070c09101c205846199083140e28140da810913e616440898679025626ea070c35912820384119837b07920344048880f250a462c21183f705d6054435581b5019603a474b80f91bed0d66070837b0122203c8c5835925450dde4cd882314390d66048880f05f103860708091101e0bde17b82f98cce0be217bc3870122462c95242f1870e02448c59179101e1e4c3c6824b034606840b8826322e64ab40a886ab0639079e0ae8e3281f307640f540e1836a146409c80e1128203e41c283591c5903e60ec896e81a306d44f98091257a2ea407c80d103ce26044b792fd228e25aa0f3c51901224af440781e701c204e421882f110ca05443558e4285e3433c31541e7898a4af440790b322f20e1c1e182f10a021d4423140d181f22ea404884c50d620fec95e81a705ee1e541ba89bd159a21e40688377128245e499983c305e20f2c4d48a0503ce264a1bbc0f901220dd4566880f0b720cd4262887907f6333c03e805102fa2dac89e85d886eb206404842f78122283c465898081f3024495e80f905ee206450742f7858e2ea40da81130f2a03e41f583fb012216e40d389f322f20e1c999918b24e20f2c50289bd1326054417b80af1112056a07ccba901220fec4f980f903b2250499983cb13224bf44dd40f997520fec04892bd13e6270c0ec894122f20e1c999918b079628144cc80f902b50c4e9a48084861727ec4b380af13310656057899082cb1c143868f4282673c8c78581f11e2904569a4803681eb061c6d040db83e20c4a054c11501520f24099816501b64e1407a908f1a5202420b2c32f1c160642099c115012204cc06d880f277504ce08a874f065d04560489225202a16549958127121e462c1a480e91d2e250408a830b0241045604881152449049e0b28090815302449968a0901224d244a083c9024e29f4407928f01522732093c09124ea04cc996812707922b3453e880f251e4a141bd8a0112e20bc4211819515d107d60ef89dc82d33b3c3be8200817f166c2dd80bf193e132c60a80f302d22c2c0fa4371898e010c29492cc811f023404743699e6e3dc40f88f4e86cb28145f5867912ce26040ed8b52815b0e4c9454023804602b2052c0a5013a13921b1cda11e0a40247864351a0123d5a1a7d09d201a1392164c62f05910d3637191428697))))) (q (q (q (ReplayFast.packedGroup 6 0x4761d98c6104cd03868048db281bb134c263822b0f323a2402187b117964b3419683990a51031e74481a2813f0bdc225408786960a141438f2680bb0b544b64051800211541cd82f705a20ddc01587d50a1a39742208189001a021a020c0d112bd00ae02880a300a21f540208d8d00021154210805d087e154c97985090ef6067c080809f00aa026c06589df00562d4a04dc09b1e39027e02e800108aa0144979819f006a01042a9877b0eea10fc2b982a70faa00341cd80dd05b20c7c9bb937903320e7c8f882db047a3efc070405d80ba057c16c409b83e23c1202ec15900c2064c21883b5193e1402028c1b305a501061c480011b1a10ac01c811d00424b4422892151f420bdc1cd83770faa003402e804108aa021c21f8509033e040421080511fa2026c0cc82d88137026c502809f097605e204fc1b900a9021e1cd829b0a8a114a020c03900810176010801d85ee0e6c003c0a306ed00061cd800105ee0ffc1bb80a3000d00060008093011a113c22682cb0625001e0008093010e2e8402e811d0712001c00e405d87660f142868501098e103200ec00101263634043808d07360084228921505ee179c1e8842300d2131c00681ff00361a7c09482f31a45001e1c480510842001c0438001174210ac0498d8d011a0e6c80680c7054e0174154819f003a108c069834502023a2413480550a12281408e84510f1e3f44932809f02f206e604889df16a61cec33d823e82f3015405b896b131626644c9899b07e6032c30740c78712021c0008ba1012602341cd8193055a0bdc1e88377068a14341378041823a3e843c7401d8736001c073829f010e4034046838900a200045d0809302fa0a9c02e82a9033e108c06983451d12003428680dd023a1144183878f1fa249940208231003a281404fc1790dc21b6c7ac4041940a027c13a80411e2239948258eba813f3ae47ad8f0f263e398a020c2750dae3c4c75e904b1ccd00767708edd1dbe1b5c5024007810e00045d08093011a0e6c0af937711024de402e83930a1a0b6c0038fa1079e06641c48c6c8003024c043808d0736027c000801d0d7235bc0af937726f2095c153839305b6039420d83cf0a020294020876b24ca1a3c06380e0808300749bc808d1ade021c072809302be0a9c04f841b0a02029433b937707260b6c1e786b900a2108421183a31b1a37ec082838918da0004273878f00821cdc12882cf140a3a5c37c88fb122a281c83289dc803b0074000813f05b101c612d8978803b000409f8421073600741ff82f70712024c6c68087011a02dc5fb8071069e055c8b68f0d00aa2774065c0b701220d5c4c4405587ae02dc4c38091136d01061cd878f26de0c9c06e401d800204fc1c48421012605f40208055083e0e3c05882a90f22064c2a58f0d04c227cc0ae8f2f1e5238c420991d11d1e1864230830703f20d84065888f1bb6214c0db801c80ab015404f4041812602340208312827f0e2402884210126021c1cd8409267e028c1de82eb02b60f1c3c8823105ee1dac09f83332046152c35581b90bc23b2c70b82ab1f0d06e606586ab140a07a40f581b90d66178470c81c71ce907a66e08df305561b5c6e941cd9d863dcc1558e0e827f024c1cd8407267e0bac35585e106d1031e1cd82f706ee08f41238c6d027e057c0cc87750aa5015604985008083024c1cd850d01da064c6984001a2a20104000824b077a08e412682450126363402a83e9039a064c19780c7137a362c4ef40c78516031c7a941cd8aa610fc3bd8563078d031e0be851b1d3238dc8128193018d01563bb878103d1010612691511e19000600087770f0245440f4400380aa45a2000c00122a23caa000c041052e092c33b800304720934122809f0126021c1cd85390ef607341a282ed22a20002176c5391e063aac78485430e4e0b2472c40418cc2196c11c824d048a027c0498087011a0a5c02091511e050a5e332809f012606ce1e380b385ee1402020c0b3073614e41ac877b039a07fc00d81b3068a144c2f9804104ee00067478eaf00023cb204fc09f074a0b4c1cd836f01260784440822b038a100421a8431071e044c1b28f32813f0b4c04981c5080210d414b81c5080210d41d9809f13e50a5e1c78112852b0e3c16940d7a1060982063cc251cc102be7b286df0db23dc2056ce371c6607c472040a983e23dda04fc093080210c41cd815d013e02a41768a0501ae3a147b140a992c212d4054409f8862024c0ae8961096a027c054c0cb132602bc6f4409f812636344e7843112c210040548297013e031a054c24103f226f478b83570152277a04fc09f08621004056829526ee0f2c130428f872a0a3c07c80111af5114e17b81b31f85112628680ec8333064c0cc839b006a35bc0e88be122de04f2200c3d108a60ecc224845700ae064c11582f705a60e3c2e3819903c20e6c2a78057080245b222bc2d30ef607040f0839b0a9a01bc0f0839b05a61dec8e9854c88a70e241d2843118da0b62224c04309b1111e7868f1704fe3c12222cedb1dca09fc76a4283888a3cc479382831e6911162228f4903e23d82222c27f08fe3d32189c4410a1a064c14740918626024205fc0bf01210d161a28090811f023c04844439c9e0242160c2c101210ab61568090854f0a9c048413182620242154c2a901210a8615080908883) (ReplayFast.packedGroup 6 0x1e3a03fc01d05b101d600e813100ea0fec16c407585a6024c01e80b2803b0ef400e8075004e0e0c01e80a3074a01fc1ce8167087a2ea41ba827704960bdc3c980d5246a382c049836880ff028c00e80d1140101d61c380a300fe01d400e80c680ff0e1c096407581e201d41fc80a3070e0ef43c681a3034205c474482e5070e00741de83a5007a149c74b80e080eb0ef401e812300fe0db41ea81a30342028c15c817100ea07a203fc123003a009c05183870eee0f6c0d181a101e601fc1729273027a035c0bd4123803a0e943068493014601e41c88a0101460074068c02701a2257a078c0f1091a0e92078c637003a11b417f401d807a007405181b3074901fe051807e803b03c400e83870245007635c803d003a01441c1800101461e4c705813e8003000422a839b072a14341e291a50882064c86f401d870e00740d081a3007a0e940b8850081c3028c1de812307e2458412580e082470ef41d2803d0a02048c096c1a302e20682071c349025a0e541eb803d0cd21c0c0ad81a706f6028c1c0845b18d61d3c7d2836f047a07e49cd80e3040a069416c420581d2345c7128dd70e4206dc54941a7872a116c1bb415b87023e941228c6a81a304ac50281a714120ef40688213137608143eb8a0707aa0e844e68991173e056a102c12b05ca0812109c12b140a28241199329140e0fdc3eb820581d236547c041d5a706257a084d1611cf64a348d58d9711c2379419f8108832f1404095c12b032e0e3c1d741d183aa00d459893cd076d04ae01e9083025505ce1c693cd012a074400b8172825704ac4a041f5a40247b41db419d8616402a0cbc03d128225e484181f482cb04a401040f980ae03e40df416385ee0dda084d10f1b2e36cc6c98d991b5e36446da85fd0dba059201ec3a70cca00f41c781090712031e3c88793251a031c097410987120e3c14a838b0f26042401c92c4821300f473d838f0136042420981119eae02a60548f3e821344fc4ee40b188921104598812e807b0e6c1c783c3071e10e41d3803d197202c201ec111071e0e9c1e3803d0212068201ec665022204bc1c783a702c600f2088c39b071e0cec1d382a902be065c89f82d8807b11ac8b985ef0bce04441c0803c82130e041cd833b07860a84157819d0ed604220c5c2891375061621880268303009c16c41658c46193c83d805881030e2c68f934301860bcc68b821b010104ae4ee80f583ca257a077cb5116a619ec57640dd83a2074c2018d3881af34e41ec40d5940a03444f9867912cd027e1798d170309022e5d98d532026342203bc14b025500560228077002a0a147b14015802a01141958f4a80ef0054022832b1b59011600a8325002a0c749028df1008a390c03b808b0f0e0ed40c581a320b1022e30680798786027c1bb40779c860e341da818b1282191416c40459ab2355c131804501ba0e2c1c8832d1efe01d65048a070fae2812027c385043501161b88262802b00542158323008a458490080790f0e03d2022d161073618dc1999201002a0edc1e282d306ee0c2c17b89f30a02057406b4015802a3dc479b804f002a01146ab916110be003c96682cd098e0eca027c015008a01dc6ab910f00ea3d04759885f009e0c6c799404f809e140436a871702ca1c5476b8f4510ee0d3413584111faa3c1c6ef824304e23a5203acc61073606041118011001e11ac03a85e70896148c10240459ad60114688407983421dfc3c382ae80ef00546d28db90c1a18dc03b808b089d01de3068bbb1aae458442f800f08a20b3426382c6802b00546d84029805201a4320928d030211ac007822280d30bdc2638346802b084c00a807700f209e47b180d5073635646ab910f1d8a03bc03481818632410a077c39b0a7209e47b18d591aae0bdc263857d0a82150c7be8e6f059206043938e431d123dea06ac7291d8a189c6cb8c61051a46ac73784d51c223de46f882ab01320352034c18b1c85005613c8f63002a1ca47628d97251a31841468e6f1efa13547088059065237c200ac2791ec635646ab839b00d20e54286857d098e00542278011001e01d2034cc5b221e3b140348df1073614e46ac8d5705ee131c2be85410a863df4737833d00b2219c4348843105e03bc0258e431c22010c10e83328427192419041ff85ce3d520ebc73f088505260c681871c6e229473041459ed636dc1428f5682871c9c16440d581aa050c0a281d681ab206c40b88691072084c0a480d48373094c31a8258832306e40c881ff11da383c1528f7283ff361c1528db283233d441528e0c82f3112c591844f044a0644160817883d736dc7bb90131e7d03867a880e11e7107a679f83511b6d07066bb8cb5002609b2089c38f022506e67788d9d11da3b6a0cccdb51eea23b47aa41899a2e0bcc17e409b81363c320c2c2f11de104767308e5f03e239b2089c501023a0df42e3916d06fa1aac089811d03c236f405182830ef61e1c3c082450576111c14c824b1d3a2804187844505ea103c59885df163d04761be85c7023a0644931850100ae021c3bd84672402070208ec7870a0206fc02b811d25ad05e61b98ba4829b061472240f981f2053442f40f982b231841fe87d5001a14341cd839501f215f400a844f1646003c1474159a06a112c010844d0bce022c0df412987360e5472d40878696021c6d1827f1b51)) (q (ReplayFast.packedGroup 6 0x10e0be802905a6008c0018e73008600d46bb81870265010e0218e728053000c739802900560934021c187042900ae0018001128100a6001802b1282000c015824d048a092c01a82d31aee4f3411c812b004639cc1db8187084e3c547568f0b1da63a347038a050356071c16b897280470b4c0018075000600e49e68095091604ac1db83c105ee13541bb83910736008c68f800b079e092c1c98397160a0ea40404023879200b2001c003003f051418a801f062e36da00fc2e122c1000e0068e73000607ac00f8d671b6e3ddc4768f5700463e140cb84c709a6135488780451bea3b2402c886310d2404441790c500963a9470a83df059a0a32011cdb711da3d5c6b3800d0051007e00181eb1ce62384744804303d604ac0068d671b6e3e0c7bb88ed1eae281461180450dae3e045dc850123563b24034853902863e12001c00308aa07a400f88e11962010c96684411402017c3bf8f84803f000c22a81e9240a39cc02d8db71bea007c0268a0100be3e143bb93c71f06008c752822d1d9249543414023804636da026c60d073601e2012c01d1281000e001800f201e3d5a001cf5722c239cc03191ed1c2a359c29c839b00e600943c287771e423e142a8910d26de361428a910f1d92000c317830703060224723813b015604f2012c5391b6e01347c1806b1f0a4f1c0128ec9045a008c75240259b6e3cfc01291ed1c2a26ac19b820b1df501ce7398cb10efe1e147c2806b9f061c9c88782c91d91018e8e1860d075a4b3426984c7240a192409584e7001a47b480c9161037a0e6c0c7850d059a1cd49e3876f035e2f0c6168cc717fa242419b8a05003e1ac44eb897113561bea02fc53b1ce501267308d912012397a018c1ad09aa0f3c1da83d3005f0c24106402d83aa250200dc3b7040601ac05280e4803335541178bb48027354c69388ed1765002e00280131822250400c844d05ee0ddc1c8800a803300e40218a7b10f5004e002839507820ddc26983911282002e68f92fb0186086c7bf816101dd0016009801b015a002c4a080050712026c207801d004e0efc12f89728017004c00d812f000a250400e80270712000404d840f001634845b6801901f603b41308959005a06dc08c80c503e500b64ac810d136d002e002812f050604ac00989410712026c2078001004e00744ac81b703e600cc0478c2f0016345a009c01b025e05f406a809b015a05fc08e8061012a004c08180d506e6026a00dc12f000a0b3c095802b22a62cc400d8a01005a074408e814b140a12941b5897300ba0b5c12e896a805b04bc0158035005a05cc0518d1e805b04bc0159153026e0c040e1400987220dda002c2fd025e2804123809b000a08f4004401b80562502004c12f1662091c04d8009003639840f88e5e803704bc123809b025e00ac0c38940801304bc015915300be0bbc03180491d3e3d3479a8e6d1d86181c01888d310c621a47f6901100e607dc13583071a5a146421d84b51282471c0a381f30132206a002c0e100fa280409782fd025600247208f4d1e6a09f413d802d1d3e0c340a9885510b2216c3678835108208c4761802f212e234c10881ff1cda0cd403081e3004e02340028def0036055416c401b853e006c0bd809d1c3a319c0e6402f9e9a2344761402d847a04ba005c0bb0a010026070807d025e0bf414180db005a3c9c04b8e99209a0c3442a885910b6404436788351082224447180a91cc2018406b8eb70c4e03c40028f5705d232d4013916b06d20a0c1ac832d1a4e0d7c25c833506723d440ff863b0eea1f1c05087730c3a17c48344005805e04ac0db8005021e0574004800b041e17dc05a40d785fa08c409740a98d9e04bc70f82311d6d025e097823d05f900b60f880db01c2280409782fd025608f41188e9101ae3ac4826802d066a0ce419b885510b207fc72f86cf106a234414f81e3011a03c4054809702ee1f1c6334097825e0a0c0f182fd025601f4179826b00c2459461785012182025c25a81f3053a02d2078c41323a1038609782fd048e035404d40db9c6607c471b40d783e2189413e8e911d620adc108407d825e0bf400e8941048e026c03e80d5831a02b203ec2fd025e0074123809b12822cc403e81871cda036c0a440d19c6a07c472440c785ee0f1a05cc0c312bd02ce0da8254800f0bdc003409385ee0f4203fc13722a500ae0c98001812600f4015850100a20004013807e805700740c282d900030e34101801d007a00ac1798d170002014450082d1076e017c0e983a3223e0efc03a8e7b1a7245bc072820108a61dec3be8c8d07de4c4c0718206805700f40008051071a0b4417b83b700be074c1cf83930406007473d80e5017600ac05c8293048209141b780d30136328c17e402b871a080c01e82470462092c000805105a20bdc0e9911f035e01d4015867706de411473d84e7099202cc3c78647209e1a3a059c01d059e0efc13987d50ea600f45028e970df223e47c887bf141100061db838d03a60e4c000830b016e2eda015c01d007a02ca000c3b701fe024c03a803d003a0e3410181d302260004500802b01670bcc11e81dc805701d40898389033e0edc02f838d0406074c1df801d007a02e468b80b31fea08dc1004001807a000401540b3807a007468b853901661dec248820081670e2400e803d04a24054629818906a6) (ReplayFast.packedGroup 6 0xc2c7d540158792429c26a887e8023000c011800f025e00fc00c801300120e141bf8373032e0bdc26384d3002a0e4c00b801100360cb41be83dd1a3e07ec7dd8bf080230e5c1c984d3098e0dcc1bf838502561de411383dd2272093c00880cf059a08a473c82c4803704bc0cb84d3098e0bdc01f801302561e2430b8e8900360e84127807b022e0e34005401b8de20f7410c81b903dd005e1cb837f070a000c01182b505be0af41ee91f506fa1a740eb84430eca17ca00ac0130032065c09784c7002e0ac400a401781fa10340d8872d0e621e2200ac12f007e04ac00a8d73037201342698c1103521aaa00ad39b1f8a1bc2007c0090006008c1c4837f06e6003c00a93cd007243e41508004802b008c00180090712091c1c2837f046a003c12082fb002a034c5e68d1f079e13548e3401580120e2411a824705f6008c001837f000a005404a80610541005600280b1006a00cc05681bb020d003e1f581d101be4f348a98039015a001405881068013002400783890cbd003e0048003004604bc00980190712039c1c68197001e0dfc017400f8046000c004812b01ce065c69c812f001e11445fa84290bea135474b8db31ea237cc7b9814d0621003e00481970006008c09784c705ee04ac1c480e7071a00640098d4d14020dcc20e8377174603a474b877d03962fec0cc4009825600240078197002a0bdc1c48003004607640748191070a046c68f40158256003c1c480030046107474b80e91b663d444768f72801f00240958247046a3804280812b05ee0052004c2dd070a04ac011800f0482091c1b9801b002e007c069800909aa00441328d1715c23bc43738ef2801305f401c87d502ca113c30b878900120fba00fc7d50006008c1e380048037003c001802300360e5417b83590042044200dc0230006003c1bf8247048204ac00d801f000a0624150821700ce36ea00fc17d025600e406980950e42018458983b703be2a9200dc12b0029003e0be812b0006008c0978019001e0ea400b81d9042e43340188178802f0c2c10b401583b203a2008c4d31c75003e0018023003204bc0be812b042e003c19680310a01003e0be812b042e0fd41d780810781000e00883890006003609581bd1b2e39ec8d58e97029e2502001c0030faa00541c2812b0022008c0de846708d24a342f3800f0f1211443a3821a80070e2400a848b06fe004400b828d0256003400d84d31b2e119c8d584690006049c196837d0062070c022401b832e005a00ac011070a0dcc1c4801700460a3409581bd1b2e39ec23391ab0a02179c2f68127002a1f5409583b71a3e4d0c00d8482802b280409581eb06fa0edc3538a05002a25040a784a501ed006e5008077057d005e1c489410046006c02b80290086184c0088d9708ce46ac23485ed002e003c9688a01008e007c3ea837d0f0600ac243837f026900ae17b8405004645c46f28509141200ac19f830506e636cc36f8b3a803f00a400880230036015c0218469001e4b44023928d05ee101400f87890e8e013a023c01108ce17bc94691ab0046006c02b838f07da1e2411d8e890211010e008802300860e3c8d5871a8087004400d80231b2e46ac0a780af140900a601180f9003739ec008c39b070a0e241bf80110052010c245812900ca078465a843722a606744f9810703ce006a021c011004603e4008809280570cc46d740298022071200dc209128500461bf8389070a04ac28080290faa1df43c1800d0056010c09c80470022006c2b984af0992132c9b7806f0092347c25f82c28093091c0f68d768037008c1c2838900521df43ea800d06fe04ac28087830056010c023801102720e6c00d84d70092091c6bb83ab068a150c06e8d1e80930e6c04583450a86033200dc385071200a43be87d5001a0dfc09585010f0600ac021804700220bdc1cd84e5018202ec68f816d0035004609585010736134c26a84c707be093c0ee82df0022333c68f4011873611ac2f3845100222ebc68f404780860e241bf812b0a0200a43be87830faa0034015837d05ee0dcc1c2839b0046012c024806f0a86408c23585e700b2011c26384510afa06bc87c404786fe0e2409585010efa1e0c3ea800d005604e41c2839b0046022c68f809f068a35bc26580470476013202cc04900de408c0118385071200a41be837f025614043be87830faa003401580430096091c026c721140901260118385071200a41be837f025614043be87830faa00340158043009604e41cd80490831012e0958c1102ae45b41998d1f07d6027a024c12b0a020e24022848b0c023122022c87b008a0052021c38906fe04ac28080290efa1e0c3ea800d0056010c032806f1a5a0332021c0290faa0034095850107120dfc3be878300560dcc0e0812b0a02030c1be846b02ae00543ea8043008b2944529867b1465010e50288f30cf6281a015c2f7073614341718dd108a62f5423e402387121e1c011878705a600a60638196804709243328373070a09343c2877f14024584502802302ea347c00182011282209c37686e30dee129400a82f51ce203ac0244023849a19948b0838d0046058c2804023885a0d9c04382f702b1000e015802905a6008c0018e7302fa010c12380450256012c13b817f1c9238a472686e11409012e0bf80d11c71011601a8d77000a0e6c094833b00fd))) (q (q (ReplayFast.packedGroup 5 0x77c4c1835b06ba00144eb400988160f840078ec113ae00ec0b789c502162802002c03b1389000e18f89a680030074504812b0026001400d8a050fbe007c0018009004625041df810501c600044e68a01052226ea004c12b0016000c17b836f0036102c10f8adf0022005c4a081d1001200641b14009801604ac00881d101860bdc1b781f50012047c04f401f80160ec40024013803601c40028021002500661ae89ba80272504008c06d004d0016095801b140a001450487df003e00a4015802d0032250400d840b086202ac042801100aa004c4cc89930202032c1818988805b006c205811505b100ae014801f0056045400f801992f200644af402b803600ac4b5893303b60f5c536402b80e202444a04029803e00860b0801a803f007c00d800526fe008401180c3004b04ac50289ff140e27344c8858b02d5008e07a801a80431084002401f800a002c1688003128200560af8000800b006c00280148033076c00d401592f2102c0ef8181128100160958a010036102c50280051d823a5c0748a090fbe16c43e18927125a208441289ff134e0b5477a82f3017204ac50282d50a1616c43ef83b903ca419c4a08355077e00044e68141068500160028a090256002c500801b140a1f7c2d88203028227fc00a850b077e29544e64015803607944a04005800a009c4af4005801604ac101883105ee0dbc1bb80190806073c00d840b043e257c0618031017e001400a83cf00061dec5158ba4803b0bdc0ec401b800e277200cc00b05a100561858fb680230044041401381923632008c03d00a1003e00783f307ca279a007c97307ce260a003c0070016028c219800b01460cec02040078256001c28083a4800f001c005c00b025600741c68391001e3a5c2f1802c801f0e6c0058025071a004400e81750256003c1c281208023002c00e838d033600b2007c00b071a00940ea800b07520fdc1c88fd30ae215bc1f183cd0146066c9878425249a0aca005c39b0016009c1c682d8800300040d0400d87e20be2005c94113ba0e340b04009851a0fac006400380120a5400482d30046000c00481bf0712002c500828300720254030824706aa1df405981688017008c0018009037e0e241418039012a01840a8805280130e2400480110016003c1f58d1e801f002c00883d90059002e0018023001e04bc095800b01460f2426a83c08017000c011800f003204bc0cb8017025600c41cd832d001500460018023001e04bc004812b00220054280812f0032005c907812f0032004c00bc38d0061004e09784c70032004c0959075002e0b3400d8525081a002a00dc12f09aa46e200bc12f09aa) (ReplayFast.packedGroup 3 0x160f28009000a077c4a740058256001450383bb140a1f9400089f30502247c4128009068204ac1ca840b140a077c0ec8adf12de003c1ae8c09082e25ac0ca805c801300144ff800915be03d2004c9bb140e00240f280d906ea25a2004c12b06ba281400089f30502247c41287e507760f9c604841705aa03d44d384151321001607a80bd02c204ac002840b140a07f4503812b07ce146400089f3140a0eec1408919123e23144128009139a00941ad8415082e0b544d34009a6fe00ec0c58a00800b04ac00089f30b12102c50281fd143a002400282d705aa266c4d9841503be260a002c12b000227cc5028679024a)) (q (ReplayFast.packedGroup 2 0x3e443f28005128200241df82a2800704ac502800113e60a044898f910fca00144a08009077e000c0ec8381002a0a8c500400380160ddc1bd812b140a00044f98281123e20944898f910fca00144a08009077e27344dd8a090bfe088450082d50005003e18580b7014d0026002894100e20f5c01b80911321) (q (ReplayFast.packedGroup 1 0x25040048003072a0034000800f063e4de40af801522de34e40e48378801b28040008005128200441bd842f001a065a008c12b140a00044f982811226) (ReplayFast.packedGroup 0 0x713ba002c000822b06fa0dda000ca07000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30176 : (runProg 6 (evenMask 217) (s30176,get4 s30176 0) p30176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h72 h80 h84 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have good : Claims4 f s30176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3302 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z924 84),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1592 93),Z6106,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3568,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1122,Z5141,Z1122,Z1122⟩,⟨Z1831,Z6352,Z1831,Z1831⟩,⟨Z2754,Z7507,Z2754,Z2754⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6534,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2869,Z7684,Z2869,Z2869⟩⟩,⟨⟨Z567,(R (R Z4782 u8 8) u72 72),Z567,Z567⟩,⟨(R u124 Z1455 124),Z5816,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),Z6700,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3089 124),(R (R Z7829 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z4910,Z979,Z979⟩,⟨Z1654,Z6148,Z1654,Z1654⟩,⟨(R u49 Z2576 49),Z7209,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,Z5226,Z1154,Z1154⟩,⟨(R Z1868 u108 108),Z6402,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2779,(R (R Z7547 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,⟨Z1348,Z5606,Z1348,Z1348⟩,⟨Z2161,Z6568,Z2161,Z2161⟩,⟨Z2890,(R (R Z7717 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4815 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1029 84),Z5006,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1751,(R (R Z6206 u44 44) u108 108),Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3707,Z292,Z292⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨Z1947,Z6440,Z1947,Z1947⟩,⟨Z2820,(R (R Z7605 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z512,(R (R (R (R Z4743 u8 8) u39 39) u72 72) u103 103),Z512,Z512⟩,⟨Z1386,Z5715,Z1386,Z1386⟩,⟨Z2229,(R (R Z6604 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u124 Z2975 124),Z7754,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4834 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1507 29),Z6024,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),(R (R Z6894 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z6252,Z1799,Z1799⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7363 u44 44) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,Z5427,Z1229,Z1229⟩,⟨Z1972,Z6478,Z1972,Z1972⟩,⟨Z2847,Z7656,Z2847,Z2847⟩⟩,⟨⟨Z546,(R (R Z4761 u8 8) u72 72),Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z5746,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z6644 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),(R (R Z7797 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4854 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1554 29),Z6070,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),Z7000,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3306,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),Z936,Z936⟩,⟨Z1604,Z6120,Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3577,Z176,Z176⟩,⟨Z1133,Z5146,Z1133,Z1133⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,⟨Z2764,Z7517,Z2764,Z2764⟩⟩,⟨⟨Z472,Z3855,Z472,Z472⟩,⟨Z1309,Z5521,Z1309,Z1309⟩,⟨Z2083,(R (R Z6542 u44 44) u108 108),Z2083,Z2083⟩,⟨Z2875,Z7695,Z2875,Z2875⟩⟩,⟨⟨Z573,(R (R Z4801 u8 8) u72 72),Z573,Z573⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5830 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2334 45),Z6747,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z4926,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1658 u80 80),Z6162,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),Z7237,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨(R u45 Z1880 45),Z6414,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2783,(R (R Z7571 u44 44) u108 108),Z2783,Z2783⟩⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,⟨Z1354,Z5654,Z1354,Z1354⟩,⟨Z2180,(R (R Z6576 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z7735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4819 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5992,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z6849 u44 44) u108 108),Z2382,Z2382⟩,Z3181⟩⟩,⟨⟨⟨Z88,Z3455,Z88,Z88⟩,⟨(R u84 Z1033 84),Z5011,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1756,Z6218,Z1756,Z1756⟩,⟨Z2628,Z7282,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z3718,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1198,Z5281,Z1198,Z1198⟩,⟨Z1953,Z6452,Z1953,Z1953⟩,⟨(R Z2834 u103 103),(R (R Z7617 u44 44) u108 108),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z518,(R (R Z4747 u8 8) u72 72),Z518,Z518⟩,⟨Z1406,Z5724,Z1406,Z1406⟩,⟨Z2234,Z6614,Z2234,Z2234⟩,⟨(R u124 Z2985 124),(R (R Z7769 u44 44) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z750,(R (R Z4839 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1527 93),Z6036,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u44 44),(R (R Z6952 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),Z5089,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6260,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z7369,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1236,Z5441,Z1236,Z1236⟩,⟨Z2041,Z6486,Z2041,Z2041⟩,⟨Z2852,Z7663,Z2852,Z2852⟩⟩,⟨⟨Z551,(R (R Z4767 u8 8) u72 72),Z551,Z551⟩,⟨(R u124 Z1443 124),(R (R Z5753 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),(R (R Z6652 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3032 124),(R (R Z7801 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4859 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1564 29),Z6078,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4888 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1624,Z6132,Z1624,Z1624⟩,⟨(R u113 Z2553 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3585,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1140,(R (R Z5165 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1854,Z6378,Z1854,Z1854⟩,⟨Z2771,(R (R Z7524 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨Z1323,Z5535,Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6552,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2881,Z7700,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1483 29),Z5865,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1021 84),Z4957,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1729,Z6182,Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z7248,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3645,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1177,Z5249,Z1177,Z1177⟩,⟨(R u109 Z1917 109),(R (R Z6422 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R Z7590 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z503,(R (R Z4734 u8 8) u72 72),Z503,Z503⟩,⟨Z1358,(R (R Z5664 u39 39) u103 103),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z6586,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4824 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z6000,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R (R Z6864 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1037 84),(R (R Z5032 u39 39) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1762 u97 97),Z6228,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2651 u20 20),Z7323,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1203,(R (R Z5288 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1961,Z6460,Z1961,Z1961⟩,⟨(R Z2838 u103 103),Z7638,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z531,(R (R Z4753 u8 8) u72 72),Z531,Z531⟩,⟨Z1410,(R (R Z5728 u39 39) u103 103),Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z6624,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,(R (R Z7778 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4844 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6964 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5107 u39 39) u103 103),Z1107,Z1107⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z3818,Z429,Z429⟩,⟨(R u84 Z1245 84),Z5460,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6500,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2857,(R (R Z7667 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z559,(R (R Z4772 u8 8) u72 72),Z559,Z559⟩,⟨(R u84 Z1447 84),(R (R Z5792 u39 39) u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2321 109),Z6662,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,(R (R Z7818 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4867 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z6086,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z969 84),(R (R Z4899 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1641,Z6140,Z1641,Z1641⟩,⟨(R u113 Z2557 113),Z7163,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5208,Z1145,Z1145⟩,⟨Z1863,Z6386,Z1863,Z1863⟩,⟨Z2775,(R (R Z7532 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z488,Z3876,Z488,Z488⟩,⟨Z1341,(R (R Z5564 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨Z2886,Z7707,Z2886,Z2886⟩⟩,⟨⟨Z605,(R (R Z4811 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1025 84),Z4991,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1736 u33 33),Z6194,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2605 113),Z7264,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3672,Z282,Z282⟩,⟨Z1182,Z5259,Z1182,Z1182⟩,⟨Z1936,Z6432,Z1936,Z1936⟩,⟨(R Z2810 u39 39),Z7599,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z508,(R (R Z4739 u8 8) u72 72),Z508,Z508⟩,⟨Z1369,(R (R Z5680 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,⟨Z2952,(R (R Z7750 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z696,(R (R Z4829 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1503 29),Z6008,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6869,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1041 84),Z5053,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1774,Z6242,Z1774,Z1774⟩,⟨(R u124 Z2659 124),Z7343,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3762,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5299,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1967,(R (R Z6468 u44 44) u108 108),Z1967,Z1967⟩,⟨Z2843,Z7652,Z2843,Z2843⟩⟩,⟨⟨Z542,(R (R Z4757 u8 8) u72 72),Z542,Z542⟩,⟨Z1416,Z5736,Z1416,Z1416⟩,⟨(R u45 Z2298 45),(R (R Z6636 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3019,Z7782,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4849 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1535 93),Z6062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6981,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3267⟩⟩,⟨⟨⟨Z156,Z3546,Z156,Z156⟩,⟨Z1116,Z5129,Z1116,Z1116⟩,⟨Z1824,Z6284,Z1824,Z1824⟩,⟨Z2748,(R (R Z7494 u44 44) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5474,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2068,Z6518,Z2068,Z2068⟩,⟨Z2864,(R (R Z7671 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z563,(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103),Z563,Z563⟩,⟨Z1451,Z5800,Z1451,Z1451⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3082 124),(R (R Z7823 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4872 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),Z6094,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z7030,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3303 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z925 84),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1593 93),Z6114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z7111 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3572,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1124,Z5142,Z1124,Z1124⟩,⟨Z1834,Z6354,Z1834,Z1834⟩,⟨Z2757,Z7512,Z2757,Z2757⟩⟩,⟨⟨Z460,Z3848,Z460,Z460⟩,⟨(R u93 Z1299 93),Z5490,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6536,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2870,Z7688,Z2870,Z2870⟩⟩,⟨⟨Z568,(R (R Z4783 u8 8) u72 72),Z568,Z568⟩,⟨(R u84 Z1456 84),(R (R Z5821 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2331 45),(R (R Z6724 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3091 124),(R (R Z7831 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z4912,Z980,Z980⟩,⟨(R Z1655 u80 80),Z6154,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z7230,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z5227 u39 39) u103 103),Z1155,Z1155⟩,⟨(R Z1869 u108 108),Z6408,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,(R (R Z7548 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,⟨Z1349,Z5624,Z1349,Z1349⟩,⟨Z2170,Z6570,Z2170,Z2170⟩,⟨Z2891,Z7722,Z2891,Z2891⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4816 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5976,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1030 84),Z5007,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1752,(R (R Z6208 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u113 Z2616 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨Z1195,(R (R Z5277 u39 39) u103 103),Z1195,Z1195⟩,⟨Z1948,Z6442,Z1948,Z1948⟩,⟨Z2822,(R (R Z7612 u44 44) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z513,(R (R Z4744 u8 8) u72 72),Z513,Z513⟩,⟨Z1394,(R (R Z5717 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2230,Z6606,Z2230,Z2230⟩,⟨(R u124 Z2976 124),Z7759,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z722,(R (R Z4836 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1508 29),Z6026,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2433 u103 103),Z6903,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z6254,Z1800,Z1800⟩,⟨(R u124 Z2671 124),Z7364,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3794,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1231,Z5432,Z1231,Z1231⟩,⟨Z1974,Z6480,Z1974,Z1974⟩,⟨Z2849,Z7659,Z2849,Z2849⟩⟩,⟨⟨Z547,(R (R Z4763 u8 8) u72 72),Z547,Z547⟩,⟨Z1440,Z5748,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R (R Z6646 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),(R (R Z7798 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4855 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1555 29),Z6072,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2499 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3307 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4884 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1606,Z6122,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7136,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3581,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1134,Z5148,Z1134,Z1134⟩,⟨Z1848,Z6368,Z1848,Z1848⟩,⟨Z2768,Z7520,Z2768,Z2768⟩⟩,⟨⟨Z475,Z3857,Z475,Z475⟩,⟨Z1311,Z5522,Z1311,Z1311⟩,⟨(R u45 Z2084 45),(R (R Z6544 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2876,Z7696,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4802 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1469 29),(R (R Z5833 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z4928,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1712,Z6164,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7240,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z3641,Z255,Z255⟩,⟨Z1167,Z5238,Z1167,Z1167⟩,⟨(R (R Z1894 u33 33) u39 39),Z6416,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2784,Z7578,Z2784,Z2784⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1355,(R (R Z5655 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2182,Z6578,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z7738,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4820 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),Z5994,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z6856 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1034 84),(R (R Z5021 u39 39) u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1759 u97 97),Z6220,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2634,Z7286,Z2634,Z2634⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1199,Z5284,Z1199,Z1199⟩,⟨Z1954,Z6454,Z1954,Z1954⟩,⟨Z2835,Z7618,Z2835,Z2835⟩⟩,⟨⟨Z519,(R (R Z4749 u8 8) u72 72),Z519,Z519⟩,⟨Z1407,(R (R Z5725 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2235,Z6616,Z2235,Z2235⟩,⟨(R u124 Z2986 124),Z7771,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z767,(R (R Z4840 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,Z6958,Z2469,Z2469⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨(R (R Z1814 u97 97) u103 103),Z6262,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1238 84),Z5452,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2042,Z6490,Z2042,Z2042⟩,⟨Z2853,Z7664,Z2853,Z2853⟩⟩,⟨⟨Z555,(R (R Z4769 u8 8) u72 72),Z555,Z555⟩,⟨(R u84 Z1444 84),Z5754,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2318 109),Z6656,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3033 124),(R (R Z7802 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1565 29),Z6080,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7011,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3314,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u17 17),(R (R Z4894 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u16 Z1625 16),Z6134,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2554 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3589,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1142,(R (R Z5168 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1856,Z6380,Z1856,Z1856⟩,⟨Z2772,Z7525,Z2772,Z2772⟩⟩,⟨⟨Z483,Z3873,Z483,Z483⟩,⟨Z1327,Z5538,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6554,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,Z7701,Z2882,Z2882⟩⟩,⟨⟨Z593,(R (R Z4806 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1484 93),Z5868,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1022 84),(R (R Z4958 u39 39) u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1730,Z6184,Z1730,Z1730⟩,⟨(R u113 Z2602 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3649,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1178,Z5254,Z1178,Z1178⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z6424 u44 44) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2796,Z7592,Z2796,Z2796⟩⟩,⟨⟨Z504,(R (R Z4736 u8 8) u72 72),Z504,Z504⟩,⟨Z1359,Z5668,Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z6588,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2939 113),Z7743,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4825 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z6002 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z6865 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3471,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1038 84),(R (R Z5034 u39 39) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1763 u97 97),Z6230,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7335,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z314,Z3756,Z314,Z314⟩,⟨Z1205,(R (R Z5290 u39 39) u103 103),Z1205,Z1205⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨(R Z2839 u103 103),Z7642,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z536,(R (R Z4754 u8 8) u72 72),Z536,Z536⟩,⟨Z1411,(R (R Z5730 u39 39) u103 103),Z1411,Z1411⟩,⟨(R Z2239 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,(R (R Z7779 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4845 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z6052,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6966,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3263⟩⟩,⟨⟨⟨Z139,Z3540,Z139,Z139⟩,⟨Z1108,Z5118,Z1108,Z1108⟩,⟨Z1819,Z6272,Z1819,Z1819⟩,⟨(R u113 Z2720 113),(R (R Z7382 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u72 72),Z5462,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6502,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2858,(R (R Z7668 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z560,(R (R Z4773 u8 8) u72 72),Z560,Z560⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5794 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R (R Z7819 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z6088,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7018 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3325,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z970 84),(R (R Z4900 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1647,(R (R Z6142 u44 44) u108 108),Z1647,Z1647⟩,⟨(R u113 Z2558 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R Z1865 u108 108),Z6388,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2776,Z7533,Z2776,Z2776⟩⟩,⟨⟨Z489,Z3877,Z489,Z489⟩,⟨Z1343,Z5571,Z1343,Z1343⟩,⟨Z2156,Z6562,Z2156,Z2156⟩,⟨Z2887,Z7711,Z2887,Z2887⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4812 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z5956,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6817,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1026 84),Z5003,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1737 u33 33),Z6198,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2612 113),(R (R Z7265 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3675,Z283,Z283⟩,⟨Z1183,(R (R Z5260 u39 39) u103 103),Z1183,Z1183⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨Z2815,Z7600,Z2815,Z2815⟩⟩,⟨⟨Z509,(R (R Z4740 u8 8) u72 72),Z509,Z509⟩,⟨Z1370,(R (R Z5683 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2209,Z6596,Z2209,Z2209⟩,⟨Z2965,(R (R Z7751 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1504 29),Z6012,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6877,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6244,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7346 u44 44) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3763,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5309,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨Z2844,(R (R Z7653 u44 44) u108 108),Z2844,Z2844⟩⟩,⟨⟨Z543,(R (R Z4758 u8 8) u72 72),Z543,Z543⟩,⟨Z1419,Z5737,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3021 u60 60),Z7783,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4850 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1536 93),Z6064,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z6992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3268⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3547,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1117,Z5138,Z1117,Z1117⟩,⟨Z1825,Z6288,Z1825,Z1825⟩,⟨Z2749,Z7501,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z447 65),Z3827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5479,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,Z6520,Z2070,Z2070⟩,⟨Z2865,(R (R Z7672 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z564,(R (R Z4777 u8 8) u72 72),Z564,Z564⟩,⟨(R u124 Z1452 124),Z5801,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3083 124),(R (R Z7824 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4874 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1583 93),Z6096,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z7035,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3304,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),Z926,Z926⟩,⟨(R u93 Z1594 93),Z6116,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7113,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3574,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1131,Z5143,Z1131,Z1131⟩,⟨Z1837,Z6358,Z1837,Z1837⟩,⟨Z2762,Z7513,Z2762,Z2762⟩⟩,⟨⟨Z466,Z3850,Z466,Z466⟩,⟨(R Z1304 u81 81),Z5504,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6538,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2872,(R (R Z7690 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4799 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5822 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2332 45),Z6730,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3093 124),(R (R Z7832 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u81 81),(R (R Z4913 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1656 u80 80),Z6156,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z7231 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,Z5231,Z1158,Z1158⟩,⟨(R Z1870 u108 108),Z6410,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2781,(R (R Z7551 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z497,Z3882,Z497,Z497⟩,⟨Z1350,(R (R Z5625 u39 39) u103 103),Z1350,Z1350⟩,⟨Z2171,Z6572,Z2171,Z2171⟩,⟨Z2892,Z7726,Z2892,Z2892⟩⟩,⟨⟨Z618,(R (R Z4817 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1493 93),Z5980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6843,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1031 84),Z5008,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1753,Z6210,Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R (R Z7274 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1196,Z5278,Z1196,Z1196⟩,⟨Z1950,Z6444,Z1950,Z1950⟩,⟨Z2828,(R (R Z7613 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z515,(R (R Z4745 u8 8) u72 72),Z515,Z515⟩,⟨Z1396,Z5718,Z1396,Z1396⟩,⟨Z2231,Z6608,Z2231,Z2231⟩,⟨(R u124 Z2983 124),Z7762,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z724,(R (R Z4837 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1509 29),Z6030,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6912,Z2435,Z2435⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,Z6256,Z1811,Z1811⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7365,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3795,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1232 84),Z5434,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1975,Z6482,Z1975,Z1975⟩,⟨Z2850,(R (R Z7660 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z548,(R (R Z4764 u8 8) u72 72),Z548,Z548⟩,⟨(R u84 Z1441 84),Z5749,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2315 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3030 124),(R (R Z7799 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4857 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1556 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7004,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u124 Z3308 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4885 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u16 Z1616 16),Z6126,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2551 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3582,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1135,Z5161,Z1135,Z1135⟩,⟨Z1850,(R (R Z6374 u44 44) u108 108),Z1850,Z1850⟩,⟨Z2769,Z7521,Z2769,Z2769⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1321,Z5525,Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z6546,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,(R (R Z7698 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4803 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1474 29),(R (R Z5837 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6766,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),(R (R Z4929 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1723,Z6166,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7241 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3642,Z256,Z256⟩,⟨Z1170,(R (R Z5239 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6418,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z7587,Z2785,Z2785⟩⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨Z1356,Z5656,Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z6580,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),Z7739,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6858,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3458,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1035 84),Z5022,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1760 u97 97),Z6222,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2649 u60 60),Z7289,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z298,Z3722,Z298,Z298⟩,⟨Z1200,(R (R Z5285 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1957,Z6456,Z1957,Z1957⟩,⟨(R Z2836 u103 103),Z7635,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z522,(R (R Z4750 u8 8) u72 72),Z522,Z522⟩,⟨Z1408,(R (R Z5726 u39 39) u103 103),Z1408,Z1408⟩,⟨(R Z2236 u108 108),Z6618,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z7776 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z768,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103),Z768,Z768⟩,⟨(R u93 Z1529 93),Z6046,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2475,Z6961,Z2475,Z2475⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1099,(R (R Z5094 u39 39) u103 103),Z1099,Z1099⟩,⟨(R Z1815 u97 97),(R (R Z6266 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2713 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨(R u84 Z1240 84),(R (R Z5456 u39 39) u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2044,Z6494,Z2044,Z2044⟩,⟨Z2855,Z7665,Z2855,Z2855⟩⟩,⟨⟨Z556,(R (R Z4770 u8 8) u72 72),Z556,Z556⟩,⟨Z1445,(R (R Z5764 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3034 124),Z7811,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4862 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1566 29),Z6082,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z7013,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z967 84),(R (R Z4896 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1626 16),Z6136,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2555 113),(R (R Z7157 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3591,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,(R (R Z5170 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1857,Z6382,Z1857,Z1857⟩,⟨Z2773,Z7526,Z2773,Z2773⟩⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,⟨Z1330,Z5541,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6556,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,Z7704,Z2883,Z2883⟩⟩,⟨⟨Z594,(R (R Z4808 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1485 93),Z5871,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6805,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1023 84),(R (R Z4971 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1734 u33 33),Z6186,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2603 113),Z7256,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,Z3651,Z272,Z272⟩,⟨Z1180,Z5256,Z1180,Z1180⟩,⟨Z1924,Z6426,Z1924,Z1924⟩,⟨Z2802,Z7596,Z2802,Z2802⟩⟩,⟨⟨Z506,(R (R Z4737 u8 8) u72 72),Z506,Z506⟩,⟨Z1360,Z5671,Z1360,Z1360⟩,⟨Z2187,Z6590,Z2187,Z2187⟩,⟨Z2942,(R (R Z7748 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z671,(R (R Z4826 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z6004 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R (R Z6867 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),(R (R Z5035 u39 39) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1765,Z6231,Z1765,Z1765⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z7336 u44 44) u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,(R (R Z5291 u39 39) u103 103),Z1210,Z1210⟩,⟨Z1963,Z6464,Z1963,Z1963⟩,⟨Z2840,(R (R Z7645 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z539,(R (R Z4755 u8 8) u72 72),Z539,Z539⟩,⟨Z1413,(R (R Z5731 u39 39) u103 103),Z1413,Z1413⟩,⟨(R Z2240 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3011,(R (R Z7780 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4847 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z6054,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2485 u80 80),Z6970,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3264⟩⟩,⟨⟨⟨Z141,Z3542,Z141,Z141⟩,⟨Z1111,(R (R Z5119 u39 39) u103 103),Z1111,Z1111⟩,⟨Z1821,Z6276,Z1821,Z1821⟩,⟨Z2731,Z7388,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5465 u39 39) u103 103),Z1254,Z1254⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6506 u44 44) u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2859,(R (R Z7669 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z561,(R (R Z4774 u8 8) u72 72),Z561,Z561⟩,⟨(R u124 Z1449 124),(R (R Z5795 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3079 124),(R (R Z7821 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4869 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6090,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z7021 u44 44) u108 108),Z2522,Z2522⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3326,Z35,Z35⟩,⟨(R u84 Z971 84),(R (R Z4903 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1650,(R (R Z6144 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2574,Z7202,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z5220,Z1147,Z1147⟩,⟨(R Z1866 u108 108),Z6392,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2777,(R (R Z7539 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,⟨Z1345,Z5599,Z1345,Z1345⟩,⟨(R Z2157 u44 44),Z6564,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2888,(R (R Z7712 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4813 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5962,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3403,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1027 84),(R (R Z5004 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1749,Z6200,Z1749,Z1749⟩,⟨(R u113 Z2613 113),Z7267,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3677,Z290,Z290⟩,⟨Z1184,Z5263,Z1184,Z1184⟩,⟨Z1940,Z6436,Z1940,Z1940⟩,⟨Z2817,Z7601,Z2817,Z2817⟩⟩,⟨⟨Z510,(R (R Z4741 u8 8) u72 72),Z510,Z510⟩,⟨Z1380,(R (R Z5685 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z6600,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),(R (R Z7752 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4831 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),Z6014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6880,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u33 33),Z6246,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u124 Z2665 124),Z7352,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z340,Z3767,Z340,Z340⟩,⟨(R (R Z1227 u8 8) u20 20),Z5420,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1969,Z6472,Z1969,Z1969⟩,⟨Z2845,Z7654,Z2845,Z2845⟩⟩,⟨⟨Z544,(R (R Z4759 u8 8) u72 72),Z544,Z544⟩,⟨Z1425,Z5743,Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R (R Z6640 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3023 u60 60),Z7787,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1552,Z6066,Z1552,Z1552⟩,⟨(R u49 Z2491 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3272⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3564,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1119,Z5139,Z1119,Z1119⟩,⟨Z1828,Z6292,Z1828,Z1828⟩,⟨Z2750,Z7503,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,Z6528,Z2073,Z2073⟩,⟨Z2867,Z7679,Z2867,Z2867⟩⟩,⟨⟨Z565,(R (R Z4779 u8 8) u72 72),Z565,Z565⟩,⟨(R u84 Z1453 84),Z5806,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2328 109),Z6692,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3085 124),(R (R Z7825 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4875 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1590 93),Z6098,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z7084,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3305,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z934 u81 81),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1595 93),Z6118,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z7127,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3575,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1132,Z5144,Z1132,Z1132⟩,⟨Z1845,Z6362,Z1845,Z1845⟩,⟨Z2763,(R (R Z7515 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,⟨Z1307,Z5505,Z1307,Z1307⟩,⟨(R Z2082 u72 72),Z6540,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2874,Z7692,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4800 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1458 124),(R (R Z5827 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2333 45),(R (R Z6741 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3096 124),Z7833,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),Z4916,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1657 u80 80),Z6158,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),Z7233,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3635,Z244,Z244⟩,⟨Z1160,Z5233,Z1160,Z1160⟩,⟨(R u45 Z1879 45),Z6412,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2782,Z7552,Z2782,Z2782⟩⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨Z1353,Z5653,Z1353,Z1353⟩,⟨Z2179,(R (R Z6574 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R (R Z7734 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5990,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6847,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3180⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨(R u84 Z1032 84),Z5010,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1755,Z6212,Z1755,Z1755⟩,⟨Z2626,(R (R Z7277 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3716,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1197,Z5279,Z1197,Z1197⟩,⟨Z1951,Z6446,Z1951,Z1951⟩,⟨Z2831,(R (R Z7614 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z516,(R (R Z4746 u8 8) u72 72),Z516,Z516⟩,⟨Z1402,Z5723,Z1402,Z1402⟩,⟨Z2232,Z6612,Z2232,Z2232⟩,⟨(R u124 Z2984 124),Z7767,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4838 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1510 29),Z6034,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2455 16),Z6948,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),Z5072,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6258,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7366,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3797,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1234 84),Z5439,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2030,Z6484,Z2030,Z2030⟩,⟨Z2851,Z7662,Z2851,Z2851⟩⟩,⟨⟨Z550,(R (R Z4766 u8 8) u72 72),Z550,Z550⟩,⟨Z1442,Z5752,Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R (R Z6650 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3031 124),(R (R Z7800 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4858 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1557 29),(R (R Z6076 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z7008,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3309 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4887 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u16 Z1623 16),Z6130,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z3583,Z182,Z182⟩,⟨Z1137,Z5163,Z1137,Z1137⟩,⟨Z1851,(R (R Z6376 u44 44) u108 108),Z1851,Z1851⟩,⟨Z2770,Z7522,Z2770,Z2770⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6548,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2880,Z7699,Z2880,Z2880⟩⟩,⟨⟨Z579,(R (R Z4804 u8 8) u72 72),Z579,Z579⟩,⟨(R u29 Z1477 29),Z5864,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),Z4932,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1727,Z6178,Z1727,Z1727⟩,⟨(R u49 Z2590 49),Z7247,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,Z3644,Z267,Z267⟩,⟨Z1172,Z5243,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,Z7588,Z2786,Z2786⟩⟩,⟨⟨Z502,(R (R Z4733 u8 8) u72 72),Z502,Z502⟩,⟨Z1357,Z5662,Z1357,Z1357⟩,⟨(R Z2184 u108 108),Z6584,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),Z7740,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4822 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5998,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z6863 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1036 84),Z5028,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1761 u97 97),Z6226,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7313 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3733,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1201,(R (R Z5286 u39 39) u103 103),Z1201,Z1201⟩,⟨Z1960,Z6458,Z1960,Z1960⟩,⟨(R Z2837 u103 103),(R (R Z7636 u44 44) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z524,(R (R Z4751 u8 8) u72 72),Z524,Z524⟩,⟨Z1409,(R (R Z5727 u39 39) u103 103),Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z6620,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z7777 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4842 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1530 93),Z6048,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2482 u108 108),Z6962,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,Z5100,Z1101,Z1101⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6268 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1242,Z5457,Z1242,Z1242⟩,⟨Z2047,Z6498,Z2047,Z2047⟩,⟨Z2856,Z7666,Z2856,Z2856⟩⟩,⟨⟨Z557,(R (R Z4771 u8 8) u72 72),Z557,Z557⟩,⟨(R u124 Z1446 124),(R (R Z5790 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3035 124),Z7816,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z883,(R (R Z4864 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1567 29),Z6084,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z968 84),(R (R Z4897 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1628,Z6138,Z1628,Z1628⟩,⟨(R u113 Z2556 113),Z7158,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3594,Z194,Z194⟩,⟨Z1144,(R (R Z5171 u39 39) u103 103),Z1144,Z1144⟩,⟨Z1860,Z6384,Z1860,Z1860⟩,⟨Z2774,Z7530,Z2774,Z2774⟩⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨Z1336,(R (R Z5560 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2133 u97 97),Z6558,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2885,(R (R Z7705 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z599,(R (R Z4809 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1486 93),Z5939,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1024 84),(R (R Z4983 u39 39) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1735 u33 33),Z6188,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2604 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3668,Z281,Z281⟩,⟨Z1181,Z5257,Z1181,Z1181⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,⟨Z2805,(R (R Z7598 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z507,(R (R Z4738 u8 8) u72 72),Z507,Z507⟩,⟨Z1368,(R (R Z5672 u39 39) u103 103),Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z6592,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R (R Z7749 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4827 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R Z6868 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1040 84),Z5046,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1773,Z6238,Z1773,Z1773⟩,⟨(R (R Z2654 u20 20) u60 60),Z7338,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3759,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1216,Z5294,Z1216,Z1216⟩,⟨Z1966,(R (R Z6466 u44 44) u108 108),Z1966,Z1966⟩,⟨Z2841,Z7647,Z2841,Z2841⟩⟩,⟨⟨Z541,(R (R Z4756 u8 8) u72 72),Z541,Z541⟩,⟨Z1414,Z5734,Z1414,Z1414⟩,⟨Z2241,(R (R Z6634 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3018,(R (R Z7781 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z776,(R (R Z4848 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1534 93),Z6058,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6975 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3266⟩⟩,⟨⟨⟨Z150,Z3545,Z150,Z150⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨Z2734,Z7490,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z3825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5469,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R (R Z6508 u44 44) u108 108),Z2067,Z2067⟩,⟨Z2860,(R (R Z7670 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z562,(R (R Z4775 u8 8) u72 72),Z562,Z562⟩,⟨(R u84 Z1450 84),Z5798,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3080 124),(R (R Z7822 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4871 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6092,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z7027,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z972 84),Z4904,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1653 u80 80),Z6146,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2575,(R (R Z7208 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,Z5223,Z1148,Z1148⟩,⟨Z1867,Z6396,Z1867,Z1867⟩,⟨Z2778,(R (R Z7546 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨Z492,Z3879,Z492,Z492⟩,⟨Z1347,(R (R Z5600 u39 39) u103 103),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z6566,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2889,(R (R Z7714 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4814 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5968,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6828,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1028 84),Z5005,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1750,Z6202,Z1750,Z1750⟩,⟨(R u113 Z2614 113),Z7269,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨Z1190,Z5264,Z1190,Z1190⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨Z2818,Z7604,Z2818,Z2818⟩⟩,⟨⟨Z511,(R (R Z4742 u8 8) u72 72),Z511,Z511⟩,⟨Z1383,(R (R Z5686 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2212 u44 44),(R (R Z6602 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2973 124),(R (R Z7753 u44 44) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4833 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),Z6016,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6882,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6248,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2666,(R (R Z7355 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,⟨(R u84 Z1228 84),Z5422,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1971,Z6476,Z1971,Z1971⟩,⟨Z2846,Z7655,Z2846,Z2846⟩⟩,⟨⟨Z545,(R (R (R (R Z4760 u8 8) u39 39) u72 72) u103 103),Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),Z5745,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2312 45),(R (R Z6642 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3026 124),Z7793,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4852 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6996,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3273⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3566,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1120,(R (R Z5140 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1830,Z6350,Z1830,Z1830⟩,⟨Z2752,(R (R Z7505 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z455,Z3843,Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6530,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2868,Z7681,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4780 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5812,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,⟨(R u124 Z3087 124),(R (R Z7826 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1591 93),Z6102,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z7088 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u124 Z3301 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30176 ok30176)
