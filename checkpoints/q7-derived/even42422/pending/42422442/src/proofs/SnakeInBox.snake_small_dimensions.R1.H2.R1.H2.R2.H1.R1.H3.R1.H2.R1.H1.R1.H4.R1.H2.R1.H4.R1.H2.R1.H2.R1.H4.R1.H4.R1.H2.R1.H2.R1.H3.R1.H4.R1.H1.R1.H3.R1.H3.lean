import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s35033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 138546787147840) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 954863182198341686) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 972852292208689160) (lf 7315726437) (lf 7315726437))) (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 6442975260) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 117654187327566) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 8707691955289546227748) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 783718699374067752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 85221681266702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584210993) (lf 9076870070726705397868) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613777399830) (lf 1080956277062393896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 9298077842039919706156) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 134150821412912) (lf 1810643) (lf 1810643)) (lf 958569))) (node (node (node (lf 1204363) (lf 3162391) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 1144026466477916236) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 963880277192015936) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520453) (lf 3227973) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 139646433230876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139655) (lf 85221278965768) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639757) (lf 91264834207782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 1134999473396121640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1062934734143586324) (lf 65426915254343) (lf 65426915254343)) (lf 1990771)) (node (node (lf 88255274414894044026257412) (lf 94564442988588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1071964473856475204) (lf 6241820749) (lf 6241820749)) (lf 2089211))) (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 138546787385411) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 138546787237952) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 8781388847497343172622) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 3211601) (lf 24740957888517) (lf 24740957888517)) (node (lf 3691405331) (lf 98962489376798) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 891797947497889800) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 118753162035248) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429905047) (lf 10939269148) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 1144006672785342504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 828752501791981604) (lf 135804116066455) (lf 135804116066455)) (lf 139104664330421)) (node (node (lf 30239724199943) (lf 1080971124630487086) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 918829987938271278) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 135250333057104) (lf 6375989279) (lf 6375989279)) (lf 1148555360443678942))) (node (node (node (lf 4764803079) (lf 3522863) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 963864884028997660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258696) (lf 918844280381472840) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 8781478923887937257494) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299797) (lf 131948912312350) (lf 64325524299797) (lf 64325524299797)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 8560262135479863541828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14564139157) (lf 783718705078321192) (lf 14564139157) (lf 14564139157)) (node (lf 12416622761) (lf 954857684640202796) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 891803996086911014) (lf 5973385289) (lf 5973385289)) (lf 140204310323415)) (node (node (lf 8486322021408760414342) (lf 5235040320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 954862082686713908) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 1099009161364930670) (lf 1892581) (lf 1892581)) (lf 8389402689)))) (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 57728186064937) (lf 139651063988288) (lf 57728186064937) (lf 57728186064937)) (node (lf 98530627489893313900199942) (lf 1135007169977516086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117))) (node (node (lf 1188989884648439812) (lf 3440955) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91276186993368266130636814) (lf 918844280247222300) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 139646433230926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 7969876235535350530084) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 6715425583125804515368) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1071941932995690510) (lf 134704738771141) (lf 134704738771141)) (lf 62129722499121)) (node (node (lf 319523) (lf 810742495423397932) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 94564443078700) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 101165472284728) (lf 1827027) (lf 1827027)) (lf 7852597305))) (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 13087014990) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874311) (lf 1144024264971190336) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8560027917512914272268) (lf 1892455) (lf 1892455))) (node (node (lf 13490266249) (lf 3227975) (lf 13490266249) (lf 13490266249)) (node (lf 62125695688749) (lf 900812289282998302) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523106831) (lf 127553751703656) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 9002839861568947552294) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47830836371475) (lf 3539325) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 900812290893873192) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 738675561106538518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9224480056519836713138)) (node (node (lf 99517145063557) (lf 95662008434734) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 9371765740242601426990) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 108859906195526) (lf 8389369885) (lf 8389369885)) (lf 8389566525))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 139651063988320) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1080980466318344256) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7231952417295469838350) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270128132100) (lf 3490133) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 112155286831134) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 1062934733338279944) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826572574823) (lf 882806687403638840) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416376981) (lf 6442999836) (lf 12416376981) (lf 12416376981)) (node (lf 3825655861) (lf 783720898397323308) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1130512369127571492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1103514964915290292)) (node (node (lf 88859811120682653817520134) (lf 918841538447507508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 1080959575597367342) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 1098997066737025112) (lf 6510288977) (lf 6510288977)) (lf 9408965512754617893054))) (node (node (node (lf 2617434119) (lf 3309873) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 95662746484764) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 963880277863219272) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 747687701318516772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 3162467) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 6641602578033813061672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485231) (lf 9076861041537218084932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14564139145) (lf 107213658521640) (lf 14564139145) (lf 14564139145)) (node (lf 516139) (lf 1135001672419377196) (lf 516139) (lf 516139)) (node (lf 14564384981) (lf 1062940781927301158) (lf 14564384981) (lf 14564384981)) (lf 1144050111280365750)) (node (node (lf 31338833174565) (lf 116561319460928) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 1135006070465888308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 6789032397843495747592) (lf 1876131) (lf 1876131)) (lf 3162371)))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 109964249645128) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 100062001217590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 891787498379329544) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989886728839172) (lf 3244349) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 96218744414351) (lf 1135019264605519900) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1135023662652194900) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429613) (lf 1044925280483409956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182836931262867980292) (lf 3506547) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772698647) (lf 810740298346299432) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (lf 7583965233)) (node (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 954857685445673004) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1071957876786708536) (lf 1728667) (lf 1728667)) (lf 729145))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 116561319559252) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 112156629106752) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3440973) (lf 5033271307) (lf 5033271307)) (node (lf 62125695672361) (lf 94562295316510) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929465414) (lf 698136016694919176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 972878680487821360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856606773254) (lf 3441023) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 918826689403387944) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 891797948437413910) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8389566549)) (node (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 95663954591790) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1071965573368102982) (lf 1826911) (lf 1826911)) (lf 1139548161054703804))) (node (node (node (lf 11074183301) (lf 3375405) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350157) (lf 92363272028188) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147913) (lf 1080981565829988416) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9076861011850404134926) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3277145) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 6442975262) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 69826438291535) (lf 972878680488017976) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416376969) (lf 4496818206) (lf 12416376969) (lf 12416376969)) (node (lf 35737953542185) (lf 7822230229749414133804) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348821) (lf 1044925283906158628) (lf 53332287348821) (lf 53332287348821)) (lf 8523800663)) (node (node (lf 127005338443943) (lf 100066497396790) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 963865984212058158) (lf 680003) (lf 680003)) (node (lf 942181) (lf 1099005862830047336) (lf 942181) (lf 942181)) (lf 1040481))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 98962489376796) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 112156629123148) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110232232) (lf 8560036937906308562980) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171597) (lf 3178857) (lf 1171597) (lf 1171597)) (node (lf 134702859493557) (lf 774711500119310376) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 698139315632504846) (lf 64327403610133) (lf 64327403610133)) (node (lf 1080995317913796782) (lf 9076861042636729712710) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 918826693899681832) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 7822320301741961707564) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 101165472088112) (lf 761939) (lf 761939)) (lf 974965)) (node (node (lf 26940786663433) (lf 6442975267) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 98962489589812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 738665108900970504) (lf 1892515) (lf 1892515)) (lf 3260675)))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 112161125564492) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 1135007169977778230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1044909887320621064) (lf 15638241477) (lf 15638241477))) (node (node (lf 11342520455) (lf 3506497) (lf 11342520455) (lf 11342520455)) (node (lf 131404458745999) (lf 116554675683356) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062962225558880396) (lf 1144031961552781398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110016824881924623227781164) (lf 1107975676206120996) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 92364211748904) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 882790749048438804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507124990184)) (node (node (lf 29140078370853) (lf 918841537910636588) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 1144008871808598060) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 107762542051396) (lf 6510321749) (lf 6510321749)) (lf 1040507))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 131952334995552) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 116553870327872) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 9076861010750892507148) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333678120) (lf 95662746484766) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 44535523156041) (lf 747682759421771784) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 972885277557686320) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159251) (lf 92369915805724) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1144006672785195048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1071941933532561430) (lf 135804250415255) (lf 135804250415255)) (lf 139104664576181)) (node (node (lf 8412526037914533249156) (lf 954870335063883822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 7527172397661583638574) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 127553751547984) (lf 6510338079) (lf 6510338079)) (lf 2089087))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 92365419511836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 139646433230912) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 9076861015148939018260) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 3473755) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 112156629106718) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839151123) (lf 747682759690207244) (lf 5839151123) (lf 5839151123)) (node (lf 110620845065368920025317422) (lf 891820483728162884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1515669) (lf 13087014942) (lf 1515669) (lf 1515669)) (node (lf 11511056563710617616424) (lf 819749694476828716) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288983) (lf 1107975678689460260) (lf 6510288983) (lf 6510288983)) (lf 113039213249465437307715638)) (node (node (lf 127005875298439) (lf 107214598307894) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 1108015258624950299) (lf 843843) (lf 843843)) (lf 1024113))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994343) (lf 112155286831132) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140421) (lf 1080976068271931468) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 1044925280483147812) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 6715398561528040243240) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 78073580355598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 1108015258624950352) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606868) (lf 92369916264488) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 7822338316140471222316) (lf 1564851) (lf 1564851)) (node (lf 1007699) (lf 118757658394672) (lf 1007699) (lf 1007699)) (lf 974937)) (node (node (lf 57727112241161) (lf 131952334995520) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 1135006070466150452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 747672310303211528) (lf 1990851) (lf 1990851)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 138551552344128) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 963870381587300406) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1044909887320358920) (lf 7852597349) (lf 7852597349))) (node (node (lf 7305658333200028598407) (lf 3309881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 131948912050204) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1144031961552699470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 9076626836764408348708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 7895990182247599030312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 972862741193359374) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856716849) (lf 9076897092324469669996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960982613777399822) (lf 783720904101576748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1400987) (lf 9371864818334892130348) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 135250333057072) (lf 1810635) (lf 1810635)) (lf 958553))) (node (node (node (lf 1335435) (lf 3277079) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 117660831105102) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 109957605818432) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 738667307924226060) (lf 16443547845) (lf 16443547845))) (node (node (lf 1384585) (lf 3293509) (lf 1384585) (lf 1384585)) (node (lf 1071961176664227982) (lf 774711497837576222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806795) (lf 90170356359204) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639725) (lf 972868784883105830) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 1144006672785080360) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1071941933398343700) (lf 48934106488855) (lf 48934106488855)) (lf 111830139851395719213236274)) (node (node (lf 99517413531813) (lf 107213927219244) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 819750794927980590) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1098986071620747332) (lf 6241820701) (lf 6241820701)) (lf 2056435))) (node (node (node (lf 9463472261) (lf 3326245) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 138551552344160) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 139646433083456) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 747675606690611214) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143932933) (lf 3244369) (lf 42333143932933) (lf 42333143932933)) (node (lf 7717969971) (lf 100059853537310) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 85221278613512) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1044953867785797680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 4496818204) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 6641611587432091074604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 828752499644497956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135041812513980628)) (node (node (lf 56628540203047) (lf 98966985769012) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362575921) (lf 8855355985369596788782) (lf 4362575921) (lf 4362575921)) (node (lf 8523603999) (lf 1044953871208480856) (lf 8523603999) (lf 8523603999)) (lf 1148555360443678910))) (node (node (node (lf 1543626759) (lf 3178801) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 94564442800156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044953874296242312) (lf 7822338331533634011208) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789388457) (lf 891795194960723990) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448981879698046982) (lf 3408225) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 138546787385374) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 85221547048972) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 8707836088069808390212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1515657) (lf 878297596123529256) (lf 1515657) (lf 1515657)) (node (lf 101717040857256) (lf 963864884029161516) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288969) (lf 91269867634726) (lf 6510288969) (lf 6510288969)) (lf 140204310323383)) (node (node (lf 8486322024707295297670) (lf 13086867520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 963869282075672628) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1108016360619688046) (lf 1925349) (lf 1925349)) (lf 925793)))) (node (node (node (node (lf 155659) (lf 3326217) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 918844280247222307) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217785703672605851654) (lf 1144014369366474806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 882780299124572168) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152082650513412) (lf 3473723) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169894) (lf 109957605818396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1144046255204073550) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662989) (lf 891802891542118436) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 7379508369780556333096) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 1130534357884059662) (lf 119311307415701) (lf 119311307415701)) (lf 7584161873)) (node (node (lf 352291) (lf 94568939257900) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 1080958476085739564) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 972878684984377400) (lf 1827019) (lf 1827019)) (lf 7852466233))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 131954482479182) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 112155421147200) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 8781388846397831544844) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 918826688060915742) (lf 35737416622121) (lf 35737416622121)) (node (lf 61029271347279) (lf 129752774959212) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507057823917) (lf 7969885243834116915238) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832446984211) (lf 3359103) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 8855337967672552390696) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 747682760361295894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2007157)) (node (node (lf 125906229469349) (lf 107214061174830) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 918829986595995694) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 972886381565771846) (lf 14832804045) (lf 14832804045)) (lf 114852565098911132447113276))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 92361661333532) (lf 33538393350181) (lf 33538393350181)) (node (lf 110514274869385) (lf 1135023662652096576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7305739393590442262542) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121271134789636) (lf 3539285) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16308936883) (lf 5235015710) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226540220488) (lf 1071941932593037320) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856700463) (lf 7969876246530466807864) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237129) (lf 13087014940) (lf 1237129) (lf 1237129)) (node (lf 35737953558569) (lf 783720899605282860) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 90170356006948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041811574325428)) (node (node (lf 88859811120685952352403462) (lf 98966986031156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 1135002771931119662) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1108004265991782488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1040509))) (node (node (node (lf 4764917767) (lf 3326257) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 95663954444316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 1080973869248675912) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 6789149506826970382372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 3195235) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 774711499179786280) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 1071941932861472780) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203773452463) (lf 972886377069412422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684649324680) (lf 900812289282998307) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 417835) (lf 1144008871808335916) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 1071947981182058534) (lf 14564384969) (lf 14564384969)) (lf 1144050111280234678)) (node (node (lf 22542605918217) (lf 117658683621440) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1144013269854847028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 639585917098639368) (lf 1925351) (lf 1925351)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 109964249792584) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 954863183003811894) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 7969885227341442498568) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 131403384971431) (lf 6443089948) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1144030862041153620) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1062939679261327396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424767508519) (lf 7379517376979811090472) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 747682760227078164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107241)) (node (node (lf 1400995) (lf 900827139401121836) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 963864884700430380) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1098979474550980664) (lf 2056395) (lf 2056395)) (lf 7047159865))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 117658683703382) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1080976068271767616) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 828739302619283468) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132681343016) (lf 918828887084204062) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100948774286038799349235726) (lf 698139315229851656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 1044936275599491120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777031044682629126) (lf 3473791) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968418983) (lf 963862685006020648) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 85222218137622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389566517)) (node (node (lf 6641602578041397330052) (lf 918841538044854318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 1080959575597252654) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1098987171132375110) (lf 6510338135) (lf 6510338135)) (lf 1139548161054572732))) (node (node (node (lf 13221666949) (lf 3391789) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 900812289282998300) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 1135024762163740736) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 738671708118220820) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3359067) (lf 13758472325) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 131948912050206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 9076770962947600744504) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14563860617) (lf 13086752798) (lf 14563860617) (lf 14563860617)) (node (lf 4362543157) (lf 7896017206044386557996) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (lf 8523800631)) (node (node (lf 100616656707719) (lf 100060054945846) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 1080959575597514798) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 1108013062084804712) (lf 827459) (lf 827459)) (lf 1040449))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 100059853537308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1080976068271784012) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 828752495148138532) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171593) (lf 3211625) (lf 1171593) (lf 1171593)) (node (lf 101716973625493) (lf 7822194198753371848744) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 738675560569667598) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983726) (lf 1044953867785797712) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 918841537642201128) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 900814489917128748) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 107762541953072) (lf 761931) (lf 761931)) (lf 7986913385)) (node (node (lf 57727649128487) (lf 10939531328) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907571875973) (lf 954862083492184116) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990891) (lf 738665111048454152) (lf 1990891) (lf 1990891)) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 112156629106755) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 1144014369366736950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 8560262102494514708488) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 855780147877691534) (lf 117654187327516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 1135039055815114848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091627) (lf 8781695104366632828964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147925125) (lf 3187075) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 954855485616947240) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 891797948303196180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175186156)) (node (node (lf 88253503491431971867082756) (lf 94568939372588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107741) (lf 810743594733699118) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 972885282054144068) (lf 6510321741) (lf 6510321741)) (lf 1007731))) (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 131948912312387) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 117653516173376) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 6125057700878335901710) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3408207) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333661736) (lf 95663954444318) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412365) (lf 85221278351368) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 1044942872669356080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642899) (lf 94568939094044) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 963862685677174824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1107970730551590934) (lf 135804116164807) (lf 135804116164807)) (lf 134706483601589)) (node (node (lf 8412526040113556504708) (lf 95668451147822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 900815588220796974) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 129752774836304) (lf 6376054863) (lf 6376054863)) (lf 8523800687))) (node (node (node (lf 1006706695) (lf 3408175) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 94562295316508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296258756) (lf 1135039055815114816) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807456308923179341512744) (lf 738672807629848598) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 117653516173342) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 85221546786828) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567638062) (lf 7969885260326791331908) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1777813) (lf 774711505823563816) (lf 1777813) (lf 1777813)) (node (lf 101717107974313) (lf 7527091331768779194412) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 91269867372582) (lf 5973401673) (lf 5973401673)) (lf 140204310421719)) (node (node (lf 6715398561535624495238) (lf 109964249595968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 819754094670823476) (lf 1613893) (lf 1613893)) (node (lf 843811) (lf 1108015261108060268) (lf 843811) (lf 843811)) (lf 1024097))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 5235015708) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1135019264605683788) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 828752496758816804) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3539307) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 783718698434543656) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 9076861052532334362712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606860) (lf 92365419733032) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 7896125292435443646508) (lf 1564843) (lf 1564843)) (node (lf 1007691) (lf 127553751547952) (lf 1007691) (lf 1007691)) (lf 974905)) (node (node (lf 31339370061861) (lf 131948912074816) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 1144013269855109172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 7969741112153366380552) (lf 1990819) (lf 1990819)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 139648916504640) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687948871) (lf 100062001102902) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258181) (lf 7231952413996934955016) (lf 7047258181) (lf 7047258181))) (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 138546787123228) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 131948912312398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7305793448880598712356) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 783718700582027304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 1044920335231418382) (lf 117112149942421) (lf 117112149942421)) (lf 62129722695729)) (node (node (lf 86441664369572064459407374) (lf 878297596391964716) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 954857684640317484) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 882806692436803640) (lf 2056413) (lf 2056413)) (lf 958521))) (node (node (node (lf 1597579) (lf 3375389) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 10939531342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 1080973869248479296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 6789140486433576091660) (lf 16443547813) (lf 16443547813))) (node (node (lf 1646729) (lf 3342661) (lf 1646729) (lf 1646729)) (node (lf 26941189365801) (lf 783718697226534942) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232238784583) (lf 10402881584) (lf 52232238784583) (lf 52232238784583)) (node (lf 130307900154029) (lf 1044926379994775590) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7527172394363048755240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 1098963531162615828) (lf 65426915254295) (lf 65426915254295)) (lf 16577896691)) (node (node (lf 95119098552453) (lf 1080958479508570156) (lf 95119098552453) (lf 95119098552453)) (node (lf 138551150149804) (lf 7896026214343152943150) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 1107993270875504708) (lf 8389369933) (lf 8389369933)) (lf 2056427))) (node (node (node (lf 10000343173) (lf 3162407) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 139648916504672) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745161) (lf 963886874261880896) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 6789149494732342476814) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3375445) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 100062001020958) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 972862740790706184) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 1108015258624950320) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870385950048390) (lf 13086752796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 7379481350381815316524) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 882795697320525860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513980596)) (node (node (lf 88858040197222780681601030) (lf 98960543318068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362543153) (lf 954858784151945262) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 1062968269717995608) (lf 17114587351) (lf 17114587351)) (lf 1148555360443547838))) (node (node (node (lf 2617368583) (lf 3211569) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 95661806960668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 9076770944255903072278) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593105863866925062) (lf 3473761) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 139646433230878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 972862741059141644) (lf 16309182611) (lf 16309182611)) (node (lf 132507192058031) (lf 8781623064364780814404) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1777801) (lf 810740295393411107) (lf 1777801) (lf 1777801)) (node (lf 499755) (lf 94564442964012) (lf 499755) (lf 499755)) (node (lf 12691792317210438565960) (lf 972868789379727398) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140204310192311)) (node (node (lf 1384489) (lf 116559171977280) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 98962489475124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1108019659154571380) (lf 1990885) (lf 1990885)) (lf 925761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 918844288233209928) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 900819987475267638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7969876220142187741192) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152082650513412) (lf 3506491) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122169870) (lf 954875276826345500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 963886874932985940) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7969885242734605287460) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509573) (lf 3309935) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796951) (lf 7527082322370501181480) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771093) (lf 1098963530759962638) (lf 134704738771093) (lf 134704738771093)) (lf 7584161841)) (node (node (lf 417827) (lf 94562496806956) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 1144008871808450604) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1044936279022436408) (lf 1826971) (lf 1826971)) (lf 860249))) (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 116559172075604) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 954875276826345536) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 9076536751577721241612) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3293511) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 92365419511838) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806735) (lf 130852286586990) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091597) (lf 972868784883367974) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 30238650327047) (lf 3383707) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669479) (lf 9298059825442386935848) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 85222217875478) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389566579)) (node (node (lf 125905424130181) (lf 900815593925050414) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592287) (lf 954858784151830574) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1044943975603830854) (lf 16980353237) (lf 16980353237)) (lf 139104664527037))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 4295213084) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 1144030862041055296) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 7969885230639977381902) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3359063) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 116553870213150) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078771784) (lf 1098963530357309448) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438324303) (lf 891813886658396216) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1515671) (lf 107213926793246) (lf 1515671) (lf 1515671)) (node (lf 4362543159) (lf 810742495222071340) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 137999715794980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543)) (node (node (lf 100617059377319) (lf 98962489499700) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 1144009971320078382) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1062977065811017832) (lf 843877) (lf 843877)) (lf 8523849825))) (node (node (node (lf 4765048839) (lf 3162419) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 1144009971319816220) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 1135017065582428232) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 747687703466000420) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95667109314694) (lf 3309923) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 7379472340983537303592) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1098963530625744908) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788374758) (lf 1044943972181082182) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 900812289283219496) (lf 1269787) (lf 1269787)) (node (lf 1007667) (lf 7527172396562072010796) (lf 1007667) (lf 1007667)) (node (lf 14564368585) (lf 1098969578946330662) (lf 14564368585) (lf 14564368585)) (lf 1112522164304265398)) (node (node (lf 57727112241189) (lf 117653516083264) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7527172400960118521908) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 6789041405042750504968) (lf 1990887) (lf 1990887)) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 112161125417036) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575462789314) (lf 963870382258569270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 3375425) (lf 11342520455) (lf 11342520455)) (node (lf 131404458746023) (lf 131948912164892) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 1080981565830070358) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824881924623630630988) (lf 1071946878650286116) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12147925139) (lf 3309943) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508503) (lf 819747497601056808) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 85222083657748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507124990184)) (node (node (lf 1466531) (lf 918828887084204067) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 1080958476085887020) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1107986673805738040) (lf 1663131) (lf 1663131)) (lf 13872483031964266987576))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 117654187327555) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 1135019264605519936) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 9076626823570268815372) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795126824) (lf 94564442800158) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644900102929465358) (lf 698140414741495816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 891820483057057840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238822162438) (lf 3506559) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 92365419823144) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1044920335768289302) (lf 135804250415303) (lf 135804250415303)) (lf 7852433461)) (node (node (lf 8412526040113757855906) (lf 95668451000366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 1135002771931004974) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 1107994370387132486) (lf 6510338127) (lf 6510338127)) (lf 1139548160517701820))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 918826688060915740) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 131948912312384) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 9002839851673342902292) (lf 1908841) (lf 1908841))) (node (node (lf 13758734477) (lf 3391835) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 138546787123230) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 698140415009931276) (lf 7718215763) (lf 7718215763)) (node (lf 69826438094895) (lf 9076861034940148318264) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14564139159) (lf 10939531294) (lf 14564139159) (lf 14564139159)) (node (lf 3825639465) (lf 810742497369554988) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1071946881670430756) (lf 5973401685) (lf 5973401685)) (lf 7986667575)) (node (node (lf 100617059360903) (lf 100066497658934) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1135002771931267118) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 1071986464089030764) (lf 827427) (lf 827427)) (lf 8523751489))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 100062001020956) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 954875277631717452) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 90165322580004) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155209) (lf 3228009) (lf 1155209) (lf 1155209)) (node (lf 134702591025317) (lf 7895981175048344272936) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 747682759824424974) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974385) (lf 1062968266563715152) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 92369916117032) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 108862053597232) (lf 778323) (lf 778323)) (lf 7986913337)) (node (node (lf 31338833174537) (lf 6442999872) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 963869282746941492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 7969732104954111623176) (lf 1925315) (lf 1925315)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 112163273048140) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 918844280247222336) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9076861008551869251592) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520453) (lf 3178821) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 131948912312348) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 1144046255204073568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 9076861023945032040484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295408773) (lf 3219847) (lf 14295408773) (lf 14295408773)) (node (lf 93694038668630720082395158) (lf 92365419708456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834291348) (lf 85222083919892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175186152)) (node (node (lf 88255274378863047984037892) (lf 107213927071788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714830349899516968988) (lf 810743596881182766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8389402717) (lf 1044942876092203076) (lf 8389402717) (lf 8389402717)) (lf 1007723))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 131954482479200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 6443089984) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 738668407435853838) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3457359) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 1144009971319816222) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 828747552714588168) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 108857020432432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282159239) (lf 95668450738204) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 1080956277062631464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (lf 139104664461525)) (node (node (lf 1368103) (lf 95663954616366) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 918829986730311726) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 130852286480464) (lf 6376054815) (lf 6376054815)) (lf 115457101795695841518534718))) (node (node (node (lf 1543577607) (lf 3457327) (lf 1543577607) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 900814488306286620) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 972888033719779464) (lf 1144046255204073536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 6789149499130388987926) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750411) (lf 3539291) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 116554675683358) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 110621361578709332299202606) (lf 972885277557784644) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416360585) (lf 774711499381112872) (lf 12416360585) (lf 12416360585)) (node (lf 12416639157) (lf 819749696624312364) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332425) (lf 828753601303609382) (lf 53332287332425) (lf 53332287332425)) (lf 140204310421687)) (node (node (lf 8486322024707362447522) (lf 112155286855744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 918833285130879028) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1108015258960576620) (lf 942187) (lf 942187)) (lf 1024065))) (node (node (node (lf 11208417415) (lf 3408183) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 116553870213148) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 1144026463994642508) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 7969822192339821985828) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 7379481348182792060968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 882790748645785614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 9076897081329353392216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663780156267462668) (lf 107213658783784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 918828888426643500) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 129752774836272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7986815033)) (node (node (lf 26940786647049) (lf 131954482479168) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 918834384642506806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 891787497708060680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3260681) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 139646432993344) (lf 31339370061833) (lf 31339370061833)) (node (lf 47834057990151) (lf 1080963973643763766) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 7305739390291907379208) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188972292462395396) (lf 3391803) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 139646432968732) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 138546787385422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 882795692287361060) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 9371729708147047514152) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007239381) (lf 1062934733740933134) (lf 134705007239381) (lf 134705007239381)) (lf 7584194609)) (node (node (lf 303139) (lf 810742501865848876) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 963864884029276204) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 891813891691561016) (lf 1810587) (lf 1810587)) (lf 7852597337))) (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 6443089987) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852103) (lf 1135017065582231616) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 738667310071709708) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490266249) (lf 3162439) (lf 13490266249) (lf 13490266249)) (node (lf 35737416622125) (lf 92363272028190) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806791) (lf 108862054031430) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 8560118003799113007142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 30238650327059) (lf 3506557) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107957927) (lf 900812289685913640) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1107970730417373204) (lf 65426780905495) (lf 65426780905495)) (lf 16443662547)) (node (node (lf 125905692598437) (lf 95668450885678) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 819750796135940142) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 108862053679174) (lf 6241755165) (lf 6241755165)) (lf 8389566573))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 139646433230915) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 116554675683392) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 828740400520232974) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997285959254020) (lf 3424597) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 109955995140126) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 1044920334828765192) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 7305793459875714990136) (lf 1957999) (lf 1957999))) (node (node (lf 1237141) (lf 10939531292) (lf 1237141) (lf 1237141)) (node (lf 35737953558581) (lf 7527055302971760164908) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 891802896575283236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513849524)) (node (node (lf 88859811084653856798556166) (lf 107214463828020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 963865983540903982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17047478486) (lf 1071975468972752984) (lf 17047478486) (lf 17047478486)) (lf 1148555359906676926))) (node (node (node (lf 4764852231) (lf 3244337) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 900815587817930780) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 963880277192065096) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 9076861016248450646038) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593105864873598982) (lf 3514795) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337364) (lf 6420241649148895789096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1044920335097200652) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 9002983993249698086980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1777849) (lf 92369916002344) (lf 1777849) (lf 1777849)) (node (lf 516147) (lf 1080958476085624876) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 1044926383417786406) (lf 119311441764553) (lf 119311441764553)) (lf 1144050111280365782)) (node (node (lf 26940786663461) (lf 116553870237760) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1080962874132135988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (lf 794689)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 109962102161480) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217821735768159698950) (lf 918834385984782390) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989886728839174) (lf 3522875) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 91277957943849737030778894) (lf 112156629106716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 1080980466318442580) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429645) (lf 972867685371740196) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 7822230227550390878248) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 1107970730014720014) (lf 121510330671253) (lf 121510330671253)) (lf 62129454063665)) (node (node (lf 1351843) (lf 107213926957100) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 7896161321232462676012) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 1062950677531951160) (lf 1728715) (lf 1728715)) (lf 860217))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 3154468875) (lf 116554675683395) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 963882476215304256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 1044912086343614476) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3342663) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605737) (lf 1080956277062172702) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197523471) (lf 698134917183275016) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 9076861025044543668262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 7822338313941447966760) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 882790749182656534) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7852679253)) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 963865983540789294) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1062958374113345606) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 6442696732) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 117654187327552) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 972855590743834638) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472331) (lf 3424599) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 117653516058654) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 1107970729612066824) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 61030076637231) (lf 7969885253729721565240) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1777815) (lf 10939269150) (lf 1777815) (lf 1777815)) (node (lf 3825655849) (lf 7527082324569524437036) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 972867689868099620) (lf 1777753) (lf 1777753)) (lf 7986896951)) (node (node (lf 96218610196615) (lf 107214464090164) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 954858784957300782) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1071984265065775208) (lf 876645) (lf 876645)) (lf 1040497))) (node (node (node (lf 9597689991) (lf 3309875) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 98960341893148) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 1144024264971386952) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 7969741127546529169444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722761) (lf 3539303) (lf 9597722761) (lf 9597722761)) (node (lf 103916265447589) (lf 7527046293573482151976) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1107970729880502284) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372026984762366017710) (lf 8560262136579375169606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237595) (lf 900827139132686376) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 900814488709169196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311374647496) (lf 1107976778201088038) (lf 119311374647496) (lf 119311374647496)) (lf 1144050110474928310)) (node (node (lf 31339370061863) (lf 117660831105088) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 918833286473154612) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 6789077433839769534472) (lf 1892547) (lf 1892547)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 112163272900684) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035937878814244998) (lf 1080963973644025910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 972852292208951304) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3408193) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 139646433083420) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 1135024762163822678) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110016382146554406048989228) (lf 1098968476817162276) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 3424633) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 900812289283194920) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 828747553519894548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507124990184)) (node (node (lf 1351717) (lf 918828892922937388) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 1135001672419639340) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 891820488761327684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024123))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 117660831187030) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1144026463994478656) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7969885229540465754124) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678124) (lf 95661806960670) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644899552838074382) (lf 738675560167014408) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 107757508788272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546408279781031942) (lf 13086752803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1134999473396236328) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1062934734277804054) (lf 119311441649815) (lf 119311441649815)) (lf 139104664576213)) (node (node (lf 8412490009117514285188) (lf 107214061289518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 1144009971319963694) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 118757658394704) (lf 8523620447) (lf 8523620447)) (lf 9335178535360133824700))) (node (node (node (lf 7231862348606289805445) (lf 3506477) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 92364211552284) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 138546787385408) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161833) (lf 891794095449096212) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 139646432968734) (lf 31339638579237) (lf 31339638579237)) (node (lf 7718232147) (lf 738675560435449868) (lf 7718232147) (lf 7718232147)) (node (lf 110621361578709332567834670) (lf 9076897063737167347768) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220745) (lf 6442999838) (lf 1220745) (lf 1220745)) (node (lf 4362543145) (lf 9371756731943835041836) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 1098968479434702884) (lf 53332287348809) (lf 53332287348809)) (lf 69826975031351)) (node (node (lf 127005875364007) (lf 100062001127478) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1144009971320225838) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1099008061853302892) (lf 876647) (lf 876647)) (lf 8523620417))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349415) (lf 109955995140124) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 963882476886474828) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 972867685371478052) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9530605704) (lf 3309929) (lf 9530605704) (lf 9530605704)) (node (lf 134702591025301) (lf 774711501327269928) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 85221681004558) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1071975465952673872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537050976269) (lf 107213658636328) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548443) (lf 918828887218683948) (lf 1548443) (lf 1548443)) (node (lf 1007711) (lf 10402529328) (lf 1007711) (lf 1007711)) (lf 974953)) (node (node (lf 57728185999399) (lf 13087014976) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 1080962874132398132) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 747672308155727880) (lf 1925283) (lf 1925283)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 1080976073842098252) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 109956397858880) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 7231790286609372577804) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 1071952929991475342) (lf 138546787385372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097415308) (lf 1144052852273938528) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 828753594659766310) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295670933) (lf 3375485) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 1080956277062369320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (lf 16175169768)) (node (node (lf 88255274414891845003001860) (lf 94568939520044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 819750793988456494) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1062957274601717828) (lf 6510321693) (lf 6510321693)) (lf 2072827))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 138549404860512) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 131948912164928) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118569510) (lf 738668409583337486) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 42333143932939) (lf 3178833) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 98960341893150) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412361) (lf 882790748243132424) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 972886377069330480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 107214061027356) (lf 14429642887) (lf 14429642887)) (node (lf 9076626847213796245654) (lf 1134999473396383784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 90170355744804) (lf 122609976533143) (lf 122609976533143)) (lf 139104664461493)) (node (node (lf 30239724216359) (lf 107214061436974) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 7822338317239982850094) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 134150821412944) (lf 8523604047) (lf 8523604047)) (lf 140204310388927))) (node (node (node (lf 2617319431) (lf 3506479) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 918828887084204060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1144052852273938496) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404841) (lf 828744798566744086) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789794827) (lf 3318163) (lf 43432789794827) (lf 43432789794827)) (node (lf 64325255864341) (lf 117654187327518) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 1044942872669454404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14563844233) (lf 878296496611885096) (lf 14563844233) (lf 14563844233)) (node (lf 12416639145) (lf 918828887084367916) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 882796796832153638) (lf 6510288981) (lf 6510288981)) (lf 135805995245751)) (node (node (lf 8486285992611741450374) (lf 112163272884288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336097181701) (lf 98961281515572) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8389533761))) (node (node (node (lf 13355901063) (lf 3424567) (lf 13355901063) (lf 13355901063)) (node (lf 34637904994319) (lf 117653516058652) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162573) (lf 116554675683406) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3195245) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 7527055300772736909352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 891797947900542990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 9076861061328427384936) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551816850382935736334) (lf 1080956277062172707) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 8855355984270085161004) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 130852286480432) (lf 1827037) (lf 1827037)) (lf 7986683961)) (node (node (lf 57727649128485) (lf 138549404860480) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 100060793143350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 74772159791112) (lf 1876069) (lf 1876069)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p35033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb41958e991fea396a812c0611d22407c045880b112622bc1e690251cb63fd474c880911be409c18488831006247444f90391ce94076029901ca0731e141e28e9706b2185c39282d5205b1d24273850920594096030901f0116202446f884d204e0c248198e6d10d2409481a5033831218f40e4502780c2407c045880911be21a4426880b112622bc401891d0fda0f348198e5b204e39b40c4863d039210340e38e75025609d413d800d1c7e02ac0765033a066055473d50378c8e3dba819d033206b1dec74c50338c8614e43b690318e4a40be3c28e96a05b0fa4743502b878a39d2814c131001a02ac06f80ed1c7d409e323819103c2078c10b82751cea408c73d50258c8e06447b783371cf6078c13a8e7520471c1c810c3c50571407e01680350062394c743850b07a6186480ec45307f93ef60c483111f7a023a808ce8b00c23a3c3c88e7b203a39b40c88647042e07841969010a03b3a3c74590130c860184047880b1012224c46f88af109a405c392901b8f063a5a80cc27b038d405e1e681890c7a072420683090a3e1db280ac27501d9404e7458e8f00c2404674c8fc32015403e48d8801011d40364569009038d402e1e686390a421032804c8df1099401e7ca88f0a00b09f40e344ed8796183c27683e88a9707440e781cd03ca117423086191be6107422484531d163a3c2a58e951d1618d403083cd200a3f0c20650059d16018428f85230a42396c74c876d0e4a3a5c0478803123a206c0a2814701f2394c278803120070b7c089454b9be63a3c03083d30322023c4058893115e400c290854aa0070f3420686390a973a642a587250f163a5a2a5c7690dd217f22a4c5490b12152a800c5691fff136c2a34ffd8e4a188c2fe4ffb89de0fa27fcc6230a12115278ac3d31e293f8618d8fe09fef00cc0178e269feb18e4293840c9fe723dc0468ff191be20221a0c64f00ea106219fc33f06f20d027f7c6170cdd3e260c38f889fc306247f04fed831209ec0e380e31fd721247f4c913102d3f9e29b84189fcb06240fa81c71fc73eec0464fe18c6201a40e44fdf87aa10527eec13510963f6e4858822860f01ec20b4303860e0dcc1814f3b81023cea3a5c535082916162c2857f077e1f123a3c18f009a06ca362c74b0bca1d1a360c6c50bc61b0242ac90f10a93f66116828c9faf189c0dd4fd58e4a1d127e9c7250c461d127e8c3bd06713f3e2fd802a91f3224c47c419d830e00e412b819c9f9b02cc015476f8e4a1d223b5c76b0bda1dba7cdc36f1f36247a7e5c65103c5223e1b7889b111d21fe48c887e9f9313743944fc7832608cc0154fc588163f0e7d3808e9f5701847d54fc18626072277ec01d0bf93b5e31e840b879a102a769ced70f121e1c7694ed79dae1e4c77e4fbf832219342fe4fbd83923eee47488009f7310ac7d24fb7811620f641e8fb5923a200a433c91310cd3ece32d81c71f6323a44784faf9236218a7d2cfa31f4a022a7d6cf95117d3eae1e6840b1f53022c7d3c8a71f4b246c40048c79232231a22ac3d308aa01241fe4fa3879a062442288a703921d542064fa188a619a27cfc6410cd53e76006883b12361fa27cdc92d1109245e0c38f3503411fe63fc89169f330f2c1f34f9790763e5648d88a69f27161c2ca84969f23061c0ce4f8f85361bc27c6c6410cd13e2e1e58605086a0f9a7c4c2db0c0e00f40cf4f878e821eca7c2c5ab07da125a7c1c7a10b8a1d943e2457382e20edc070818289171cf439b85fc890b12142b9848a9f0314b47bfcf3710691ed62d787b49efb1e7c3d987b50e4a18742fe4f7b831e011c31282f5043606e27bcc0df10061fbe00687ef0fd93dde33f84709eeb0f043e44f738c320fe27b8c61b042619b27b7c1910656085c0f04f6d8c0e067240fc3bf0f851fd63fa881e9ed714d420c4f69859e0e1a7b3c5ab09353d96163833a883714dc20d47c98f421f22440c90b11013d8e1e9818f00aa00aa7b0c44910853d7e48e881a920f246c4834d0b9a1634242cb4f5d9eb223ca7adc62700aa0fea451c8df11453d6648e883c9eaf1c943b648438c8a3d3a081c103070d1fde3fb8842817305d405c48d1921623427a7c3d5082d3d2e1ea8f4e90633d2c4184f5589663d4e3fd88369ea317143e3c7a10f8d3d3e32984169e9b06440f14f4b925a238208ec117023a00aa7a4c23105413d1e2d585149e8b0f5420d4f4387aa194c20d4f418322194c0f149019226203a45cc92d11712076485881c90f3244c48047ff8ffe21e279fc79f0f693cf648e889e9e77194c0f04f3991c2233649688cc917b209c47147fb8ff622f2429c92310a53cde3fc88ce9e6b228c46f88409e6721d448c88288f871e843e14f31913e247447946738cae066473c46718ce217843394f2f8bda17cc3764f2d832606541c34f2b846209c278bc3a91e2d3ca644b88279246209a793c1a3073e09aa439c92310e53c961eb83d90b2d3c8e2aa84d309f53c86269852c9e3f01fc20b4f1d858e3c6e118839f070d3c660b785a902f13c5e15f83209e2b188c1fe4f13907623a648d884490c31ffc43047eb8fd623a42ef485d921e217242cc92d10b13c46080802a9e1f136c28b492192462482786c8951e1724b4418483991ce20e2495c92d12553c2605d8270905b0e7c13647fd8ffa20b2783c46b09293c1634183830b2d) (ReplayFast.packedGroup 6 0x396c051877f2093116481d50478c8619aa1f3ce7b1d160f34092806b01460f9c736863d06222c4c22c8e8f0a46103445688df109a40cc0f78e74962739b473d80f31cea38fc0f7827b16262bf47e883bd06fe0a6a1f3ce8b014603d471383e708b240ec73d480f8cd617f411c86e105410f9e81e8e870076191c1e6866f0c2a3a4c24083e71142244c4078e7504a60324056904581e638fa820c1c705723ebe7d788448eff054c3bf8e8f1d321e2c3218fef1d2d1dfe0a9877f1d1d40f632382192073115c8315031807e13bc07d83e9026a2274817c91b104140ae2ea85cd06220722486c3d3009e24327e0c1891f8140a633a8696a03b03ec09a501380963c427f3c64507aa11347f350098bde17c40154fa5879a0c6c7fa90331edf40244564f6b87aa18540278449121b124c1fd46d78c3240e229dc53b0b2d1b3e27b8e968bbb0f54321844d1ed514360ad8e5282933a440a4850d20b214340f285ff0b9a173c0c8864703be0784335866f04ea0c2437a890d1d321b3c73d8f6f1cb601742ee8e870c1600d474987131d2a1eec36b89090112244c40245dd88a6112474785dd1d15243632381910a1a079482d45d380c2402a286c5d30a1a409c7d245d38b9a243428685d50ba639b402f90488ba714343228191206240f4286c5d50b9a3a2c030850d0c8e19043218e6d1d2a404c80f808b1012237c426904b038d1436745850d0ba63e968228e8e8ba70184486901f0116174c7368fa51ce9174e74c80610ba6407c045880b112622bc7fa8e5b1ede152e3bd8e7a8a1b3a2c48685ff0a1a152c73680611cea02447d2c5d50b9a202446f884d038e09d413e8e9511071c4c80d454b832240c40c88e8f1d160184042854a8a1b018448685ff0baa174c2e6901f1f56022c401880b1012200448e889311be246c3f688af109a220c4348821081a147c2868e6d038e405c3928e970c1e3a1c80e8fa08a1b064481881910bfe143433581df0dea40ac13a82b91ce9143680f8e75205e17fc2ea85d30e4a1db418481cd066e396c81480fb1ca614343a482d5122b0f141ac490d9d26182c74383d3121a1914820490d8b9a3a2c03086090c8e190c7368e992026407c7d2460980c23a4c3058e870c123a5c2e985cd121a3a3c048880b112622bc8058e990e4a174c2e6880b1012224c46f88af109a103480b851f0a46411c736490d80c2407c22985090116202c44988af081a0bde28f856e82933a4417b814891d7017483045dd8c72414217bc2f70c2a079482e8e990bba1914337844d0ef23a3a2eec2f71d16177432390588eb3247447585de8bbb417474c863900c20f3430a81e50cd61bd43898e951cea1eec10381f11cf639b47b7819103c2077c72d830904ea3fd429388ad11be243448a86d70bba1d6282ec1e50c8639d410381f11cf639b419690538322078217bd05920a641748338e9903ca41947438e8f0c8a3a4c0c881e10d9e0c2473d8f6f1cb6149417b5067a0b219140f2819120b7416c0f050658c8a1124831c6190cdd0bde02e83cb006a02244018801123a246c44f882109da0f9c1f481351d2e120427384ef01f2389c729804b05ee048a82dc32d20b5418601a84ed20bf3ed4044505da04e414a82dc6cf1cf5414e74581e50d9e39ec82990599cda415e0f88e74a0ab144417b8748a0a301841e6852320a21032829c061079a06443238f6f03c2396c184832d1d323fd42939051914e22ac48d890b1002208c04480050269413e01080d88d9f081c73a41499d220524367504d84f639d2824c08f1012237c42681c7203a09d43228e7504fa406c74a4fc18c763f02048c08f0002024281cc4490cd140c673d8217205b0cb40f0501d8e26412c74a501b8cf21bc2808c7130c821bc2367ce910d9e40422a5c08f1016202444988df115e21a480d81e103c6152c13a8e75201e19a280dd00b1d32191c1e68615066e396c291840d0c6a3a5438986791f3e0734378500f8dea40827e1c3d320393e8e392902c8d9f3a2c30a90311cf63f0c73686cf005a00d40188ff7203e3a1c7298e8f07a6124c1ff851120351b3e31e818900c2403c0e38275079a022c7d588031016200448e8893123623ac4578fa31d32190c80b85f30e42177c3678e95206b1c4c378500f80c2403c4224fc380c20f340c886471ede085c72d81e1065a3a647e18ff4a06301843c88e8f203e022c40588091002224c46f891b115e213481a8e6d0c7a3e8c74c86432062405a81ac0610f223a3c80f808b1012237c43488831006247444f83cd0c2a0644323903506120d340f182751cea0acc15c823f0dea3e8474383e708e61afc33c87011d2940d681a8e75203e0f3481c50478eda0cdc72d50119d2240440a4d0271d1e411c736805f207a39ec0478803123a227c824884308923a1c1e5803507d213bc81f8e531d320c6c0a48e5aa09709f473a503f879640fa824c05f0312200c404891d11be227c42681c90bb218ec74c884308923a1c81fc03507d213b4277903f1d2e0bdc7295047a04e3a3c3228191207a39ec10b81e1065a41163bc8e98a087209c41950418892105a7dacfb5113d40fe01a83e909da139c74b86170edd40f6813903b8f223a3a813c645204b0f542268416a0233a4c7488e8b079a0184808901f0116202c404889311be22bc4269027061240cc73690251cf6)) (q (ReplayFast.packedGroup 6 0x37cc0398e6d00e2396c73d8e8b00de38fc02c81ef04f61824422891b10c6057c047841d1d2219bc30a90231d25057e0738133012a37ca099ce8b011e10bc74781670265057648e88fe8267023c745842f1d1e039c02c831500fa01e40998e5a82a3072c7b7840e81cf3a2c0478e9101ce059c747842f0842057c6f98e871cda088481c818900da18f4320864302a2057474a8e991cb6394c29080fb063604d4411890b1096412c0e548139236204a40bc91312111dd6129860b090240a2367c7a70d31052603080fb02911a567d782b48a9703b428ec27505690a4601080ec82930c6c2938fdd2065039e74580e71cf605247368e8f011e10bc6f98e911cea07bc31e806d079a0a4432086431d2a3a642908fc1109e224c457840f095e4112148ce7b029239b4747808f08423a1c7488619083a39d40f7863d00da062433482911c7e09ec0e388451236218c8074291811e3a3c21782908667062482040e781ce3a2a0f1c61903c5054e422891b026f200404340e782920c546f9815302920c546f98e6d1cf639d40f7863d00da023c7488e5b06221824423884910962474489890b101a205c41183330c3218547438e9301e638fc13d851d1fda039c0058403026d147607a851d1c4e037c01d853984a612040644333829239b40368e7b1cea07bc72d8609108a246c431884f112622bc18a8df30c7a0f34047841d1d220ccc74c8527081e03cc71f827b095e403c7c68e9486670524736806d1cf639d40f78e5b0c12211448d8863011e107474886430cd20ccc71f827b201d0cce0a48291062b39b473d8e7503de01b4047841d1d22021421282231d0e19c430c86f50cde19043218e951d3209f47e088451236218c810414982be3a3c0a4806100d637cc0a98e5a82bf023c748842f084237cc81e8e86829339ec73a815f1cb6052409981651be504ce73a8e911cf6023c20e8085084a407c1038e87010e0f4c30c8803123a206c09983fd009e03da0a4ce751cf605240afc15f0a963a62148c0f31be5078e2858fc283c324b4442836e82bf3a443238191011e107429c83370eda07842f281e5043219a46f9901f010e191c0c8833703c609d40f081e51012237c434900e829339d474886471cf6023c20e8e5b02923a641488df304323fbc0af4291862a149c0478e91084a407c1038e870c320a447e18e5301f604d404382f79046242c40342918a12057e3ba8e96829339d47488647032239ec047841d0292086481e866f03be07847f78e870c2a0a441998e971d26057c02280431ca60c0c713826f0d9e0b7c2408253169e2d442d5849e82bf3a4430a8e931d2e179c73a8e7b1a9603bc074815f1c4e09bc0158e530606094c08386cf05be137c5a841499cb63a4432381911cf6023c6f98425203e081c74386191f42021c40188091002247446f891b103621a441081331f86052418481e304ea403a0a4ce5b1ca603ec047841d05ee04d2099c4e70a1614247298e9701f6400a047ce91029204cc81d807b1c7e01d46f9807f1cb602047368059001e007c73a808f1d1e07c413d83e711d6024418d880310123a6448e88df11fe227c42688691626175c2e68637207e3a54743844907f61b5c23986f50e260ae474987dd0d29023e73a844d0c8a07c4047880911be2134589863b0e963a6281dc07f00ea02046f9805900f638fc7368e7b03ea396c18883e71ce91b5e32286d69f7b07d47de43e7831209ec0488fbb038904ce0a48e9107ce058c099501989de00fc08941339d2204cc0a44b13831207c480c47678e4a1d9a099c3e7029a04cc73683e700b2396c0b38df31d1618f41e68e8f0a461034453891b100202240188b128d9f186430b86cf1d0d04ce1f3805900fa01e47458e5b1be638fc0b38e8f0a4604cc589c1591ca504ce01880fb026602221f3c3e700e601c404b8e6d1cf6396c18880a316251436291850c9f4718543f6c6790e261afa3bfc635095e102a099c801123620844058893115e200c48e87ed079a103409984090bb6037c00643e79be63a2c02c83e700fa01dc7368e3f028e18f473d8e53006241347f2450d879a1dfa1f3ce8b07ce39ec81d80591cf637cc72d8fa31cda191c1e6901f08a615ac2b680891d0e200c405891d1126227c4578ff51d32056c729850d1d2e183c27b83e88a1b185c39287490e861db416383a105f90f9e6f98e7b1d160f9c286477f83ea1dfa286ce5b00b23e8c73686470a1a3a3c33788eb8c32185c74388eb1d2d143602c8e5b1f4639b432383cd203e3fbc0448e971006247444f866f0bfe186474383e909ee14327d1c1f50c7a3ef21f3ce7b07ce40ea3bfc63d0efe18221f3c15b07cd1826188903287cf016472d83cd03ca37cc80f808d1016224c4578ff51d32200448d88211006247440d87ed113e39ec00e801f1ca603ec1f3811309ce0bdc20684090266176c31e800d1cda037c03c8e3e87cf190c80f83cd05aa0b7c74b86170e4a19a47d187450bfa1a6c3044149829237cc74883e720c30f543228451082d41760c88f3a8a3b062407a80f31c4e38fc056827b00ca072c7f580e48a3314642c0851c87cf3a440a48df302c60f9a82dc6431ead41261e983fc8eff3dbc20643e79cf60f9c2ff80a320921dfa82cc40b20a303947f488a88eff39ec33786470c8639b474c83130efe2c4a1f3ce7b07ce) (ReplayFast.packedGroup 6 0x183c1f44fc38a1641227dcc27b038d3ece024861907f53ec613d892c9f5b19043374e7f8c8619ba735cbc7025e2e8a3b3c6430ecd07de0fb8e7f1cd607cc7394fa58b9a3e62633c52318cd3e8646188a09f1303ec01b80ad0fdd3c562888f149a93351c6a485969f0f0dfc1a14f8388fa3e627bbcf990b9a102a798cf311d113dce7d88e889edb3a24302803f11e63c5e79e83e89e0b11cc2654e759cea3b5a74dc06504f618c40e34e898c0a196a742c64b05a539d67d684cc9ce31c3c3818e9a86670f141994e4188fa3e2a427c84f1dad389e7b8863d04f6213a589c4a9094e3902496c0e51fd6071a427c8af109e071a0fbc1f71cf207bc73841f783ee082473449238c9a077a40ec81d1d1a107c744481d8866109c742400d903a003248ec65305a5246e32282d2923303743f7491380da405a488c63b1f71243e0378f4e87cf07c41f348fb80be3f92477c6311c4d039e30080e691af18d446b450d80da1432476c7a51e09188e02d86228eeb1bdc3ba48e780be2c4a46fc069205523761e98ffc91b701b47d248d9879a3fd2304c06d0c1123560c38f6c91a71e7c7c3417982de05e20bfc17102fd060e0b881828f571e5c3d541a1830e06820cdc1870335067e0c3819e82f705bc0bd417d82de05f21f2c3cb07c90fae1e583ea91930d1c78b418582e206120c0c171030107160c481c4881b0f3420641c78312071a3dec7990f7910261e68408913710e473a482f913620ba445c8e7111522d647388c89127239c45a486b912621aa405c89310151fce46f87f2915b237c456481191be2042459c90f116521d648c88749113248c444486d924621b2446c92d111921ee496887a873b244c1ce48c39226230a406c91d10191fc648d87f08fd3246c3f4472392221c8a33bc8fb0ced18fe477863e8bbf23b42ef457d91ba15f2448c8d90af92236469857c9117236c2be488991aa15f21cec89107390dbe446836e910f22241b7486f91160dba436c88706dd0b1643782c48fe321b4162400d8fe200323f4c7e900191fce3f9800c9ee318f40368f6f8952102a3bfc0670efd3d6e03690328ba710bc2e9430787aa0c1a7a0c18f1fad3cee3d18fc8833b18340ce4ed780da3b5a78fc3d71eed1ed63cf87b48ae717042b94f1d84063e2274cc3d31ee51f163238f70820f05cc08347298f461ca211ec19304791f063d087c08f671e843e241df8322077a0eec19103b911c61eb84708377063c0dd41b9831e06e20dac18f036906de0c781b683b706440ed43ff87a60ffa341c7a50d051ec63cf87b28f5f1e7c3d844198f3e1eba169c3d5083106560ca82d28367063c0d947b78f3e1eda1fdc3d307f50fe61e983f89d2f01f481b4e95877e3e0a749c0811e813a461e98f5a9c77019c0368e3a9d1f0dfc1bd833a9d17136c2a14e878b9e1b62139c32f1ead09be137837504e539ee2258f4e9ca715f41b78e5311b5242e21c890a9ceb00fc4854e2783e6389a736c64b1e9d0d0622783d50a6a0d02486c61f1219396e1de8f1c9ca7239c4464e3f80e6085420d484f9126213a073c20901cd389e0c4827d0dfa3eca6f9d0070cb535360c8832d0ca20772453c8a712362004044441b8322106a3a5c64f0e95352e0408f4e92170f2c3028ffa92133ca41e34863879a218a47fc651065a3d5a47cc4f707d30f2c1f448eb8df2196a0e4c1890391235e0c4877f050e4032207c07d03220cdc7e54005800a103a467c0530055227e449880b012100163c6800490130644404488580620232431c5230819212e0c49004908b15f4467891911ad208e2238f4e90130cac79d46238c622c4a2a0c07b1e8914f6302862b0dfa196a207c40f1d1d14ee47b848f91be2024048448d8e4a188c82a441b8ca240b2207c40f02ce39ea207c78f00090ff61ea86530835072e400808a82a3202c47c865a826723e440540e78e0a196a047cfb50119001674880e70c8a0f54047841d000a103c6f940058266415c74880e70c8a0f54047841d0a820014099805f1d22039c32283d5011e10746a68d4b06363a640e58e8f08763a1c30c86d70dea39d40a8800f00f60ff41fd8e3f0b5609ec2468fdf0a7a14ea246c48f091a389c7fb8e931043021c129881b90120ad446f8868882f01fc7f34005800a39d218ac64502bf0f5418a40059d22039c32283d5011e10740af8e99082e3a3c00285419e3e396a002c1330312017c31d81c91096242c4118845123620042928004882f04cc0c4805f02be3a6431d81c9108a246c4008e91203e021a0afc08f083a3a4407386450266017c0c484171cb6054403d8e3f04f60714422884b1236242c400882302bd105e1ea807f0a8210620afc08f0266017c74880e70c8a0f5420e815e83973a44073864507aa072c04741339d22039c32283d5011e10740998e6c882b16ac28b440f80ea105a18ac41d082d072e20e874a82bf105428f8005826a0014043415181ce023c20e88431d2104ce040841681cf039c02c8e8b079a3a440998df300e201cc0378e5b1cda38fc0c4863d02be19043218e951d320a1c2578527063605420afc1331be6057c748808f1d16088481c8e87084205a4747415f9d16039c0998df300e639b431e806f1c7e01c472d8059079a3a4473d8e7503de18244278893115e057c32086431d2a3a642578527081d057e73a80e70266))) (q (q (ReplayFast.packedGroup 6 0x42ce859805100a63a747c18ee8a167377c6ed884308923ba47c190519d3a3fb610990509097186484446dd8c6e212a2ebc0f1026f3b148368f0108b63874728805b0502175c76a90a3026e23a47ca88130dba3abc3238217215a039405580ad1c723fb4778808120ba077c19482a1046242cc02580d908e63be438190650116132c4618804a16739442eb8ed508b638747808ec5026e23a436e8eaf042e3e5402d8fed1de24174184864701023a5c733902f1cb203ec858c1350a3e3d1209bc5d71daa428c22d8e1d00b641b409b50af88b6387421b8ef8a147116c70e802d006600c474e8e590d93087430d82f30371175e22d8e1d1d8a41b478085d7006a00c47748e5903c63bec36488010122422e2208ef88d93116c70e88e91f2a1b747f68eaf1de202047b045d788b638747628f010502016c83690ab10023e544838fed1de242bc36487010bad3fb683f877e8dbb18dc47346db85ba428a364cec51e0241b4140845b1c3a016c8558801100a219c81086db11d21b247dc908b1d5d1b6e836845b1c3a016c76290ab1e0242bc40288c3083a113477c8fed1df5175e36d85d70db942be78090ad895a3be2855c45b010e3872854c07f1085429e23990a58c263e62842c637005e4212851c611033d3e0e3098f82a14318d483bc02f20ed427e2358682a13b0b1c19e509b9e06426630784f7011e0fa2832c45b1c3a10dc2158ee920ca3bc284bc64508923fba84ac63700be4216143907b81163eec0e35077894e3eaa836cf0108b6387483690851dfe41dc84a8e39009a41ea84ad0851dfe00b4007845b1c3a3b140f8820703fa3abc76a8e9d1d2e01540288e671dd2396402e808910063cf477c909388b63874841908f1de14246322844d0cdd423e4218ef9089a11f47f28efa91f323e47815077a0ee3a7430d841d03ca116c70e8ec503e23abc846c6470cdd41de22d90771c39422e0408842a11311241fd508588b6421470e50878ca6077a842c20b1d89420e31a8061005e129c840c8a7081541fe22d8e1d20fb10ac77c506380b6418a836c45b1c3a41b483dce9d20ef07f4762506d88b6387483b8ed520da3abc83cc1f11d8941de22d8e1d040e3b12836cf011d8a3be40f2845b1c3a377c6ed820b1dfe186c82881b900b2020403c82f31de2394472c842b0062418e453877e84cf0bbc13350418e1e10a432d445b82ca116a6f9cdf3081540fe01c824d1f2100fe01f82db033d40ee0348311039140de31281b89f5b191c7f7495d858e0ef419e445b9bbe376c77d895d1d3a011c22d80751f5a410477f90371d5e417481f865303be396c81d81b6a07f410477f8fad12ba3a740238efb037240ee312906ca06f116c81f844b20823bfc831903b206d41c62bf8546a07f3eb422d807512ba3a74023903f037217847a7503f9d8a116c03a90411dfe40fc7d6906320e22cac7a7864b0e3141d61cf8f2aa0e308240f98ed51d5e0d7482e5041a082116a831c45b00ea107483890629e1f047c78750719df610fc77c506f8276041a7d6c95d1d3a087c77f8efb04363c163c98ed488b7257474e8efb1de23eb477f842d01ea116c0f282111d5e41bc7628e271df1116e782895d1d3a011c83881b9073e116a838cfad12ba3a74312907088b73c1479582711df63bc47d68eff085a116c4ae8e9d008e3b1483b8eaf20ea41ba83bc37b06fe01cc0ed81df06ba0cf42f781391f8d41d60f9827b15f93eb67788efb1f5a109c77c4fada0de3be44ae8e9d043e186c22d8ef101ea12a47628e39015a40347d68f009e0b116c778895d1d3a011c77d8ec501e603d47288ef91c72019c21384a91e0a3bfc10f90738c3606da782c62f0e1e102c80f88a91dd2230c7828e90a0e33bfc77d906d8f0e3c0a22dcef91de241b40538097083a257474e80471d8a377c6ed845b20a2186c75781b920e23b540f78e2720dd41c68368ee9083a257474e8efb1ef60bcc7818e590c1e00fc833889d1f2a3dc4837c0f31ca141b622b8eff12ba3a7477d87871e061e4c7bd8ed49f3b3d64479865a92bb03cc4ae814b1ccd257607a8e5100c6061c0cb8ec51c7209bc01c824d015a055c72c80fb0146058c76a81fb05b625747ce506b8082184c83382db20d322943fb819ea0cf13bc1f4506390863bfa81fc6fd207d099e13381b2a0771074762844b08a23ba477f8ef903e640ea82bc523084e103282ac70f1df14146323861b20a6077c0dc8e5b036d413631381b8a0970dec1384f9d9f3a066a822c627036d410603a9060a07f39b4780503d83c63ba281dc63101de38e43858f30a06f3be477490371ca23b147b9c6311ee540de0f98ec4a06710742238ee91df21bec744502d8c6207e40e3449f90fa0c8224cc4990b06127a427c63d00da09f4253884e9fcb00fc7f2502b852e19347a64923852e248a798cf311c81218e07d813080d701ac4314fed8e063fb2814c7110995408e417817aa03f00ec23e8f76a02f098442a886e9eef132c46088bf1e7a3e547bb500d80ce1dfc1409050a00f0b1c17e50058ca2077a801c2cf1e753ff611c85fc9faf3e547eb4ffb85021b627fac1ef0c113fb62e484cc9f433e847204feb8c821854389866a9fcf11ec7c54fe589de0f927eec3bf070d389e0328e269faf23c47444f739d361c3c7b94fcb8cf2237208cc119020d390601d8e409f93) (ReplayFast.packedGroup 6 0xd7419e4293904604dc3268ddf1bb618141f484f709de3c0c77d82f905ea0bb40a78387067a0a4c0ee40c79e7a116c70e802f11f220340da81b9047e01540638ee9079618141f4810f021625943f748f98bfe189c31288f91dd1295e03e832b20a5208e09b864d08b6352c70e463f80a2189417d81b88497116c31f81370c9a092c77880810caa3d147a7856b08c518fe09b864d04963bc4040878d104511d62238fc284ff022c7f888f70e1a3a22125c45b1c3a10c43178e5100b611d44008f951e0106567288ec5032a09fc125453f8f123c0a266c53f1e8911d60f290ce8653181c81f43278c4e01541ff42d7816a3c7a13fc6550e3d092e0f286f508b638740de805b026e1b1c6ec8ddd1dfe199c3318213042e3be474e8ed5030e00cc1e290ab100620044028ff11e7a3d647ca886711861b6c15d82b91e060904126824b04fe38e41938ee9079610dc30983e9033e3e6427382d505ae11e423a8749111e1c8433b85df0c7e12a420484cd0b66134c2be4327809e412428482f18f223bea0cac6f508b638747288ec5026e19340ca8eff1df243440ef86e121aa3a740fe8a571dd203dc1e981370c323efc6ef8ddb06523b5432690d120a60c9c0ef829505260e1c13a90a308b638740c8805b009e4194045880510ce230c15a823f216e3cec24582f1074942de30c83ff209211cc22484cb09523bc252bc45b1c3a07f41948ed52146016c21b86130116200c79e8f5907d2067c52b81591cb1295e22d8e1d086e42dc0878ef10952295a86acddf1bb6116c7f6804d01ed43461948ed51d2e399c851845b1c3a016c00780811de210ac25490c903fa3a7430d86c90372022472c82d505ea200c40280fb1e063d7c46181130996139c27b847307fe3ba2864c45b1c3a10ac851808b10023e54204852320a3059c77d432988b6387409b864d00b6081c1e283290032003c0408ef1085612a40488803100220144038f591f2a219c461888108160ae415d84cb0b9a09d411f847303ba0c241ac82d503663a7481f80d91c710ca622d8e1d040e04dc3268ddf1bb6077c13a82b910d23fc4855802d006641420cac78f0329099e7a2853704cb1e4c77d419588b6387410586f5026e193402d8ddf1bb63b5413281dd20ba414c14a82931de2006c00790771d3a099c1c382eb032a17940dc42659daa116c70e820b0dea04dc326805b1bbe376c184832b06520c9c7338265052607541c390c9005a434474e804d00aa014471c8ee91cb202b41e5843d0c0a03ec04588031fe21fbc47b85db0cb54346016845b1c3a082c30390771de23d147a7851f083a022c40188011eb240bc81f8e390096407472c50c99daa116c70e820b04ce3bc47a28f4f218715ac865506d90ce0ad2133c45b1c3a016c83b8e9d04ce41b471c50778c5e10c483b4265864e0ca409b864d08b6387402d81df0032003c0408ef1086218bc1328e9d20ef00cc819c60702a109966ef8ddb206641b471c826704c941b6317845b1c3a10c40178fab09523be2819c1b3036e0bbc2f1823d070d3c067b78ef89a9710742188d4b1de123ae2f985e30e9104de09b90c320da116c29d8e1c8df3181c31586fd1f3a40fa09bcf0120da430c09b8eff0df23a74303862b11d53fee017805b01151be678081371dfe1be48648efb21a23fc447b90c31ff638e478081371dfe18ac836845b1c3a3a2432d8ee90bfe180c77c80551e0641dc2848ef120664122864d0d1100223a4780906d08b638748648eaf00be1b7476250c9826e3bfc78090c921a23fc447b90c31e0204dc77f862b20da3a2432d8ee90bfe180c3c980551e063b5417a820f0371434e1078808a1a3430c83690cf88b6024470e50cd8a6e111c48e50cb8f1a3bea864c6fd1d89431e02a9048a18b00bc31586fb02a3054404550c3826e3bfc22d90c11c393fee09b8eff08b638747fd90c188863be285dc4731f3142b622d808b1c393fee85d906d08b638740788e5100b6022c0788e511e0204dc77f862b20da20047f8890711ee3b1437e865b0b9e42b47fd426584ca0e1a411c8231df542ee77c81371dfe00b422d8e1d00663a7401a8ee90062396485d8f030c063c04315906d0df642fe29d865aa177189c28882fb216b0ffc06a81ba9be718ac37d84a71be5175e3099066826f116c70e85d71de241f478085d71de23b1483681371d5e213c77c4137a1763ba478085d71de218d422d8e1d026e41b46ef8ddb00f242fc74e8033216942fe02a8feca17b014c78a50bb9e02175c778863508b638748368035216b3eac2538ef8a1270fa47cc85a109a6404e24388b31121175e09b906d1e02116c70e8ddf1bb601ec77c85d70002017402f8e671d5e105c77d84410122200c85a8f3d1eb23ba48098e9d1fda01340288e3921263962809cef908b6387420b8efb0882064403d83d51f0642dc71c8e590166404a2ebc13700f60c54780906d1d8a116c70e85d71cb200c4043880111d21b7475788031eb23cf409b8ef900f6377c6ed90b51dd2424c71c90b721733a740268feca16f116c70e80310c8a184c0cf9067007e0b8c77d8ed51e06113410b8feea16b01ec7b045d7826e3be403d845b1c3a40f42eb803521673d84774503d88b638742208437207a3bea2ebcec51e0204dc77c807b20da116c70e808b1006200479e88e90dba3abc85985d71c71)) (q (ReplayFast.packedGroup 6 0x11a42d084b50ff6224218cc137050a13c4757863d1cce116c70e805f1f7a3b52088c137050a13c4757807b1de218f403b8e6708b6387402f86410c36044476a866f083a3ef2088c00f0c3606dc11f828500ee399c0dc82d5026e19042788eaf00f63bc431e845b1c3a017c16f8dd91bba428c12582f51cb23c0c07d8f9f0cde1bd420e8ef91d8a023486488031002201425284a11ebe23a4433811302223d6c0e382bb09ea13ac1c78317063209dc72942df850a04dc0f284f105be3aba278c07912450b7e22d90791c390a1616f815905be051c76a828508b63874728805b032a3abc733831107ce3b12142c285215e3ba2142c2df032a3abc22d8e1d1ca2016c6ec8ddd00a61414557850f1df6078c77f8f011d3a00cc27882838c0e00cc318805b100620047ac88e911aa067c311902d03920afc1c88283050a3c160f0885104bd3c060ca8eaf05be014c557850f1df6078c77f850b1ca2189c1938475209211cc778841d1df23dc425488a911861c2c2654aaf85be0654757845b1c3a07ac0fa81f91d3a3b543648efe8a1f0b7c5578eff1df240f42874aaf88b63874222850fa19e0654757845b1c3a394440088e90a1e3bfc3118ec48a1f20047ca82df00a606547578e511df240f47b88ef108923c543c18f028a0b0b7c02985051dfe2abc78a8f030a1e3b4e3c38efa8a1f141477f82df00a62abc78a8f03032a3abc318845b1c3a07e4728850b2092189c74e8ed3108e143a769c45b1c3a00bc7ac86db02c23b52557c41d032a3abc22d8e1d1ca2141477f863103f23fec40088e90a1f239c762450585be078c77d845b1c3a1414778842f1ca200bc0ca8eaf00b63be44538f708a0b186416f81e3026e1904029844920921414287858b10863f7c03f85468a1f0b7c30c80530892412428790890176126a16fc1951d5e116c70e8e5100b6396401882df1daa07d4043880312323cf47338aaf0b9a18f43188ef11dfe01fc20b8efb2166352e018843b20cd2abe728845b1c3a016c0ca8eaf1cb200c416f8ed503ea021c40088e91f723b1248cc801205e23a4401818920760c4407d85d9038a246443147938f121e4c7818efb0a12111c82447c585b6066a16fce5905be3bfc3e28ec492ff189c86348238a6e3d123e2c1951d5e116c70e81f90062394402d8e9b109a3fc4278d0c101150b7e0ca8eaf08b6387416f8e9d03d600c4728805b010e0654757845b1c3a0b7c74e81eb0062394402d88031002201479e8f5911d2230c7628fb90526173431e8f03207e3bc430b8e3902ce3bec845845b1c3a00c48338ee90dae013c37a8ef9211211cc17cc5c9099d0b7e7628e51032a3abc22d8e1d03e2087430d803100b6021c40188011e7a23a47dc85cd0bb218f477890911df60b7c07d8e6700fe210c20e844920ce3ba216fcf5f08b6387401881951d5e0624728805b0fde02b471c804d03720b5417a811309e23c0a149c1fd0c220b8c043883d033d092e02886c8832b092c77f819508b638747288ec5026e193402d82df1cce0a4c77488231daa081c17c8e9d0f8a1074229844901223bec7788ef91002148c2548f9508110be622d8e1d040e186402d803305f20b6c85582dd1cb2200478181e30a22014c7ca8efb209210742248ef11df2148c25484089047186422d8e1d026e193402d821712fe19b474e844903fa3bc477c84a921910a4e1258eff032a116c70e8e511d8a016c09b803510463c0c30782931daa25fc74e81fd010e200c79e8f59033e0b8c72c81611df610ec276497f842e186c7cf429388b6387401a8137040e42ac4018f590db60a4a411c24b1dfe06547288ec5026e19345578ed51a96084c74e82f908b6387401a8e5100b63b1409b864d032a092c77f88230112200c79e8f591a96084c74e86131f3211cc5578ed5040e40fc71c8f91047e0b6c72c897f0096006406c4d4b826e185c7cf4aaf8c2e085c7cf4981842606e24bfc24b1dfe377c6ed897f0c2642e24bfc2d508b6387401a8e5100b63b1409b864d032a092c77f88230112200c7ac8f3d1bbe376c1f48f9909ce11cc4bf8efb20ce39640258fed1d3a07f47c8823f209e048a4bfc24b1dfe185c0ca81371f3e084c10b8e9d1daa0b6c4b2c15b1cb1208e30b841d0cd10be622d8e1d040e00cc02d808710063d6436d8f030c2e20047ca819f0b9a184c7748ef90cd2116c70e805b083a11247b78ef085bf116c70e8ec504963bfc74b8ed5040e065472881370c9a0b7c17c82939d3a186c14942f988b6387402d8033010e200c4008f591f2a067c2e685ff0c263ba43348449083a3c0477842df84963bfc74b8ed5032a04dc0a38e5905be0b6c7818e9d0c2e0a4e1098f9e84970654728824b1046116c70e8ec504160244402886710063cf414982f90062259474e804d11f206dc11f870d08b6387401881370c9a016c4bf8981056a09d455781df01ba01f43f780fb1ccd259622d8e1d1046082c04888031eb23c7476a816721950be672c815b02b23c1477d42939046116c70e8ec5041602444018f5900b638e405683291d3a0a4c72c815b02b218fc76942939d8a116c70e820b104602444018f591c720ca474e802f1e7a04dc32688f9018e0a4c1b8837b052a09c40ef800f036d0a4e411845b1c3a38e401788f9026e19341498ee900aa06dc1cf907504e2077c0ee837f00fa) (q (ReplayFast.packedGroup 6 0x16402e805f00c2399c7578ef121a619341338ed481573bfc0558ef1026e192c142807b1e8a430c00940ab88b63874055802d006a3ba40188e59005e38e40ac815f1d3a002c142845b044e01e4059862707a6063c0158115022e42d2055c45b1c3a3bfc218862f050a04dc275880310023fc44748f9511ee09940358efb025240b47578079052e3b1431783cd05be0a140ad8e5901f603b405587ef1df21754820412988b6387477f843109d620047ca862f04ca01ac77d88e905be0a1409b8129061214fc757860902ce3b5229fc079205504a622d8e1d1dfe10c427588011f2a18bc132806b1df623a4206840b205e200c1e682df050a04dc3638f5b1d5e01e4094886312c904a613a80db0ae604a41db80ed106e02ac42e87ef03160a3a132ceff0c5e116c70e843109d620047ca840d0a3e23a416f82851cce09947578f5b205a0c24287c275052301dc148814484cb057c74e800b041e3b5477f814f04c914163038033100620047ac88e911aa067c8168391045a044214cc0331f6e0ca20afc45b1c3a057c77880611dfe0b7c762905520ed057e142815f053113d614b80ec89d70b7c856447980ba022a0afceff026e192c142807b02be116c70e8033032e002c16f8ec5065208a4112884120563fc4195808b00ba399a088c63100be40b408881c88017002c7624111857e0ec4146885d10dd002e082845b1c3a04dc14284f11d5e017c16f800b1d3a00cc04588031eb2044400982ef1c7240fc19486131dfe112477443198c62181c387865a82230c6477884eb022204dc14284f11d5e18f4082845b1c3a002c74e803300be0b7c06d86c71bb237747d5808b1006200479e8f5911d23e547c8819f1eb6071c2068391057e0ec411685bb06de21b442d828d055241dc77f84531df23ba42508f9907d211e4269888a89d704440058e9d0c0e3bfc3098ee908a60c6677d8ef90b92002c74e82df050a03c4762826f1c72093457b42ef81e20a12088c00b1d3a04dc0888eff0c820bbc3088fef1e050bbe09b8ec5050a13c4757845b1c3a017c16f810500163a7401982eb8116200c7ac903f053303c471c411180163a7409b828509e23abc22d8e1d00be0b7c77c8111020a0b7c3858b2a82231bd483b4105850a04dc20e801320fe3bc2009c07b1cd9002e09b845b1c3a0444005841d1cda41f4778400b822204dc0058ef10c9639b47a2856b0026396431f8f0308b6387409b828509e23abc02f800b1de2044473681051da63bfa082c2df08b63874224844d1dd23bec01a808f09d9004e088800b1de204dc32582851e8a147c736845b1c3a13c4757805f05be00c40098ee9020a3bfc2268ef91df60234277880711a217242b2410588b6387409b828509e23abc02f82df018e15ac77d40c7806222147da890a802704440058ef1026e39b402a86270892111c0dc8eff1df61e1c78182f50f263b52005c111026e0a142788eaf08b638740058eff0c36031c72c80310632004c08282f505de3c0c14c81b705d611a477483d31ec63f1c059827085d7116c70e803100be0b7c047429988b63874018805f05be015484c8ee8820b0414733831908b638740638e590062002c77f861b080204dc14284f11d5e017c16f81b900aa3ba484d81370c82116c7f7815508b9041618c845b1c3a031c72c8031026e0a142788eaf0c7a017c16f808d10023e54035905080270c6422d8e1d018e3964018800b1dfe186c09b8641050a13c4757863d0222063c02f82df1bbe376c00981b905d60bd41778f03020a399c08384df011a200c4008f3d1f2a11a40358ee91df6114c82441058052008408287290bfa1a041c3829901d90c6622d8e1d018e39640188137050a13c4757863d02223b5447d8275052204dc14284f11d5e18f422d8e1d00be031c72c803105be02344008f95081a147c4748f5b06120c640888144894b186c117446989ee3f22117c4530cdd031e0058eff026e044422d8e1d050a13c4757805f05be014436483190202031c40084eb0119031e0808137050a13c4757863d08b6387402f82df11d23e547ad840d0612147c0a2400b894a002c72c863f1e061e1c0b08efa8017129409b828509e23abc31e83cd08b6387402f82df0062023440188011f2a3b5c206800b05ea08ba005c5bb08b638740188f3d11f204dc14284f11d5e017c16f80db0d8e37646ee81b900aa01347748e390c0a0fa472080c709a6002c23444a5826e0a142788eaf0c7a044422d8e1d00be0b7c76a8319094a3964018808d11f6200413a88e91f2a3d6c20683090a3e13d4010814489eb03b414244eb806a00bc7748e3901663d8a252c63f0a7d08be3c08f0282230a1403b807b1de2116c70e81111dfe10c418c813709e23abc31e8e6700be0b7c77c84f505e63964018808d100223a40e380fb1eb60ec422d8e1d08620b7c02f82f31cb200c404688011f2a3b5c25288031ebe0bd478182d5022613ac11744f588b63874142807b1de2044477f8431001e04dc2788eaf00be0b7c0dc85ff0c4e1894774845f1e0600d4585808d10061cd478b422f88b63874218863d079a017c0c482df050a036c09b86c71bb2377416a82f305ea396478180310c06023440188011fe23d7c3f788e91f2a23dc08981c71dae410427a822f09420a34430857c88d33cf402f8189006a18143f783e91f32) (ReplayFast.packedGroup 6 0x112c2248224915b0ddc1c18271031e354c674824d0b2a161c1ed849d2172265a23bc377070609c413f8d6919d21b1c0ba83d307aa367c6d7803b0c7a01b423b8d53049a184c0f38f91115a20ea23bcd6907aa36bc036863d07a6367c01d85e702ea06dc0f284771b9a087c664842501162004456c8e91f7212d60e390151a0d11de0f28d6907aa36bc036863d07a6367c01d8cab070605b41be84230c0a42bc45188ad07d23e64720840b081a168423b84d30b76222445d84b501b609ec14d893f018a2612857c63d11ee41046dd427f8b2a05cc2c38175032200ac1e983d50bce12748578ce91b3e36bc01d90bd1aa606dc0f28211042633246e6843d00c218bc13f50bd87a6367c1268999217311f46dd50b787a6367c309824d00760f546d7895f0432332421290b293270f546d783d31b3e108c0ff88d51326257c42080a71fe2332485ac061011542be2c3859507a6127485685870b2a0f4c24e824f133242bc66f847b19c542be1e990aea16701840af50ad8bce0f541e990ad04a62664857c48108fe3662856ccdf19c2335c30581b703ca08441098caf19ce00d421e80610e0a42ae3178150a14733ac674860106ee0e0c1388cdb02e60df40ba8cd9053a09f484d824f19ae063c7b1802b19be0f54670806d084623ba84dc17302ea26144c1802aa133093c66b508f82ea05cc7b18cdf008e32bc21e90be91a716b41d088d2a1170bd40da507f818a05ea83ec1cd06be089a0d6c667044a063c01581ad0bf941e634e86a90bf940c625d859b018a05ec1789030a0cb187c30e8512a0ab1e9433fc67f0b2d41460c981910535413e26d85670a293e7e17d8f9ea07b08dc15050318b363a727f6c6a70d3617f27e6c7390e7e17f21b2c5ed0bc21d22131c46308ba19147a2425d84c60d9412e4fc98b6e16e456b4e07883e10dc7034fc3839a0a7a7b7c38d054e3dba7d3c07b0a993e7e31281ba85470d7c0e98222853f0a8c1bd829e9edf08b412f4f2f8d5a125278fc4d311193c5e3738f149d1f0734747829c9e2b0f043e34f1189c6041a781c07903b50ba61c8819906aa0ba2780c621036d19ce15886729dff03840c2428d9de20a3277dc07d03b53be631081b49de320e442f4ee9837e0a2276ac1cd05393b4e11682a904bd3b1634d8f7c9d5f1a4c2d287aa9d3b119c2434e6789a615542964e5983aa3f42728c7f30bbd38e63ae87631c3b1aac6efc69f0bf92e2e0688b8a9bbb08c41e082a09bb3068c17e4c738c8e19a25c5c0cd00552cae2c5849a955f187c82448cb85ce1ffe3ff88ca830b0ecc2de812f0eaa06141908a9590fe20d24b2c64d03b9248e37383c1053a242e03c82a091f7065c30448f989be041a46fc1eb1d49234641788ca912318840dc488b83460bfa437c4db0a89218e0df831e90c3119c25a485b823e0c023c9c07900551c9e3578f3e8d931ac406a82708c9f3d4c25a46278c9e3f7a304c0bb04dd159644589348a07140c2cb450d880614c2276c2bf03c10b6616c826089d70e442d080c508b7043c0be435986ea06f414e42f1916620aa177c625036906ce02881b285d704943a6833c85bf073414d42858c3606d2133cb8b18e6031454a426580be10bc31e808d1f4e103209bc613207d04a60fd903e820b016c0434101807e03e641e80908157012c091400b850a116c70e82df02520414080800b04ca0bac762400b8016396413280f90c26184477490bd1e05002e09b828501f2004c778800b0156099c76a82171d5e18f4082810102520b7c22d8e1d011620047ca840d029a059c73385231df5099e0828265032e040409b82850252002c16f845b1c3a0b6c04688071102099c1e28ec484cf0d141ac83090a7e088a132c137050a03e40098ef108b6387483e80ab00163a7410e8ed508b6387409b828501f2004c77882131d5e18f4080812905be13ac47d880104ea23a47ca8264820304dc14280f900263bc4055800b08b638740168033006a00c401790a31d3a3ba472c8e391daa063c10983d303c602cc83f8eaf1df6143473380771e2103e607c841d05be433a07cc0ab01f21124778880111d20bbc7ca8ef908a63bec20e812900160b7c14282671daa085c757863d1eb6415c08042ef82520b7c142813704ea0a5c75782918c7a071a133c0ab01f2114c17842658c123d6c080c40d0202399a07ccec508b6387416f8129083a3ba401a80f91d3a184c0af82ef1c71057e7db903e81f33ba407c8ef108b6387401a80ab0016107409482df050a084c10e84eb1d5e3b54400863d11d23e5481d81c703921034733827502030c2428f829081f3116c70e80350156107409481370c820a141ea807b089a13ac7a28efb1df2200c400851f1e7a3d64474902f02be3a7407c8e67020238e484781471cb10406055800b04263abc0c7845b1c3a00d409482df050a0134059802b02023964076906704ea17340e340f98156002c10e8ed504263abc0c7845b1c3a00d41e5812905be0a1446f831120623e6409a8e5908fa03e40288fcd1c71057e22d8e1d006a3bec20e84ed1e0602ac00586670cca0b7c14281370c263e0c0cf906707d238e416a8e5909ce02cc3a4804b0bf61c9c797802b0b8a04042a34129826e02ac320828508b6387402c805d00be01847338eaf1de20a5c74981411e8902ae09b845b1c3a3bfc0af8e9d0156))))) (q (q (q (ReplayFast.packedGroup 6 0x14e46d046d38dee1a5e15a8253060f337c305847b1f310546030841d0c660c1c0a88db08c6710740a88ce0860f1bdc12982b510ca05743ba8d9702a3194c18340e7805a16542c685870b2242646aa86f702a20ad44348ff10122021c20e8061131103760d68377070609c4073909901ba1bdc4e08633196e1a5c36989991a791b4e07389c10c661a5c65b8377070609c40d680dd0dee4264016817502a23d345a1880510ce24fc3694b43812200b42ca858d0b0e164420e808700c201746a48d29028224724c4c3071a91054631486530c8e351c6a880610c0210c40a846d381da33ca34bccb703ca42bc10581df0c8e3542319c9c101ce18cc0f290af03fa07fc0ef8647198d18ce3198377070609c40d680e701ba19d484c86f70c1a067441f88790d2e11fc433893f02ea03b4680463393820ddc1c18271035a039c06e90990b0e16342ca859111da00b466b8caf0c1a07f47c8883b11d22d1c3198cd900be1b72319c6750dee335c306802d03fa3e4441f88790d2e3d64479883b205e2d7c6738647042e3d3423d8cdd19ae061c00a801706ee0e04029861919a60bf42fe82db0e4226245a187eb0c661b4c677875d16ad2d7e315865b083a10f4218844519be33846728053219a24747498cd319aa147c184805d20392d1e1bb838304e205d48618ae69383026c0d6493f85020ad213fc481013a2bba06ed0990b2a161c6758d55127e03746658049093a36842408aef03fe079c13f40dd99d600b40fe819d107e240406e49af89022bba06ecceb0b2a161c06e493f99d600b42ca858703ca067441f890101bb126c6de847f0b2a16342c3859102ea2d1c55980c901ba22b60768d0a81cf06b41bb838304e216540b985870b2205d47b1804700a212740738da119d6332c691848104a6297c45681a9169e043c5bc851502ce2d7c1a98d90915b2bbc0f8820b04ff35ac6e7864703bd039e2c3859502ea05cc7b1849d035a011c1bb838304e219d437b80e7115a337c657860b04fe33640ef86290c8e339c105908e84ff07c413f48ad82ea094c4568481168e24fc07690c0927f2d1c2c6837d03be19443e48b830daa2dda456c253197e22b46af81df0ca6191c6cb8d9d00c210c4300820b218a3662456c27d03e22b9a073c6f700a2011c0ba81731ec600b40f281a9115a094c49f8cbf01ce357c4ccc27d0c6e017c15a8faf038d039e0f2817502e63d8c10782131b0a367431589930a76039a4c9c4431b3124fe12984810c161dd45a38a5f169e240c13e88a31f320fac0878d131966084c21e8d1e915b079437b8675008e05d40b98f6319be32bc305827f19b2084c673862b211d09fe0ba827d0c6e017c0e38849102e1b640768cd1095a338a0d6c377070609c42ca817306fa161c0ba81ad115a063c0cb8f6308ee2664015849d07aa09fc49f8253215a33ac66f8ce119b2428c14e86f704fa339c4e0821f0cce32bc21289ae927f0f542c38595093a0e0c1be8ce91baa367c6d78993053a35a413e89b3018a24fa4c9c63500760794108821319923734212806101161bf40998e8884ff0ddc1c18271115a05d40b985870b2a3d8c24e868b216e0ddc1c182710b0e16540ba8173115a3d8c24e818f005626640cb81ad06fa42b414e827e915b06b41bb838304e205cc1be817520f622b484c868b13260a740c8802b07a611ec1e990b799d242e46cf4993a13205cc0ba909b218e09fc6ea8d5304fa00e46b48191005617bc4c981df1b9a079485b427fa13605d4076817302ea43040c8802b07a609fa863d09b02ea33ac861c28101da334284cd0c3213233a2456d07b035a0ddc1c182710b2a05cc1be858702ea12741e9802b03220a7485a90c12136430c4568ce8a18709341298d52a1834304140827b1ad543062ca858d0b0e164467a827d1a1542d60ba80eca0f706b41bb838304e216540b9837d0b0e05d46be8cdb1afe34fc83d8257093a0f4c0158191053a356c84d8287216703b467b41ad86ee0e0c13885950b0e06b46be8cdb1332126c83dcd3f04ae1a2c23f8d769333336c6be8377070609c42ca81730b0e05d40c78f6308ee00ac24e8d7303ca0f54240860b007635d44cc8a0d1f32029c4528cbb101642d24ccc423084a35ec10f8cba932f357c13d8cfc915b33646688cd704f6093c84d447782e605d445641ad88ee0ddc1c182710b2a05cc2c38175035a093c1298cd7031e3d8c015849d19be0f542f38ce1036e11ec6718709083e287c506894d814e199c22f493b82ea03b413a907a915b06dc0c785e7005506b61bb838304e211dc0d685870b2a127423d868b82e605d44cb8999005511ee345847f08f6337a345cce30902366213fc99d133225340708cfd090233420d6c47706ee0e0c138827f0b2a05cc2c3817507a63d8c01585f1133622b424d8997217a256c45d80a712b6107449d85f70be217ec0b98175035a269434584bd19c6330c0028da7018642ca85ec98508ae42be85781e703fa32e2857cd3d03e232da4c2c98503fe07cc69e49859aa2079c6b348ad82ea05cc1e9802b0bd216542c390ae88ef0ddc1c1827104fe16540b9858702ea33a46b484770056063c2f48d53049a079c4ad88ad1b3e266c4c290af89360fea4c2c377070609c42ca8587130a126c4cb49858bee17c42fd817302ea029c0d689a5097a36ea45dcf4f0897) (ReplayFast.packedGroup 6 0x9fc65f860d00a632cc23d8b6d00260684660883f085221e466386991d3214243d38ccc88f718342298447198e33040ff862f20823d740ce43eb84a611fc5598a5f0e1232840b681750c160fac20e8f991142240443380ed0d2e15b45bc43eb96da004c20f8cc0834318340cb8253033a06840f290af03fe0b8c3268cc71fde33320aec02d0b2a161c6578049008e011424e8cdf2132335c1f58ce70c82057423d889f08b202847f7489f99a6337c2c3859119ca1b3e28a84ef16f105766698cd719be0ddc2c383810b2233b4182851b02b919d630b866887d707fc46a884111463f9c6714307835a1b3c1838ce707d6082c016817302ea3d8c66f843d19c63f9c300c89f11490c1e06e86cf060e338432581ad005a05cc0ba8ce30e120fac7b18cdf08f6182c21b8f991142230c2678f4f089a172467243eb8d9e338c3848085035a00b484c8cd70c1a07f44818998860f1b3c06e81ad005a26bc3008ce70c820fac183842b19c50c1e01680610116200c79e8f59060e335c3068998860f00b40b981751ec60c1a1f5cce7035a005400b8377070609c41be81e503e207f41038cd919ae19d40ef861b07d526be0168ce3085626524ccd0991f22335a4cac06102ea03b414b8cd9131307c4482c63d1275180603087050c02082c21890aa8da736746af820b11f91b3e3678253010a06b4369847f08f636e402a8705041600141948903907e219c476c2b504ea42d407b46d38da616542c3849b0d9e021406e81ad005a0ddc1c1827102ea03dc4768db91b4e082c009841d01da0a5c6b188fd80be18c449d48ed84a623b2383c41d0886004c6d646d38b2a161c24d86cf04a606b41bb838304e21b4c38388ed8e1221ae38f8b7e8e0f0184200808502e605d46dc8705041641dc218800516da3d8c22f46d380c211fc23d8db900aa1c14105907700091b3e06e81ad005a1b4c30681fd207e21047f886cf00c2021a367c70703fa183481f883f10f2094c042802d10d6107407b80131b4e36cc384847f0d9d21ae0fe860d207e21047f8883f1202094c0af8ffb000e032423f847b1a02369c22480128e0f07f4306903f107e219c480887904a600b438380c9000e057c20e86170c82094c33486f50d321f7415d47198e32369c2208daa8e3310ac2178db68e0f07f4306802d08fe11ec383841d0892057c0308da68e0f11fc23981fd0c1a40fc4208ff11d3214246db8091020a10bc68080131b4d1b4e06e825306ee0e0c138859502e6161c0ba86d30e0e3d8c24e847b06ee161c79f87188eeb297c2c38591021e2de42b685148e332e043ed8b7c8e0f094c0428377070609c42ca85870e0e126c00280f70e122dfc333801316da10ac6a3470788fe0012369c6d304a602141bb838304e216542c38707215e126c002847f15dd1c1e12981ad06ee0e0c138859502e6161c2c881751ec6014430d849d0e0e1c64845851b0eea07c46af8d131ada1204410c4f716f11dd623d8aee8e33094c6ae8d8503e226ba383c253040e0f1457546f789e203da369c0dd02a218ce0ba84f487d717cc4074151810a03da073c3810b22106c38340dd835a005400b8377070609c42ca858d06fa161c1c0859111da037414e80e703ca05440fe820b040e19d41f58d551b9e18cc6c846758702164466b8ce719ba18ce30d8647083620821f5c5870b2a06b42c6859111da0e0c1be80dd053a039c0f2815103fa082c1038633093a1bdc150802d002a005c1bb827104a619d4369847b0c8e16342c883eb1a8a36146cb861b21a6106c7a190910a8d0fae1298ab314be1bdc0b6860b0eea240c4828811114621ac1f58f990d2e10747a78ca68da73674240871916fd19d633a8d9d0c161dd424084251206228c7cc46758c6a0f3412986750c8e1b4c6a08d850c36182c3ba84810bfa23f44ca87210fd51b4e32383810b223a5c20d86d30c3620862fe8707a1161ca2369c58d080216442a68d451a523564240852716f518ce00a80170702164402a8cd71aa235043238619083617f43948fef212e10746a390830009054607381e507060df406e829d0542161c2c685950b2223b40d68015002e0ddc138838102a218cc65782530da60f6c13f81ff03f6331c65e86470c323a5c20d85fd196a333c3948fef212e114c66085451986149c2538b868da718cc657825319420ddc1c18271035a0df406e82a102a21bdc016859502da161c24e8cbf0c161dd42408903120a297c5598811114621ac1f586978b46036c13a80c9056e2ddc05883ad071e17040c18833104e222427481788c670e0c1be80dd0a7303cc150415d89ee0b8c5a8415181e6332a073c38301ba09d40d6837704e2039c01681510dee05746578049008e337c84c8cd70c160ad47c88f5910c9057637b8253056a21940ae8f590eea067413fc27f00aa012465b427f997e011c6a241518b2a161c6758ccb04a6012424e827f1b41039e1c1837d01ba0a741508275035a00b40a8909901ce18347c8883f10ce1c1c15a415187060df406e829d054206b41bb82710b2a05cc2c381751ec612740ba81731ec609d401681510a721bdc34b882119be109431946978dee05d40b98f630116200c4028f3d10ce1a5a29ccceb1b42094c2408aef035207341078b4f16b60d246c8415182ea05cc7b1800702a2024440188051e7a203443386d319d6)) (q (ReplayFast.packedGroup 6 0x37402b84590012185404e866e81bb00b4004861519b60e0c1bb838100aa0124029826b1a7e32ec68a80dd02ba114c0a48d7705ee356c334866f042e35c417e83f30a121b143568e9887e71e146c043138c2a0c1e389866885ef017c12b8d750c7a10ac7d584a9127633da12bc05f082e246c2ee8d2d0a3e360c07d847b06360bdc09a41499a2a32ec32386450c86356c6ba8d83029234b40aa8d831ab6345469f837706fa0e046b882fd04460cec16d8313161106b60b9837d070205140aa833a82bb012465d802d1af206b40ae86470c8a190c6ad8d751b06148413241ad809232ec30a841d07de11246bb8d7521061fb46bf415d809232ec6bc8d770882024440288c31aee35e400a801706ee16341be85870b922a2c5b980c51846133c3ea86f50dfe1f7c6378d7f18da406c3748f7d0f65039e6bc8d770b92110459440dd8b1a16440f2820103d635c46ad841b1d2e191c8298d831a5a0c2402e822f1af2151c292901d1fb622ac2e98d750892246a004c38306ee09c40d680091afa336c06e8d7300aa012469f8cbb01ce05740f2820503d635ec6ad861908a642320aec377070609c40d680091afa336c06e8d7301ce015469f8257009232ec016819d107e21044808ff102ba35ec6bb847f08860324003808a82bb0154029845319b635f469f82571a2a0ddc1c182710b2a161c1c0849b1aee3a6423f85091b020c141718b4e81cf012465d8d7902ba1074217844501cd09fe41e808682bb012465d80531a2a35e402a8d3f04ae16342c8827f03ca081410081eb02ba35ec6b88d5b08363a5c3238d830a8e34b4829852514c22e3c087835d16a509fe07c819c82bb012465d80551a7e014c2c3859107e2145c576820503d635ec7d68d5a81bb002466d8d7d035a00b42ca85870b220f6c3058481093a037412b8d3f008e014465d8d1502ba35e428a843b1a9613bc4528c631016024404481e500c2017c02e8d751ab634b47a184110282414a0aec047197600b40ae841d087a1094073c0e71af505767cc88a510160224030805f00ba35d46ad83fd1a5903762c3859507b612740048cdb1afa120430581ad005a0ddc1c1827101ba011c0288cbb02ba09fc6b88307169e06a4577820d03ea35ec6ad864707e62db47cc88a5101612d42268d7500c2022225acd1507b6161c2c886cf1af10fce20e8fee860f345452f83db0b0e16443ba810f16da2de421e84250a2a15a46bd891b1ae909fe0ae86251a2a0f6c17a908b169e08743ba8d7b087a2db20aecd1507b6161c2c88d810a36208206ec5870b2a0f6c24e800919b635f424081ad005a0ddc1c1827101ba015c0ac8cbb1a7e12043058d710402067457788410452228c7cc841d084a039e4218d7481bb34fc0228d1501ba0b6c0b18d7081bb0ddc1c0815c80170f6c20e8775122e3e62004c1ad06ee0e0c13885950b0e0374674827f093a367c0048cc9008e4264005809f1b5e36ec23e841f16d9002e06e81ad00123324005809f1cd9002e06e81ad001233240238d5306ee0e0c138827f1b3e33a401680e700160c1c6e684351b750c1e06e81ad001233240238d5306ee0e0c138827f1b3e33a4073802d0bfd039e1c1837d03ca079c0ff8d691b9a191c0ef8451121e0a82005c1371082228c183400981ba0ddc1c18271035a09fc6cf8ce9005a005400b860d1aa601440048dcd041610f400583f301ce37521f9d0b5052e23f46b440e78dfa18ac7988dba801703741bb838304e206b413f8d9f002e00540168ce90c1a354c02880091b9a10f41058d071ff6200c79e8e411b7500266cf860d1aa6002c004841d084a210c6d7400b8c3616541c1837d03ca07c41038d691b1e191c0ef80e70bfa1a0c278880e8013367c3068d530c3634841f988031002201c79e8f5f11d222042348dd70012002c6d784b51ad2084c32381b52116414c16a8d8f0d330c2448a4697a01e19aa25ac1750c7a239c25a400b8c36191434b844d0bba19bc0058213043a35a47e08d8e8d2f34846cf8dc521723f92004c61b0012018402f805d1b5e35a469b8213082e06d46e282d520310fce1f9847b0116371469b8061082e36ba306c1fd026e21047f886971b9a18346d78061084a022a34bc1fd026e21047f8843d1ff6022c37c8d0700be375485a82971ad118360fe85ff826e21044518315060f3e0c6dd427f99d200b402a804900a642646a98cc91a4207f413f830707e6371423d8d370bfe373404880870862017c6d790cd1ad117fe016847b1a6e105c6d78061011610ac6dd447b80ba021a1f9c091088236ea183cce903fa200c40088051eb223a47ca88671f22066c19487c50b9a17fc30882d51b9a363c6eb83f31b8a0c1c6d790970dae085c37a8d69056a017c7dc8275216a341a1f9c3770a120fe43da86c4860f018421785d315da10346ed835f0a3e416a13fc049199201546a981fd005a0fcc1f8827f100620047ac8f951f22066c194861105aa37346eb844908a636bc6e285d30e921c946ed427f883a02420d0c3770702297c5bc8aef021e2d3c1b082fc81bb06b404d80dc82bb2d3c0b182fc81bb06841bb838304e206b406e830704fe05721f5c0ad019109fe662825306ee0e0c13885950b0e126c661847f0b922df20d0c377070609c40d680dd060e0574129802d0b2a161c0b2849b19861c2423f80f707d6) (q (ReplayFast.packedGroup 6 0x2444018ff11e7a3d6447b819f063233640c8870b0cb6337c315862d088e33ac1f985351d091c2e37a820b05aa335c019860706ee161c1f4853d1d12139c39a8ceb0c5218b4676867907e61bfe7be86c48d9f082c33a83d502e605d40c786211ec600ac66f802d00a2334c04888031fe23cf447b84690a7a3a246768ceb0c5a18c433c8cef19b21c947df467582e605d4670860b0c5e01847b18cdf006a18367f98e888c17335c67085ff80c241da2eec06d11dd14960568521895e403222bccaf08ae32fc3c68cc500ae330c3868e411e7a23cc2908e8903ca07cc1048777197232f420d8cce8a4318a4316862f199e330425ac5351e8912060ff832888af1e346628caf00ae00241c1817306ee05d47b1826b196e093430381ff06521be47ac8ccb11e619e422b86f50cb618b431786310f021e3c6678cc11972333465e84798a6a23fa22bc61f07a605cc0ba86bf19861c3c5ba89a508970fbc01543f3841633bc6ac82990df2017c02d8de31ade18cc6874247848e19343248d6e848f378c3288d6a81bb19e47df405780ae03743c68d7a81cf18743b7405781ba35ec6bc80e700ae0fcc65d80471a7e080c12343f3841a059c6b84255914e236202bc0dd1af6039c02b82551976110c6bb4255809235cc21a8d7680af03746bd80e71af2336c02b8049008e01146b98d3f1a2a35dc72088a50fee3c74123c1691ae1015e06e8d7b01ce0d04123802d1af232ec12a808b0f1e015c6b843418c0a181c6b980551a7d015e4018f591e7a00b43bb8d8306820fcc6b9805700a234542348d810e4a0bd43a4405782c2015a1f9c02d00aa014c69f8d15033e0b54171876f1b010d067ac8f3d005a139c1f48d7300aa34fc1f9819e85ef06bc135425582e6018402f805d1aea356c6968537028a0cdc1958d830efa35c2123c0e7005a35e406e8d7b19b6002430f86210c3a35cc6c0824704aa0bdc02b432f80c2017c02e8d751ab6202469642f79af632ec21e8d3f05ee210436d81611ae10bde451847884ab360469f8d7306ee161c1c08591008a345428d830509ee0b8c04e8b0e848f34fc6c08203040a07b46b88cbb1ab638fc19740e781ce35e2117c17302ea17e47e740e781ba35ec6528cdb00120e0c0b9816d06ee05d46bb80e70056063c0c885e90bee09ac69f8d5b0072181c31881ed045e0bdc1a0865b11e623c447b8f5911d23fc47c8819f04aa091c1f98aaf08aa111c65d8d7521423fec08843f38a16142468a82e31b010d062f4841d088610a48248cbb1aea14241a08d81065f1dcc6c142f781ba35ec3858d76845f35dc66d85950b0e35cc24b84351e621bd435f40e79aee03746bd8cdb0b2a161c1e983d51ae6125c6ba843508fa283422f870b1c822284461847d086a03cc26584a919ed037666d80090b2a05cc2c3817501ba039c01583d307aa35cc6ba8d77092e11f420f8a0d045e35e422c8cbb00c20bdc38984811afd0bde66d83d31ae611f450f87e513bd08be6bb85c91439072e33a87b081cf039c6bc83770706063c13585f703220374004861519b616542c6837d0b0e35dc0e58d73092e11f435f87131afe0a743e389b114421b5450a41cb831e34fc01c814903c6114c68a822f0322356c0f282f7014632ea073ccdb031e34fc01c8377070609ac2fb819101ba0524004861501ce07941f9841d0cce1afc7c9844b08ae35d465d8061065e072a1f9c18f06ee0e0c135861519b619a46bb858d06fa1c4c3e385c9128e267c52280c50f9628643568a3e81cf153c0738cbb07e641846ba43f387e6109c6bb43f38a9e039c65d8cdb031e34fc01c80dd065e22741f98d7308f33e0c6bb43f3829240e2197c1911ab601b431e818f1a7e05cc4748f9500d6402c2068d2d1b06147c0a2832f061235c40f48f5a81cf336c0c78d3f007206446ad8377070609ac04281eb00be256c49c80e7018a10744b880f71f2611244828d74829305cc0ba900881bb03746b984790292079400a80170012336c6bb8f9308fa0fcc7f58d7f096a35dc6bc85c90dfe31e225acd7f1aee35e41bb858d06fa161c3e385c918fa1eec3e58d831d8a31ea1f9c3f3082203da23cc3f3197605240f280dd1ae6336c0048d77086e11e42268d7500c212762408feb1afd120625386ff203d11e61f980090292079430a80f70cde10461c1837d02ea190432383fd853a03b21f9c0dd07e605946bc43f39ae6011468a8cdb0b0e16442a784ef0a2a35dc7c9847d0866027c631425789de2cba0a4c1491af203746b98cdb04ae32ec21d8d7708fa0fcc68a86011fc90fce21d802d00a234fc3008f8284af03746b981491af2011468a84ef0b22161c28a8cdb1aee3e4c23e809d165d052606e8d7319b60e0c1be81490c82191c3228d7f1ab60a746ba8257197611646bb8f9308fa107c04e8b2484af01b40ba8425210a42ca0a4c0dd1ae600b40048cdb07060ddc0a4804500a232ec1358d3f04ae35fc6bb843721423e0c6ba88a5082e202c23c8d2c862710742268d75214235da12bc6150b2a161c389867902bb125c35f414981ba35cc01680090c2a336c68a81490e2619e4189841d089a11646ba8d771f2632ec02b806108fa1afc04581af034a200c5868a551e7a043c1f241499a2a03746b9802d0012185466d8d7f0292011c65d8d77086e42846ba844d0cde095c1098d5a8293) (ReplayFast.packedGroup 6 0x362c23e85c918fa1f4c618432b80ae095c421844d0b2a161c7b08497065619b46c48d911b0a362c23e87030b9231e2336c2070122081c40288670cea36f4380866c8ceb1c444028867040e19b61e28a831866031415d432b99c633ac66e8ce50e060f142e48c5484af210c22686751989057665981e5042e32f43e2883f10ce0f1415d413786560c544818137198632bc1958645001218541ea859502e6161c2c88175122e19e4389815d031e3d8c0158497197e014433686bf08fa32cc22681a5198a145412b415d80120cac48b87130cf218542ca838306ee161c135889f02b9245e48181371972330c657832b00ae0e0c0b9837706fa05d414e8ccb04fa1c0c48b8f63089209ac65b824d1689245e6618caf0b2a161c24b8cbf08fa2bfc5dc86671785240e09b8cb9198632bc19580090c2a015c2ca838302e60df42c3859102ea07940f790af197a3d8c1259091092e32fc6598515198a11f42778feb053a332c13e8bbe826f0024195861500ae05cc0ba813703ca07c410390af19b2358c6ae8f63005e092c848890f1abe344c6b2847d1fca22940a6880b1a560174044413780ae0cac004861507aa16541c1817306ee161c0ba813719b2017c48b8939092e203c045880111d21b744818cea9273245c09b8cd900be015c195817302ea3d8c22480130efa33ac48ec08b1f761b7248bc13719b2338c02b817302ea107421b8cdf1ec6004c3be815319d504de1958315026d24560298d1c921f358c21b8d5e82a7017c0a986dc915736f421b8da08cdb002430a838302e60ddc0ba86790e261afc336826b034a063c015413780ae0cac004861507aa16541c1817306ee161c0ba88ab092e04dc481c6790e261afc135818f11fb00ac0d28fea826f00bc1ea817302ea04dc0c7802b00a223f402f808b1006200479e88e90dba36f46d08d2308fa3f948138dc691fb04dc0ba817307aa063c01580510c8a358c6af8d1308fa02444018f3d1fca40946b24137805e23f46b18d5f1a7a04dc47fcf351f0523f6017805f0116200c4008f5911d21b746aa81371b4123b66b18d5f1a7a11f41268b6c91573d84195489f8892004a195c40101f2015c0b9817519ce331c6dc8d67005e07c402f889f1b9e0cac6ce8f631aa203dc383815f0b9a24ea195c05f03e200bc23e84370116200c4008f3d11d23e642e688e7038e0cac682489f80be07c4017817302ea1c0c13e86dd109221344338ff1056a022c12684371aa23d8c6ce489d840e363243cccd91ad635842928cf490430a7485a480f805e00d466f47ed8c26057a3efc1fd040e35023d3c2170cd51b3e32386ce83970ddc2c381ca8efb00cc0178cd68e1b07f409b470b80a23e7a37cc8e911ce34122e9c0611f52174a369c1a50cd51b3e109866a8ceb1e4465e44b59982108c65f40f9896a03e420e8675198610a40098cc08ceb03e425a841d088610c40098da6896b03e40b98175096a3d8c27ac4f5087a264a27accc3086a32fa25ac0f9083a015c25a8caf199632dc66186fd049a07fc1948429087e20fc6608cc510ce0ad413e8cb9123a14d41f944b5888a082c21e8443086236646db8ce31fee36f40028da70dfa0934194883f1082219c7f882b504fa358c866845788f634ca1f9c777199d0b4e6e3853d1b3503e602b845704161e3400480f919ca338c38786750d9e335c30380911fe223dc32d86290c5a12d41f940f980ae115c07c82d30e1a13d2169c5950b0e05d40b980f91ec6125c004862108ae015c37c820b05a619e435f823f01222014433870d11da015a195c27521690b4e2ca858702ea05cc07c8f63092e015c22b86f90f1a1954195870f05a6366c231847d18c90b4e02b878d08ae03e4195870f02ea05cc0c783d5005616542c38f63092e1be410580090f4e368429d862b0cb6180c6d182d3167a1f9c58f42d38c4206a40d286bf0be617ac3a4856d0ad20b4a195c17502e63d8c6db8dbd1b321bf43d340f980ae115c07c805708ae1b4c1958377070609ac105878d0caa353c002870f0e1635543158f311a8a111c3ef470b80ae00143c68d4f08ae1b4c195820b0122200c79e8e411a8a111c009c01301ed1b4e017820b02ea18bc0308fab0532001485086d28df3015c22b820b0f1a00240ba86f50e1600bc3be84f5065618bc03085ff1f56001425386d389523554679893b01da0a5c69e432b841619542ca858d0b0e16446a482990df2017c02d805d1b62358467f8d3109e240ac19582288c1b365c2ff8d4489eb00bc105865502e605d47b1860d1b2e36643178fab214212a46d08cfd09ea1b4a306c02f101e369c31780610c191df622b800900ae1e34385820b02e605d43be8db70fda353c7b18d9b101f180472047ed84160a6437c805f00b6371c6b286331a051df600480570f1a115c38586550efa1c723efc02f02b6053c0b380911a2234a4114880100ba03ec4b6896b15da294c05e87e88fab17cc36147a7841614ec29e8e890c5218b425a8de28efb1bd407c83d5005e082c0b981750cf2192c04888031fe23cf447b87a7031e18847b1877d0bfa1f547208e8908d218b46df87251b811f563bb87811b4a1c946d147a7800a1ddc72083f31a8a14d422382d28efb05cc0ba818f1ec600ac0288d1d1c82346207cc20b01f20ca2385c6f504163394671867507aa1b3c66b86070066)))) (q (q (ReplayFast.packedGroup 6 0x81c453830e826f018401786152142022c6aa88010e263e8c7ca8f93061a0ada057c135005e015c00480f9002602c430a859502e6161c0ba8f63092e04dc05781e5042608746b08d8700be022c4018801100a2034474886707d61b7427440af82ea05cc7b1818f015e2bbc5928a5512e611740158051035e346c586810f0ada2cba057c17502e63d8c6cb8ca7005e05b40f882071ac2361c32381df20a63a5c125825704ea0c246988d1b0dea02ba09bc02f00c2229c09b42439b42090c67e413780c216542c3817502e63d8c24b8135005e015c07c80130162002409b8207011642844018805101a219c1f583e509d3084c0c7817302ea147433c87130c823e8c37881a5034609d401589c906a60aca1f2c00900ae03e400980b10c2a05d407b841101da09d415a86f50cd5090e2788d5e826f01840ba81731ec600bc121813707ca13a42a58ed708163e946af454b894e12a47f5851d8b2a0e0c2c6837d0b0e16440ba829d115913ce2c6837d0e261f1c6f087671bc513a6030817502e63d8c017861502da191c0ef90531d2e095c13a83090dea1c4c255901f094e032c69c8cad015d12ae8418da087cb018482f42578c8e19aa09bc06102ea05cc7b1802f1b0a095c0f88d5d07ca04da251c703094e132a1f2cf3d101a3e641f585cd19f6102c27884a71b21095e0ba81731ec636140c7808b15de29544b9880300563cf402881af07ca345c0878b0c848701840f28213043a35747b8863d127633ea09ac02f00ae002407c8013016218542ca81730b0e05d411f824d0486200c40088051e7a3e544618257061e3d8c24b8fa30946079410e8d8700c204d2251c17502e63d8c23b805109461c0c26584a71b0e365c68d908b08d236ca251cda101963644234908b1bc10c3e2ca858d0b0e16446a48d4100c20adc10b8e97083634a446c8d58856f0184857830e84af090c4008f9511d2200c02b824d047e00bc00480f9002602c430a820704ae0adc85081351aaa1c4c7d18f93061a0c3e69e8f710c7a24ec679430d87a619040b98175032200ac1f78668826b42841e68f3d047e00bc2ca81730b1a161c2c881751ec6125c7d18da11f3217342ea860f1f563784254870b1a16348c49d8d6b042604d215bcf3d049a08fc2ca81730b0e05d46a38f63092e365c7d183cb1f3236c42ea860f0dba36cc6b0870b0426346c09aca55017a04d212bc057040e03e400980b10b2a05cc2c3817500c2017c02e8d611a8e34c47b18213092e2c940a7845c8487015c07c80130162083c030805f00ba35846988e971b0e081c048420f805e0222065cd551b22092c69140b18b2a05cc2c3817519ce331c6dc8dad005e10ac1e680610162032c1268d51031e3d8c24b845f1b3a2a245058a0d017a00ac0288d1f026a04de4018088826b3cf43f7810b07c9032e6738cc71b7236b40588061085600bc2ca81730b0e05d40658d51031e3d8c24b845f1b3a2a245b68a0d005601440d78d1f17da043c0448fb507c9032e0588061085600bc0ba81fd2142022c0af8dcf1006173440683eb1a0a24ec07682971acd02c6030842b005e05cc0ba847d1b3a3d8c6a881fd049a022c0af88050b9a219c7d584a9097a152c682401381f2015c09b8257198e36e40098dcf0e0602c4673817502e63d8c6a8824d03fa0f540c8802b00a6347c6dc802d019611046e190cd1a6a11ec4018f590f8a04c60b38d8c8197339c0ba81731ec6354412681fd07aa064401580531a3e00b40658d350122200c7ac87c5029a3632065c653019611ec18488051e9a219c28e40b180ae03e412b8db90026373c3818cc71952339c0ba817307aa04dc0c8802b005a194c0b68d9d086e11f433a8d5100a2347c0588251048604c469a805d019602241848803100a417479e88c3041e0f942658d8d09e613a425584a3061e0c34729413182ea05cc1ea8191005600b46738db90cea35440288d1f08fa10dc32990d31b1a081c04888031e7a3f944118dc28197017407d8089100240bc85840b180ae03e409b825719ce331c6dc80131b9e1c0c6ce843708fa05d40b983d5032200ac01686751aa202c40288d1f0b2a161c24b8ca902da2db42318775169e06a4843905d1e8609d41848537015e34d2058c17502e60f540c8802b00a2347c654802d02da08fc0d2908720ba09d418480af1a6a434c6c68207091e21a415a40af80ba03ec04488031002201479e880d205e219c7cc83e50192032c09a8131056e17442ea84f309d2043c05880af02ee16f41d687f11ca5004e02b80f904ae331c6dc8ce702ea05cc1ea8137032200ac0168653001216542c38013092e367433a8d510dee19e4310819106ee161c10781a50d8636347be877b1ba519d621b88ff0e19004e004867901f2095c0ba817307aa04dc0c8802b0ca60e0c1bb85870c3e3d8c7df826b00261b0c7be83d5070216446e9872909160fe422387791b85004e1f7801284af04dc004838306ee185412b86790e263fac109826b0d7e1b5c7c9466d842e3faa12bc0090c2a04dc2c685911ec2095c10b88092122106c2a382631235095e18a825686570cac6cd84371b6d0cae21d84411b31095e7b0813700ae210c226825706561bd4333908704ea19b46718cdd19ca081c1e285c9163919b61be858d0f8e16542c384970cda081c048880510ce4082336cd891b0a) (ReplayFast.packedGroup 6 0xac6cc8d1d1b7e146c27b89b904f604d60798d008193338c00380570192002207cc17302ea256c4af802a819318f4036817501da340413d80ad1f723ec44238849095e3d644338dbd0cf202c43788641029236e40238329000902c637a82b5057208fc12683c5000a3624023821b08ed014e1c1837d01e60a6a003c38306fa05d406480070269004e07680f6800f001c66180131b4e01840ae805719c603e4058838302e60ddc0ba8191026e066c1358005049a095c10b8d8904ce014c01583d31b3210943f6405380c2095402984251b31099e6c48d1d04fe1f1212bc005049a369c09b8647032205cc2c6859102ea257c01582571d2e106c2a68d331b82149c57a4257800a09346d3806106ee0e046c48255083a3fbc6df82ff05ba2ba212ac24d0116057c40186131eb236643e289148337015c07c80130162001c6618da702ba04dc3238061001218540b981751ec6084c6cc81df084a09d40458801100a3e54433819b0d2e36220cdce97083634cc46c8dc0826f01840b9817503ca07f410380051b123d8c74b841b1b3234cc6e0842504a903260038cc30012015c07c80130162185438980c903ca07c412b8d6281930324004867900ae03e400980b10e26190437880071986369c030815d07060df409b829b120a358a09bc0090cf2015c07c801301621c4c32086f1052e03da064c013000e369c661805701f202c4004838302e60ddc0ba841d084a02bc6cc8f6304d5021e0f8863d1f55001e064815d000e015c07c80130162002409b84b9010e072c23e8ce1033606820e5cd9700c2129c2548da119fa19e438986410de20a5c4c48d5e810f001c064815d026e12f425c805708e603e400980b1001216541c1817306ee16342c3859102ea3d8c1358fa30342072c6a48db103fa0934043848f10d1072e2ca858d0b0e16440ba8061094e12a46aa8d0b03fa0934076808b04ea206a0d0c1a119c105760b981750efa3d8c40741378192004c09b8ce10856015c0ae863519d6265407b415d80c2420209bc0c9000e11cc02b80f9002602c4004847d026e365c215815d1f4612aa0aec05701f2004c058800708fa04dc0ae80c91b2e10ac00481cb0e2612aa0e5c377070609ac0c7800900ae03e400980b10c2a05cc0ba8a2b01ee00ac20886d282bb1c4402b4137819200bc02b800708e603e400980b100120e0c0b9837702ea3d8c1358fa3026e099c38184c51aaa36c40fe80611f5617340af413788e63e8c0ba81731ec618542ca858d0b0e164409b8d491b6207f4126808715e2057443286670e323d641fc903f0a120f9209bc4731f460df42c687c702ea05cc7b1842b02ba09340628d55026e2a5c3dd81e5215e1f7c20d8d5882bb05d40b98f6307a6266c5b7802b0cce114c1f88af1170a07f45c4855f1a9d0326003847300ae03e400980b100120e0c0b983770b1a0df40ba8caf198211f465f83d31ec609ac65b8fa3007209346658703094e266c01580f70f8e014c0768b8d19660a743dd80c902ba333c0fd841b1979001e004805701f2004c058859502e6161c0ba8007195e072c65b8f63092e32fc1868fa30e26063c0b981750e22287c47e430d9982107c01d817519961c0c25386350a4a128c65888c1117e03b479e890704ea3a1c7cc41cb80ae001c6578013198203e4058800907060ddc2c68591032e093413581cb03ca07ec8578cbd1d2e106c65a854d199e149c7f58b87094e332a0e5c3770706065c1358007195e015c126800901f2004c05886150b2a05cc0ba80c91966072c38986411f463e4c18683d300a619a40158f8512b6048c15bc3610445072e660817302ea332c2538b77133626744678f9281930ddc1c1819704d632bc02b824d0072004c66080f901620df40ba81090192332c38184a715e2057409ac3fd01ed03261bb8383032e09ac6578057049a002407c8013016218540b981750e2619047d18f9307a619a41f7844b005502be30a80c8800f002402b80f9002602c430a8595070605cc1bb858d0b0e16440ba80af083a10ac21b8ce11b2e3d8c1358d4903fa093400380871b62032633c87130c82072c35e408782ea1c0c49f82b5202a33fa003c02f10ca21a44068ff10192001c04340af80ae002407c8013016218540b98175015e3384030813503ca07c40fe8cd919ae3d8c12b880f19be1bd43898f770343129c675413580c2015c0b98175026a335c7b1880f19be022c40188051e7a230c7cc84a30b9a33ac7d5819b89522654668413580c2002430a805707060ddc0cb803304d6022c4018801100a3cf47ca88c3214a337c2518ceb0e263e8c1868cd91ee218f449d8cd0815f015c07c8013016200242ca838306ee161c01780af032e07f433a826b026a125c6cb8fa32142368209ac13500ae02bc0fe83770706065c13582b70026066c52f868b16da03dc02983f116f206841878d1a83370f4c1bb8383032e09ac02b80f9002602c40b98175033600ac4c8866708971c444d243e58c2236ca0cdc3770706065c135805703fa00bc009805307de0fdc52e8b7101ee0c3c68d810f012220f40cd430f83fa00bc0ba80612142057c04585cd10063d640cd80ed1276043c6898d23039a40aa15bc17302ea256c577895f15da112c7c940af805e015c07c8013016200242ca838306ee16342c38591015e09ac6a48061026e)) (q (ReplayFast.packedGroup 6 0xec12686131f22107c79a8f98819316542c685870b221c3c12180c91c823cc4452862f0fee12046a440c99b2e351431784810c0e3e72005c007009206441f2800b03de0324121c429086a365a064c1ef0016012409a864d03be09d40b486c7000e06441f281bd0192365c121862f00ce02b42549058819305d40b980490322032401581690b2a161c00383e5092e11f40528a0c819307bc02b800b0e1e0024024800703220f9409a8feb09e205a41c18377008e09ac064847d1c82228445288c30fee132c2408cf30952351a0f7c049000e064409a864d02e605d41ea84110055032602380c907fa027c576400b801201242ca8587000e06441f28497026a3fac278805702d20e0c0b9837702ea367423e803b03de0f540158047008a09ac6a88d1f049a184c005816516da10cc6e141ef9a0a0f946ce817302ea36b420f84a9142e0c346304169826a00240f781691fd6339a0b4c057009204d40f784f119a2001c0c883e519be05cc0ba843502d2011c01583d519c212a40528a1082d306441f28cdf086a1c3c668817302ea335c0ff816900560f5467084a912ed05a666b81ff03220f9466f804519a6095420d8cef0c5a3db4277816919c909560228cd319ae0ddc1c08cdd05fa0b6c04f8b0a83df001c024819107ca337c02b81e5043208541088ce719ba335c04e80410c0a10d40b9817500560f54670862f208223cc79e8f5907d2067c78e84e705aa048c66941358b2a001c024858703220f9424b8255026a0ddc1c1821104d6002404e830e826b095400380490322015c0b9817504ce07bc6718dbd1b721bf409a83d5210e00ac13a8047000a07fc240906d107d04d612a81ef1b7236f4003804903220f946cc8ce300ae369c2118525026907be003804907060df41fc8047029207ba1fcc057000e012412a82670b2a161c0c883e5092e00241c1837704d60c3c1fc86530823027c7a743f98b2a161c24b83f916ee2bc41fe847d19ae07fc67343fd9b3a07fc6a243f983420fbc23e809f16da107c21a8dac87df365c2538da0861f05cc0ba802b0bce17d438e86be84cf08fc187826702b90c3e023847684cf06441f280c904ce10d4673824d1aa1099e0c883e5019205cc2c6859102ea099c02983d50ca600ac0168045061e09346a88e711aaa18ac79882091a82202420d8f451e9e113c2a3430f99ae339c6758cd30c2607fc387862b1eda14f427788f319ca3d64227819f021e294a133c3e5019205cc0ba840104ce335c67381a103fe25dc593830d813e00aa133c24d08fa35446aa8fa109450956003804907060df410c864703df14e40ef415d99c6093400240c984aa337a024c15d0091014e2ca858d0b0e1644670824d1a9101260f783770706099c1358053000e015c004837d05360c3406490c104fe26141878039049a0ca4240883f1082240445180491c82265a024c61f009203e405383fb08e60fac67f8049029239ea194cd0504f6359a187cd3d04f633ca13fc6792021032602b830d06fa0e0c14d81ef06ee099c1358007019217c44c1893d049a03146a389b11cf63e4a064c05300ae0c341be8383053607bc1bb826704d6001c2ca81730b0e05d41f28497061e032420e802b04fe2614194824d1a8a10d46a84329813a2b9a13fc5950b1a161c2c8827f10860ca21f2c17302ea0f4c024802a861f014c02b830d06fa0e0c14d81ef06ee099c13580070b2a05cc2c685870b2205d424b80c900560c3c4c283e508a20ca61948d6087cb26142ca858d0b0e164442188ed0653079c6a4430f813e027457e430d86fa0e0c14d81ef04ce014c003805719c233646688cd703ce09ec1ea817302ea09fc0a4802b1e9e029c4b0427f8b2a161c0248497013e02745808afd09722bfa0f7c26700a6001c02b838302e60df40ba81ef02ba0a6c13f8cd919a2335c0f384a904f62c044da82dd813a00aa13fc37d0706057414d859503de0ddc133826b00a6001c02b80090b0e09fc186849705ba11f41878329049a027c5b643299a7a38ec679863d095202b413d9058861f05cc0ba802b0d160c3c50a430d86fa0e0c14d827f02e605d40248149005617dc18690c1206a261419480a713220c3c507432992b625d4187c24d095233ca186c9ad014e42f44b0427f82e605d420f82dd0092052401585f704fe40d48608983136a093458942dd9a8a33f46af824d095209ec5a4427f86ee0e0420e8429084e2abc6a88dc30a12142c1268dd11a3e0c14171898684af0e0c1be882083df05740f74255849a35120f7c5f506ee0e0c133826b0012179c2ca858707a6125c35f86f500a6015c1be829b03de09548608fa3130a095c6b38d5f0c5e10a4798426780a6001c02b80090b2a0e0c0b9837d0b0e05d40c78f63008e125c0a4802b0192057414d81ef04aa430480d86f50e26095c6b38cf51abe10a42548067203d095e31e827b19fa107c68281f31e6109564d989b708fa12a467e41ef99b233440cdc4a904f626da0aec0f3000d03261ea800700ae33846cb847d01e60f546b0838306fa0a6c67f827b1365014e003817302ea014c6d383d5019204de0c78047005503266b18ce3000e015c1c1837706fa09ac002824d03ce03cc14d8d0104f62b9c04e909a80a7358c003805702e6161c2c8817500a603240f981e703de36e40028d89031e3d8c023824b1ef6) (q (ReplayFast.packedGroup 6 0x341c2ca85870176126c0b981750caa39046cf8f631d220c9c03d844f8ada118214cc1ef199200bc2408cab02da354c2278dcd0886081430384a31ad2017c862808b05321412251c4811a0e02ec03c8008889f120468380bb089e12866b48079000d113e6a984a11b3e11440f78cc903d6113a228c1ef199202ec228444f83de332402f8619005e120468385950b0e02ec24d808b100223a47ca84a3089e0fea251c44908a636bc6e2863d1eb6415c20681c7061234dc28f850e894307bc664802f0cea35f20f7c4811a0e02ec0f7413782e605d409b44818176120466484a1095236bc03a8008894312846b480db0b2a161c05d849b07060ddc1be82711afa0a6c13d8a69177a03145a444a18902332405d80730011120606d80bb02a111de74b86470b1a1644040841b1e9e3d14226854688a316542c3849b0856110c21b8daf1b9a367c30c9089089f003c004444b8856110c2208daf1b9a105c6e24411850e18dc256892c81c7062440988e9038e071407185d9024e1fa21fec1eb088618c481943f981d6001a187c5c3030507be0378008834301ec85a417788561c1a04ec1ef000e01bc022807b013a059c38c409d83de0e0c1be8177000e01e414e807b00de011403b8059001e036c04e830f0666059c048880111d20f940d08b390fae2cd21f2cd771b7a0f0e36e8d6283430684017839d05c242840a98d60873b36c469c8d6b0076371a199c58d06fa1f1a187c58d06fa2bec5538b19076e15cc2e08839126a0c3c3e38b22861f1b546d88d391ad6236c3de409d8b1a0e0c1be829d0dea067415d87c7013a0c3416e830f0fa230f2187c2ab0fae35dc6ba8e751ab50b7616e8c42861b0b840f88d63094e3582170cd77094e35d216ec2ab0fce35dc6ba8d5b094e39d204ec34505ba2f345368bb7157a17041c783ad03061f747858bd9112a1abc04e83c685bb1f4c3e88bb085b704bc3ab8d3a857735fc0f88d6a84f335ec2188d7484cf2c9c57e80e115510996682842919fd09561048251895a12a46d842158102421a104c5950b1a161c2c88d011a16129c67f41ef82c603da0bbc177000e024c07b4177800e1c4c037807b00f201140ce816708c21c640bb8b16833b06746ad820b1acd06760f881f91af505de3898345000e024c0b3804501ee01ec07584610e32294c5548afd16522c9c1c783ad0ae61f847858b2d112a1abc1e382a715d905762218da68163182c673409f80f203da02bc2071ab901266b48d371b5e363c6dd863d08563ef2022c007001e0e0c1bb8cbb009232c403d807900ee330465c8cb500ae0114138809d013e057410e8cbd1fea02c4424415d800e003c65d8049196201e402b837707060114138809d199232bc65b819d107e02c643380b1195e332412985950b0e330c24d870908fe2dfa058ccaf1992094c2ca83770b0e1bd415d8cc309363cfc23f87dd1701027e003800f19760124658807900ae0ddc1c1804504e202746648caf04a601ec6608cb900ee32d42c68591154641cc65b819d107623a47fa8f5b197a04bc57a81670a8902760f29073215d011665d8045013a1c04665409d80ae001c024809f1961011602b8007009232c403d8cc100f232e431e8077195e32ec02c800f013a05741268045196e087465e80b102d332e465d8ccb02c309f4199409d8c2a32e46608cbb001e0e0c2c6837d03ca42bc0db8feb19960a7413e809d0c8639fc335841d0d5e330c3e384a7179a39d43e68bca82bb015c0038049196201e465c8cbb00b204d4665809f8c82027a058c05701f21074058413584fa1a5436e40f98c2a032632083068163330c02b8007009232c403b8cb500f232e403d8cc11976236c4278ccf1996190c04fc7130cf203ac3784057800e0124658807b198201e465c863d03120f3403b8cb5194232bc65d801d003e05b466381f300ae09e413e82771996330c387842911b63cc46678cbf0c92027c34286790c3e23742fe8ccd0e42180c82088f311e223d43ac88e91f2a3fd47ad806b1dae32f418b8cc50942058433b8cb3111e09440bb82e107861ea41ce409f998e330c65d870f195e16541c183770b0e09c4664849b04a611fc4354057996201e465c8cbb198e07cc03d8cc10c7a01dc02c801d038e211c42488e91e7a219c4788057199203ac04e809f198607cc31e9041109e39043018ccb197e333433c864911b9027e66084291985027665a8cb9198216341be83810b22333c1a1854d0a4e0c6c5d2400d801a044a02bc2530e0a0ad2022c23f0089012606d80f6808f23842e54045849a3c0465b403b8a460992005c03102b2334a003c0070012012409a800b007636e410c8fea8077001c024819107ca002c6cc805702e605d401d8045008e00ac1ea8da7084602741048d8908363dec6e087731b7d0276052896e808b002c6718057009204d401d864d03be09d4003819107ca366400486790b2a161c24b838306ee1644135815d000a07fc24080f915de20fc022809f10ce2bb405883dd0d7e2bcc30e851a8077001c024819107ca002c6cc860519c6002409a86790b2a161c24b8057070605cc1bb817503ca08541088d8904d600140948f5911e6027401583d50bce369c35f84230c5e1bd4744400b800e01240c883e500ae05cc0ba81690016079410c821100760f5416e403b819236746a88dad08fa) (ReplayFast.packedGroup 6 0x11402b82bb013a11d41868701191507d622881e50622001c00790730c2a06e400f818f0702164416e84a30949015e0fa80571ab507d60f881f51ae112961c0859108a207941888007001e41cc30a801f0572063c335869f0bfa1ca431f816a85bb11440f28311000e003c83986150372007c15c8045070616341be8381094a0cf4255866b1fd619bc37a829d0f8e0aec20e844d0f760c3416e8bcc89570e0c1be807903ba3fac15044a5831e18541c0859109470bd439484a19bbe19aa188c04d0621114630a82b903ca16341be859108a2128465d8cb703f632f474b8cb51fd6332c24087c71986333c3dd84a5212233042a684a2894b333c3bc8cc489430ae422881e5094234fc3ef8e970c2a16341be8feb090235543e38d590f76129484887791a9d12966ac80051aaa34a42ca858d0b0e16442a68d490947149c2538c828943079410081fd1ae23fac23b848187060df46a6890b083511de1be858d1fd61f1c6c184770ee2360223bcd831d2e191c30a87a71fde1c4c6bf87bb08ea11343bc8d7888eb35fc6c18d2d0b1a16446ba854d05c2149c6414451a15e356c69f81eb1975112e28887871aad0f9e326901a8623188413481b6812f025c0e242b981ea024c00342999cd62ae2128c00f0086001a120c3770b0e1b0435f861d0f6108460b981750bea17dc01541c581ea001a0cac58d024a16442a6837d07060a6c6bb8cf71aea356c6bf8d8304a20a1c09bc527178d041632486f0801300246dd40e381c62002041c1f104f60c440828fbb03890126212840a8013012400480f519d101266648d7d032a0124683805b0106354c019800919d204dc027841d0856110c2208daf1b9a371430c84752092348428482931bad06560ba800919d204dc027838301060ddc13680d908e6354c6be81fd0092341c02d803307a632ac0b6837d0116200c40088051eb223a443388c3032a36bc38884cf03de35a414d8e9b1f7209ec6e685cd038a0ae415a8449033e0afc1c683a90482299c0f0859f104a05ea0f7c17302ea0644040802a832b020c6a980331afa07f40248d0700b6022c40288c302ea00246748137009e0e0c1bb826d01b211cc2549028826f012468380831aa60024674859507060ddc2c381751b3e125402081371b5e12a420f826d1afa03640ca800f199207bc0fe80871b1e3eac6b4862f0c7237346ed8217083507be0248d071b3e04dc6d7841f00ce020c6a986130b0e165424a800919d205d410081010256348411f819b8096036209bc0831aa6367c30980410b0e165424a80491a0e0024674837702ea0654664843700b604dc045812b100608fc79e8f5901b20fa40cf804b09ce0b5469084691bae3cfc362419587060ddc0ba804304da036209bc1e50106354c0f58205040235a46e684771b1d04ae30980411f6e3e42041c00919d205cc0ba818f009a04ac6b4813701063d8c0158d9f07aa36bc036863d1afa06540778cc9006a07c449d4195801233a40ba804d02e6020c6be818f00560f546d7812b1ad20e0c1be8d070536066a041c0831a6e07bc6be4083832a36bc09b812b1ad204940248d07010635f20f7c1951b5e04dc0958d6900ee01c46838cc903e2389a041c38306fa036c254827b01060a6c04b8bba832b016409b812b1ad20024674804d0b2a161c0ba807500f601fc6648d071a6e06546cf8495006a036411f8d7d04f607c47b9808b1b9a2004402861b0c8a23a443381c5056a0c4437a8d8f043a19aa0cac07f1a6e01ec68380751992016409b812b1ad20e0c1be81951afa0a6c13d81f1154a2bf42098b03025e0f9a0cacd071a6e04dc0958d69001233a402681e5032a37343188fbd1b1e35f413d86230e1e212442688671fe20ad4045823f00623d041798d20832b34dc6838d6907060df41c08449043a35f414d8d8f067209ec1888ba0826f04ac6b4813700b20654664842b088610dc220844b1b5e37346cf8dc51a6e01ec0f18d071a4200c40f781e5043a11ec48c8d8e83df186c8484195826e10740048ce9009a01d46d78429083e37346cf821f20e603547d94137801233a4026818f02e605d47b181ef005504ae0b98175025606546648073026e3d8c0f7c3d51b3e107c6d74195825605cc0ba842b086e36bc6cf80811ec504ae0048ce9009a04ac02c807900e6020403e8d07199236bc69b84a9032a08446be81ef0c362604323829908a200c406a8d21023e0c9a228c089100212947ca8dc50a46102214ccd7d1a0e33246d784a91b3e0a646c78207078a2c6214cc03504960bd46908dd720be11a20f7ccc91b9a082c0f74211809a16542c3817501b2411424a41ef9b5e37343178cc909522c9c7d584610062056c690419583ca084c6e6862f1f8904ae0048ce9009a063c0b981751ec600ac1ea8daf0092341c2548a1102560844109845e825705d40b9818f001233a4026802b07aa36bc68384a91ec635f44bb80f51992081c6c7841b032a04ac74b845e82570f546d7858d0b22153469b85271445012600480f119d1002605d84811a0e114425081ef199200240f88d7c80130a640f78cc90902341c05d84a31b9a0024017805f011620047ca88e9100606f40c485950b0e02ec24d807b00ee36bc69b8049079a18f47ad840d043a04bc0958aab149602fc3f744a383de3324017805f0116200c79e82990902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec02483ef07f3200c04843ef809200247ac83ef1a3218346a286f50c0e067c35f82e30c3a368a1f7cf591e7a0124004860507d2139c0c38d1b1a8e11a40cf8db305aa187404887490d7e3fc439286f511ee36d43168e88830f18141e5804902da0184317808b1f5620047f88f9511ee10341fc879b0f3a328c0c387ea82a3012400481751aea0184317806b0116200c7f88f3d1eb223dc0a8815d01b20d0432d86f50481057623984931aee3e2c6b941518092002411f826911aa34fa035c17502a100ee46a8f9708150006005804900760644035800102ba36c431586fd07de14ec29e43ef809200240b981751b2e0f4c027802b01c60164819415d81760124004816d02ea01843178fab0116200c4008ff11e7a3d647ca88f7081a0fbc656845107f236840ae849311aa11d611f80d887f316ec317860520820fe47cc4451995a16ec31780bb009205b4027804d1b42355430290a520820fe6233909287df012400486fd094e14f42ff832f009e0134306432f839205d40fac0d904d200120e4c4931b3100060c88049001205cc0ba8001005a000c01a80330062057437e80e30a4204dc03c802b07a6183468c82691f3e368c3018df31b31038e2ca858d0b0e16440ba8d4901c6365a0aec1751b42038c6aa413782ea33f40718cf280d700ec0058049001205d46ba8d7f0c5e01ac09b8151805a0542035cd75032201e4082817302ea00b401a802b07a635ca01dc00b009200240ba803b00be18c40358d751afe235c67b80b105c23eac0a8c035006635cc69f80e3892609a406c40b180be003c016893a80d700ec005806b1b6201242ca858d0b0e16446de8e2701e2342a035c63100be0124004817504fa1bf436e88ef026a212442685cf0c0a08fc40b8ff10db2022c01680d909260fbc6cc403b8016021402480091ab635846b580610dfa17fc69e8621062209a4026822703760bd46b68d630c0637ca005c049000e038c0a880790016057401d8cd91ac235ac8508d6280770124003815100f2002c071815d00d601dc02c86310162203c017803119b6338466a803b19d6334c2ee8fbd0c0633742468cec816318c400380590092022c40088e9205a02c413e8d75020b0b847d540b1800e016402486310116200447481c906123e541be80770b1a36c469c88db081a378c28f87c70ed501ae00380591af6339c6b38dcf005e2472005c00b001219e4003815100ee01e4071804901620fe40358dad1ace34d446d81051ba501ae071815101620124035848f109901ae02480e302a2002c05883f9001219e4003807700f2406c082806b1ac234c47f08db480d7001c0a8807700f20164024803b00d600bc04588011f2a05dc3878d631a66236c6e041779a5a23646c140b182ee36e42188da68017002433c800702a201dc03c80e300b207d405880eb001502c637a800702a201e4071801d003e0214024800920f217f430f86210d56117c0ae82250162294c57680c5164907d637a80490c9201ac6d68ce11ac234c46d38db5005e110c7f18fe080d7012401d802f00d607d46b38d3511b6374a035c629086217fc04588011fe23e5447b865b1d12180c0358d2b1a66244469d406b8c5223640358d591ade372c6d28de51f7a14246ca82f506c900ee6738cd519b233bc21888da8017001c0a8807700f2038c02c8049065e00ec0178ce719aa3364218862f1f7a002c66e403b8092001c02c80e302a201e403b832f08a207d46b38d35007618f47de81318262370a228c5ed00121bd433c800700b201242c6837d086218bc0458ff111ee1bcc32d87b30c061c943c7878d1b26059c6e4432f9b5a33846b08d311b4e00bc221808b100223a47f08db50f021c946d9430d86ee161c15dcf7d0b1a0df43d942798f023432107c6051f3108360e786f084173df435d42079f9637420aec15d086207d62158db882bb05746d6419d99e61dfc6aa413784f235d467b8d7b1afe18ac072c4af1f55038e00380850111027e31b86dd038e0a1c67b409d9ace35ac29e8d5e811301ec07b40579a0234cc6718d6300ae00bc056827b01c5015e0458ffb0015012600481e500ae02240ce80e50622001c04081e500ae02240728311000e02740ce807900fa0e0c2c6837d0b22027c1058dad1a6a34140fa804909020a846e7854d1ba60a0409b41f59b5a12a46dc409f80ae02240ce81e501ca0c4400380791aea33dc04f84a91aed03960728d7b040a34fa072c20b03fa3542044c057057207940228cbb198e0c440ff8cb6809319e402b81e5070216440ce864d013a295c04f820b03fa36b46828d351aa20f3403086210622001c673801f001e00bc0568fbf037206dc17982f5047e347c39480fb1a9a09d407288151fd220343f788a9100a0fac2ed8049011211cc6ce841d1d21027e02b809d03ca09e46ba8d7b065e08143178d3f08160c444578cdb1016083a04ec09d041a082c6b8409d913a35ea02bc1e508a20c4400382b9008a027404f8056813b07d40f2861508a20c4404e904683eb0c3422881e50622001c00790730c2a06e400f82b9008a063c1c0859103ea360c10381f11b2a35bc17a86470e520aea186c2b903ca11441888045000e01f40a6805685bb21e46ad42bb8c2a12820fac45105720794188804503ea191c32082bb0c8a1eec1be858d0f920ae40f284510622) (ReplayFast.packedGroup 6 0xfe309803e8263164400780090b1a04c2088c001001602740738645022104c610b8e970cda12042a38f428223003c003804d009634440278d190c26347401680010092002404888031e7a3d648528f9108e608fc7d1800f000e012c691870307060df407882a119e2077c14084ad0cce2f22073c00f108502c60079026813b002c000800f000e0134025804f005a01246af8d131a7a184c04888031e7a419c8138d648017003c18a8001810a00240058001083a243427a80010016002420e890d1b3a10dc6dc4001801601240008d7b013a367401a81111ace04c46d680e70c7a017c04580b10df22002073c0010222359c02f800b1af602746ce8035010a012400480e7011635444018621062209a40dd8f3d044e0bcc17a8d1f08d23742098c0010222359c02f800b1af602746ce8035009200240ba8131001e01ec0738d0501163544401880104d23cf447480d91f7211cc7d2413187aa0004005817302ea04c46a8818f009a00aa098c00b022200046b38d7b0092017c04e8d9d006a022c4018f3d0c26039c0258d1f20ce040409841118002002c6bd809d1b3a012408883d503de012c0268d1f1aa2184c08081511b1a017469a81550122370c4018f3d1a950546000800b1af602746ce811107aa07bc0268d510c26012c68f80350092022c08088031b1a3cf483381671b85044604e8d9d006a012400481751b5a01840888d5104d2013406c8473011636e44018f3d1f3203c42e68d05026712a47d5411180c202746ce80e70096347c3098061006a0124004808b0202200c4008d8d1e7a3d647ca83e908d2419c0cf84e71ba2370c16a861d0e921c946e988d902aa34d2073c09d1b3a184c01a804902ea031e045812b100608fc79e90bb01b10276024800902e605d41e9861f009e124c48683ff01b208fc1348d51006602746b3819103de00ac6d6805900f201f40458d051a6a200c4008f591f2a3e443bf88d90c22373c6e98247040d0276019808500be022c40188011eb223a47c885cd0c22239c0e38dd11a0a09d428481a108c10006005800902ea0274000802d006a00cc0c34001813a000400580c701ce04441ea81ef009e3662073c04900b2020407340c7813a000402480c702660164073c07b1aee039c6b14133818e0274088cd6300be35dc02486311276039e6808fe30c45031e005800107aa07bc025809d1a3a012400083d503de002c026853b03220f6c04e8009018e200c79e8f59041e11a407386791aee00146df88d50c3a08fc35f86f50221031e29d80810116031c31980e79b7a14f46bb40c780b6340204ec001001601240998151001e013c025804d013a031c38780e70c660574302853b0a7a3a246aa8d230c5a04046f18d910c0214f4234889b1bc211e4169415d9a8a181c6d0862b217d039e387804f009a012c1ea80490012039c6a28d1919fa181c02d808b10063fc47ac88f7033e196c171862d0c56368c6d2816d1b41039e027804d0096005402486010e1e01241fc80490a763d6430283e909ce01240048e890c5a04446888d27033e0b5439a80e71a4904460248e890c5a14f47ac860507d2139c32983d5001211a444d81f5033e0b540ae804900120ddc2c38dc905a604446e541f59aaa35646ab816d8cf21c9430e8fbe82bb3d6427386050ca60f54024800906ee161c0cf810105aa059c6c88d931b2a044633c86fe818f002c0a8804f009a012c0248d3f1ae60d0468a81011ae203c467b805b018e059c6bc409d809202440058151009a012c02780150266000405d80491fe223dc0ae809d00be044204ecff111ee200c79e83d5009200246ad8d5f013a344c38786790c9611a47448d6d0c5a18746b787250bf90446303804910063d640cf88d507223fc447b880111d205b418c83fd205a329437d822d050604420aecd451a7e34f4302870f0c62196a0a8c13300020f540058049001205cc0ba81ef02a211cc24981f5065e022c40188011e7a23a40ae8f8b1a8a357c0c78623005601ec09b432f82e605d402c805f0056063c69e41f5801604cc0a8800107aa07bc02481f50012124c239804910063fc479e88f702ba3e2c18c8d5e82a300041ea81ef0266002c024817501b208fc0a888d510823fc40fac08b00be016c0788cf482a300240ba80d904d20f540f780491a7e34f4387805f0c62022c4008ff111d223dc311902d1d120542099c00107aa002c042800902ea00b401a8033006207bc099861f092624341ff80d9088e09a46a7844b1a21054609b8275034104ce6a28d190c420c4413481bb05e6089a000c00b010a012400480010cf20544099802d006a00cc01881f50e1e0cbc249860d1a32188413481bb1f3e0bcc6d187891b090cbe0ba80d904d23514688861f121a0ffc285846083eb0cbc0044187839207d2099c13307de02ec024800902ea369c030808b10063cf47ac820f01b208fc13488d5030e0cba107c473041e0722099c3ef009204cc401808b00c2114602d80f119fd04ce38780bb009200242ca858d0b0e16440ba8f3d1eb204cc2288f8b08e6036411f826911aa061c6a44133810a012400485950b1a161c2c881750c3e124c48683ff01b21184284823f04d223546a48d5700c218bc301808b02664102228c049001218346cb81970c5e3eac07884a9026d0fbe004867901a2034c026804b009e)) (q (ReplayFast.packedGroup 6 0xf4c0358001018e1c4400240c780c2012404588031eb210040048f91025617346cc81cb1f5502c600f8efc811b190438986790bf217ec0a9408780120004003801f003a021c33c87130c82054c046409d8cf20c32046c00700120004043808d00f2185432086790e260184024808b100a219c40088e900d60e0c1bb86bd047e09ac378827505660a447f5821d078a3572046c6410cf21c4c1c1837d1f1e3fac32087130cf20834003408780c201240458807110220047ca88e91006001c1e6806b0016002400086150b2a0e0c2c6837d0b0e164404382a1011a191c03e809d0b9a176c31a8ceb1a1634e40af80ad033a1fbc109898101f6077416a8699019502762ca858d0b0e16447d5809d1a1612a46de409d894e12bc680408780c2022c40088e9000e01e4043809d094e0f0a04ec061011620040038079013e01dc47484011ad60e7404e8d38813f18d431e8d6a813b40ec0b38d90811b100416e90c10521021e0438fab0c6a35aa035c009000218540358d7f0c82027c183406b801201ac0468d75013a012431a810480d700bc0358cda813f35dc005808d1aea02740008049013e114c6b980350162190c0638148816302c4000809f08a635cc01a808d1aea027402480e502a2055467b80791ab618f4080801d003e002430a804906ee161c33c87130bfa3df439286bb0d7a3604239823f04d2183c69f8f991e6a3e420aac01d003e00d46bb8009011a35d404e80610002185402483770b0e12a40458fab1006173431a8f3d1f3235fc23986790e26082a0a8c001013e039405884531ae600d46bb8009001602346ba809d00c201241c1817306fa05d41178211011620044748f951226356c0c8802b01e233dc3bf84a91afe25dc20487130de2147c16f876c81cb000404f84531ae600d40468d75013a01246c1863901ca04060828d7e81cb01240468d750012027404f8d770002114c6b98035018e03946c186390cf21c4c7d584a90de20a5c67b40e59b06356c46d8d2d0ad606b2063cd830c7201840458fab100212a47ca8cf700ee05da058c001013e114c6b980351aee00240468d75013a018430a80490b2a0e0c1bb8587000e336c24b801f003a022c189847d100620046bf8f3d11d219e43208fa31f3217f424e826b0c1e08741098d811ae2356c3928fc11b05027e6bb8009011a35d404e806100021854042804906ee161c6bc845d07a6027c0038cdb003a00bc850808b0ba635fc4028d830cf21c4c32088c31efa172435d8473099212a437880eb19ed027e1e98d770012002c0468d75013a01840008615010a01240ba806b0926036411f82691a7e022c2e988031002360c7ac8f950c863e442e6861120ae3eac2068d811a5a0b8428f87251afe09cc279866b0cf23efc111409d885635da046c08d083a02c403d8cf707aa002c0f78d5b00be0004024800901f235fc04e8cdb015a10446bb409d9ed602746b9408d816201ec67b837d07aa002c0f783830536356c02f80010c8a0124004808d19b64214063408d81620df41ea800b03de0e0c03d829b1ab6017c000864500120124035808d100223a404f80c7910635fa058c3d5001607bc6ad805f00020124004817302ea001c015806b1ed6063c6b98d3f0c260274063403f88e611d2005c00f000e013c0058d73007e027621b8d76807f003c003804b001634540268d3f009e35cc0168001009200240728d75013a02c46b8906b007e35e402e84171a59027600580e51aea003c003802d000201240048d5b013a35fc84a80f119ed0276322800f013a001a072c00f000e012c0058d15009a34fc0278d73005a002400086150092018401f8d71016205546ad8d7f04ae235c67b40b1842e106c23b400b801e001c026804b009e00b4000804907060df400581510c8e057405881870542077c10b810100c2081c072820f011a00fc4008f950339083e6d0906319f903960078007009600b469180e519e1081e6c88cfb01cb18d4072403f9f6e00fa080cd971a36351c0808d8683eb200c4008f591f2a102c2e686351f2235520c3c00f02db03c4003415d80020544323800f000e002404ec6150cf21c4c04e415182a2002c00780070012000430a804902aa003c003804f1abe3584212802d1ad6095c31a80e519e90546005800f000e00240008615009202c40a881558cf21c4c320809d813a19e400a801702a70ddc2c382bb0dd905460de802d001e095c0888cff1a02213c684411180be06f4045880111d23e5436e83e51ee236c2058c00f000e013c048c091084a10dc6d340919b2e10ac6cc400b801e001c000800b204e017c322804d0096013c0168015001e005c004861500920cac04880b11a22022c0958803100208fc79e88e9214a1b742398fa31a4502c6027832b00be013401680490012022c40188011e7a23a436e80b11a963e646a78dc708e604ac11f8fa28163013402480090b9a184c0e38d5504ea02c206bc61506ee16341be83810e4a1d0c3e387491fda1da417e835b0cd502c600a80170c2a0ddc2c386790e261bbc15d809d8d76035c35e40918656017c02480091a3235144428153052620046d08da311d219e42fe87251b4a18ec473893b19f9002e000800f000e0134005809d0162013c0168049022204c40a8809110063cf43c88d850bae35020a8cd9b1a9e362c080c6130201) (q (ReplayFast.packedGroup 6 0xea001c001009200241bb858d06fa161c001845908a632ec6608cc3000e1c4c32e86670f8e332c00584a7032225dc59c87bb0f96333c7628b36800f0004001845908a632ec0048049000e002c33c864100c2000422c803f81e20112003c001000611642298cbf1986330465d8045083a002430a804902ea064432380c7007e001c021872500b6332c38184a7145617f42b6874301ae1a84351819a80b71c9433c8fbf197a32ec38883c513f9010e65e8cb70082184c0b9837707020bfc66686db1082228c1f4846909ce02ac659400780121854003803f8c8e1e9a003c4590002333c3bd8cbc8007002430a800318e6000c00486151f1a000c00486150002012401f8007008602543384043800201240048045121a002a017c0410c263e42003c009000e24340008049005d00fe1c1837d053a32ec6ad803f000e010c0a48668807f35d46bf806f19ee12bc143803381322c02001c001009200241c1858d06fa0e042c887130f8e000c32386430cbe0a740198007008a01bc038854d068600fc86081951a5900fe5528b0716060b6c57c40338006191c00487130002012448680328007002438980010092000c003890d007e00be12b802f1aea35dc6bf8d5b1ae633dc036841f11ad00be017800680af05cc0ba896112c600aa01fc057007e32ea02bc00707060df407782190542077a01fccc11986332c65f84a7083e2c9c10b8cbd078a307a001c0090e260004024838306fa000c486803300e601e465d8cc11986332c65f8cb10542095420f8281177500ce01780f5197500be07a800b9982330c6658cbf1972107c4274003801218540008045012a19ba000c0090006002c0008085006601e407b841d005d00ce20e8007005f2434048400180120004001841d0c2a0324001800b0e320024001800b006610740358001010a0124048890d03c6001c02c80f700ee015c4268ff1007e00bc0188cd280af1b741f2842b1ac100fe22b842b08f634c2019cdb1085636f2005c08500160224003400b81e200241ea800b03de00041c1837d0536020c001841d000242a41ea800b03de01ac860837d07060a6c001841d001224342c68381121e0cac455874b0f920d0c019843719fa34bc6d284ad006b0c6c5d140339a66370418d87bb1751000e001806b00160004024800900ae016c6d38035018e351c019805f1b621c0c043803f1b2d021e0c88049001205cc0ba83d3092600ac06c805900f208fc0458cff100a0a04836405f80b6000c004800100ae00d40638d470c8e06440058615009219e4389803f1b2e0f4c24985fd011a1aea01fc451007d00d6035800300b6369c02b800b0012000430a804902ea358402f8087031e065c188826901c6087406c80351b0e11cc045880310023cf44748f990dba3f043078db11b6a36cc33c87130c821c9438883c513fa17f2043c05b0006358402f806b00ae002400080491a8e00cc045880111d21b746d886790e261904078806187060df47c7403f8066022c4018f3d02ea04ac01f90a480b7015c07883d5001607bc030805f00b633d2030c37d07aa002c0f78383053601ac0ba8173010e00ac0c7821100ae00040048f6b0c8a012481a8060810f015c00080091ed60f5400581ef00d601241c1837d02ea016403f807b0536020c8608061062209a410e80d908e6021c01a808b1006200479e88e9120e3e641f285cd038e33d46b585cf0e2212b436c40879a5e357c6d08d850c6e3ef2041c6451105018604180611b320f9401a8fe2810705d46aa8da1006604ac045823f1006036479e90a680c305d43818061047e036423980830dba212442688c31fe2132c04584ad006a33f2041cd3d1abe00cc04790a480c304d469e812b1abd015e042800701120124005806b0006001c02b806100b2007400f8009000218540428ce1005e022c40088e901ee01e46b086dd1b6219e438986410139015e02c801f1b4e338c0f7807f00f600bc6b18d3300ae34040418d8880c311cc0038085010e02240038059000601ac00080490012338407c802f0116200440288e911860182043cf9308e6001c02c800300d60004024844908a633846d5802f01162014461871105f1018602c8db10e061b742658d6100f20952001c00b000205cc030802f0062000c407877d19a6078c1258ce519ba027c09182fb010d027e000800300c200bc0188cd3101e078c672877d0496337428880878f1633b2001c0090002002c0308033006a000c03586150092021c0028d4507a6124c07881371c4e12a48068d3d1aaa064432386790e260276376809d0d75021e00480010016018401a806b009205d413480c701b2124c0e48d5f1c4e03c467e40618162021c030840100d6002c00080490012027c06380f1011620047ca819d0196082412a877f1b79032e03080490116200c79e800902ea3eac0fa8635047e03642398493214a3682063c2130621027e078809f08023eac10482550222358a058c0870012000430a86790e2602c435d80d50d7902c6000864100121c4c33c808700c201ac005861500920e0c1be8175011a02c404588031e7a1bc413a80f105363efc06380d90d9e11cc06590a51f3233cc00285cd0265032e1e980610092022c40288c30012185433c8641016210046cc81cb2051031e03080490012021c045880510ce01ac11f8269056a) (ReplayFast.packedGroup 6 0x2a3a09ac2c9005504ce1cf8f1b1e5a0b2c2fe40918b560fb40488512826315cc1db828c82570a2418b817e815b1d8c05641118cce1c72082c29d01ca0a82080c46b08da08f207ccf2d1ffa0e1a077c3ad07522b12071c3ab01c5039e333871681cb01e482940e387522e9a06bc12f02fd032e2f285e10ed903261c38f2d046a17f2063c1b104dd02de1f68494816702dc11e40b187da15b428c40af8dd617f2056c75d0bf902ae0e680a9044d027e374909e813b068c02082fc812f08d43414095825e16f40c040918b1e1252047c1ab0451023611b80448117224c42b4089832e08a2043c0a9010b068c1144083846209b2040c6e10dca17f203dc397206101262d9804880eb02641514031806211ea039c39f111501960328fb880e30634162406f8f361c8a02fc39700bd00f61cd803c80d7192c266406987323aba033c0552089018602a8f4080bf169c83f405b8b4e242483f4059839a3f4202bcf810301014e1bd837104d900360568037001901262a88f20808b0ef416f404388ce16842be404186fe0dcc0d1826c807f0a7415080b30f2500f62d4817a80771ae43da40358fb6309a019c6c70e3500b61e086e70f85002e2e087b30f820e9c363864f030500261d482a7045a0f1c1b7830b0511001e19283670645000e71e8e4303d637aa000c00907060df400080030572011465d8cc5000e32c4661802d001633043228f6b197e10cc0198cb9053609ec01d8035177500ee2568883199500d600082b91976001c6588033197209ec1be83830536002c66083d5005a0114001800902e60e040ba803b006a063c188821d005601fc2098cb506720a6201ac00100060ae40058cc1005a01140048f6b06fa001c1c18033053632ec6588cb904f600ec01a8049007a01fc2098cb516022ae41518e6a807b0df41c1829b00ae05641114035997e33142c38591006900ee65d8cb1197209ec1be8383053601147b58cbf198a161c2c8804b006b32cc28a84ef178900ce001800105723314661802d008a00240058cc11ed632fc21983d5009207bc063804b196e32cc83581311979002e01682b90002330c0038cb10006331465d8045009200240b9858d0b2205d420084a9084e389c65c8191018e32dc0198cbf07a6013c486802b00fa32d42a2852315b62ccc33381d3039e002c7354033998a330c21384010b1a16441ed845d164e085c65e906b1966051c65a854518cd00b615c80011986001c6588003198a32ec02280490012331c387843f005a330423084a900ce18bc486840b1fae32fa016c00300020ae46628cc3198e10fc65d870f000e32c40228049001205d41ea802d03de32e413d8f731d3632fc424849310ce036411f82b4805b33146618cc7087e32ec022800f009e32fc2318f731e9632e2005c275050209ec66583e71971001e00082b9007d000e003800300ea0712003c00900020124003841d0006111c65f844d198e18141ea800b03de00b4022804b1966013465b803d199a187404081911976330c38781731716034c0198ccb0c5614f47b688f309ce3d640cf82d50e9217cc38e824080670004022800307aa0124003800b03de002420e8447197e11346638605005a012c659804d196e00f4666861d0cf23efc39283f28017111c65f844d198e32ec661870f083a32e43188f731d1232c4478807b11d2002c32581a11e8a09d429b81c700d232d2005c07b04ad001e0008cbb008a000c1ea8049001205cc0ba8007198e002c65b818f009a031c1888269043a00ac65c80af197a01646658cc30e0618dc0b4400b8002011407880010012000c0038cc71986105c65a8cbb008a0f541c1837d070232c400580af19960a84256828110861d2c0408ccf068600d465c400b882e32d40318009121a32fc020861307aa012411f80d11f2207bc41d8cb911d21b7407c8cca800f00040228009121a13d40008045000600240038cc701e2039c6588cc319760f541c1837d03de32e414d827b01f2332c2568bba800f000400480451986243465f8cbb00060f54024870f000e07bc65c80f11ee632c2003c605001e00ec479853d0cb6332c3168e850a6a333a001c0330002001c0018009008a243425a8cbf0c0a33043178cbb0092330c82088f311e23e54005803b9eb2012c0268cb3196e3c740b38cbc80170004022803b00b2002c205403b8076002e254800a806700cc0e2403b82e605d45078a11005500ce1288003000e0124004838306ee0df41c0807300de0a6c01d80431ac2369c67f8e9b04f61c3c424803310ce090c15a861f1ff21154486823f00a6142c0db81bb04360c02021c049000e000c01d806f0c5e010c68084290e1e03d46688f3119fa3fe413c40438092001c001803b06fa01cc1c1806f053601c402c8033079a01240048423085236646b18d330c3e115448681891d36142c67188471f12347201dc37d00e60e0c037829b1aea35dc67b8429006702541334003800636b40008cc71af601241c1837d1b720714039806f0076099414d8329095200ca003c097000d00ee039806f1ace389c6824007883a000c0008049008a32ec6608cc3000e00ec65c403d88d20b8c834403b9c4e002e0788cb0800f331c660862f03221074024800902e605d422f8cc307a6187c027849300560ffc06c805900f2142c11f8269196232cc65b84a9007a)))) (q (q (ReplayFast.packedGroup 6 0xe607a80f31c6e00e472645138a2638242138e0a8a2710cc2108e108a1310ec2844511858e0e7c6ec44af86ba12ba287c0a508b9142e1ea83d3129914261ea83d3088210bc76c424389b6090c43744f58e8213d21f5ca2512aa03844dd40659e72172a017c63d03ce0194789802e848f170c1dc85730daa20e412342738d621c6a126c0e104e504ce3d08132825315fc4374039807209341f585091022173442081288a1301941f589011091141e76684211d910cbe19783c68a0b16ac2894503917a172a27bc23d2086060227ac2c706ba216a279c3c10f8513c620188b90965137e350909e894303843274383872605e2134c5bd04d102ae1af80aa86170e3c26f40d78766035a09bc35f0615027e11c809e80ff167409b406b80fe01aa149c38300021a141bb82708013217c004403f852600fa02dc39700b5125624a84a089df383421a8e1a89db0e5c0bd44df872e137a00cc019001e0362274c05f16b1123e08a848e83d737fc0f58ea0847708ec34144e5872e05e2271c3a10f6d07f60f381fd1bf1132e0c784ca88bf0c9c22f44df87362da2267c4950401046626f811889030b2c240443d887a3b72169c6af05a506861cf81af0342092c17e44cd871e05ea265c19304d913262cd8599185913163e88c2884033ac470082011ced12d64bf8498891f138c24744af82820872255c65f1e9912a62cf859b0b322a32125c39f049512961cb82af00b5128e1d08fcd0f6d128673b8ea303d6380224ec5e50fa9125624a8dfb03ce37d224ac1fd03e239ba239c18f08e5124e2b18c2086732ac402f8a4c81a7034c01542c9858e0efc19c411985920462247c2c920dd12362ce859f0b362a42240c73b1e7511ee1bc8f3a88f3141c28140c9873e032223bc98b054a269a083c139020d11d6604809518a511ce0c8822288633bac77984311c2d11a61df875d059d116e418818088b31e841638fdc88af15642af8c4488ab01dc03c821c88a3059c28a444d8b3a166c61a41359e5a04d41c342b783460ada225c3a9063d11261d8886282ef0a040bb44478b6614a220dd0430129105e2fc85e70e910ebe1d783ad15c90a2e152822d051510462d6848b0f61103639a83e488170afc1f4433f867e2fe2204c76f0f650ffe1778ef9083106a61b081a90142088a176c3b305d90ff61c985a308b50fe60b78171149d0c2e09c830a816719f405943f3857e0f921f7c38b05cd0ad63de82c5056a0c7a1f4c22d072221b21f3c3950f55085e331821687cb0e4c17082f287871a8c35a80ac874f3f4c28b439d876213b216fc2df0f5d0e061c08be5069a2f6a1c0c35306923012167c2cf06750d9e15f82e4820f139408343418e561eaa19fc347183100ee1d1803a865f3ca417941a5834a0284114432b8e561eba170c10f05c10ca6166833c864b1ab420c4323824a1d34464431b8fa62fea18cc6670e3d0c5e3dc81d2862b043c39a82e68627199c1f6856d08c50c463e98aa0861b0c34022430f8ae62e22186c37f00b10c2e1668058860f075414d4303859a0e1a17cc61b03710a8e151858f1f090bd63a6900085e70e4c2d1810f02f102561d9809480ab015482642ed825e16f41908a9503010b8e30b874485c33ccc173421b8b520e6c10d803c85bf09c4136804d206d012e026804b05f9096e1c6825a815f1ba405742dd8eaa399a028c3a100a21eda0e4c1a903910b6e2e183bb03010b4e1d087410b5a1eda162c3bb061d0aee1d483c68573186c30b8302856b06f436380db053d0ace2b384db05470fb47a342998ca2089a149c19303220a72148c1d1053d0a3626d85670b560fb428941cb8396067c62b427b84f6327c3e98c5684f71f2c13d42878ae630f2141ca19143a00aa140c2fd0c4a0c0213dc7dd18b109ce116827284bf20e41b7405185fe18840284247926a1ef2080c101070d061e0c3825e8387199c11341c18386070472841d383a6091a13cc7d317ad09ce365813084d31d542698555025e14b212cc18704b106760df834f0339080e1018ea4843720bc10d4267876e0ee457242658c3a095e30b871484131b7c10442438afe14520e9c7d303a508163aa805789a616f402b41f983f239e446f8e0283f3090c0fc82051cd109564698c4684a304f472c4247848e3152125c37f05da09b2123c7cf18b1090e6f881ed1bed09061cf873f0d6a1eba11ec39b1e3108be2e28f14843b0b1c19c421b92521eaa10bc65f0bf9084e0df834f1d3d08463de86d5187904ce1e0813283971f740e5420d82820832107c23107421abc3db82f504d908360de833e84170e840e342098d3a427a103c74d0d8e1ef2099c6eb0dd204ca0fac68504bd07be358826e83c708ac12c412b825615dc0c141dd9e4a3df20e9c7e51939072e3f28c9a8393046c17e41c78d5a1ed2027c04f0a2907162bf8b2a836f1e9411a8386825705c47858859025607820d6c12f0b7a0f1c7868180835705cc1648f1a834306bc08d8302833f1f6462a419d9c8e3c0c74f419b832e0bf20cacf6f030f2154415416986ae05a20bfc07d03bd05de3a18300810f199c0434169869a2c5205bc5ab016d02ae33380aa82bf0fb424c415d912a05567858573190903e61bf8375070603e20a9c1ab015208a20a8c2cb0e51014617f830100a206da0a4c99f134617f20a3ca39147a17f209bc5a50b52) (ReplayFast.packedGroup 6 0x250415f80f3081a27ac4f284db0a32105428b884b025114763f387dd147d144e2e287688a1f27cc285c7d1140914263f389d48a0f00cc3de44cf8322063c2674473814611ca27dc5b90b86170464444df8fce1f6c4ff44a38d36128c3e3857f0b163cfc1ba868289470dc41bd8f3f0b061a0a250c0ad103d122e3b083de87e70d1c1f9447d897a2182238c7411e1d116e322854088ab07347b2443582e605d4015816d20a1037615080dd053508162aa820488470b1c1ae830087b30f6441244218472137a20fc7e7180d105e2b083dd0b421402208c7610eb607ea0f5c2311e920a6c79581eb04d50f7e2e287c087b33c2c2b943d7894215ca1eac5a3021e107a1e9c6491e7e19e40fe43c98cf2192c0fd400d847a003401e43c3827204f406940c98b72116c2e540b58cf602d42384017802e03221b4c017094504d600b81348657005c2084307802e0f0a057c017015d04ce00b813281f3005c07c40ad802e02b217ec0171c7100fe00b803e81bb005c06e4283802e3872040c0170101047600b811c84bb005c7f64243802e41e2110c0171f99087e00b8b8a842f005c7e34203802e3efa0ffc017091507f600b8f7c83f7005c2fe402b802e00aa0edd005067a076a0fbc01708e6085a025c017077a08c41638e5b035605d4149804b0056115418341f586fe0dd417e41ed83320972069c017019e034a0f5c0170c4203720f4c7d10fce30da0f3c01708d202ba0a5c0a306c2089a00fc35d12b9005e00f8017029506e61df87c682af07dc0ab81fb03fe079c753415782ae07a4101415b800a07f40f541579d3e07b47594017802e1f9c3e88a0882971f9c0ab40ff8a060bca07ac72b007100c61e083d6802f1f9c00b8952804b1fec47285ca802f07d4018801713c600941d089df01ea153c07f857f1e7e1a14357898f00f62512018c59d0b36280c01289de802f03d40a581f5004a277c4e389e30bce005c2a780ff0afe1714018850b12d206e40028199005e263a07fc9e30b6a052c78b89ab00bb08642b9403193b6153c23381710b6a24dc1ea83c907a627bc2018da91db20f7c0ad8e570b9623840b38165029e22e44468ecd1c22398c25980ff06aa01747bc8030843320c42e5414b829600940fac7db1405052e0a589de82c302ec27641498ae6119c07084bb0c9d048e2d187351e4500e61d186af0f5d00be1d18726805306641578e72803f08841ec801f004b16bc01c401f805e27dc0b08029002e007c4e78353004a28c420b81230e6a059c72a4025805e15b44fb801f139e0d4c10f401f8442090c00f8a31023e086200fc94b02c227dc1c780170052009400f82830b4e05e441488c707b200bc2a782210bea17bc2f385f903ea0524357836914260f74195850086d305844fb838f02f220a4463802f044215ac51b832b1e4507d64a580170052009400f8283005e08fc06c80c502c227dc1c785a702f2209c44b8829118e20ac42a822107b20f4c21083dd142615ac2858a3712fa3c8c15783570e560f1c3d7836903e910860ad8e1e883f0bcc46884fa826308b40708130883b12f474e43d9947a1f944fb43d78dce0a821e2c6af0105051e3f2814684870e84110ca430fba27da0b0c9f7005e04243ee8a4302c21f4c524822106a60d344e789d904323a542b742218bf2179c2f785f513ee1f940a381611426252c3ee8a43005e059c0b283d507a6087c518810f139e0e840e38a1d07ba3814763842b1d91087e1ea816707a6284c0b28569146e28a42018ec71c0e3b3210cc3d307b21d042d6851a82c327dc4a587dd148600bc0b3856d1462043c4e783a102c225641d685f50bde179c00f85f9004a1f4c3f28a49028e071c2858a1d12fa12944d186af0e361b9c51480ed137e03841558e4682c317d42f785e70bf20d5c4be87e50a16051a079c2bf06921d5417640738b5a1452017c02f01e6284a020c04100e5055e3f189fc829712ec4f140f5805e276c079c3d507a6143a01cc3d707a63cba017c509007200bc1ea83d30296055c4fb85570aba27bc12189e8807300bc01c83d5084210cc0798ecd078a3af201cc3d507a600bc01c80f382c6142201cc039078a3ad42138eb680730f541e98507084e3b1a017c50907a6148401c84230442149407a83c507a600e42118521005e142411080f5043e148c29287851dce058407987ad07463b8c127898e82c3280c3ed89f681e703cc1e9802f1dba071c4ef84b913c503ce01c83d308461074289402f87a600e4211841d0bde179c3348039083e00bc77a85090a420f4c21182191d5a18f4036822101ea14940f286f50e26058428e402f8072142429083d30846086420f8ead043e148c292802f01e6393a07acecb083e3b42017c24f005d00e628483d50a4200e475582190a6a3bba01cc3d507a63b6c2938e8d0a4207942848eeb086a3bbc1108ebf1d9e03d401c847d1c6d149e1ea83d31db61484284821f0a4e3bba290c41d0bce17bc1ea85210a6e19bc777453787aa148429ac3d31db6149e21a8eea8a4b3b0420f8eb88a470f541e9881d000914861e985210847148c76e84231de5148e214841f1dc1148620e85ef0bce19ba28ecef7083e3b92289c5e70bde19a2284c50907aa0f4c2898e0d1c26107c70b451387aa0f4c289842b086e3b6a289c3d507a63b742128eea8a1314241ea83d30a25)) (q (ReplayFast.packedGroup 6 0x1b7c01285ad00560f2c01783250d0a263403d89dc804b022c1f583cd0d8e27843ed8a0113ce12c404585b50822167c1e78025138a12ec1d081c713b90f363f3808a879716b40158418866b022c3f3837101160fac3e887db140e28041e089511352022c0e389dd066a12ec4f04335866a2782032c4110116167c1e883cd00ca111a175c4bf0b9507e604585b307a20f34265408b93ea022c3e98a46811727d420881f9145e168c0458a3508d629041e583d1071e255c1d68555028a275c1df83cf139a0e84163835d05d62094462817909f20424395842285d716f41e883cd1e1623340c082eb0a510f3e20883d106b50bb62d687b108320dcc35986a1015a090c79d80ae83f327d42358a41011628d40fc83cf13ae1d5446989cd057e0bb44ab43cf88d629040fc8a270b5a12841e78f0b12ae11ac5208573137a133e01686e70ec61d7425ec18f0e350f3e44a882508220e3c2358a4112ae0eb41e3802f13420a9c02f82af137a286c4bd8f170dce3f0c07581370d5a034c0e241f986a60d344e6838513ad064e27081508117022c2e2846b14821ecc1ef83710782255c4fa89bd079e064c33c86df0f6a28ec51381f914350f3e4ab846b14821ec42d78a1b0f5e10442358a410d0a06544d080391476289c0fcc4bd0669064e0fc8a2f0822022c4fa8e9513ae0f7c2358a410e560fcc4e6819302ad07e604585c50f6627d41be837107be11ac52084db0b5a41540fc81938dc61282050c7a10f8e0ccc1b881930b2e19ec79f408b8eca275c3b0846b148210441e583cf099e28bc2d184f5011607fc05089cd074209040ab81fd13421ebc2d783970d0a286c0628489204622da050c4110b460e4c15f87350692043c46580a08117104451785a313ae022c4e6824b857e0d24206408b8dbe1ba44de8a2714761a0433c87bf08d629043d0841107960f3c1d081fd0f5e1ed42c38a1b070e12f412589a1072e0314346848301163b4a27ac4cf145e17142358a4113ea1d944eb875b0ec210443f287c714760dc40c784a30f5e07fc395873f07e62732267c75b0ec211ac52085ad099e063c20c802b09bf1b7c25144cf894227d2050c41107960f4408784fe8133028409b80990039132e09780951efe14ca258c55f13cd12863f28a3a88ef1b8c245446b8fba27d2208c41112910fae3f383ea804b0f341e78025096110463f3894287d71f8c4fd43d3837e001a19ac3b706690f2623580228787047400e83f70a290da63a68528866b038419a435b8e6a0f5219ac3cd079e17047aa818286573c1c015430789fa15c42804303834e198c114427b84f61f9c13d87db0fa2317a0f5c3bd1d1d000e00181ea85fb000c18142838006132a12ec0030a15090e00184a08443000c1e1421f80060f220ffc003082107f600183d28097000c02540d38006034a0f3c00303cd07ee001836883f3000c19541e580060c1a057c003015d02b600180ac83bb000c17e4193800607720c8c003050502060018080823b000c08e418f800609720adc0030485055e0018220828f000c10f40b780062372015c00303fd009e00181fc8047000c0fd401d800600aa009c3730f5a1ca2001c1470026000a00ac6d50261004e01381e50be217a40c8818f014a19bc0b1815680070cd41ad84df0326005400e802300061ab406c801280070cd41ad80270322063c23b84df03ca17c42f481f90cde056c0c98015003a17ec01180ed000603dc1f580d90b9216bc0e3832507421d242b680b707da133c2c7845088ef0cd41ad802709be064c28787e708ed009e01384f48a1f148c4f9450981b6061227ac9670fce25e20a3c14713f21f8c4f944df8a12143a248c3510949051e3f385f70be217a42fd8146832b03140ca805e88b30e7c22c433589be14744f94083834e020a198c33506620e1a238c2cd1e210c0e0b9821f0525015602a849883d70ef4118829b03aa1e7c1d181eb043e05cc18141eb87461e7c1de823105263da40f542a98ad211c20a2c3b30289048e0878122849b0aa412641538cca054a1c2c3a109e9070630b8fd481f30dec07c40b5892202d20c4c189038106760f2819c83bb1e7c0ee4009913200220d0c11b0341054e1b0815283930d840e440f9870a03e2285c5c51eea108420844cb8b8a10443d9435b87460d6a0f7c0d503dd0fbe1a382bf07dd0d6e35784ca832706440c9835a878b0e8c1e2445182b21142239c357094911561c785a702f10d6e1e08524840b134c1ea414d86b61152094c2a7078d009e09484730bd217ec01383610e89009e239835f029a142c09484730be23d5c1b08026828b04bc1024027804e00740a281670a4e1f9c51989d50eaa04bc0798e650ab2272a0a6c12908e617c42f48191003a17ec0c7835f06c205340b381590e9216b426d8515117617c42fd886f0a261522285c12908e617c42f48191003a17ec0c7894f06be0d840a6816702b227444e1874913e603cc2d689eb09b6145428585c50a41148e4cf82a7137514263f387d3148904a60948473068a0d7c1b0816702b21422192c5af0649142628e85090fce272a284c5090a46149e3f389548a470afc07985230fce251a291c40d0a4616b428b84db0fce28ca292c6e70539148e3f38a2c825311cc094894e8a4322ec4374129868a064400a818f06be028c1b0814d02ce05644e882251386) (q (ReplayFast.packedGroup 6 0x1cdc121820304fe089a0b6c21f0915054e3f28b9515c2321402f88251e1615cc5e983c10b820eb40c081250306036c41588b3018a05b460b8095069a3254252822f167a1ba414181e5191e092c23e8bf702a631aa0f2c56909b618320b6c16d068a0d4c1ab8bf709ea2cf20b6c4a5167a0d7c18640f19712320420d8c10800708c41d183c1000603c4075816d0b9a3cac01280af03ca207a334c7e515390c8e334832310dd19b60ff819283eb068c1b081f48cd315a47454665828a03cc64788d317ed196e5728c1b1732106e20d805e8cab045400e465396ca031454045a1815a400a2aac4d30aaa0d6a0c6c3571621062e0c5818d03c1159623386d50b421e643a884d30aca1ef2327c12311a213aa323c5bb1e3d11f62d08467097211f226cc92f10fa1ef413e831e89af190c38b44b386d60a3a16cc22d05b112867cd806884bf097c2b9448387560aac1a583c688ff0e843d88f3f0e7e1ce4040818f0e3a191c14f440586a6016a061c2f306a2242205fc833106e209c49088890ff612841f384d709b2030c05f847f0d1e1a1c20284b287c31b3436884ad09aa0f842414259818a096402f464b87b2017a20ec5a70d1a031402f82f1083919262d384cc88773b7c779843b1c3119167018ebb08763b0a31fc4630c8a11722a9c00f01d903ee2a98056801b03ec006463d828a30b231dc7e7159118e63f38c2e8c6f1f9c2db45d789be17e4203c5e1080d111e3ae80ad031e175a203c6e3048510162028407088d18d67868129871a0eac0944633906a21fc1e9463187361a4c11681868c5f032425d8145187118b625d805c8c571f6c62946298d5e188e01c86218b0a022c056420f8976032209ac7a1078206ac118839f0062248c07482fd028e0bdc09a404b8f3e396c0258587041d01f603e909c8c2f12ec61d45d58fce1752309c7e7150518463f38c3e8c1f1f9c5b3460d8b5a419419a460b86ea3cfa2ffc1470a150a4637282908beb1f443f38b6a898f131c2e545518dca17fa265c0e901d60072022c1cd1f0e011216fc7e715a5020e1e085c51e2a1ba414187b30eb61bac3cf823107461494265808305bd14f63f385508a4b0e8c1e08231035614942c3800105261a14068882d0f6e00fc0d88739015d14961e082310a7a41d441680d1036214920a1c5f5150d040e3cf83bd04620e8c285800301a20334075801d0206050a303c4bb0b95181600180f10a150a2e1d881bf0515140e1a783d28733017c2618502830f017c062818685b30e64349879700be0314412882b0436078442a82d88c0712ec28141498b72052228ac06703661452205c3b90f32102a063c6ab018d1806326817e8a87048400e440f881e150a2ffc65d0e3905460ab81508b071f9c2c144e189b61382167c3bd059d072e2ab81ca872b0e2c1ca450b8746142a0a6c3bd0299067613a819c80130e34004443586fa10d2025c39f009517f626f83a10bf2055c2c087af0d4e063c0ff81508bf717ec61584bf183917ee26184bb183d17e61d081570f61131e25d846e8983130461984bb187d130626084c7185517de3ed8c088beb017c5b543e38fa22b5a1f0c3e307c2111a2dac5b50b722b2a2f8c8d317cd13a62748a728bdf1f6c5b445e98fb6312a2f3c7db1509177e11a82828bbb1f445db45db8fc62eca2ecc7d1150d175e1d0873f0f5d17563f18c3288df1f44621423b88de08ea2e9c30b02f5039e37980e68ba316ac1fa851486331ac418c426b842e09aa2e7c6630045151679f87af0b5a0d92039c4db00e514fe29f822683eb07d4793447186fe08d419e875f0045103e20785448287050c2384173a152150a081c17302051736138862104d516de3ed8c348b3b1f6c56a459189be07fc01186e307bd0e561ca83931509160e3ed8c408afb1f6c5da45778fb62fa22aec59f0aba03fa21cc4450872382a005c46701c2002a2abc7e70fc61f6c62d45518fa21f8c62e454b8abe31222a4c55f18990aa62d682a88a8f171478b453d8b8a1a8c35a813303fe3dd2104c235041102761cf809c8a7707fc1ef45138a26031a29cc3db093114de2d781fa8a6b02bc12e45338b3a167c54245278b3e166453e413f8a8e150c09f8e6c8a1f31345f582f3150d13861d1858109c21ec42878f3e810f0d840434525826600fa291c55f175914860d1882c8a3b160483845138d6e1a94011450587ea141209dc13f0275143e35a87488a171abc7954501869e112209dc13b003913f6209845c859f07341af82ce89f3020438d44858d0a0f6c24244f5839a0b22265c6b50d46008a258c7e718a1128e1de8ed489430e4c0bd447d87ba120a232c57318750266331809920f9111e223846488d716d461d40258f463da2006c02500190626012818888cb00942ef4447804a1fca208c4650935057e358815e87a317041e843eb8d2606521e8c6cb01c215cc7a9847c85ff1a1417f819704c10f3e2db84bb08ce15cc07086d50c9d02861ef848b0141087e0fe821f0a850f362e2837106ee1f1c82a8282866b171426d85ad0f3e106479f873d06e20ddc141867f0f8d07e6321871c8117185c38f40658cc21c7a012c08b07d60cd41e687d10fb6281c50089e10b6a00943e387c3094617144a8874d13da156403281f90976274c4ee80ad04ca0c92012c3cd01160fac3e88a0713c21f6c50084110dc6) (ReplayFast.packedGroup 6 0xbc2d686af01ce2f3c1258ba681cf0e2c0738c1318fe15cc419882710e6192447d836681cf092c17983d91821014e1888a75057e00bc2d68a6b05aa00e4475857f0b021abc1d183811526293c23380e11dfe2a6c12b86c700a60d8c52c82ab0339014e2e080e10e560e2c07180d1019a04ec07380530117022c14140e7832e069c17281ff10e2153445c8401096d038e1378271034e0dec141408985aa04cc02686af01c600bc01c85ad11d6022456e80e701e31f4c57240e79d2a161456f80c3815a106c3128608811300bc2d682d500721abc1d18545075a02243e980e717ae324c0618b40811300bc2d682d5007223ac04440e785aa23ac39580a306be0c0c3a487250b0a324c073810f05e631bc414856107ba231c18340e385aa00bc01c85ad11d60c44314802e81131abc310405b86f20dfc16580dc809b013409980e300b602245ae8b55156a0c3c2a38b9311a605145c840898266038c026805b011203c43e98ac1158a0d3456283a9094a2ab41d080a306c22b9401680270c860a62078c7d30112017c4128f0b01e203ec1a6805f104a3c2c04a83ad018a12940888b410a8e2cea088c8251e1602541d68111193220ac45988d3091e0e8442a882510f60e340b481bd039e07440fc844b0e9a054437081570326063c3d741518742089c0a881c907a1054623f871b0b021a6c0a8818e844f0b2c25e41f983a2073c1b083a10f3e0af40e48435003a08dc1c3829503f21ce40ab818f047507e615e836b07420bfc3d7416999260d8405182270cce31bc23e8c8881f7017c4128f0b075a306c0888169094a2c52078cbdb17f602542a38bf481131f4c53883a115421b9c078802c80b7016c5ae830f0a8e2ad40798b9280b71f4c12c82d50702016c1b1808915ca0b542a3802d01962ab2044c3ad01f612442a38b1501e62cea02dc25905aa0e04044805b15ca0b541c08ac5057e017c016874d07821b9c412887b089606f414e837501e307e4013405b818a169c1c583ad00b6017c412882b10523c2c4598875022203c460d8c930cb616b464c84db0ad23224233815908a2145c1ed872b0912093c1b340898522028c02f8825105221ec43a83ef15ca0e2c373802d07822b1456e874d057e02241ac844a87df054c5624291814603141c583ad00be209441588291e1621ec459887501e2044460d865b19260afc64c856901120dc41ba84fb0302060c09280db02d60a6c08481bd07de1dc418f40898b5a3cfc3d8869b0e561cdc1b381f70111044678b85b10306036c148803106ea009a078c3ad0846151c3738f1701e216c423e8181022230340978c688847054c60d402789be00b478b857f004d09663e98a4f05aa0e0410e8363154229642a3802d01970abc0cc80cb036a39ca10eca7515420afc2a384df005a2a6c78b81850afe036c018829106ea009a07dc3af09222d02026c13301c61f4c026401f803e087472c874d03ae1ef436382a1207a08e408d81570845013612c84cf075e2e64572804d17f60e1464980fb08e62d0207dc35d058e0ef405581cd029a016463784af0e9a049407d8c98809b2e6406283af05aa0d4c2488b41014602ac1af81cd20fa31bc111866300c206ec0268e311bd210dc71942598fa6133c55040e38266038c12c82788b43119c32342598266038c12c830f0fa62b943258c88861f1f4c5cc40c38556030a12cca4f0266038c5318aa1054e005454940e38b42038c5d38b4b04b22e744698447179e2f440a28aba84b329ac5d38abb018a017c4128f0b012a2f440ca8255179d038e2d080e316ba298c55a825916aa234c2238b91028a2e4a12cc0f3172606545c882f3104a3c2c187419589be0962071c5a101c606522c8c3a109be3cfc3d7857f02ae11ee26b87c084b307942c8828303fe1cdc23d42578b8a137c3e0848b0eb607fc0c782570f5d065611682a7071a137c2e685d70742234c22385fd00b6065412c834502d21a140cb80a30f5e08a432f81568bfb293c53a8a99028a2a6a2ebc5d714e1173615382d50bae173452745d78702016a2e6ca75068e04a444a8f0b0ae62a4a2d0c4df1d2a0c5c20384f50b9a16845e88b9d179e193c53545cd94c62d545c985551721168618b840489eb137c1e5802b0d4e16840c7440587560a9c27a8a4f080a2b0227ac4f514e2192c5f844f5854e0eac20284e195260d4c23bc6350ae5111e23b85fc862f137c2eb85850ec6111a0fdcbef05e631d20d8c57318e104ce0418c790fca30c2041c3170105030e1c780c2807f0e8c118826d1e560f043d081ab036200fc37586e90266161c0fd431587260c52170c39307fa1cd4170441d989e106e1fe88d102450f46074801c861b024c00e425582a63ccc1fe4153821e054a101c3bf1eca427430087c88237045408d801c82573c2c09541538e6a0fba041c1cb02a62b4462a8c59150230f41e8841d17622d940018c050f3e020c5f2852502db313c0a28254810703cc0418c4e82a719a40e981530fca2b840b68003182e020c3328c9482db2b841d68c8507460e3c5e9857301c220cc7858827112a192422a80bb021208bc59e81f517ee0d4c1798203191e305c2d682bf030a3cfc3d88c950d461ad439b802b0b8a13842b4816c845f0aac1ab83c684072f4c1d1838f06a60bcc1e38c8f055616b459e8f3f0f62028c1af86a30d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x31645728bd703ea0ebc1a983bd0d5a003c5a08199055e0f1c44a88971e16214c27d81830302036c09281cf01a6024c0ea80f7053602ec0f1400f81460d7c0e6813720fa088c0698663001e06ea00ac083006605f404f8267045a048c5688015054a2c741af8c3d01c21b542b98247106e1d343a8885d189e083414741cf859a045c47c41878cb2308a0a6cf0b050d048e041817d0fa6027e62c8ae506a6027a065c0331502020c0be8310816f0a941168397030d016615f82e08067020c02c803317ca2f6c5f980b7173a0c6c2a38ac1028a2fd205bc38115822f940e7812880670e4402c8381010602dc0658c4718b22b445408c050e6a043c1da85c3057e1d4c17382e110e2194c4958c310f7a1ab401940cb816e016418887d31836092c64940b780b20e0404180b70196311c5d88a81180a151c15f823b189d032e05b80590196020c1c08123158a2aec56e82bf0a8e08ec56f41238106048c2a381eb174d048e04184df02461ab419281c706ca0dc40eb80bb029a304c0798c8c829b09542aa8c148247013410340cb81061ee41c08a4f14d608742a3802d06c6032c52c40b787f20e4402c8381010608b405b8c4715a22a0460287350b46043c1d982bf05ce0b8443888770176194c0f088b5186215e427f86ad0a7102de1c0814c80b3020c02c8be506362b0426f84cf173a0a9c2028bf117de04c419286c70469016605b8083024601646238bb118b22b4454085c303ce0bcc58e8045808a209202cc7d31542324c5eb83530e6a15540f383e519322d0415e814106be0162091c4cf1d2a29ac5e7855517a102de126827501060fe41278799044e16bc35681c708320dcc1b8872b06ca23ac3e98c4715a22a0408785c30246313c0a080b701760ff4414887505d22c74051835f0e3e0cf43af81f6816f05040e28499093602dc2c7833d068615341af82148247168c20d812309a602ec46284111119089e126824f04ea020c11387d3188e30c4540873509d6043c4148875118e0ba458e80a306be105c611856b0cce118c0308228849f099c1c88c591542324c1538353065d093613a808309be0efc74a8407044e1ab419281d701760934623841d150109361a9814c846b099412141d7838a126405b87b2829b09d4094814d112a225c785882703ae0bcc2b98adc844f081c0298c471502194c20e4207951e31d42aa8c7683fb30140268c0e83f32c740268b3083eb31640268c7c83d729ac1258bce839f2254785857317e105f626f840709e900565688015187905b615782a7160901161dd8f0b12560b1416d80db024a3f0c103804481a7034c0fe41639502194c2d3817c813f11dc64440838106027c62a415d8ab61432058cb651502194c0b78f04813f020c5b2809f01062b4204fc09f02ba020c09981d300a2064c0b68c04813f020c568815d010604cc5f28a81013e3014079824b189e311c0e9856909b607d42e2825d0a6a1d6c39b81f8813f020c5408be5013e2c740f38c4701062c741588be506aa195c0cc81cf0266058c0b381590162308c338867300c21912058c3ed016218fc231873d0cd502462b6809083cf1cd408782f31e660ba204fc13303a60d7c05181cd013d073e75982851ce505760418bb1049a30f20a9c74d09e504ee2b8852a81071f940a9813b0fca020c63c815d182e2b841e08a9d0cca32542e281931ea21ecc5fb86e903fe092c0f28c8e82bb1f9457087e5010631e409d8b9502ba0abc59e81cd00a2028c1af809fa0fa088c30d81eb03ce027c121415d8fca020c63c813b075a2e541c68051153a2fdc1a983c7112e209c1798c8f02ab089c17686a10d661cdc057824282771f9409d8c17172a2f4c570834d02a904ee3f2813b15c105560ae812882771f945ca8bd3045a04ec1c6808318f216bc54e81cf07420e141ae8c8f0b460554412885102f204248038f3f032e08d20aac7e502aa2f4a0e7c7e517a604ec5ca83ab071a2fdc0e78353078d073e3f2815d17a5053653584e1149d01462d7835d058e073c2718051034e05320e7c3a107821cfc0e7423b82461ffc18a42358d0a096a0f5c6b3034e3be4167835f015e07aa113c09f05da0f2c39e86eb048507f624c849b07ee11b400e41f9851a04fa0c9c1f90d421acc29a81ff0e72064a0fcc5af09c6027c29b873f0dd609720fac73d0a09075e5f882f318fd074606b8ef11fb1073e39c81cf015e3d9421081d702ad073e2d781fd084202b20c6c3530319069e35086b30159067674a8b9282d31acc29b41538fa632720a8c1fd0f6501161de804482770ab41538b9481e303c418b8ac0813b0d7429081a3013a038e03a823302350226099804d00a6022409d80e3174e2e741698bcf028a2f44223827881c705441d186af09be00bc01c857f0b5a038c0ab86e308f5038e1c78bdb17e22fcc2b9814510663c2c5fa8827112a192424180bb01c62c4209dc089027609e40a8c31b0fa60eb41c78c890ae620cc7858827112a1154324822f021202ec0fa8b4082771abc26f8623005d044604282350e7207da044ca7114d6293c1698a99152603840448a7501ce2a6c223831081cf09a47bf80d681130c5c188405385aa013409980890702014c07380f101f700bc2d682d5007223ac1d186af158a2b740a9825510ee02ec45a826f04e2048c312837b05062b7a073c0390e56) (ReplayFast.packedGroup 6 0x35435884b503dd013605d804c8197144c011404f8d5e02ec02787ae8187180c02f405581aa1ac402a81ee816b0afc1d883e9093d02c63b1875d02b6013204fc3bd0dce11a4044c0f90539020e2d583c280c307047ea861d0e2d016677c82850e2d014e09c8328809b12647b383f5079100ce019804b809610e421d404b886610fc2208e0e80873864218842d1c2100ce2778e16802300442a9403182b2059c1d384508053090435780310071007e1bd85de802b161c2c681510665003e007803b001e010c0198799003e0b4c0208015078a142c025832701760fe40268a811862311c58e8c0515a230f42d38753069e170c2338053189e123c2ff80291846158432c847d11621fe407a879480a7134c42282688053024c2b584fc802b003c021801f008200cc0268bb1163a0ee400a8c050ea606fc61e85bf0daa1ef4498893310fe2174568850101c212ca00ac04d1762007c618801500b2003c03080330b86010c357835d03422a040b783b905a6311c1d18039048230f423386d50aca313c2478053028e09b404982fb02d615ac01483d680b300cc0078043003e00542e186af06ba06840268a8102de2ec41dc82d3188e30c41d18271018e014c62785651879014e1bd835d0282123c257847103b2085a020c6af0a42028c1b081110081007e00780430106003c00f80430c0a142c05d8059009b1f4c019401f803e2b440298ad8803f003c021801f1066209c02680838b5a00ba00fc033058a020c00f4061827a0182041c08903622f02026c04d011207ec54740618272051a029c0531581005600a8ad0809b311c5f282f31501010e007803b026500ce021804d006604cc62c800f0d5e0e8c01c802f0afe16b478b8ad1180a30f46238bb101c2039c6278447009e02ec02cca81180a311c1c0805917c9013e13782710c4a0dec204404d801e00cc62c8133150205f426f83170d5e311c5f28039005e3a542c280c3189d00ce007803b0066003c09986af009a0e3c0278ae518fa306c2d38089069a0f14285819701761334414887500721cac312836700622fea027c133001e00e4017872b0afe16b478b804f0112303c63a814507e631dc2238bee809f003c01c84df0d5e03ec56081570dc61642026c00f0266293c5508a8f011200bc2bf8f16808700ec0074033801e00ec019800f0266040c0268e9518f900ce099803300860136044801480871814007403398fa05f418b820717dd00560998ad900a603c2007c083001e0e840e38014803f30f40708bb0802b007c00a40318e361ce404040298972308a00fc029003e3014568803118b21d4c61885c30f320ecc0b889f1001e2a0432985a700be2094415882f1e1624ac459809503020b143de8c4f025a049c1548c47187a119c06f83e1008500c600783a10106111c4698c4f188e039c06d8c3d01c22ec401686e7004e194414f401f80522b446188a81001e0d74041831718b20eec2e182c70742017c4128f0b12560604162812501b605345d883bd003d00a60268ad9005207f43e9804d001e020c0fa88d3088e31d40a28c768053003c04183170fa607d2012c3510051003e007801514c6020c5aa8b65061e0c94022872b17220fcc2aa819d16b900565b2804d16f9003e0078be5010600cc00a8045063500565f2804d17dd003e007803301060fe400a8ad1180a0ecc01286ad008a31642e1803100322ec2018c753081624bc2834025801e005460282bf15a20ecc0198a8107f20e041c885ad010630c40628025009e0d8c0fc819900c200c40fa87990ea6027c3b5856909b6145473e8e811ce6091444388750f060d9a04fce830e8e38d2018c5ad0c1600c2030c363010600cc5408c31018a30141d983810d0a3be46a190170456027c018c19500621424627404f81062a046188c05057e013c3428061013f07d43a985c30766017c4128f0b125621ec15a406189be1b9c1e5865f0e2d013e041804f03ea1d4c61883b3150230f423385c3018a169c02f882510563c2c49588b3058a1ef42568486809f06540798c4e804b00cc00a800f15a20fe41c08bb1180a0afc1d980250d0a013c0fa85c30ea6102c4978210809f0cd46278eff18790096041822d18620afc1d9839101e6313c0ca81f50f32170c3a9840b09b202c200ac00f0066020c00a86ad0032020c019800f002a0094022c6ad09be071c1e583710dc6135c3e140258fa6027c5eb4015810607f40268ad90fa603cc0fa819518ed003e00a80330106034c5d8800f0d5a00662d68122801f003c0698ad1002a2ec4065816f006616b461885a7018a011403083ff163a0d540cc8c31018a169c041816f0b5a048c6188c3d08ce2c740418ad10b861e640be86850d4e036400c84d109ba404c0c784b90aa2308a00cc0b50d0a00041de85ad0f3e165c2e38569003208dc07480dd004a1d7c00940198032013a06cce2501b238b41968e2103e207cc6f38e29014a39fa06cc7770f7638a43898e2a809f036408e804e80e703a481e406198622b4458e81990106170c3cc817d0b5a018469f8e2300e6048e20c873d0e6e13e2039cc3d08ce0e442d6879f0d0a02d40f6885110ae22343fe889309a2058c244859702120f6c2e3856900e5018658e80610e8e0a1417781b30a3238bc2b68186808b170c022805e81a71f4c007c015010600cc0be83910b5a)) (q (ReplayFast.packedGroup 6 0x18f45fe40498ab216cc0bc85590b3e0ecc097862e808300fc01a8559009229e401d86ad0416296c0228a6f14f6149c0798a73099e010453286c7024604c453b82a50e3e199c52840498ab2166c0248a65099e29cc53d83b3025e083a024c5590b66067453d4041877e137c3e38235048615fc3538418807f1f9c01a85b3149a167c020803f1e2e18ec565857f0ab212ec01785cb117a0ce2020c20b008a2afc2aa8acc807f00d4526859f02de16cc020817d0b5a234c0178abf156218ec55b8ac3072608b402f855907621d541a482bf104a209c3fe836f10f62334471857908920c7c29485cb154e06f420084c3014600fc5634041806a29342cf816f0a3e115c31d8ab7159a155455f8041062e2b0a020cacb0eaa16cc25d84670b962384471887b0c8e209c1b683390a02010455340358fce065c2cf80610a3e00d401686e71e2e02e4088874d04e61c7438d857f0b161854321869d015a17dc1d9812f012a03244198835014a199c4138f370ba6012405d8497027203dc229806708ae039458d4035832e167c030851f0202044409d820901aa1ac40e285830ae600d441a812d0632016c43f8f37073e1b241bd87b30e9a032c2fb812f0092037209dc10100c204441db81970b3e16cc28f85ef045a04ec2fb83bf0b0615cc0708833106e20d4785882710ba3cdc47085d309ca02ec0848035014a058c22b85cb0fb6312c26985550aee0d740a0828f026206f415281c31641050636384a706d21f0a01ac03501be048a09dc5ef0202018408883b7032e167c2d9812f012a20cc41a88271e6e174c27280bb021203240b187db05ba312a064c095106a3cdc097851f006a037c0648582823b23844718f0b104e15cc09d40618fce18dc0cb848d0b6605040d483c1005a1b9c78b80730b0616242bf84bb08ce06c42f7813504623774030892301b6047428b854f0ada172c01a84f111c106c603d86850e3506a631b81010222160c2d985590339050631b8197091a16cc28f8457022206a4080802d0dce160c25d85cb11c2238c0a0882700be17bc0d5c1dd0e3506a628f84570b6606742c14179973e06745ff415991c2238c7858827012a056209dc17914c903262d984bf080604ec06440358fce00d20cec59b0c5905a63f18c4880d3247c03441419e16147c0b88475012a1e5c5fe85a1180104e6052816901ed03a61de8231014a04e407480f7053607540a340e981d603a4052856d023a04e426583f104c614642318141209e070428e40d18abe2f8202dc31900a900fe3338225089e117a000c7a1078203440d5803f09961a1435a805b00023c6a041c567010505762dd815c83370eac11741978fce179a0c7c79f0a49049e1d8812680cb1aa4032404b8a9e012a0c5c5e50cd904f629e81d281a3034409e401586ee00520c3c5eb080d011e16a80468307087c79f4169814a15b41f6816908ba116c23141818c3a1d120bcc06305e62eb209cc139039d05d62f7882700be16da0b5c2bf06920612048c0a50ada0fb431f85ab0d5a0cac048411782ce3b32041c0a507da11743d084db0b8a0acc0b48413022e05d40414169814a0fb4159845d082604720b1c56d0545052e2328bae821f043c5b082f31699043e02f814b185a043c5ee41578d5a055a0afc2f3187105662748bfc810716ac2cb846d010504de2d9846a81b3165406c400d923e249c78587fd03023c2c3cb81710306062c006408d86c20b1c0e6813704a206a400e80e90119055e373871a8287050c61b40b9846e03a423680cf017105462f085e302d103960728494829b10ac777414b872e167c0bc413d84620e7c17b40cb8ec61d7406541338fc60b7a096c0d502bd048e2dc8573097e086204dc09b0619048648f892503c2215415e819b04c1011e3f381210b36011c0318acf0b721f6c62988d308ae119478588e10c2e172a090c047024218e2023c7e7008d0176749840e808f048c090805d00c604b402382a904f6179c2e281331066209c02f85ef0296160a099c2a90279011e264812d0266011c13d85830b8a052e25d814900161b1c3b0875b03221c6a023c5b9088e11bc25d83cf0ae63134785855f008d04ce09681330bce17bc02f88251e1604f62b98582826704b4223846f079e15cc8218142825b18dc22381e882471f9c02e81110fa2111c56b41218fce048402e87db0416314a090c12100ba018c105827b025a1f9c1058583076e16e40708573106620dc785882710ba2384091412d873e1b2406a80c7003d048e105827b1d2a17dc2f385330bde0c2c276817901760424093812d05661f6c09182eb184d04b629987db18962c842af83610146172c07b84bf184e199c29f871c824f08b41528ee88247158c613412180ba082c088c7e70b390176031805d0fc612c202ec7e305be1f9c0e588d3189216642af81110b721844260805c8223072c29e8e95180e0e842d7803b0f6a1a84308860f0bf215cc24588370d8e09fc326885d0516052c58f41038abe29f2037c72f09aa1d3c161806e80c703ec088400d80c600340bc40fb820603ec090810111a61f9c3e88baf175a2edc0a28317173d03ee0818101088e03ea090c7e7156d04463f38b9a82071f9c2ed41018fce15f207dc7e70bb903d63f18be681e31f445f540e78242401a06fc559092503766008503163503662c9810081a7) (q (ReplayFast.packedGroup 6 0x36424d403980020094540802f00622d945688bb1076e003c62b816f05b22f92018c00117622b445f28c4f001600040078c57033e00040188c3100b601140694031800227c45f28c4f001e315c3998c3d08ce03842de85a90f2e05bc05f8572804b0004012800f0071009601f802f0002003c01d804d0002003c01d80470002003c01d8049047e1f740e58f17005a1b9c00285890afe2cfc02c8031004901363ee8ae301e63062025c755025e02d2023c0470fba155464840478002011a024c00106a6003c3ee8ae317aa11dc64340478fba2a7a01dc001007500fe3f2802b007e000401c403f800200fc019802b0fba326c54f8b97193e2b8c0008353071615540798c91183200046438187008a31ec02380a501d22f542b988331e16209c44a8649033602ec59f80f70cce150422740478002321c636855b08063f7c25c81171dd501161df86b101aa02c40e287b2807f0004015803b8fba2fe201cc7dd192d00ce3dc802f84f600ae000800e805300cc0258029087610dc7704029888610f2013c001031a2f941aa8b1c8033000419f401580021f745ea401380021f7457140058dce0f04002400b800230140798ad080070d1c0014005830e07341af829d013e08dc04c400387160aea000c7e7000a04f413d800108de176401d85f504163f243e88ad7000600ac04885630989000e3e885d901e204f4024850f0496000c0f38825181613145918f0b015615cc5db40018002001413d813d03d2002c07880470052234c2fa80490bb23f242af804d08dd002e00281e904f604f43e88a87001616b456b802f02862094785846f000a09ec09e85ad005e17d43e8857300f62edc342801880171f4454382d50b3601242a4850f06b6209c2ba8038800b1f9c00281cb0002002c00a801301ea064c0234013802a0004002800b0396175409985b90fc6184c0098047031e234c308860f0a96013200ac001000a002c74a85c503961f8c309841f049605a42d684db03ca15a41e687b10e6e060c050400b8fc63142002c7e70002002c00284df002a151c223806317be2afc2da85731066209c0138045038e0c9401d86ad06e20d945a68a6f0a4e05840eb4027888e2f740ce819501a100565f180470052082c469813716c630bc22b8c3b009a29fa005c0010016137c00a8027038e0c9435683710115009e00a8e950b8a151c0ca82d50b6a00fc0288393004e013c4128f0b00ae2ffc1258c3880af13242b985230c0e2eaa027c4c9021e05ec1d1804e80a329e45328a7b0206067201fcac3149a092c5664015802a01146228acf14fe0bcc125882518063c2c267814a802b29fc617859b09be04dc61d84bb002a16b40178b63159e013402f807b01be20943428f0b079615440a5401588ae03fc622400b832e14cc00580010c56151c0808111000218ac2e282d50b0615cc419882705e60e0c2f4810909b615a404185d1082a3f5409f83de801700043158547020218dc0888395032e160c22685c50976052400585730d8e1d843ad88331ea2209c0ba837106f605ec0c88f08800b00fc3158547008d000e25f855c8003001409e87e3000600140e5801311a600140308559002a072c00180130002183c1d086130c2216cc099804d0baa05442d780510f62107c39c83b3025e02bc0a9805680271f9c5f340038fc6001400a8133039616cc308861301e6107c001860f002605542ea85590099004e30881cb078216cc2ac804d0baa16bc03082050e5610643d886b3034e207c3d980af0b12004a030c7e702d101362cf80c2802b1f9c3f18014804f238c08e882702be2f7a00ac0050a7a001430880050b66009c5418bb3009a301c5698559077e00542cf879f0ae6048c0ce8833184a175441380a500762d9c27284ed021202ec0b1816905e62f9c16383a1070e1ed405980f6809b00140138ad3012a20d479b812f0b661d5473380f30be205a2020c3b703a1009e2ab80058fce009c0208005041607a446984a90b66147c22b85d9009a17d401480fb08de06741f1404d841607a402f88270073238c26340058fce0012015c5ad0d5a106402684c507da3c1c015865d0e3d00160208027007216b401785d90bea018404880a50ada07a4062805f105622cc03385c9000a199c38f848508c5019e01385d9008200e4030809103d216b401785f500be209c471859f0b66131a030c0410072009c2ec85b30a3e037c262804d8b5a00bc2fa806103d2013425f846e809b16b435684190e6e167c01785f50b96238c413871b0e3e13b4320804c80c3167c1cc400581e217d40308199000a06d477c85e10bc60f2a030c7d1164500e602080270a3e00e42d786ad08321cac22b80490bb2134c03340398082009c28f84570092134c2ec80610bea00e4395806787aa03c2030c0270bb201240f480c50fa2106c5f540498fa23132020c02704f500fe3f38576806b056c38d40278fce00fc01a84df0082167c01381c70d5a082c1928371071201141b281d700c202ec0bd88251e1615cc0ab8bad0aaa018a013c5590b3e16cc013804902fa16b4469802f02b2172c0338bfd01e62f72033c8d302fa12ec5ff80f317bd009e2d984cf07821b9c78b857f005e05642e585fb0e3a1544333802706ea0412024c5590b3e16cc024831700c204742e584bb185a15545ee4061987215545ef40498092) (ReplayFast.packedGroup 6 0x7c13840138fba043a000c00100a201ec1528062800b0074018802b006a010c002802b077e038c072801500263a540c38025058e0d741cf80470ae620cc41380e902120a0401d80171ec9011e3ee80588087038c05f8015002603e41f5864b00b100ee1ae83bf00861d8c0ec80530075010e1df817f213a005e0ee875d058e0efc05680170dbe01fa01dc39f06ba0b1c3d080db03be0bf403a85ed0466085c08d80cd02ed0016002803b01c900d600e808d009900c601a80e50dce00c201ac01d006a03540728e9504121ac406c8025013a071407a835d01cd00d600e83bf01ca3a540c3802506ba00c401a909d1eca1ecc110806b012603dc0e28085029e010a01ac0e500621b7c1ae81871d2a00ac3ae80ad02b6019407a871f0c4e126415c86630c36033c08a811f000203cc04d856f01520802018c187103e1d7401a402d8cc6023a013c0bb0121007600e800581ca3a540078005004e013200ec0e5003a1b9c0c3802d0eba00d4018401d813e0d74163802b00920efc07180e5030e011c03d839f01be20cc4138091047a02ec0848293018e401c22c81b7002e06bc11980ad014e019c03e801c808f0b540718051045a08fc015805701ca027c1db80490b520e6c3cb830901be024402380c5106603041298827124208f43d580fd0e62044c3968070809b00ac07180e5030e00b4373875d006a00c400983ad009a03cc0d580bf094a1f74040404d894608e4088871c808f05c412f403187821b9c2a380730056012404c805b0b4e015c233809f02e2029478b857f0b1200b4018807b00321a4c02f80b300c2086c412882b009a1cac78588b30e361c743308551012a122424e80b507b6011c04487330a3603ac19b8117011500c62a380a5005a1b9c01881ab015502ce2d3805f05e202e2055c00b011502a60548dff01563af2054c0a9016637f2043c087010503b63ee809e81b70efc163810081a7034c03140c580ae027c028807b00560314048813101761b1c0c381b9103e07143ae815a81a701ec05a809f00a2015c070812710be20e406e40c99e16037a062c07b013218c402840b9818a1a4c243404d89720132059c441009902be2ad804c815710bc02640a9884e0132053c3bf01fd00ee1af803a8143029c0e1406785a2041a022c5f3031500362d4800c802f011400b4001800203241558066812f3ffc26d817280ef01dc7d3407f8b2a025a030c05b0092026402b80a501621e5c03f806100790246024809f007a410c06e4021828e09aa00dc021003603b2014c02908c60132043c4030099021614b827e80871184021804c810714c42ba852e809b013404840798d3e1b7c38d404d80561f7402640618b422092027c7dd00a100c609a80e48033034c04c400981520c4a001c02b01660394001800900320184024834b015e028413d80fb026a0abc04040198012012405980a306c20d3405780a10eaa013c0978095106a21fc79b8059000e05740de81c30099002602480b9009e0e3c06180b30752006403080a30012036c0188081045a0a9c0958895069a04a2018c361056e021403c84aa801302cc061801900c20d84051816f00b215cc07088390012020415b8031010e068c1818e93009a07bc1a683fb1c9637b42128e4880130a9c67c800880330e3c24180ef1129000e01580490166039404180190206028405780c301720afc02483a9009e1f4c206804b0156171402c8573000620d443f831d063e049417a40038ad205bc15f838b075215cc07085c1106620dc41a8f0b0ff621fc44a800304ee09f4436857b096e100419140af8a8e02ba081c02b0092147c01240af8fa6012a044c3c1015e0222080c1db0591010e02181030202041470941178232150a088c65f0b9d043e045805b016a092c0584105820610a470d41038086040421f84271c2904062218441029903fe056833a8087010c2188445085e3bb2073c0ad040503361cf81af01cd032e0658051076e027a03ac3311df500ee01d81a30062144406680750ca90236015835306ae1f74030808d010501c63fa807081f702e41c783a9035a013a07cc0810fba01ea07ac6190c3e1c7a074c23d01d103ce03087dd00c503c602881bf016902fe3ee80be81c700ac07180b881df3c2c2b980588127024c05181de81d3115405f40e58056072a071c7dd00b5037e3ee80dd80a215cc02b40d981aa1ac424c4001800205b2069c0010ca5034600083808197000407740c980022d2a061c00117a902fe0008c7a8173000454f40b580023012059c001183102c60008c468157000464840a58002313a050c001192d027e0008ad08133000461840918002308a045c00117c9020e0008bf8810300045cb407b80022d92033c00115ed018e0008b1c80c3000459f405b80022a0202cc001190d015e0008c3c80a300045d8404f80022b8a026c00118d9012e0008c9e8093000462b4047810203e415040458f461e94011403f9cba397c0f88dee8077068c1cf8f2701c6401a01cc371209500c61cf8361034a06840e4865f05960642007c001004a2a04017803116ca2ec4568800f18ae1e5c0b78c4f17ca00e46028381009500e60008025187a00bc1df8be5001e315c3998a8100622d941d28ad117620edc2d4879702de313c01c8c310aaa15cc62388330b56209c49083e90ba60f9c15e80bb0d0a)))) (q (q (ReplayFast.packedGroup 4 0x20d443f811f060a0c040d183450065002e01780e3000e1b9c00a802b004e031a003c02f0e361c7430a8685000a000c3cb80150026027c05a81710766038c1cd85a9000e151c7a8853b00a20de41b880790d3a01ec00c8099045a02dc031800b01161ccc1ce806880171e5c08f8361060204841a04007800a1c740098015016a027c052812f0eaa001c2bf8f170f8e1f04028800f06f20dc4321876d0e4a047c180834506c2018c0128056800f005400280b5014a1d5404f812f0b7a000c38d801301c616a41cd83b309ce1a14055800b012a13dc08f800d106620d43d5882710fe3cdc39587850f0600f40038321010614b401b81bd058201b426881130a2e20640b38165029e23a47308e5f007e1b7201dc001042500ce1e98062800b0014017401580661f740158015009500d644882f90e3d00c617181810e3d00963198572803f1b9c36f800f0b8a15a426d801d83fe04fa00bc04f0185004e0028013002a03b43ee80b1014a051405a4015800a000a009c0131d2a000a009c0e3002e004c07680050b520e6c2e287dd016a015c1d98731003a20cc41b8839104e248442e806f007a08f43d580bb021604343428f1700a2038400f807b073e031c00a401f817a094c348868904920624144401d9e2e037200bc7dd0161004e74a8012802b) (ReplayFast.packedGroup 3 0x3aa472285c509b600c4392801100361ecc01a837100ee0082006c005002a02d2004c005002a02d40068001000e00bc37380130012028c007801f0ad203d43318028801b0004003802f0dce001400a896500aa002e015801706c600ec031400180160054003802f0dce004c0028001014a17142b484db00ba034c2e286df01460d84050802d0039000600a809f000e00bc373805100ae0384005807b045a001406580b50d8e04bc3aa80d7008220dc41a800110ba3cdc1b0828f037a028405780868017001c01786e30dbe1b9c0098005002a0e7c04f80b500a2015c070800b00460b2c39d8481008a1d34052812f01ae)) (q (ReplayFast.packedGroup 2 0x3cec04b82d708f100360048007005e1b9c0158001002e00140018797002a027c05a80cb011602641ca80f902e21ccc15f822d0941002e000801501160034003802f0dce00144b28001002a002c00280030e660054003802f0dce001403180f100ae00ac0008017013e03841b1800d12ca004c1a4816b014a) (q (ReplayFast.packedGroup 1 0x5404f80b500ae03440458099072a1ccc15f80e10b4a0614052800f0d0a1eac064891e801f171436f87a10e3e198c3338111050607fc1bc837d0072) (ReplayFast.packedGroup 0 0x1ca00340058009000e00bc373802b0002005c00980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35033 : (runProg 6 (evenMask 217) (s35033,get4 s35033 0) p35033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R Z4547 u96 96),Z1003,Z1003⟩,⟨Z1765,(R Z5656 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R Z6822 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1158,Z1158⟩,⟨Z1943,(R (R Z5823 u103 103) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7517,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5332 u103 103),Z1356,Z1356⟩,⟨Z2162,(R Z6138 u104 104),Z2162,Z2162⟩,⟨(R u64 Z2849 64),Z7844,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4299,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),Z5479,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z6482 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,Z4618,Z1035,Z1035⟩,⟨Z1820,(R Z5711 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3635,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),(R (R Z5186 u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1978,Z5875,Z1978,Z1978⟩,⟨Z2768,(R (R Z7570 u88 88) u104 104),Z2768,Z2768⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1383,(R Z5371 u96 96),Z1383,Z1383⟩,⟨Z2197,Z6214,Z2197,Z2197⟩,Z2893⟩,⟨⟨Z908,(R Z4351 u112 112),Z908,Z908⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z4703 u112 112),Z1096,Z1096⟩,⟨Z1836,(R (R Z5730 u96 96) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z7091,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z264,Z3690,Z264,Z264⟩,⟨(R u29 Z1266 29),(R (R Z5242 u79 79) u112 112),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨Z2784,(R (R Z7660 u88 88) u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4146 u78 78) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1411,(R Z5411 u112 112),Z1411,Z1411⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,Z2991⟩,⟨⟨Z953,Z4408,Z953,Z953⟩,⟨(R u93 Z1594 93),(R Z5554 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2397 45),(R Z6622 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3543,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1120,(R Z5096 u78 78),Z1120,Z1120⟩,⟨(R Z1869 u104 104),(R Z5753 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,Z7349,Z2666,Z2666⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨Z1326,(R (R Z5303 u79 79) u112 112),Z1326,Z1326⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z7748,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z607 76),Z4258,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1453 76),(R Z5457 u96 96),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 Z2256 60),Z6414,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3042⟩,⟨⟨Z986,(R (R Z4523 u96 96) u103 103),Z986,Z986⟩,⟨Z1729,(R Z5601 u96 96),Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1007,(R Z4552 u96 96),Z1007,Z1007⟩,⟨Z1787,(R Z5661 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3593,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1169,(R Z5148 u78 78),Z1169,Z1169⟩,⟨Z1949,(R (R Z5831 u103 103) u112 112),Z1949,Z1949⟩,⟨Z2743,Z7524,Z2743,Z2743⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨Z1360,Z5340,Z1360,Z1360⟩,⟨Z2176,Z6154,Z2176,Z2176⟩,Z2856⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4319,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R (R Z5483 u103 103) u112 112),Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R Z6502 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R (R Z4632 u103 103) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1824,(R Z5716 u96 96),Z1824,Z1824⟩,⟨Z2575,Z6953,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z187 76),Z3645,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1205,(R Z5198 u79 79),Z1205,Z1205⟩,⟨Z1984,Z5931,Z1984,Z1984⟩,⟨Z2772,Z7585,Z2772,Z2772⟩⟩,⟨⟨Z525,Z3879,Z525,Z525⟩,⟨Z1391,(R Z5377 u112 112),Z1391,Z1391⟩,⟨Z2210,Z6238,Z2210,Z2210⟩,Z2942⟩,⟨⟨Z923,(R Z4379 u96 96),Z923,Z923⟩,⟨(R u29 Z1554 29),Z5531,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),(R Z6571 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z4708 u112 112),Z1105,Z1105⟩,⟨Z1847,(R Z5734 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7118,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3713,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u8 8),Z6010,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2792,(R Z7689 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4171 u78 78) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u60 Z1417 60),(R Z5423 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2239,Z6368,Z2239,Z2239⟩,(R Z2996 u124 124)⟩,⟨⟨Z960,Z4436,Z960,Z960⟩,⟨Z1659,(R Z5562 u103 103),Z1659,Z1659⟩,⟨(R u64 Z2452 64),Z6642,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3550,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5107 u78 78) u103 103),Z1140,Z1140⟩,⟨(R u45 Z1886 45),(R Z5774 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2675 u124 124),(R Z7489 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z329 72),Z3765,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1333,Z5314,Z1333,Z1333⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z2828,Z7761,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z611 76),(R Z4272 u96 96),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1474 29),(R Z5462 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2272 76),Z6430,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3047 u124 124)⟩,⟨⟨Z991,(R Z4528 u96 96),Z991,Z991⟩,⟨Z1736,(R Z5606 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z6720,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z4560 u103 103),Z1018,Z1018⟩,⟨Z1799,(R (R Z5682 u103 103) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z6848 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3601,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1186,(R Z5163 u78 78),Z1186,Z1186⟩,⟨Z1960,(R Z5845 u112 112),Z1960,Z1960⟩,⟨Z2752,(R Z7540 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R Z480 u12 12),Z3840,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1368,(R Z5347 u112 112),Z1368,Z1368⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,(R u64 Z2860 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5489 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z4656 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z5720 u96 96) u112 112),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6982,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3674,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1214,(R (R Z5211 u79 79) u96 96),Z1214,Z1214⟩,⟨Z1998,Z5958,Z1998,Z1998⟩,⟨Z2776,(R Z7636 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z533 u12 12),Z3883,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1400,(R Z5385 u112 112),Z1400,Z1400⟩,⟨Z2214,Z6258,Z2214,Z2214⟩,(R u60 Z2958 60)⟩,⟨⟨Z927,Z4386,Z927,Z927⟩,⟨(R u29 Z1564 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6586,Z2382,Z2382⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R (R Z5077 u78 78) u96 96),Z1109,Z1109⟩,⟨Z1854,(R Z5739 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7165,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3729,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1299 93),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z2804,(R Z7705 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4211 u79 79) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1424,Z5436,Z1424,Z1424⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,(R u60 Z3005 60)⟩,⟨⟨Z969,(R Z4470 u96 96),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5572 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),Z6662,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R (R Z5122 u78 78) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5791 u103 103) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2679 u124 124),Z7495,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3793,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1346,(R Z5319 u103 103),Z1346,Z1346⟩,⟨Z2152,Z6102,Z2152,Z2152⟩,⟨(R Z2836 u103 103),Z7789,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4278,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5466,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z6450 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z995,(R (R Z4533 u96 96) u112 112),Z995,Z995⟩,⟨Z1753,(R (R Z5627 u103 103) u112 112),Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R Z6794 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z4602 u112 112),Z1025,Z1025⟩,⟨Z1815,(R Z5700 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2551 113),(R Z6857 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3618,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1194,(R (R Z5173 u78 78) u112 112),Z1194,Z1194⟩,⟨(R Z1973 u104 104),(R Z5856 u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2760,(R Z7544 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨Z1377,(R (R Z5365 u96 96) u103 103),Z1377,Z1377⟩,⟨Z2186,Z6194,Z2186,Z2186⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z894,Z4336,Z894,Z894⟩,⟨(R u29 Z1509 29),(R Z5502 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z6538 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z4694 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,(R (R Z5725 u96 96) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z7029,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3680,Z244,Z244⟩,⟨(R Z1226 u8 8),(R (R Z5227 u79 79) u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2031,Z5978,Z2031,Z2031⟩,⟨Z2780,(R Z7645 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z541 76),(R Z4126 u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1407,(R Z5396 u103 103),Z1407,Z1407⟩,⟨Z2225,Z6278,Z2225,Z2225⟩,Z2979⟩,⟨⟨Z933,Z4396,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5542,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),(R Z6606 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3211⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z1116,(R (R Z5083 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1864,(R (R Z5746 u96 96) u112 112),Z1864,Z1864⟩,⟨(R u60 Z2648 60),Z7285,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3738,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R Z5280 u79 79) u112 112),Z1316,Z1316⟩,⟨(R u45 Z2096 45),Z6050,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2810,(R Z7733 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4236 u79 79) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R Z1434 u12 12),(R Z5443 u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u60 Z2248 60),Z6394,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3025⟩,⟨⟨Z982,(R Z4496 u112 112),Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6681,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R (R Z5139 u78 78) u96 96),Z1153,Z1153⟩,⟨Z1935,(R Z5807 u112 112),Z1935,Z1935⟩,⟨(R u113 Z2708 113),(R Z7506 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1351,Z5328,Z1351,Z1351⟩,⟨Z2157,(R Z6123 u88 88),Z2157,Z2157⟩,⟨(R u64 Z2845 64),(R Z7810 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4294 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5474,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2307 45),(R Z6466 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z999,(R Z4538 u96 96),Z999,Z999⟩,⟨Z1759,(R Z5645 u112 112),Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z6810 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1004,(R Z4548 u96 96),Z1004,Z1004⟩,⟨Z1770,(R Z5657 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6823 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z139,Z3586,Z139,Z139⟩,⟨Z1160,(R (R Z5144 u78 78) u96 96),Z1160,Z1160⟩,⟨Z1946,(R Z5827 u103 103),Z1946,Z1946⟩,⟨Z2731,Z7520,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5334,Z1357,Z1357⟩,⟨Z2165,Z6142,Z2165,Z2165⟩,⟨Z2850,Z7846,Z2850,Z2850⟩⟩,⟨⟨(R Z748 u16 16),Z4314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1496 93),Z5480,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R Z6486 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),(R Z4628 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,(R (R Z5712 u96 96) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z6947 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3639,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1199 u88 88),(R Z5193 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1980,Z5899,Z1980,Z1980⟩,⟨Z2769,(R Z7571 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z510 u78 78),Z3875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1384,(R Z5372 u96 96),Z1384,Z1384⟩,⟨Z2198,Z6218,Z2198,Z2198⟩,Z2916⟩,⟨⟨Z920,(R Z4352 u112 112),Z920,Z920⟩,⟨(R u93 Z1535 93),(R Z5524 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6558,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,(R Z4704 u112 112),Z1098,Z1098⟩,⟨Z1837,(R (R Z5731 u96 96) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7095 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z265,Z3691,Z265,Z265⟩,⟨(R u29 Z1267 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,(R Z5998 u104 104),Z2041,Z2041⟩,⟨Z2785,(R Z7667 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z554,(R (R Z4147 u78 78) u96 96),Z554,Z554⟩,⟨Z1412,Z5418,Z1412,Z1412⟩,⟨Z2236,Z6359,Z2236,Z2236⟩,(R Z2993 u124 124)⟩,⟨⟨Z954,(R Z4426 u96 96),Z954,Z954⟩,⟨(R u64 Z1621 64),Z5555,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u45 Z2398 45),Z6630,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1121,(R (R Z5097 u78 78) u112 112),Z1121,Z1121⟩,⟨(R Z1870 u104 104),Z5754,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2667,(R Z7362 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R Z321 u8 8),Z3759,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1327,(R (R Z5305 u79 79) u112 112),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6070 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z7749,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4260,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5458 u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u60 Z2259 60),(R Z6418 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3043⟩,⟨⟨Z988,(R (R Z4524 u96 96) u103 103),Z988,Z988⟩,⟨Z1730,(R Z5602 u96 96),Z1730,Z1730⟩,⟨(R u113 Z2507 113),Z6694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,Z4553,Z1008,Z1008⟩,⟨Z1788,(R Z5662 u96 96),Z1788,Z1788⟩,⟨(R u49 Z2528 49),(R Z6840 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3594,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1170,(R (R Z5152 u78 78) u112 112),Z1170,Z1170⟩,⟨Z1950,(R Z5834 u103 103),Z1950,Z1950⟩,⟨Z2746,(R Z7531 u104 104),Z2746,Z2746⟩⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,⟨Z1362,Z5342,Z1362,Z1362⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,(R u64 Z2857 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4326 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5484 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6506,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z4636 u103 103),Z1042,Z1042⟩,⟨Z1825,(R (R Z5717 u96 96) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z6955,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3647,Z194,Z194⟩,⟨Z1206,(R Z5199 u79 79),Z1206,Z1206⟩,⟨Z1985,Z5935,Z1985,Z1985⟩,⟨Z2773,Z7598,Z2773,Z2773⟩⟩,⟨⟨Z528,Z3880,Z528,Z528⟩,⟨Z1394,Z5378,Z1394,Z1394⟩,⟨Z2211,Z6242,Z2211,Z2211⟩,Z2946⟩,⟨⟨Z924,(R Z4380 u96 96),Z924,Z924⟩,⟨(R u29 Z1555 29),(R Z5533 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6574,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R (R Z5057 u78 78) u79 79),Z1106,Z1106⟩,⟨Z1848,(R Z5736 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7119,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3715,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u8 8),Z6014,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2797,Z7690,Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4172 u78 78) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1418,(R Z5426 u112 112),Z1418,Z1418⟩,⟨Z2240,(R Z6370 u104 104),Z2240,Z2240⟩,(R Z2998 u124 124)⟩,⟨⟨Z962,(R Z4450 u112 112),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3551,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R (R Z5110 u78 78) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5779 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),Z7490,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3767,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1335,(R Z5316 u96 96),Z1335,Z1335⟩,⟨Z2146,Z6086,Z2146,Z2146⟩,⟨Z2831,(R Z7769 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z615 76),Z4273,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1477 29),(R Z5463 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2277 76),Z6434,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R Z3048 u124 124)⟩,⟨⟨Z992,(R Z4530 u96 96),Z992,Z992⟩,⟨Z1737,(R Z5607 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R Z6736 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z4572 u112 112),Z1019,Z1019⟩,⟨Z1800,(R Z5688 u112 112),Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z6849,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3613,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1187,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1187,Z1187⟩,⟨Z1969,(R Z5846 u112 112),Z1969,Z1969⟩,⟨Z2754,(R Z7541 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u12 12),Z3854,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1369,Z5353,Z1369,Z1369⟩,⟨Z2183,Z6182,Z2183,Z2183⟩,Z2867⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5494 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6522,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R Z4674 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R Z5721 u96 96),Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R Z6984 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u8 8),(R Z5213 u79 79),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1999,Z5962,Z1999,Z1999⟩,⟨Z2777,(R Z7637 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z534 u12 12),Z3884,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1401,(R Z5391 u103 103),Z1401,Z1401⟩,⟨Z2215,(R Z6262 u104 104),Z2215,Z2215⟩,(R u60 Z2959 60)⟩,⟨⟨Z930,Z4388,Z930,Z930⟩,⟨(R u29 Z1565 29),(R Z5538 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6590,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R Z5078 u78 78),Z1111,Z1111⟩,⟨Z1858,(R Z5741 u96 96),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7207 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3733,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1304,(R (R Z5264 u79 79) u96 96),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2805,Z7716,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4212 u79 79) u96 96),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u60 Z1426 60),Z5437,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,(R u60 Z3006 60)⟩,⟨⟨Z970,(R Z4471 u96 96),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),Z6666,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R (R Z5127 u78 78) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5792 u103 103),Z1924,Z1924⟩,⟨(R Z2680 u124 124),(R Z7501 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3794,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1347,Z5320,Z1347,Z1347⟩,⟨Z2154,Z6114,Z2154,Z2154⟩,⟨(R Z2839 u103 103),(R Z7797 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4280,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5468 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R Z6454 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z3054 60)⟩,⟨⟨Z996,(R (R Z4534 u96 96) u112 112),Z996,Z996⟩,⟨Z1754,(R Z5633 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6798 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R Z4603 u112 112),Z1029,Z1029⟩,⟨(R Z1817 u103 103),(R Z5701 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3620,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R Z1195 u88 88),(R (R Z5178 u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5864 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2762,Z7553,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z499 76),Z3866,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1380,(R Z5366 u96 96),Z1380,Z1380⟩,⟨Z2187,Z6198,Z2187,Z2187⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z904,(R Z4338 u103 103),Z904,Z904⟩,⟨(R u29 Z1510 29),(R Z5510 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6542,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R Z4695 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,(R (R Z5726 u96 96) u103 103),Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z7082,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z3682,Z247,Z247⟩,⟨(R Z1227 u8 8),(R (R Z5230 u79 79) u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2032,(R Z5982 u88 88),Z2032,Z2032⟩,⟨Z2781,(R Z7646 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u76 Z542 76),(R Z4130 u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1408,(R Z5403 u112 112),Z1408,Z1408⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,Z2982⟩,⟨⟨Z934,(R Z4402 u112 112),Z934,Z934⟩,⟨(R u29 Z1569 29),(R Z5543 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2393 45),(R Z6610 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,(R (R Z5091 u78 78) u96 96),Z1117,Z1117⟩,⟨(R Z1865 u104 104),(R Z5748 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2651,(R Z7312 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨Z1321,(R (R Z5286 u79 79) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z6054 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2811,Z7734,Z2811,Z2811⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4254,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1441,Z5445,Z1441,Z1441⟩,⟨(R u60 Z2250 60),(R Z6402 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3037⟩,⟨⟨Z983,(R Z4516 u96 96),Z983,Z983⟩,⟨Z1712,(R Z5593 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2498 49),Z6682,(R u49 Z2498 49),(R u49 Z2498 49)⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1154,Z1154⟩,⟨Z1936,(R Z5809 u112 112),Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z7514 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3809,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R Z5329 u96 96),Z1353,Z1353⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨Z2846,Z7825,Z2846,Z2846⟩⟩,⟨⟨(R Z695 u16 16),(R Z4295 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5475,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2309 45),(R Z6470 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z1000,(R Z4539 u96 96),Z1000,Z1000⟩,⟨Z1761,(R Z5646 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6811,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R Z4550 u96 96),Z1005,Z1005⟩,⟨Z1782,(R (R Z5658 u96 96) u112 112),Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z6829,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z1165,(R (R Z5146 u78 78) u96 96),Z1165,Z1165⟩,⟨Z1947,(R (R Z5828 u103 103) u112 112),Z1947,Z1947⟩,⟨Z2734,Z7522,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R Z5335 u112 112),Z1358,Z1358⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,Z2853⟩,⟨⟨Z750,Z4316,Z750,Z750⟩,⟨(R u93 Z1497 93),(R Z5481 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6494,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1038 u88 88),(R (R Z4630 u103 103) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1822,(R Z5713 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6948,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3641,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1202,(R Z5194 u79 79),Z1202,Z1202⟩,⟨Z1982,(R Z5907 u88 88),Z1982,Z1982⟩,⟨Z2770,(R Z7572 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1385,Z5373,Z1385,Z1385⟩,⟨Z2199,Z6222,Z2199,Z2199⟩,(R u113 Z2921 113)⟩,⟨⟨Z921,Z4354,Z921,Z921⟩,⟨(R (R Z1552 u78 78) u96 96),Z5526,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2337 45),Z6562,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z4706 u112 112),Z1099,Z1099⟩,⟨Z1838,(R Z5732 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z7096,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3707,Z267,Z267⟩,⟨Z1278,(R (R Z5253 u79 79) u112 112),Z1278,Z1278⟩,⟨Z2042,Z6002,Z2042,Z2042⟩,⟨Z2786,(R Z7680 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4148 u78 78) u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,Z5421,Z1413,Z1413⟩,⟨Z2237,Z6362,Z2237,Z2237⟩,(R Z2994 u124 124)⟩,⟨⟨Z957,(R Z4427 u96 96),Z957,Z957⟩,⟨(R u64 Z1624 64),(R Z5559 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2420 109),Z6634,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R Z5104 u78 78) u96 96),Z1127,Z1127⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨Z2670,Z7381,Z2670,Z2670⟩⟩,⟨⟨(R Z323 u8 8),Z3761,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,(R (R Z5306 u79 79) u112 112),Z1329,Z1329⟩,⟨(R u109 Z2128 109),Z6074,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2820,Z7750,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4261,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u29 Z1470 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2264 u12 12),Z6422,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3044⟩,⟨⟨Z989,(R Z4526 u96 96),Z989,Z989⟩,⟨Z1734,(R (R Z5603 u96 96) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6702,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z4556,Z1009,Z1009⟩,⟨Z1789,(R Z5667 u112 112),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6841,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3595,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1172,(R Z5158 u78 78),Z1172,Z1172⟩,⟨Z1956,(R Z5838 u112 112),Z1956,Z1956⟩,⟨Z2750,Z7532,Z2750,Z2750⟩⟩,⟨⟨Z477,Z3824,Z477,Z477⟩,⟨Z1363,Z5343,Z1363,Z1363⟩,⟨Z2178,Z6158,Z2178,Z2178⟩,(R u64 Z2858 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4327 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5487 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6510,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨(R u29 Z1044 29),(R Z4654 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R Z5718 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2577 49),Z6957,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R (R Z5203 u79 79) u112 112),Z1210,Z1210⟩,⟨Z1987,Z5939,Z1987,Z1987⟩,⟨Z2774,(R Z7605 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z529,Z3881,Z529,Z529⟩,⟨Z1395,Z5380,Z1395,Z1395⟩,⟨Z2212,(R Z6246 u88 88),Z2212,Z2212⟩,(R u60 Z2947 60)⟩,⟨⟨Z925,Z4382,Z925,Z925⟩,⟨(R u29 Z1556 29),(R Z5535 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6578,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R (R Z5062 u78 78) u79 79) u96 96),Z1107,Z1107⟩,⟨Z1852,(R Z5737 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2614 113),Z7138,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3716,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u8 8),Z6018,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2801,(R Z7697 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4196 u79 79),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u60 Z1420 60),(R Z5432 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,(R Z6372 u104 104),Z2241,Z2241⟩,Z2999⟩,⟨⟨Z967,(R Z4451 u112 112),Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5565 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6654,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R Z5114 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5781 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,(R Z7493 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3773,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1342,Z5317,Z1342,Z1342⟩,⟨Z2150,Z6090,Z2150,Z2150⟩,⟨(R Z2834 u103 103),(R Z7770 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z618,Z4275,Z618,Z618⟩,⟨(R u29 Z1479 29),Z5464,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u76 Z2283 76),Z6438,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R Z3049 u124 124)⟩,⟨⟨Z993,(R Z4531 u96 96),Z993,Z993⟩,⟨Z1749,Z5608,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6737,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z4590 u103 103),Z1023,Z1023⟩,⟨(R Z1812 u103 103),(R Z5693 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6850,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3614,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1192,(R (R Z5168 u78 78) u103 103),Z1192,Z1192⟩,⟨(R Z1971 u104 104),(R Z5853 u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2755,(R Z7542 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z488 76),Z3856,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1370,(R Z5358 u112 112),Z1370,Z1370⟩,⟨Z2184,(R Z6186 u88 88),Z2184,Z2184⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4333,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5499 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6526,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z4675 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R Z5723 u96 96),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z6990,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u8 8),(R (R Z5217 u79 79) u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2001,Z5966,Z2001,Z2001⟩,⟨Z2778,(R Z7643 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z536 u12 12),Z3885,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1403,(R (R Z5392 u103 103) u112 112),Z1403,Z1403⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,(R u60 Z2962 60)⟩,⟨⟨Z931,(R Z4390 u103 103),Z931,Z931⟩,⟨(R u29 Z1566 29),(R Z5540 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2384 45),Z6594,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5079 u78 78),Z1112,Z1112⟩,⟨Z1859,(R (R Z5743 u96 96) u112 112),Z1859,Z1859⟩,⟨Z2628,Z7245,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z289 72),Z3735,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,(R (R Z5266 u79 79) u96 96),Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z6038,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2807,Z7725,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4234 u79 79) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u60 Z1428 60),(R Z5438 u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2245 60),Z6386,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3009 60)⟩,⟨⟨Z979,(R Z4494 u112 112),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),Z6674,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R Z5133 u78 78) u112 112),Z1148,Z1148⟩,⟨Z1925,(R Z5797 u112 112),Z1925,Z1925⟩,⟨(R u49 Z2682 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3795,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1348,Z5321,Z1348,Z1348⟩,⟨Z2155,Z6118,Z2155,Z2155⟩,⟨Z2840,(R Z7798 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4282 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z6458 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z997,(R (R Z4535 u96 96) u112 112),Z997,Z997⟩,⟨Z1755,(R Z5638 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6799,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,(R Z4604 u112 112),Z1030,Z1030⟩,⟨Z1818,(R Z5708 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3632,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1196 u88 88),(R (R Z5183 u78 78) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5865 u112 112),Z1975,Z1975⟩,⟨Z2763,Z7559,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z500 76),Z3868,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1381,(R (R Z5368 u96 96) u112 112),Z1381,Z1381⟩,⟨Z2188,(R Z6202 u104 104),Z2188,Z2188⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z906,(R Z4340 u103 103),Z906,Z906⟩,⟨Z1526,(R Z5516 u112 112),Z1526,Z1526⟩,⟨(R u45 Z2332 45),Z6546,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R Z4696 u112 112),Z1091,Z1091⟩,⟨Z1834,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z7083 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,Z3684,Z255,Z255⟩,⟨Z1254,(R Z5234 u79 79),Z1254,Z1254⟩,⟨Z2033,Z5986,Z2033,Z2033⟩,⟨Z2782,(R (R Z7652 u88 88) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z546 76),(R Z4134 u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1409,(R Z5408 u112 112),Z1409,Z1409⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,Z2989⟩,⟨⟨Z936,(R Z4403 u112 112),Z936,Z936⟩,⟨(R u93 Z1590 93),(R Z5551 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2395 45),(R Z6614 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1118,(R Z5092 u78 78),Z1118,Z1118⟩,⟨(R Z1866 u104 104),(R Z5749 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,Z7321,Z2660,Z2660⟩⟩,⟨⟨Z314,Z3741,Z314,Z314⟩,⟨Z1322,(R (R Z5293 u79 79) u112 112),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2812,(R Z7741 u104 104),Z2812,Z2812⟩⟩,⟨⟨(R u76 Z605 76),Z4255,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1442 76),(R Z5449 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2253,Z6406,Z2253,Z2253⟩,Z3038⟩,⟨⟨Z984,(R Z4519 u96 96),Z984,Z984⟩,⟨Z1723,(R Z5599 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z6683,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R (R Z5141 u78 78) u96 96),Z1155,Z1155⟩,⟨Z1937,(R Z5810 u112 112),Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z7515,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,Z5330,Z1354,Z1354⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨Z2847,Z7830,Z2847,Z2847⟩⟩,⟨⟨Z696,(R Z4296 u112 112),Z696,Z696⟩,⟨(R u93 Z1491 93),(R Z5476 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),(R Z6474 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3061 60)⟩,⟨⟨Z1001,(R Z4540 u96 96),Z1001,Z1001⟩,⟨Z1762,(R Z5654 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2521 113),(R Z6820 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,(R Z4551 u96 96),Z1006,Z1006⟩,⟨Z1783,(R Z5659 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2526 49),Z6830,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3591,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1167,(R (R Z5147 u78 78) u96 96),Z1167,Z1167⟩,⟨Z1948,(R (R Z5830 u103 103) u112 112),Z1948,Z1948⟩,⟨Z2742,(R Z7523 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z455,Z3818,Z455,Z455⟩,⟨Z1359,Z5339,Z1359,Z1359⟩,⟨Z2174,Z6150,Z2174,Z2174⟩,(R u64 Z2855 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4318,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R Z5482 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6498,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R (R Z4631 u103 103) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1823,(R Z5715 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R Z6951 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3642,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1203,(R (R Z5197 u79 79) u96 96),Z1203,Z1203⟩,⟨Z1983,Z5919,Z1983,Z1983⟩,⟨Z2771,Z7582,Z2771,Z2771⟩⟩,⟨⟨Z524,Z3878,Z524,Z524⟩,⟨Z1388,(R Z5374 u103 103),Z1388,Z1388⟩,⟨Z2209,Z6226,Z2209,Z2209⟩,(R u113 Z2927 113)⟩,⟨⟨Z922,(R Z4378 u96 96),Z922,Z922⟩,⟨Z1553,(R Z5527 u112 112),Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R Z6570 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z4707 u112 112),Z1101,Z1101⟩,⟨Z1846,(R (R Z5733 u96 96) u112 112),Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R Z7107 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3710,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z5258 u79 79) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z6006,Z2044,Z2044⟩,⟨Z2787,Z7688,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4170 u78 78) u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1414,Z5422,Z1414,Z1414⟩,⟨Z2238,Z6366,Z2238,Z2238⟩,(R Z2995 u124 124)⟩,⟨⟨Z959,(R Z4428 u96 96),Z959,Z959⟩,⟨(R Z1627 u16 16),(R Z5560 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6638,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R Z5105 u78 78),Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R Z5762 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2673,Z7390,Z2673,Z2673⟩⟩,⟨⟨(R Z325 u8 8),Z3763,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1330,Z5313,Z1330,Z1330⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨Z2822,Z7751,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4270 u96 96),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1473 29),(R Z5460 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z6426,Z2270,Z2270⟩,(R Z3046 u124 124)⟩,⟨⟨Z990,(R Z4527 u96 96),Z990,Z990⟩,⟨Z1735,(R Z5604 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6717,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z4558 u103 103),Z1017,Z1017⟩,⟨Z1791,(R Z5675 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2530 49),Z6842,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3596,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1174,(R (R Z5160 u78 78) u112 112),Z1174,Z1174⟩,⟨Z1957,(R Z5843 u112 112),Z1957,Z1957⟩,⟨Z2751,(R Z7539 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨Z1366,Z5345,Z1366,Z1366⟩,⟨Z2180,Z6162,Z2180,Z2180⟩,Z2859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4328 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5488,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),(R Z4655 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,(R Z5719 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R Z6976 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1212,(R Z5204 u79 79),Z1212,Z1212⟩,⟨Z1996,Z5954,Z1996,Z1996⟩,⟨Z2775,Z7625,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,⟨Z1396,Z5383,Z1396,Z1396⟩,⟨Z2213,Z6254,Z2213,Z2213⟩,(R u60 Z2949 60)⟩,⟨⟨Z926,Z4384,Z926,Z926⟩,⟨(R u29 Z1557 29),(R Z5536 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6582,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1108,Z1108⟩,⟨Z1853,(R (R Z5738 u96 96) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R Z7145 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3719,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),(R (R Z5262 u79 79) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z6022,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2803,Z7698,Z2803,Z2803⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R (R Z4210 u79 79) u96 96),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u60 Z1422 60),Z5434,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,(R u60 Z3003 60)⟩,⟨⟨Z968,(R Z4452 u112 112),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z6658,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z5116 u78 78) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5782 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2678 u124 124),Z7494,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z380 72),Z3792,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1344,Z5318,Z1344,Z1344⟩,⟨Z2151,Z6094,Z2151,Z2151⟩,⟨Z2835,Z7776,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4276,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5465 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6442,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,(R Z3050 u124 124)⟩,⟨⟨Z994,(R Z4532 u96 96),Z994,Z994⟩,⟨Z1751,(R Z5620 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6768,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R Z4592 u103 103),Z1024,Z1024⟩,⟨(R Z1814 u103 103),(R Z5698 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6856 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3615,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1193,(R (R Z5171 u78 78) u103 103),Z1193,Z1193⟩,⟨(R Z1972 u104 104),(R Z5855 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2757,(R Z7543 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z489 76),Z3860,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1374,(R Z5363 u96 96),Z1374,Z1374⟩,⟨Z2185,Z6190,Z2185,Z2185⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z883,Z4334,Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5501 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6534,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z4676 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R Z5724 u96 96),Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z7002,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1225 u8 8),(R (R Z5224 u79 79) u96 96),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2003,Z5974,Z2003,Z2003⟩,⟨Z2779,(R (R Z7644 u88 88) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z538,(R Z3930 u96 96),Z538,Z538⟩,⟨Z1406,(R Z5395 u103 103),Z1406,Z1406⟩,⟨Z2224,Z6274,Z2224,Z2224⟩,Z2978⟩,⟨⟨Z932,(R Z4392 u103 103),Z932,Z932⟩,⟨(R u29 Z1567 29),(R Z5541 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),(R Z6602 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3209⟩⟩,⟨⟨⟨Z87,Z3533,Z87,Z87⟩,⟨Z1114,(R (R Z5080 u78 78) u103 103),Z1114,Z1114⟩,⟨Z1860,(R (R Z5745 u96 96) u112 112),Z1860,Z1860⟩,⟨(R u60 Z2646 60),(R Z7257 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1309,(R (R Z5267 u79 79) u96 96),Z1309,Z1309⟩,⟨(R u45 Z2095 45),Z6046,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2809,Z7730,Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4235 u79 79) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u60 Z1431 60),Z5442,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2247,Z6390,Z2247,Z2247⟩,Z3018⟩,⟨⟨Z980,(R Z4495 u112 112),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2495 49),Z6678,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1149,(R (R Z5138 u78 78) u96 96),Z1149,Z1149⟩,⟨Z1931,(R Z5802 u112 112),Z1931,Z1931⟩,⟨Z2705,(R Z7505 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3799,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1349,(R Z5322 u112 112),Z1349,Z1349⟩,⟨Z2156,(R Z6122 u88 88),Z2156,Z2156⟩,⟨Z2844,(R Z7799 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z688,(R Z4284 u103 103),Z688,Z688⟩,⟨(R u93 Z1487 93),(R Z5473 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2304 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z998,(R (R Z4536 u96 96) u112 112),Z998,Z998⟩,⟨Z1756,(R Z5643 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z6806 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z4608,Z1031,Z1031⟩,⟨Z1819,(R (R Z5709 u96 96) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6907,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3633,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1197 u88 88),(R (R Z5185 u78 78) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5868 u112 112),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,(R Z7567 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z501 76),Z3873,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1382,(R Z5369 u96 96),Z1382,Z1382⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨Z907,(R Z4350 u112 112),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5521 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z4702 u112 112),Z1095,Z1095⟩,⟨Z1835,(R (R Z5728 u96 96) u103 103),Z1835,Z1835⟩,⟨Z2600,(R Z7087 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z256,Z3689,Z256,Z256⟩,⟨(R u29 Z1255 29),(R (R Z5236 u79 79) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2035,Z5990,Z2035,Z2035⟩,⟨Z2783,(R Z7653 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z547 76),(R Z4136 u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1410,(R Z5410 u112 112),Z1410,Z1410⟩,⟨Z2233,(R Z6354 u88 88),Z2233,Z2233⟩,Z2990⟩,⟨⟨Z941,(R Z4404 u112 112),Z941,Z941⟩,⟨(R u93 Z1592 93),Z5552,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2396 45),(R Z6618 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,(R Z5093 u78 78),Z1119,Z1119⟩,⟨(R Z1867 u104 104),(R Z5752 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2661,(R Z7332 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1323,(R (R Z5298 u79 79) u112 112),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2815,(R Z7742 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u76 Z606 76),Z4256,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1447 76),(R Z5455 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u60 Z2254 60),Z6410,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3041⟩,⟨⟨Z985,(R Z4520 u96 96),Z985,Z985⟩,⟨Z1725,(R (R Z5600 u96 96) u103 103),Z1725,Z1725⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3575,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1156,(R (R Z5142 u78 78) u96 96),Z1156,Z1156⟩,⟨Z1940,(R (R Z5818 u103 103) u112 112),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z7516,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3811,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1355,Z5331,Z1355,Z1355⟩,⟨Z2161,Z6134,Z2161,Z2161⟩,⟨(R u64 Z2848 64),Z7835,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4297,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5477,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R Z6478 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z1002,(R Z4546 u96 96),Z1002,Z1002⟩,⟨Z1763,(R (R Z5655 u96 96) u103 103),Z1763,Z1763⟩,⟨Z2522,(R (R Z6821 u88 88) u104 104),Z2522,Z2522⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35033 ok35033)
