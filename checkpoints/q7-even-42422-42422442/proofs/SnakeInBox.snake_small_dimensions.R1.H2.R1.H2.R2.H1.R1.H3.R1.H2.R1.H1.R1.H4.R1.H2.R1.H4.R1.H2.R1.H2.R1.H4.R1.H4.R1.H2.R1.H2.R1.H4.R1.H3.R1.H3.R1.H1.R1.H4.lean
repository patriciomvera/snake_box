import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25919 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954852741669879836) (lf 286725) (lf 286725)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1130531059885998102) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735727) (lf 891820483728162884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 105565532881064) (lf 109963242962996) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056413) (lf 1130531063107223622) (lf 2056413) (lf 2056413)) (lf 1144050111280365750)) (node (node (lf 1302559) (lf 6715398554930970476572) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 139650862661696) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 891803990382395400) (lf 843843) (lf 843843)) (lf 3473693)) (node (node (lf 128105521160357) (lf 9371810767442782191646) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679563) (lf 137999849668616) (lf 1679563) (lf 1679563)) (node (lf 13282160193960349040712) (lf 1044916484390387732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 1080950779504255006) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 9298113870836938735660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 972867689868099620) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211025) (lf 1062968266563715152) (lf 7584211025) (lf 7584211025))) (node (node (lf 954862087519248530) (lf 13691805772) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1071975468972752984) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)) (node (node (lf 319523) (lf 9371810766343270563868) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1044943972181000200) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 11068532865973856059404) (lf 9371954882630858309662) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 138004682096648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 7969876227838769135638) (lf 15906726091) (lf 15906726091)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 1130533259983028262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577880275)) (node (node (lf 963870386419851410) (lf 1080987066810892384) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 131953610063926) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1130537662861443182) (lf 16980353181) (lf 16980353181)) (lf 8523849825)) (node (node (lf 8412526040113757855906) (lf 131951865233436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 9298239993616737894484) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 972859988789870604) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 1433773) (lf 7527091329569755938856) (lf 1433773) (lf 1433773)) (node (lf 53331750395977) (lf 138001057775630) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 8781478931584518651940) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178869))) (node (node (node (lf 9740205152082650513412) (lf 1144013272338382900) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737953558581) (lf 8855401021365870575662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 1071957876786708536) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9298262528114529304756)) (node (node (lf 1261056277933637640) (lf 17046986878) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228309023) (lf 8855392024062220468288) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1062930883167813640) (lf 1826975) (lf 1826975)) (lf 3449251)) (node (node (lf 31338833174565) (lf 8264925058224903012382) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 9372081019704308629600) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 972859988789870606) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 1466419) (lf 7896161319033439420456) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1130533258775068692) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007368016167116) (lf 1044926379995037734) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 1080949679992627228) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593222676) (lf 9297969755648862617644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 1098963531296833558) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040943791) (lf 8560262135479863541828) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329107) (lf 1144019866924638272) (lf 1946329107) (lf 1946329107)) (node (lf 1007677) (lf 7896161325630509187124) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (lf 9372058511608756486326)) (node (node (lf 1302685) (lf 95667980976156) (lf 1302685) (lf 1302685)) (node (lf 1581241) (lf 8855392028460266979400) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 1098969576328445960) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 3154485291) (lf 7896125284738862252062) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 138001863180296) (lf 1663115) (lf 1663115)) (node (lf 13282160193960348811304) (lf 8707908119275567382548) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 1144001175226966046) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1107975678689460260) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584161873) (lf 8707908156658962727000) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1144026463994478659) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 109963377180726) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1062977065811017832) (lf 8389369933) (lf 8389369933)) (lf 9335178535360133824700)) (node (node (lf 1368227) (lf 112160655638556) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 129749620490248) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 12684992677) (lf 139648580960286) (lf 12684992677) (lf 12684992677)) (node (lf 120960038027460) (lf 138005219033096) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224444023324234301610) (lf 1062931982679932950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857))) (node (node (node (lf 4764852231) (lf 1144008874291871788) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1107976778201088038) (lf 53332287348821) (lf 53332287348821)) (lf 68727329169461)) (node (node (lf 1543675913) (lf 15033172035) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 81365202731016) (lf 6510338079) (lf 6510338079)) (lf 8523620417)) (node (node (lf 1368103) (lf 7084306415907579953182) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1062940778772611084) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 1974447) (lf 7527136365566029725736) (lf 1974447) (lf 1974447)) (node (lf 1513271052884082760) (lf 698140415546802196) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104127639757) (lf 1044925280483409956) (lf 139104127639757) (lf 139104127639757)) (lf 3309941))) (node (node (node (lf 42333143932939) (lf 12214362166) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362543159) (lf 9298167915131978907694) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671304) (lf 1130512371275055172) (lf 123159866671304) (lf 123159866671304)) (lf 13798732086116386390102)) (node (node (lf 1286299) (lf 6198817663272125448220) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 8265105220901695832128) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 82468740972552) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 57728185999399) (lf 9371729702649489375262) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 139654889193596) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 1108015258624950286) (lf 15638257831) (lf 15638257831)) (lf 3375437)) (node (node (lf 16308936883) (lf 117659019165736) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1130494776001740822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 9003056034351061729318) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1144003926019784732) (lf 1204359) (lf 1204359)) (node (lf 103916265447589) (lf 7896071249239915102252) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 747687708499165220) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 9076861041537218084932) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 1135017065582231619) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 9371900851529957670964) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 138004547862608) (lf 1728667) (lf 1728667)) (lf 2072827)) (node (node (lf 1843359) (lf 8855256896282189807644) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1044936275599491080) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 15772016811) (lf 116558836432926) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 16844980232) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461640) (lf 7969732112650693017622) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539291))) (node (node (node (lf 4630814725) (lf 1008898686447255592) (lf 4630814725) (lf 4630814725)) (node (lf 65424767508519) (lf 9298239971626505338924) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 891803996086911014) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194345) (lf 9003083083436616695896) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 14227767363) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 8855392018564662329398) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 1130538761970434152) (lf 15101305037) (lf 15101305037)) (lf 69826975227967)) (node (node (lf 29140078370853) (lf 116558702215196) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 139651667968076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1071975465952673800) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 138001997414412) (lf 16040681671) (lf 16040681671)) (node (lf 68726792478765) (lf 747687703466000420) (lf 68726792478765) (lf 68726792478765)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 1135002771931029550) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 101163324801080) (lf 5973401673) (lf 5973401673)) (lf 139104664576181)) (node (node (lf 5972877321) (lf 1144037459110920259) (lf 5972877321) (lf 5972877321)) (node (lf 16980091053) (lf 7896125303430559924288) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 108856348868616) (lf 15101321431) (lf 15101321431)) (lf 7584096321)) (node (node (lf 88859811120682653817520134) (lf 6641602572536254922782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 138552827412566) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 1062950674377408524) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 1581229) (lf 105564391079976) (lf 1581229) (lf 1581229)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823949) (lf 1107975676206120996) (lf 132507057823949) (lf 132507057823949)) (lf 3228023))) (node (node (node (lf 9887797112474035109892) (lf 954868679756505152) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3825639465) (lf 139649654702126) (lf 3825639465) (lf 3825639465)) (node (lf 1007709) (lf 1130522266879852612) (lf 1007709) (lf 1007709)) (lf 13798732086115580952630)) (node (node (lf 1286173) (lf 8855148809891132719132) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8855446067257749012544) (lf 12819292319) (lf 12819292319)) (node (lf 15101305049) (lf 882795691481792520) (lf 15101305049) (lf 15101305049)) (lf 3195149)) (node (node (lf 57727112224777) (lf 8264961087021922041886) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 10401988616) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 738671708118220820) (lf 16577781959) (lf 16577781959)) (lf 3539277)) (node (node (lf 1482805) (lf 9371954888128416448552) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 882790749182656534) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574767) (lf 8707746009480191049784) (lf 69826572574767) (lf 69826572574767)) (lf 756694358065217564)))) (node (node (node (node (lf 1335443) (lf 864777994370547742) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 891802896575283236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211053) (lf 8560262136579375169606) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670533) (lf 1008918477656555596) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 131953475846196) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1044953871208480856) (lf 1810525) (lf 1810525)) (lf 8389566573)) (node (node (lf 15101075613) (lf 8265006121918684200988) (lf 15101075613) (lf 15101075613)) (node (lf 1728707) (lf 8265096220299510841420) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 972885277557686280) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 59926403915789) (lf 9371909846634584522782) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 138004279394312) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110232232) (lf 7305739397988488773654) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440993))) (node (node (node (lf 107763146588293) (lf 864785697394393132) (lf 107763146588293) (lf 107763146588293)) (node (lf 93696104703966975552176150) (lf 9372080991117006307372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (lf 7986913395)) (node (node (lf 118209782210711) (lf 14362632278) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 8855446061760190873654) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1130537662727225452) (lf 16980353237) (lf 16980353237)) (lf 1148555360443547838)) (node (node (lf 125905692598437) (lf 8855446047466539712540) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 9371909876321398472788) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 1099005860212703240) (lf 16443580645) (lf 16443580645)) (lf 3359031)) (node (node (lf 11745452199) (lf 7822230227550390878248) (lf 11745452199) (lf 11745452199)) (node (lf 15973564614) (lf 129752774836236) (lf 15973564614) (lf 15973564614)) (node (lf 62129722466349) (lf 9002758795676143108132) (lf 62129722466349) (lf 62129722466349)) (lf 3285391))) (node (node (node (lf 2751537159) (lf 954862087988478004) (lf 2751537159) (lf 2751537159)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1044936279022436408) (lf 123709622509781) (lf 123709622509781)) (lf 139104664330421)) (node (node (lf 5973155849) (lf 1135039058432458864) (lf 5973155849) (lf 5973155849)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 828743699054886920) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 8855211861385427648542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 9298240000213807661152) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 127550328799244) (lf 7449927751) (lf 7449927751)) (lf 3227973)) (node (node (lf 16174817449) (lf 8855355982071061905448) (lf 16174817449) (lf 16174817449)) (node (lf 14430134419) (lf 1130522263658627092) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 9003056033251550101540) (lf 132507057627309) (lf 132507057627309)) (lf 3342711))) (node (node (node (lf 1215997189164187654) (lf 1080969474624847936) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 864792845495992488) (lf 7896071253637961613364) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 104576584825608356753915930) (lf 1071964473856475204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310323383)) (node (node (lf 10478164998020038606860) (lf 8855193845887406506012) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 131954281152576) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1062939679260966920) (lf 942181) (lf 942181)) (lf 3424537)) (node (node (lf 15637749927) (lf 8265006123018195828766) (lf 15637749927) (lf 15637749927)) (node (lf 118760746303684) (lf 85222217662472) (lf 118760746303684) (lf 118760746303684)) (node (lf 1908841) (lf 8560117993903508357140) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 64324987412501) (lf 138549740404776) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 137998776270870) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194347) (lf 1062950674377605176) (lf 16175194347) (lf 16175194347)) (lf 864780749122306076))))) (node (node (node (node (node (lf 90119) (lf 954848888547205148) (lf 90119) (lf 90119)) (node (lf 93089501971846011145191444) (lf 7084360466799689891884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 1062934734277804054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194287) (lf 8560181070686570725444) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 8265060178308352278580) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1062958374113345606) (lf 1810587) (lf 1810587)) (lf 1144050111280234678)) (node (node (lf 10551816850382935736334) (lf 7084333436405832597532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559225) (lf 9372081002112122585152) (lf 12953559225) (lf 12953559225)) (node (lf 876611) (lf 972868784883023880) (lf 876611) (lf 876611)) (lf 3490077)) (node (node (lf 15637881001) (lf 7896107270340352737310) (lf 15637881001) (lf 15637881001)) (node (lf 15772262603) (lf 101165472088072) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040680) (lf 1062930883168305172) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408215))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 9371900847131911159852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 1044925283906158628) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194665) (lf 1071975465952673872) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 1135019267223158860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1130534362850115672) (lf 6241820749) (lf 6241820749)) (lf 1139548161054703804)) (node (node (lf 352291) (lf 8855337961075482624028) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1062958370958917640) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 11068532865973856010252) (lf 131951999451166) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 134150821412872) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8560172038198548529174) (lf 15906726059) (lf 15906726059)) (lf 3228003))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 4764803079) (lf 4764803079)) (node (lf 105015777091735) (lf 8855256906177794457646) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 1071947981182058534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880243)) (node (node (lf 963870385950048390) (lf 1080987063388209219) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 138550679928886) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1108016360619688046) (lf 1826911) (lf 1826911)) (lf 8523849793)) (node (node (lf 8412490009117514285188) (lf 9298239962830412316700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036103) (lf 138552693194836) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 828752495148040204) (lf 15906676901) (lf 15906676901)) (lf 3391803)) (node (node (lf 1433769) (lf 8264961092519480180776) (lf 1433769) (lf 1433769)) (node (lf 62127843418185) (lf 16844980238) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 882795692287361060) (lf 139104396091627) (lf 139104396091627)) (lf 3195253))) (node (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687700) (lf 1130534360702631992) (lf 123159866687700) (lf 123159866687700)) (lf 2023543)) (node (node (lf 1261056277933621256) (lf 17046683715) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341879) (lf 116561118134336) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 747680004065902600) (lf 17114587295) (lf 17114587295)) (lf 3482023)) (node (node (lf 22542605918217) (lf 8855220868584682405918) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 138554572243056) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 828752495148040206) (lf 16040927463) (lf 16040927463)) (lf 3227975)) (node (node (lf 3691421747) (lf 8855392010868080934952) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1071941933398343700) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368016167084) (lf 8560262118987189125158) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 101716973740197) (lf 8264961094718503436332) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 1130537656955863062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114718439) (lf 8707836088069808390212) (lf 17114718439) (lf 17114718439))) (node (node (lf 3557007381) (lf 963880277192015907) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 8855392017465150701620) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 138003205521488) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 12953313437) (lf 7896017197248293535772) (lf 12953313437) (lf 12953313437)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 882806686598234120) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 11745468587) (lf 112160789856286) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 108862053597192) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 9076861015148939018260) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 810740302842593320) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 9298167914032467279916) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 828753601303609382) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992464) (lf 8781695132953935151192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563219) (lf 1080980469741125716) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 8265060179407863906358) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1130533264412213352) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 1400995) (lf 7896161312436369653788) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 9298239989218691383372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 134148203872264) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 15906218149) (lf 7527046293573482151976) (lf 15906218149) (lf 15906218149)) (node (lf 129756131049668) (lf 101165472088076) (lf 129756131049668) (lf 129756131049668)) (node (lf 1941613) (lf 9076770944255903072278) (lf 1941613) (lf 1941613)) (lf 3211625))) (node (node (node (lf 2617434119) (lf 1144008871808360492) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669463) (lf 8265006131814288850990) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1130538757541249062) (lf 5973401685) (lf 5973401685)) (lf 13724936101522781798452)) (node (node (lf 3825393685) (lf 15033983072) (lf 3825393685) (lf 3825393685)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 91262015340552) (lf 8523604055) (lf 8523604055)) (lf 8389533793)) (node (node (lf 30239724216359) (lf 8264898036627138740254) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9371954913417183887446) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 882806686598234124) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935)) (node (node (lf 12953428137) (lf 7896071247040891846696) (lf 12953428137) (lf 12953428137)) (node (lf 1513271053890756684) (lf 747682760227078164) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104127639725) (lf 1062939679261327396) (lf 139104127639725) (lf 139104127639725)) (lf 3342709))) (node (node (node (lf 24740957888517) (lf 13087719478) (lf 24740957888517) (lf 24740957888517)) (node (lf 3825655849) (lf 9371954891426951331886) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 107762542051396) (lf 778333) (lf 778333)) (lf 13798732086116386390070)) (node (node (lf 1302683) (lf 6420178592157042720796) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 972859988789870600) (lf 6510288977) (lf 6510288977)) (lf 3227913)) (node (node (lf 57727112241161) (lf 7896017198347805163550) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 16844980251) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 675621313334919188) (lf 16577847527) (lf 16577847527)) (lf 3391821)) (node (node (lf 12282388627) (lf 8855446054063609479208) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 828747553654112278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007367613317292) (lf 9076861025044543668262) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1144000075715338268) (lf 1335431) (lf 1335431)) (node (lf 103916265447573) (lf 8265006130714777223212) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 828752495148040219) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 972886377069412422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 1144024264971190339) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 117659824472116) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 138004682096720) (lf 2056395) (lf 2056395)) (lf 2089211)) (node (node (lf 15101075615) (lf 100066027552796) (lf 15101075615) (lf 15101075615)) (node (lf 1614019) (lf 9372026963314640552008) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1062950674377408520) (lf 1990887) (lf 1990887)) (lf 3178789)) (node (node (lf 8633859947400709554314) (lf 8265105202209998159902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 118757658394632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461608) (lf 6789149499130388987926) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1080956280485314600) (lf 11074183301) (lf 11074183301)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1130512369261789222) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175177961) (lf 9076861061328427384936) (lf 16175177961) (lf 16175177961))) (node (node (lf 47832447049751) (lf 1135023662652096579) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 116560447045686) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 1071986464089030764) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 88255274378863047984037892) (lf 9298113862040845713436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9372081008709192351820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1098997064119549960) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 25841409253391) (lf 8264925063722461151272) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845511) (lf 16844980236) (lf 16040845511) (lf 16040845511)) (node (lf 59930564993069) (lf 7969741127546529169444) (lf 59930564993069) (lf 59930564993069)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 1144009973803499566) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 8855337970971087274030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 138001057972280) (lf 6510288981) (lf 6510288981)) (lf 134706483601589)) (node (node (lf 5973155863) (lf 16107462768) (lf 5973155863) (lf 5973155863)) (node (lf 16980091037) (lf 8265060184905422045248) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 5368807432) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 88859811120685952352403462) (lf 7822194193255813709854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 139652339056726) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 972885277557686284) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 16174817453) (lf 7527172394363048755240) (lf 16174817453) (lf 16174817453)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 8560262117887677497380) (lf 132507057823917) (lf 132507057823917)) (lf 3252619))) (node (node (node (lf 9887797121270128132100) (lf 963875879145463872) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543145) (lf 7527091336166825705524) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 1130531062973005892) (lf 778323) (lf 778323)) (lf 140204310421719)) (node (node (lf 10478020865789331144716) (lf 86871887822876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 123158187999296) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 90165322481672) (lf 123709958095064) (lf 123709958095064)) (lf 3244301)) (node (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 16844439560) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3178833)) (node (node (lf 31339638579237) (lf 131952670539816) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771155) (lf 1130511268676403222) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503584177088541573222) (lf 891813886658396216) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 810737553593761820)))) (node (node (node (node (lf 7158066364012550996100) (lf 900806791725080606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025301) (lf 109962706092076) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1130512369127571492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946257) (lf 8781623065464292442182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 1080976071694614604) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 9298239976024551850036) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1130531064315183192) (lf 6510321749) (lf 6510321749)) (lf 68727329366077)) (node (node (lf 1843393) (lf 8855301932278463594524) (lf 1843393) (lf 1843393)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1044942872669356040) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 11068316684945203691532) (lf 8855446048566051340318) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59929625468997) (lf 129752774836232) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992018976014504) (lf 828744800177422358) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3490145))) (node (node (node (lf 1105927) (lf 918828892922937388) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 8855247898978539700270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577896691)) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1108015261108060268) (lf 14832803997) (lf 14832803997)) (lf 1148555359906676926)) (node (node (lf 125906229469349) (lf 123155772080156) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1108015258624950280) (lf 15638241477) (lf 15638241477)) (lf 3408183)) (node (node (lf 12819226791) (lf 7896017203845363302440) (lf 12819226791) (lf 12819226791)) (node (lf 15973728458) (lf 138004547862540) (lf 15973728458) (lf 15973728458)) (node (lf 68726792233005) (lf 828752496758816804) (lf 68726792233005) (lf 68726792233005)) (lf 3309935))) (node (node (node (lf 4899020807) (lf 1008905283517022260) (lf 4899020807) (lf 4899020807)) (node (lf 9076653869361651826838) (lf 8855392014166615818286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 1130531062167699512) (lf 119311441764553) (lf 119311441764553)) (lf 1135041812513980628)) (node (node (lf 1261038683465875464) (lf 1144046257687216240) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 891794094777597960) (lf 17114587351) (lf 17114587351)) (lf 3227907)) (node (node (lf 8486322021408760414342) (lf 94568603549726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 9372026976508780085344) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1062968266563715084) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 1974441) (lf 112161460944936) (lf 1974441) (lf 1974441)) (node (lf 8929188018558074372242) (lf 1044920335634071572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590605) (lf 9076861023945032040484) (lf 139104127590605) (lf 139104127590605)) (lf 3449251))) (node (node (node (lf 1215997190170861574) (lf 1080969471201927232) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 1130538759554515012) (lf 1827037) (lf 1827037)) (lf 140204310192311)) (node (node (lf 85837127663780156267462668) (lf 92369446043676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 1098968476816801800) (lf 827459) (lf 827459)) (lf 3375389)) (node (node (lf 128105521160359) (lf 8855301933377975222302) (lf 128105521160359) (lf 128105521160359)) (node (lf 127556839325892) (lf 137998775795720) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129454227529) (lf 9002839851673342902292) (lf 62129454227529) (lf 62129454227529)) (lf 3391829)) (node (node (lf 31339638464533) (lf 139649252048936) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 972862741730230294) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735783) (lf 8781623057767711047736) (lf 140203907735783) (lf 140203907735783)) (lf 864776894858919964))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937198424092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337380) (lf 8855247897879028072492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 1130533258909286422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718443) (lf 972885277557784644) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 1135012667535679552) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027)) (lf 1112522164304265398)) (node (node (lf 10551960982613777399830) (lf 8264925057125391384604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559225) (lf 112163608428616) (lf 12953559225) (lf 12953559225)) (node (lf 942147) (lf 1044926379994693640) (lf 942147) (lf 942147)) (lf 3522845)) (node (node (lf 1044936279962468516) (lf 109961766567966) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 138001057775624) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 1098959680724140052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 9002839869819446395028) (lf 117659287601196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1062939682415673380) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695761) (lf 1062977062656868432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957683957892) (lf 1135019264605519939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466539) (lf 9371810780636921724982) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130537661385048152) (lf 8389369941) (lf 8389369941)) (lf 1139548161054572732)) (node (node (lf 417827) (lf 109961632350236) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 9298167931624653324364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 118753162035208) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 11611234469) (lf 9298239963929923944478) (lf 11611234469) (lf 11611234469)) (node (lf 130306960629957) (lf 138005084798984) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 972859988790345750) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 135802505339063) (lf 100067235512366) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 1130534359494672422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9224480056519836713138)) (node (node (lf 963870386419851398) (lf 1080987068958376032) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559221) (lf 139650191573046) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (lf 8523751521)) (node (node (lf 8412526037914533249156) (lf 138548935098396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 139652204838996) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 90165322481676) (lf 16443547845) (lf 16443547845)) (lf 3440955)) (node (node (lf 1581231) (lf 8855256902879259574312) (lf 1581231) (lf 1581231)) (node (lf 62128917192781) (lf 138003205521422) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 891802891542118436) (lf 132507057873101) (lf 132507057873101)) (lf 3228021))) (node (node (node (lf 111062084173963) (lf 864791188510081078) (lf 111062084173963) (lf 111062084173963)) (node (lf 3825655861) (lf 8855446057362144362542) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 1130537659237564472) (lf 119311374647496) (lf 119311374647496)) (lf 65428660084791)) (node (node (lf 237595) (lf 17047249022) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 9298113881832055013440) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 828744798566531080) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 57727112241189) (lf 95668115193886) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 139654083887216) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 90165322481678) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1130534358286712852) (lf 64327135043605) (lf 64327135043605)) (node (lf 8855504637150434525356) (lf 8781623047872106397734) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1107970730551590934) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 8781623064364780814404) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 1080973869248479299) (lf 5704491029) (lf 5704491029)) (node (lf 1007679) (lf 116560312827956) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 138004279394384) (lf 1728715) (lf 1728715)) (lf 1024123)) (node (node (lf 15100797085) (lf 98966515908636) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 117661166649416) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 891813885987192840) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 15772000427) (lf 7896161313535881281566) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 138001997414408) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404873) (lf 6789140491931134230550) (lf 132506789404873) (lf 132506789404873)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 819747502097350696) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508531) (lf 9371954890327439704108) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415255) (lf 1130504672680280102) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 8781713147352444665944) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 1080980466318344259) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150015983770) (lf 112162400469046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130534363923857512) (lf 8389369885) (lf 8389369885)) (lf 8523800687)) (node (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 9372026965513663807564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1044953867785797640) (lf 7315693637) (lf 7315693637)) (lf 3506477)) (node (node (lf 15906349229) (lf 8264916056523206393896) (lf 15906349229) (lf 15906349229)) (node (lf 129757137707210) (lf 138001057775628) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129722712141) (lf 9076861016248450646038) (lf 62129722712141) (lf 62129722712141)) (lf 3260777))) (node (node (node (lf 4764917767) (lf 864786796906020910) (lf 4764917767) (lf 4764917767)) (node (lf 135801968418983) (lf 8855301942174068244526) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 1130511270958104632) (lf 53332287348809) (lf 53332287348809)) (lf 13724904574675183108148)) (node (node (lf 5972877333) (lf 1135030262339436640) (lf 5972877333) (lf 5972877333)) (node (lf 16980091061) (lf 9371846814931498893376) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 101158827950088) (lf 6376054815) (lf 6376054815)) (lf 8389533761)) (node (node (lf 88858040197222780681601030) (lf 8855193846986918133790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 101160438923276) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 1417385) (lf 8265006128515753967656) (lf 1417385) (lf 1417385)) (node (lf 1513271053890756680) (lf 1130494775867523092) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 130307900154029) (lf 1071946878650286116) (lf 130307900154029) (lf 130307900154029)) (lf 3162487))) (node (node (node (lf 42334217805837) (lf 918839888039215168) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 131953073193006) (lf 35737953542185) (lf 35737953542185)) (node (lf 761939) (lf 138001863278660) (lf 761939) (lf 761939)) (lf 13798732086116386258998)) (node (node (lf 1269907) (lf 6715326497336932417564) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 117660629778496) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 747687700647411720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)) (node (node (lf 31338833158153) (lf 8855247890182446678046) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 10401972232) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7969669061156398088212) (lf 16040911047) (lf 16040911047)) (lf 3440973)) (node (node (lf 16308953267) (lf 123156577386536) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 828744803063103510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1957999) (lf 882806687403638840) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 783715955963707422) (lf 1597575) (lf 1597575)) (node (lf 134702859493557) (lf 8855301941074556616748) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 828752501791981604) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1044943972181082182) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 954875282128011340) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 123157382692916) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 138005084799056) (lf 1663131) (lf 1663131)) (lf 2056435)) (node (node (lf 1581213) (lf 7527136358968959959068) (lf 1581213) (lf 1581213)) (node (lf 1630403) (lf 138551887888456) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 891820483057057800) (lf 1892547) (lf 1892547)) (lf 3195173)) (node (node (lf 1417261) (lf 8855401012569777553438) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 138003205521416) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 7305658333195195957270) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 93694038668630720082395158) (lf 138550008840236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 137999850012710) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507124990184) (lf 9076870070726705397868) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615985488019) (lf 1144030862041055299) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 8265105215404137693238) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 1130534364192292972) (lf 15101304989) (lf 15101304989)) (lf 1148555360443678942)) (node (node (lf 88255274414891845003001860) (lf 8855401011470265925660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1062977062656868360) (lf 6778560549) (lf 6778560549)) (lf 3391797)) (node (node (lf 61026049777679) (lf 8855220874082240544808) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528134) (lf 118755510910988) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930637) (lf 8560036937906308562980) (lf 68727060930637) (lf 68727060930637)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 819754099167117364) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 109962840309806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 972878684984377400) (lf 5973385289) (lf 5973385289)) (lf 139104664461525)) (node (node (lf 3825377289) (lf 16107044931) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 127550328242184) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 7895981169550786134046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453641) (lf 9372081014206750490710) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 108857020432396) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1974445) (lf 109962437656616) (lf 1974445) (lf 1974445)) (node (lf 16309199059) (lf 85222083919892) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091597) (lf 8781623046772594769956) (lf 139104396091597) (lf 139104396091597)) (lf 3277175))) (node (node (node (lf 25840603750407) (lf 1008911880586788928) (lf 25840603750407) (lf 25840603750407)) (node (lf 106115288719541) (lf 8264961099116549947444) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 1062957274601717828) (lf 1007711) (lf 1007711)) (lf 140204310421687)) (node (node (lf 10478164980977407000588) (lf 7527028272577902870556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 9298167925027583557696) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 972867685371379720) (lf 843877) (lf 843877)) (lf 3244303)) (node (node (lf 11342766245) (lf 9297978755151535980574) (lf 11342766245) (lf 11342766245)) (node (lf 128107668906183) (lf 85222083428360) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 828743700665794580) (lf 15503777959) (lf 15503777959)) (lf 3211601)) (node (node (lf 31339638579221) (lf 9298239969427482083368) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 1130512368188047382) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503521126143666995246) (lf 972878680488017976) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 810733699330375708)))) (node (node (node (node (lf 1089541) (lf 954849988058832926) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 90170356006948) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584211049) (lf 9076861042636729712710) (lf 7584211049) (lf 7584211049))) (node (node (lf 810733704834072708) (lf 13691543628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1062968269717995608) (lf 6510321741) (lf 6510321741)) (lf 114852565098911132447113276)) (node (node (lf 123158188507292) (lf 105563585773596) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412161093) (lf 9298113888429124780108) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 108857020432392) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 11068532865973856059428) (lf 123155906297886) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 138004547862536) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 7969822184643240591382) (lf 7449976939) (lf 7449976939)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 954857684640227372) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443662547)) (node (node (lf 819742003734659206) (lf 1144031961552699459) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 9298167919530025418806) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130538762238869612) (lf 16980353229) (lf 16980353229)) (lf 9408965512754617893054)) (node (node (lf 125906229502117) (lf 9298167905236374257692) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 9371954912317672259668) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 1044916484389896204) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 16040452263) (lf 8264952085320225423400) (lf 16040452263) (lf 16040452263)) (node (lf 15973728454) (lf 138005084798988) (lf 15973728454) (lf 15973728454)) (node (lf 110016824881924623630630988) (lf 8560118002699601379364) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3457393))) (node (node (node (lf 2751537157) (lf 12080930868) (lf 2751537157) (lf 2751537157)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1062950677531951160) (lf 123709622509769) (lf 123709622509769)) (lf 1135041812513980596)) (node (node (lf 1261056275651919880) (lf 16912769148) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523358271) (lf 7896161332227578953792) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 81369229328392) (lf 14967038111) (lf 14967038111)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 7527055295275178770462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 138553498501216) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 1071975465952673804) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 1974465) (lf 9298077839840896450600) (lf 1974465) (lf 1974465)) (node (lf 1744981) (lf 1130531059751780372) (lf 1744981) (lf 1744981)) (node (lf 139104127590573) (lf 8560118003799113007142) (lf 139104127590573) (lf 139104127590573)) (lf 3187075))) (node (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857256) (lf 105565196386356) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810643) (lf 138001997496390) (lf 1810643) (lf 1810643)) (lf 135805189939383)) (node (node (lf 12684861589) (lf 8264916049926136627228) (lf 12684861589) (lf 12684861589)) (node (lf 1441187619047702584) (lf 9372026958916594040896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 828753594659684360) (lf 827427) (lf 827427)) (lf 3391773)) (node (node (lf 12416524453) (lf 105563719991326) (lf 12416524453) (lf 12416524453)) (node (lf 127557845983430) (lf 90170355646472) (lf 127557845983430) (lf 127557845983430)) (node (lf 57731139051561) (lf 8560172037099036901396) (lf 57731139051561) (lf 57731139051561)) (lf 3424597)) (node (node (lf 64325255864357) (lf 9372080988917983051816) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 972859991139221526) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194343) (lf 8707908139066776682552) (lf 16175194343) (lf 16175194343)) (lf 900805692213452828))))) (node (node (node (node (node (lf 1106053) (lf 1008892084880957468) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 1130534358420930582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773485231) (lf 1044942872669454404) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 1144019869408149568) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9298077846437966217268) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (lf 1144050110474928310)) (node (node (lf 999903581552459926) (lf 8855220867485170778140) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 9371864833728054919240) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 1062940778772611080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 1400875) (lf 7822338308443889827870) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 107762541953032) (lf 1925323) (lf 1925323)) (node (lf 13282128667113555558440) (lf 8781623037976501747732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 1134993975838007326) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1071946881670430756) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584194641) (lf 1108015258624950352) (lf 7584194641) (lf 7584194641))) (node (node (lf 954862087519248516) (lf 1144026466477916236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466523) (lf 8855337975369133785142) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 1130538760896692312) (lf 6241820701) (lf 6241820701)) (lf 1139548160517701820)) (node (node (lf 1351843) (lf 8265060165114212745244) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 9371954907919625748556) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 127550328799240) (lf 7047258181) (lf 7047258181)) (lf 3375405)) (node (node (lf 15906218155) (lf 138549069316126) (lf 15906218155) (lf 15906218155)) (node (lf 1062970472097464516) (lf 135250333057032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943787) (lf 1044917583902015510) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 2617368583) (lf 2617368583)) (node (lf 101717107859607) (lf 7822284274044454305838) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1130537658029604902) (lf 1777753) (lf 1777753)) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 7896107289032050409536) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1130538762775740532) (lf 8523620447) (lf 8523620447)) (lf 8523751489)) (node (node (lf 8412526040113556504708) (lf 139648446742556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 9372081013107238862932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 1062939679260966924) (lf 16443547813) (lf 16443547813)) (lf 3473723)) (node (node (lf 16174817455) (lf 100066832859176) (lf 16174817455) (lf 16174817455)) (node (lf 62128917192777) (lf 129752774836238) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 972867685371740196) (lf 132507057873069) (lf 132507057873069)) (lf 3277173))) (node (node (node (lf 24740957888523) (lf 12215148598) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558569) (lf 123156980039726) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 1130538758749208632) (lf 123159866687688) (lf 123159866687688)) (lf 69826975031351)) (node (node (lf 253979) (lf 1144052854756982908) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 891795194289242120) (lf 6510338137) (lf 6510338137)) (lf 3178761)) (node (node (lf 31338833174537) (lf 9297942726354516951070) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9372081028500401651824) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1071975465952673806) (lf 15638257863) (lf 15638257863)) (lf 3342663)) (node (node (lf 12282405043) (lf 9371900844932887904296) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 1130538756333289492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368015970476) (lf 8707908129171172032550) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 1134992876326379548) (lf 1138823) (lf 1138823)) (node (lf 134702322573461) (lf 7822284272944942678060) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 1130538756467507222) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911023) (lf 9003074065242245660740) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 13422362691) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 9298113875234985246772) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 129752774836304) (lf 2056403) (lf 2056403)) (lf 1040507)) (node (node (lf 1581215) (lf 8264961085922410414108) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 123158724870216) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 101160438923272) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 11745452171) (lf 8855392005370522796062) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 10402529288) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108474212521) (lf 738672807629848598) (lf 128108474212521) (lf 128108474212521)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 864783498371137576) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 131952938975276) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 1130511269750145062) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194349) (lf 9076861052532334362712) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838725143) (lf 14228414548) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 8265096208204882935862) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1130537662458789992) (lf 15101305045) (lf 15101305045)) (lf 69826975227999)) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1062968266563715080) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 1062952877763674276) (lf 94569274638376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 129757137707204) (lf 138001863180300) (lf 129757137707204) (lf 129757137707204)) (node (lf 68726792478797) (lf 6789149506826970382372) (lf 68726792478797) (lf 68726792478797)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 864786790463569966) (lf 4765048839) (lf 4765048839)) (node (lf 135802505322663) (lf 105564793733166) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 1130512370469748792) (lf 6510288983) (lf 6510288983)) (lf 139104664576213)) (node (node (lf 3825393673) (lf 1144037461594194016) (lf 3825393673) (lf 3825393673)) (node (lf 12684992669) (lf 7822338327135587500096) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 107756703023112) (lf 8523603999) (lf 8523603999)) (lf 8389402689)) (node (node (lf 88859811084653856798556166) (lf 92369580261406) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9298239994716249522262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1044936275599491084) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 16174653609) (lf 8855301938875533361192) (lf 16174653609) (lf 16174653609)) (node (lf 1728595) (lf 828747553519894548) (lf 1728595) (lf 1728595)) (node (lf 139104396091621) (lf 1098968476817162276) (lf 139104396091621) (lf 139104396091621)) (lf 3211639))) (node (node (node (lf 9887652997285959254020) (lf 918839882200670272) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543157) (lf 138550143057966) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 972885279906660420) (lf 761931) (lf 761931)) (lf 13798700558169410289718)) (node (node (lf 1269899) (lf 8264852999531353325596) (lf 1269899) (lf 1269899)) (node (lf 12819292335) (lf 9371909865326282195008) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 828752495148040200) (lf 15101321433) (lf 15101321433)) (lf 3326217)) (node (node (lf 57728185999397) (lf 98966650126366) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 16844423176) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015)) (lf 3457357)) (node (node (lf 8929043885775664726162) (lf 9298167911833444024360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 1130504671606538262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856929839) (lf 8560172056890246201400) (lf 62129856929839) (lf 62129856929839)) (lf 711654507528044572)))) (node (node (node (node (lf 1204363) (lf 819741998096760862) (lf 1204363) (lf 1204363)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 828752499644497956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946281) (lf 1062958370958999622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 954875276826345539) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 9371954894725486215220) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 138005219033168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056427)) (node (node (lf 1843357) (lf 7822284264148849655836) (lf 1843357) (lf 1843357)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 107757508788232) (lf 1892515) (lf 1892515)) (lf 3227941)) (node (node (lf 24741897609229) (lf 117658348077086) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 127553751547912) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 7969741119849947774998) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1144006675268616232) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 972868789379727398) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 9076897092324469669996) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 1080981565829988419) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 117659958689846) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1099008061853302892) (lf 14832804045) (lf 14832804045)) (lf 1148555360443678910)) (node (node (lf 99517413531813) (lf 117658213859356) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1071984262045827080) (lf 15906709733) (lf 15906709733)) (lf 3424565)) (node (node (lf 11142328850567594852390) (lf 7084360464600666636328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14899822790) (lf 138004279394316) (lf 14899822790) (lf 14899822790)) (node (lf 68727060930605) (lf 8707610890496253411364) (lf 68727060930605) (lf 68727060930605)) (lf 3244399))) (node (node (node (lf 108862792450183) (lf 864790095440904244) (lf 108862792450183) (lf 108862792450183)) (node (lf 9076653869361651925142) (lf 8265060175009817395246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1130522266074546232) (lf 6510288969) (lf 6510288969)) (lf 139104664461493)) (node (node (lf 5972860937) (lf 16107724912) (lf 5972860937) (lf 5972860937)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 129749619933192) (lf 15101321375) (lf 15101321375)) (lf 3195139)) (node (node (lf 8486322024707362447522) (lf 8264916051025648255006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 131956428636256) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 118753162035212) (lf 7986864231) (lf 7986864231)) (lf 3195205)) (node (node (lf 1581225) (lf 7822338313941447966760) (lf 1581225) (lf 1581225)) (node (lf 16309215443) (lf 972862741596012564) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091565) (lf 8707908128071660404772) (lf 139104396091565) (lf 139104396091565)) (lf 3309943))) (node (node (node (lf 1215988393071165446) (lf 1008911876090257472) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (node (lf 680011) (lf 1130533261996294212) (lf 680011) (lf 680011)) (lf 140204310323415)) (node (node (lf 10478164998020038606868) (lf 8264898035527627112476) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 9371954901322555981888) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 1044925280483049480) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 12416524455) (lf 9371765731446508404766) (lf 12416524455) (lf 12416524455)) (node (lf 128107668906181) (lf 137998641561608) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 7969822183543728963604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244369)) (node (node (lf 64324987412517) (lf 9372026945722454507560) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 85222218137622) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735787) (lf 1044936275599687736) (lf 140203907735787) (lf 140203907735787)) (lf 819740898585133084)))) (node (node (node (node (lf 872488965) (lf 1008893184392585246) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 137999715794980) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856913489) (lf 1044953867785797712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848892909928580) (lf 13690830915) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130533263338471512) (lf 8389402717) (lf 8389402717)) (lf 139104664527037)) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 9371900864724097204300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 972886377069330440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943)) (node (node (lf 11068532857727317475340) (lf 9298167906335885885470) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 130852286480392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 9076626829067826954262) (lf 16040960235) (lf 16040960235)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 1008900885470511148) (lf 1543577607) (lf 1543577607)) (node (lf 101717107957911) (lf 7084369475098456277038) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443662515)) (node (node (lf 963857191810515078) (lf 1080987063388209187) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 9371954895824997842998) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1099009161364930670) (lf 14832738461) (lf 14832738461)) (lf 8523849841)) (node (node (lf 6641602578041397330052) (lf 9371954881531346681884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 131955623329876) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 82468740972556) (lf 16443613413) (lf 16443613413)) (lf 3473719)) (node (node (lf 1071961176664260774) (lf 98967321215016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 101165472088078) (lf 130856783528134) (lf 130856783528134)) (node (lf 110016824881924623630630956) (lf 8707691955289546227748) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3482023))) (node (node (node (lf 4899282953) (lf 12080144436) (lf 4899282953) (lf 4899282953)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 1130533261190987832) (lf 123709622493385) (lf 123709622493385)) (lf 1103514964915290292)) (node (node (lf 1261056277933637652) (lf 16912449603) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1044916484389896200) (lf 2089183) (lf 2089183)) (lf 3326211)) (node (node (lf 1384489) (lf 7895990176750040891422) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 139653010145376) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1108015258624950284) (lf 7986798631) (lf 7986798631)) (lf 3162439)) (node (node (lf 1080969475363537064) (lf 9371864816135868874792) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 64327403610181) (lf 1062934734143586324) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127393965) (lf 8707691956389057855526) (lf 139104127393965) (lf 139104127393965)) (lf 3219847))) (node (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 9371810779537410097204) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810635) (lf 1130522267014070342) (lf 1810635) (lf 1810635)) (lf 1144050111280365782)) (node (node (lf 990895282651873428) (lf 94568469331996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575609) (lf 138551351017536) (lf 12953575609) (lf 12953575609)) (node (lf 942183) (lf 882796790993436680) (lf 942183) (lf 942183)) (lf 3440925)) (node (node (lf 15637749925) (lf 9298023791147809767454) (lf 15637749925) (lf 15637749925)) (node (lf 127557845983428) (lf 91269867290632) (lf 127557845983428) (lf 127557845983428)) (node (lf 62129453998121) (lf 891794095449096212) (lf 62129453998121) (lf 62129453998121)) (lf 3539285)) (node (node (lf 64325255864341) (lf 6715398563727063498796) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 1044920335768289302) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114734831) (lf 9076861034940148318264) (lf 17114734831) (lf 17114734831)) (lf 918820090991370268))))))
set_option maxRecDepth 524288 in
private def p25919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c7bd8d8e884f18ec34286810886109c17b86ba9ec30c4c7b04f7f8ac23b627bdc42d1d093d6e1288f729ea71a141288d8e93ab37246e58f531eb636c40208f7b1b763cf437487df0eae3dfc0c189d49eff0dcc6e1830b004a3df6190839d1a893d6e7ad8dc70ace3dec7abcf571b753dee7ad8f7981b2371a7bbc6fd0e113b760c882ac8ce3159c18a83470d0a0dcc31d8dc31eea373a336cedd0ead13fe33884ff0cd93dd60128f309eb7159c18a8375068e10ac2148d8f1ba200fc7b286ed0f261c8c7ad8db10242157c11981509eb70dd47ad8dbb02f627527adc567062a0dd41a3842b1ee518de31b86391b9e14e432f4f539b9237147a98f5b1b913dce0678d8e9ec300d47b04f71824215840a84f6f8ad23a7a7adcf631eb63dae6e8855d1db13da61ee83fb0646370a7adcf5b1b623da46c78f6b0492033c6dd4f6d8fca1e5c2764f6b8ad204a47b34f698ad204a41288f6782f2056a7adc0431ec63d6c0304f63803a00940108f629ecb0184064801d004a3d8e6b88dc307f60c4c29d8f6186ee0cca7afc30d024215840a8833b045610343424f539b8e3d4c7aa875f0aca092c0c189d506f214ec2c981dd04fd1d7e6e28dc7008637447a7875f0fba1b9c79e4f5d8eca3d040a74f5b8dde3d663a587671dd53d5e74f8f5581a2363a7a9cdc71ea303646dd4f4f861a1574207833a9e9b06f474a4f4b837a05627a4c6390cdd3c967928724802b001c00a85451e8f0fe41994f45800e00441fe821b01453d0e184827e9e831e4c3914f3f8a32184a79ecf2100c13cee29185869e73161c79bcee91e6b3b3c3d44f33830636ea798c30b0a620f7c1914f2f8dde1d2c3b38ee888871a04303851e8883110424284429e5b18ec2a2851e9e570f841914f2988d20cf42314e4186263902793c23304513c963a587b10b053c8e1a483710b0e149c6e14f218046007c6a24f1f8aba105419d425b8f261bb212cc259053a096a78ec5390b2d3c6e0228063000900b608f802c845304841144f19824208c40b481511db6162278bc71f1e2b1f4c37a4f1388560d1a788c007017d08a62aa804b02a10896114829504493c3e26c833d0875397602a8e5c9e1b137c2ff86b49cd30bdc7344a09856e0ac41598a08818b120423d82f30d710306062801101813c2e2a885250c7216043d487dd0f9a19aa784c27314f93c1e1c083b68bd701fc04e45e78bd6142c2f34f0585360a4c35d472b8f7e1caa781c5530b0d3c063ee875f1dd53bfe2a4814687ef0fdc24b4efd80fe02fa77dc5090a16184a77cc74b0f61166e2a0859a8267047c014819902651a1e72882ad0c8607ba341c6830a261a1a77bc57302b93bd618984af09620cd239ec7db0e793bce125843c9de30f543224eef8fbe1f0a76cc0431db13bb611881509dd71584774c30d06713b9e186804f06751f1e3dc87c69dcb079c1564ee3806a027a770c1290ade147a76fc79f0dcd3b763ef86e89db71e7c3d44ed9861a0ce4030875f0fba1b9a76bc36d06a62e323bec7db0ef93b5628f86950c82125a769c5630b253b4618583209d9f1f743af4ecd890612541d44ecb823e04ca762c6951d893b26185852706be0c8238bc6f30e2d3b1e0d382ac9d8b18f424b402d83f614a401681349d87149c1b185869d8319643524ebf80fe027a75ec4e305f21aea75dc4b7064a0ea275cc69309b619ec35c4eb781ce0b8405681049d6b1954327851e8d4f1a4c17684d50d7215ac16384b30d4e167c7534eb389aa3ac63498eaf85da1aea756c41b16c31b843854b5996ae2bde35f8b5e95e32d6457b8af10d7e2bd25accb6116b61b0c5ac4b618d8e1b345b04eab897a1a9a754c3870d2e137c30286bb053e16a2753c6910d4a1a9c31d853f0a3d0286050800b014d3a9601a832e8db3001436c86d68df31f6c37c4ea385ee1af2750c53b06593a7e094824702f6056a74ec52902653a6e0948177048e056a74cc2f31ca93a5e1fe84629d2b04a42b4817902b13a4e33784f90b0d3a460f682ac9d1f12dc1d64e8d83ce0952745c03501453a2601a8e878802028a742c07f01851af634986bc9d070c4c093803700353a061e984969cff15041d2832c9cfb15041d283348f9312dc24b46dd8dba1f2273dc6ad162d39e62a4803706611c563ef8714837718ec342406581de01920dcc1bb03720ab273bc4b10e0f0e041d4409981321c1a73ac6930d7539ce349815d0ade15cc35e4e718ae6056a737c6111cd539b603f80bc9cd70e041dd40998fd61e5204ac099012a006a734c69309be184435d4e67825215d40ae4e5b8b560672379c7d30de516f61908e5b0b791ed63e987b49ccb12cc731c2cd1cc31a443534e5f8fbe1d5a72ec57502b5396e3da87d30eb139663ca87818fd61e023c2c6fd0f2d1ca63f287288dc31b843c247198eba1e4c38c4e578e6e1f6c37f4e558d261ada729c7570fbe1eaa2cdc59f0bc516662cc85090b351ef62b586808dc71b8c3de4e51825604b41564e4f8e9e1bf63f286fc9c9b1d3c39ac7e50e69392e18b8319092d39261e8841a9c8f079c0c582c90559391607284ad01ed390e1ed84969c831514199479f8fba1c6a36ac6d50f3e141a399c7bf0e651cbe3f5872e9c7f0f4c20347e38fca1f8a71ec74d1c771fac383470f8f3a1c3a3f4c7eb0fd11b9637287029c73039c26482db0209) (q (ReplayFast.packedGroup 6 0x3d3c3388eaf82423bb227fc6ad09fd3a7e06780d91b1e1d7c6e349d58b26166429d83788f9f14ec2c9475f8ace0c541ba8f128a2b145428b801a8d3f0c341198f1f1ee219c67a087648c6f14ec7b3442f885e125a30cc4d9092d16ce7ac872489f70f946e744f79ee636ea19ccdcd047f1564774415d9b92057411f815f0a420ce42b38f830b26370c319852d1b950ce627b823f067236c40b38dbb02be371427d8f570ac637340af81671b7601047a184fd09ea3df227dcdd10082148427c84f5183e372c295852d1b9e370c27d85130b5a371c7a7840f0eca1e4c3eb866f04563d0a2d6c31306ee0fe432f8ea10cb60b3475544fb8b26165c31883771b9a371c3568f4f081e1d947c2866889ef08fc19c8db102ce36ec0af852109ea307c2b287cd0b26165c6e586310a5614b46e78dc30c760ddc1b98dc71b8a16cc0dd868109b63abc13f4339847e057c29085690b26165c19c8dbb1d3e363c27b8dc30a5a3d5c6e544f786ee21aa19cc0d91b8e18cc1ba83391b95110e020823102a21c6c3ee86e708860182213c5311b9d10461d18496847f13f427a823f082216b46e884271b62010479e86ed0f261c8c0a882311f01109e2d684f709ea148411f841109f6371c2b384271ea117be31f82ac8b5b13dc27a8521047e104427d8dc709fa16b46d880411e7a1ba437687df0f261d5c391815104563dfc3388dbb08723dca2d6c4110ace04a47ad84f709ea148411f841109f63de2127c24d049e0ab227dc567062a0dd41a38591085210ac30a862d1ba2363c6e6803f1eca1ab437686190be510466e280431e7a13d4797423f89fa13d46e5852b0a5a373c6e1823f1f0610446e384fb1ba217bc02085ad1b6117be79e86ed0f261c8c2d68db102a208c479945ad82f63d4227dc56706260dcc1a38f830872363c0678f3288230dcc18983f91d420e041d684b108d108fe6e5852d1b860c4c2958dcf0a4230746e2823f0a2615943af837707f23d84750865b0cbe35c425e82cd01fe24940468b0a847f010c6e5852d1b8614ac6e784fb09ea08fc6e38f3d0dde1d2c3b38f4f1ba218ec27d84f50dde1bb43a587930ece1c8c19d8f5f081a10447a98db0847f010c7b1837707f20184377874b0ece0cec206846482bb372411f815c86430dcc2ca423f8b5a14dc0af823f0ace1eea11fc5ad0f9a37440af8dc5008615747ab85130a2215a42b18db11b9a059c6dd823f1b8e3d3c3b287930e463d0c090822b0c6d08fe0af81671b763d0c319859906ee370c7b181211ba21574021830d0a6e307c60e822b0bde06c417781530e3a1c943ef874b0eae1d9c1908f1f0716363c2f2823f035a3b1a2f7c22b024237346e8855d061a3a64356869f1b9e18e43358a7116ca1f3c2f787a18fbe1e84283469f80860c344ea8c1f183a0c84191838b07ba17842f2865f0d3e069c0f3821b055a35c41218f898192363a7c3c5e10bca1a7c7634f858f261f5a7abc53702be1eea3e6c53702be15943ddc6330b251e96094815a8dbb1b743ae46b78fba1f322d6c5ad0ace372c0af86b71f06370c01287bb1eae36c402087a502ce36ec0af8f428f4b37442af81210616371c1158f850b26142c29c8dcf0c723cc43ae87930f4a1c8c3eb850702a619ac2ce81b10d56184c6e64f859ba218c474c8dcd0d5a07242de8a709eaf16b435b8dc70ace03647ab47bb82be371c3dd8db102ce36ec0688d8f04963d0a3ddc56702be04a43dd815a9f07159c1b9853b0b2d1eee6e382491ea11ade2d68567062a057c60f8375068e16642148dd10c621ada30cc7930f7516b66e280431b96057c19c8dbb0c3236c42d68f430ac637342b081211efb08ac77587650f261c8c31bc1530b7b06d46b242158c72373c60f837707f218dc32d8ea1042a3aaa2d6c15f1b9618646d885610b5a371c7a185b3808608ac06880d71b1e35c412583091ba20a047a7840f04361d946e787930c721f5c33745ad9e86372c7b186191b62010c2de8f7d0a7614e46e189d51ba2373c31c8db10ac2048418683210b5a141c7c187a08b5b372c60f859d0b5a16cc2d78dcd0c622d8c51782d10d453df66e586191b62010c4ea8f7c9f071f7c7804f7d9b96165c1bb8dc31ec60c347be4f018ec23baa2decf6300860c341258d8f019235c418482810436373c6a285bd0a76370c1ce832113ab3c043aa45bd8b26165c30a863106ee37346e186990b3a0e742de461980860c3409485691d3e056c6c782491ba23c7c3b087df0eae1864435c0d11b8d18661868f63019235c47b48f7d1b8614ec7b043399b8a010c186815f02ce36c4094856902b23d340d88dcd0b3a156419c87650f261eec30c85f482bb37244ea815d10d63e066dd8f7f8c66159c29b81830b25109e6e88537183e04a40bd815b0b26090431684269ef704840208eed8abe3bb27b5c59f0bc93d9e1b985909eb736ec0bd8f218492056a435c86b1ef139ee1858025064521ae2b3831506ea0d1c2148dd10a6e307c2c8862d0d6f3c3473d8dcc82bb05746d88dc51e423dfa221cf631ef105766e485690252275429b8c1f02ba36ec0bd815b0b260924120862d1ba2109e35b8dcd0d5a27ea0aecf791b9215a409489d502ba08ac7b3415d9b8a010c7b180610dd21f7c3ab830d1ed63d8c2b481290a6e307c7ad815d10d62aa41bb8dc30646109c6e783e51ae2) (ReplayFast.packedGroup 6 0x36c20ddc75d1dee33cc05d85571b1e1bbc0dd8dd10aa20ff46b8802100c10ff602980bb1d0a08ac1238db102420544392874b0f62161c79183fd08c906ee77b85571b1e014c3ae8cf3017615c412581bb1d363a146e78db11ae214942aa80210b0e394c38d46ef9dee155c6c78053062a02ec37786ed1eba1d2c3c98db10f621c8c090855502a208ac061800b0b0e3c8c29085250a4e373c7a38dc28e37014c7428d71017615c42fa81bb06e2373c6e1852507ca0c8e18583228aaf3bdc05d85571b62155438d8dd11e4e1c943a587b10b0e3c8c29285271b9e27546e1471b8aae36c46798ef7019235c438d8dc306e21eca38dc0c91ae215c405d8555183e30741858527004a161c3d587a90fbe1f743ab871b1ed208a4231822b016202b427884ef0d061a144cb86411d7a0ec424b455799e61d7477b8315183e307409480550aea05dc1a38e5d02b20dc40648249047a06e46e18d711ba2009407e8557042602827aec6ef0e961ec43ae8ef7062a02ec09480550aea05dc1a38e5d02b20dc412481bd1b8637446e685270aa218742c2475d99e63d746dd875d1e7a33ca3aeccf30eba3d7601e8d648ebb3bdc18a80bb0dde1bb43a587930f621c8c3ae80531eba37442a88eaf1e4636c42ba83469ebb02ec2b885f51e46153c2aa8dcd1d2636c27acc12102a13d566c780511d363d3e2b783b89e9305dc123827e9d2706f47494f21824208fc0da8f5c9def3bdc6e24ef9860609fa77bccf300861d9e3b38e9f8e961bbc79e4e9380a204a41288ef6867306f419c47678ece02ec744c5531dd11f663d887d91d25390e3af8f549b933b0c2c38dc30a4a373c10d8e888ebf04a43af47d180a60d1a3dbc4b1068e00441c084d31c851ece1fd84648f4701043d181291b611e8e020803f1b62363c3afc2471cb91d767b98cf28d773db43bd45f38aa63cda2d6c5731e41155e05d855106e2370c18583491ece1d743c987af1e4510d634c8b62877b1bbc77c8584848b3be437742158c223a8a05dccf30aae04842d68dc9042a159c05d8349183e0ef40af8f1d1f0616642cb8dcf1b861854290850d0a6e18c418583651b9637346e3855b0b3a09146e886390d5a17ca1decdc9042a159c18a80bb0692307c60e84351b1e014c1a3875f09b210c46e383651b8614ec1de44358d76155c1198dd10f4621aa217c435085d1e8e35d822b0b5a372410a856701760d2421486850a1a060c2cb46bb8aae01046e482150ace02ec1a486bb1e3a3e0c2cc85971b9e370c290850d0a6e0c2c1b28dcb1b8e155c09085ad1b9208542b38c1f0c623734122855b0b3a37440a886390e4a141c3a587a68d7716b40c18dc88c6f014c3af43bd877a180e06b8d708beb0c540298439068d155e6d885ad1b9208542b380bb069205ec78e8dcf00aa04a40ad82491ba218e4115815903620c541a3840d0b32165c30a86030a6e37346e585570b3a17d43db87d30fa219ba2d6cdbb042a33cc2d68cf31b76372474f8214877b00d4199833107fe0ef22d6c0531ee514ae3ef87b2877b0e0424b43b98772121c1de44fb8a620f9432642159b8a02ec35d8637017613ec6e480bb0692060c2cc86311b9a18cc6e5859d0ab218541868c1f062614ec2cb85130ad215942d68db11ba2373c09086ad042a14ac2f9c5070f4617cc3e987b69ddb3e246b846bb9b8a02ec35d86378c6e371a35dccf31b8a36ec05d8dc9069e370c27b86ba93ab0fe423244f78a7613da3e5c6bb1b751d0675786390e4a19343a587ca8d7703546b8463786b233ca27dcdc3069e33ca27bc3fb1ec1110e3f58741052105766dd80cf19e502ee6e4815d0176110c67980531b1e01546d8886b0ace307c1ba81830b32165c318850d1b9a09146e882330d5a2aa474c8b16848b10a4342867f09be091435d444399e6014c27b44278ace18da05dcdc902ba37142138db10ac233cc221803b1eb2060c05d8dc713aa035c3b28d710f260c243eb828104fe3bb410d822b1ba2373c2078f4882a714442c940bb9b9233cc7b1815d0886109c6d88dc50ac23d640c18d6502420c3401d8007183e3074184828104fe3bb40f3822b048602ec27d8213055a3d3c0a9871d0fbe1d5c7b38463022e3afa7a7cdc9183e06c40da8dcd0ac618c42d3861309be1ae227dc56102420c346b88f4f02a61c7439287df0e961d5c3b3823f1b9a158c31885930a4214ec6e184fb06453d3e0d881b51b9a158c318859303be14e4164822693ab371c6e28f4f047e37446e685650c6227527acc42700ad3d0e26984f289f714ec29c84fb1b85109e67980511b1e109c435455d9eb208fa213c0511b1e110c0bd8dc50076004c0648d711e8a3de47a18dcf061a08ac1248dd10aba3c7c31c84269ef305ec2b4840d082a374412486831cd2055a221cdbb1b8a33cc7bc8dbb0076001c27b80511b6203546b8856102ce04847b1830d00c2110c37486ed1ba21f7c3c9842d0eae1c8c7b38f711d7e118c115810d01813d9e1fe8f689ecb13d4774415d82ba33ca205c1291cb91026204847d08153b1e0278ec68b67013c2d98eae9ebf1b743264f5b86260cca7acc0791e2a1d8a7abc5650b253c063ab87df009e3c0227ec4fd09ea08bc0a844278eca3e1433743fd87f60ff42138dc2860b0c147a9c21305013d0610d8f3387fa197a797c21b05013bb6125827e9d8f))) (q (q (ReplayFast.packedGroup 6 0x134c783479b88fe0eda3c9c53f1f0d0ff672583fc81fb05dc07e47918aaa3c6205dc55501751e3e2ac8f208f1b04a473944fd809613f23c5c3131e591a7e027869e8f13047c74e47538d223b02353c6a71d6503de07280f68207039c081469d8d1a1a7209ac11f026903e607280f881f7039407d40f381ca03ca07ac0e501e90c7e185831e820b039c082414d8242053219dc30d0675053e090814e8d671a3c359443786c610da388c7530e211c163a987048e971e743cd46df8e961b7a3b2c7930ec91dbe3df876e8e6f1f6c39b47478fca1d1a36dc7e50db51dae3f2876a8e931fac3a447398fd61ce23bdc7b90fa91dde3e987768de31f7c37846d38fba1b4a283c7a70a0d11e63c884788ecf1e3423c47498f1211e23a3c78b08f10a463a482908e8b1d1414847438e8e0a4236dc7430521001636d80048da71b4c00246df8dbe001211fc049047d1d5e0278f708e4b049c77f452f8d2a3bc2099c52f02651c6e3498f0c8e07013c77546f589aa3c12377c6911d5500b60b7802c8ddb0c4c75246d7862639fa35cc3131d41191634a8644832704ac0c946b58d261ad2352c6930d710566094815882af04a40ab40ff81d203fa0a3c127028d051609381448283049c0a04143824e050a0aac12902a90cbe189832e866b0c4c19a45a98d2e16a2351c6910d491a8634886a287b71a443504347862a0d1a0f7c12d03dd0c6618c83da827f049c09f410781d6041a354c6910d510cc61898330865b0c4c19640a780a2029a10ac4df042917d62b885f48cd301447b7464b85e63ae2301c6931d7916b602a8e6682a30c4c73c40ab8aaa048405581508aaf11fc1dd44ff8c2e1602199c47905220ccc3c7446180c601e221bc02f0ecd10c62a880ab1e4d10561778e4686731c0c14883338f3a1d22181c1f1014509463a58724841b0e041d641bb8c3a160205dc1691d5e02ae76d8586814f04a41288e7080f73cdc2c2405d9e6a161201dc0bb19e600ec0af81731b76017402187a31b89017667980bb007605cc6dd8c1d183e057c0b58db100ba01542ba80fd06061d7c6c780c91ea635c202ec0bb19e600ec0b58db1025205cc6dd815f1b8a0c342a9835b014e103419d87630fa61bd40558d7100ba371c0688d8f048e01447368155020235940d8807a80bb33cc05d803b02e636ec0558d711b8a154c186835b014e103419d87650f261f5c3d787610fbe1f0c3ab816b1b62057c02e8f6706120ccc6e881bb0022001c7a280a31b9e07c429286390c96160435f8668837733cc05d8dc50aa60c341ad80a7081a0cec3b187d30dea1d943c987d71aca06ec0d8807900c635120ddccf3017600ec0b98dbb02be05ac6d8830906663744094815902aa15bc11584ff1b9902ae67980bb007605ac6d881731b7606ec7aa40a7817633cc6e2835b007605ac6d8812902e636ec0af80a7048e01440aa83390ec61f4c37a80bb19e600ec0b58db102be014409481731b76091c0aa8d6503620304080807a814f33cc6c7886b017633cc01d816b1b6202ac6b280070022363c0dd8d711b8a0d6c2a9830d02e636ec0af8c1f183a3d146e7852500ba0c241998dd11e3e1d843b287df0f261d5c37887af1ece1604051809f014e185410680f10372077c6a2819500c601ba199c24904fd056e09482490ae6055a055cd8f19e621ac05d8cf3007605ac6d88c1d183e057c0b98dbb037635c46e2830d06b605746e88f1f0ec21f7c3ab805d1ece15e420a86d706660dec01a80a71e9e03f203bc0ab00ed03f6094815b02b208f40dc40a7842603f40534333911611840888d651a8a260c0558f1a83770324679415d825216b201dccf3017606ec1a4836706b60dbc6e18dc51b8e0c4c0ae803b008200fc6d88d8f0aea3c4a0aeccf3017606ec1b38dc306260dbc6e3835b1b8a0d2460f8c1d02ba10c41fd80351d4a0ccc290850d0a1e14242a085451b96373c21b840d085210ac6e88d8f0aa2155c31c866f0faa1ee439087ad0452160c6d8861702ee01547a58dcc886f1edc230443182ba33cc05d81bb06ce370c189836f1b8e0d6c6e28349086210ac0298e4f068e36c42a6856d1b9a10dc392874b0f6227546e785250b7b18742c144378626014c1a3856d1b9a04842a685bd029d10c67768cf282bb33cc05d81bb06ce370c189836f1b8e0d6c6e2834908620fec01a83330a1205746c7842b0fa110c63e58cf288231f943bd41bb99e61bbc6d8804101761bbc6d885551dee0c5430181bb1b8e33cc3ec8d710e36363c21884370f66370c37684108f6702ec76186ed8f5e1e4c3768f3c8ddf3bdc37781bb1b8e33cc0bb8e428ecf0c2c2938f2a882300d405d8c1f183a161c79d85210a4a372c6e78401066a39f420846038376371c67980bb0dde1ecc3b38dd10aa2180c03f8e5d00a6393c7428db10456048402081510e4a1d2c3d88dc89cbb02ec3b38dd10376371c2bc8dc506fa103c586460399e606ec3018dc69c9f05dc3af47678f661bbc679824b0fb235c4742803b00a61d9c6e247d98376371c06b8cf28f671c6c6c7475d9c9e0bf238dc1bb1b8e034467946ef8376371c7a88cf287fb3b1424b808507b50fde1ff83f6837733cc05d8ef703761034214842b1ba2363c01f80cf1b76155c74f83fc8aaf08ac1198db102ee102a1fec5510fb106ee77b8cf30eba06ec02087a302ee) (ReplayFast.packedGroup 6 0x64a18fc059037a15bc0af8157063e01640de856f02be056400381571a7632f465d85ad1c6605cc0b88dff1bb6090411e8ef08b5b057c2c4ced300b1082e02c81bd0ade082c71981790c62055c76983b380b218c418fc50b0c26137c76d420b9ad234ec10584151a7601dc6af420b80b206f42b78d3b1ad200f43738ecf0416376c0ba8588841734ec20a825b0f5e082c30a858a841701640de8d3b1ad200f42b7852900461ba438a813503e219a46ff80fd1c6e00b46c5831f1c3a16b41d9820b0c263b6e17986a4841714642858f33041634ea18fc6e71d9e0c7c69d4e358a32142c32f46699a761b9c7678059037a15bc0bb858982b2015470e831f86b63a2203bc01f007a018202cc0771c6638d476d831f04b61ebc3348e3500ee38cc2a780590b113b6e30f8e26863f34ec18f86691a76357c00f805900c139fe0be82190289276601b8f5a877b0ef4030466980ee38cc212c4151a7510862128421092d10561b68e26875f06d41d743cd87f61bb202ec54f00b90c1601a87d880df01bc69d4243830214f40fec217028903f60fe8e7e80ef01dc0c18dff01fa34ec1218e1d1c4e0d841b58e111c5e13dc31b8eda848734ec1ac834f0609055629a8ed081fb38d403b81791bd634ec6af801f00b2090c6b440779abe016471a8d3b1c4e01dc717836b0cd234ec6af801f082a389c02c80771c5e0dac03086eb0eee03f44ec853b0ace165430a83cc80ef01dc0aa4e9581aa37fa73fc5330269055602c80fd13b214ec6af8d3b003e055411f8e1c93b3389c6af8d3b1c220eac1b08ee881fb03f46ed8e27069234ec6af801f082a016471a80610dd2397c3b18e951c211d8e29a87d081fb389c3b18e1101fa357c02c8e35072e0eac0ea862113b11d8e03b80fd0a7a357c02c8e351a761d8c73f8e9586e619a670e85598ab219a273fc1d50b291d8e03b8d5f00b234ec2a685671c3a19a600f8ed88abb0e0c2d440fd8a7a357c71a8143000e15746f5807701f9095e0f382568abb14f40a180331b1600dc70881411a76357c00f855d1bfe01dc10c82131c6e387429883e51cfd15766c580d51a75105669d831f807a35a2182c0d51c2238bc27b8d8a85ff159c1b98f1c8487156c02081b500c23b7c0a7415580b238d469d85591db1016671a805902aa38cc17f82431abd0bfe0af807684870554719801d000e057c69d80fd1bd6058c0b38ddb1bfe00dc0198e111b16084c70e8e27072e1c0c3b08e5f06120c7c14083e5043238da11fc56706ea165a109cd3b0192035c6d686371c5d03f669d8e951ad206c401e80630aba38742b48d3b197a32ec1098dad019e03246ff8d8b060a03f2109cd3b0cd218dc6ff820b81b238ba0aac00702be34ec0b5817302e237ac6ff8ddb006e00cc7088d8b1abe0d9c1058e1d0086084c6d6824702aa06c46b480630ab9084e0648d3a841734ec0b98dff02d637ac0af875f019236b202cce351abe082c02c40779a7601dc7758e1c8417017c69d40779a763e0c708806f86c2389a02ccd3b003e057c65e8cbb00b201bc71981b91bb6047c0b1816d1bd637fc2b486691ad236b403180c901a2362c71784f706123844140830b042603f402a8e1d047e1d843b186d91e2a01da0dcc15f1a7632f465d853d028a050c16481b91b5a090c6f581671bfe0694105424380a21052105c1b91b5a32f465d820b055a0bfc121827e837334ec06780c91bfe085c6c5406f9a76007c0af8cbd197605ac0b981711bd637fc6ed81b9002201540288e1d1b5a35a40648063047e362c3b082170de204fc04e819501e201ba0dccf0101fa14240a28143041606940dc82ad04820552780c1a9042204fa77fc37306613bde2ba81589de305140a18211034a0ab2776cd3b1dd70d547134edb9db636b2774c39713a53b6e0658d8a9d8301347234ebd8efa1d9a75cc7150f561612759c7af0b1518661e986189d5712dc10647a587c20c8a20ac5690a7a1e940ac8145082a050a752c54902893a862a481429d3f04d46ed4e9d89b239aa74dc22f015539fe7808322860700c4191813507ba0c0a1d7c55502d6053a1d5c3ab08fe0eba3e1c7c30f6539f61ee8e7983e20282720c5271c821eca739c10102391dce01583970ee51f2e39587428ee70f243ba87731cbe3b3c3e54e718ae605620f6c1ed0a5d1216242848d0775399e729858a9cbb122c24a83b69c9f100419a4e478aa6149c79c4e4389c2041a720ce530b010f3627583cc9ba304046e7c4e5023937362b185370c5a164a6e5c3951d9137263188ed29b8f12c42794dc585e60ab26e1c627079136ee25983da9b63148c31285809b1f086c20144318a4e10c26b8cd650b151f762a987dc80bb3ba430f805c9acb1ea46a2cecf0e0533ce31487be983f148c3128584983b08ac0554c1b896e1c1a60cc5250b0d1ece01587b293ab14c4191498381620cea445c3fb1eb521ae31485848fd718a42c547e589c20bc408347b18526097203cc7b100f11f7e2b285968fbb3ba479a858a8f633c5400246df8dbe1ec22c5c58b09ea16223edc54104191f662008e408faf138c08347d589aa13ca3e9cc191836125a3e8c3971da11f2e7b28ed08f87394c3dfc5270b091ee62b683468ce319c43ab47b78a6e16423d9c3971d911eb6242848d076d1e9e03c8f17029d1e8e0de856f02b11e6e23d879a8f3b)) (q (ReplayFast.packedGroup 6 0x1ba43738e5f1d9e1c0c64184f50f3e3d64115855a89eb13d42aa855f195232ec2fa83730fa231d231bc35506da0dac6418ca90c6e32722adc6e71d9e03b407587031906014c05e41b5836a156c3d34dc9987e1254245815f1e8a058c612853d1b920eea7a3c15f036a3724659423d82c60db42aa823c9e8b30fc0b58ca89e7f148c0b585849def015477b4f3d8e9e0bf279cc62f1e6b125424583ba8ab30d542ac4f339b9a0ed2798cb8b06a62e3a796c3930e91165629b85949d7314a475c4003872e0d2c01583c90ee61dd400186f100e53cae2b485929e4731e45f18c6100de174465f4be3984e31844458be297ef03245fb417b82f6164a790c5370bca14442c847178e2e01ca0a3c033028d3c7e5c5834d170d31ae78f836706da31aa78fcb8f06be2e1a78dc49509160ed22f5c0350bd53c662cf8ee09b1f03b407484830922027c6c7809c9e2f03b4075842b017d3c4e2a885869e1b13ac463451581da03bc28a4b078d5a2c1a782c5110bd13c0635185e69de30e741b38ed09ddb2e1c01b8b7c8ea712e416687528ba308640a040f980da03e22e2c5c50ba2147a775c5410a7e100a774c6970b4b169424b4ec3894213f2759c4c70d1e039425087468883110422283d308d1051e10e81469d3f173c2e1851e9d2b194432b851e95df13142638aee850f144c284865e83470c1407f419f83460a1c0cf4e87898e13244c04e7d9c0e349c1a78e149cf30d0c1dc4e3788420eda719c2d30d4538be1e8844b07d5338e2608ce29c4f0acc6734db799f2375c0b58db6828f151c0a3438d88ee0e341f44e1d8b563982708c6011bfd383e17986849bff0bdc73a4deb825e06726edc57302ad36b61638e60840b1cdc1024d9589b63ac26c5c38900c935a62a18142848b14fc12285e49abf144c79f4d3b88861c9c0ce4d0189be3ac2679c5430281339e0c481a099c70b4c7304cbd8a7e3daa2e9c1490cc609622e3c5d30b8e147a39fc4b305a213541798e610d4a39d42e5873e8edf0b443b749d9890e0eb24eac5411eb521ae25986a28fb31cf4385476f896616223a1c56f02ad1cfe2b58ea68e67092421f47198e0a1dfa31fc3410a3d16b6399873e8b13175c730453b83c6052c3a18733036d14c6762865e89fb022c07b44f783c6110a212c3a10ede1c021ffc54702810ece37e86f68667395c104432192b201b4478404d8a7a050201fc03f0642013c0268ce2864300fc680804b19cd00fe01f804100863652121c53b0641084e29c853b1c1d082e01880fd0e323cc20dcc3d1066506062d682ac829b1354352406f87ca275202ccd3b041637ac0c0805902c6084c0198dda80b3090c0378d3b1ad200f40dc8e11004a0184373879f041637ac02c8f5904560534719852707660c2413d43b3848601bc69d8d69007a06e4708802500c21ba438a818103e2085c74f414d841637ac69d8d69007a01bc0dc8e11004a0184373879f00b23d6411582430dd21c540c0888b0306376c13e853503e204d202cc24300de34ec6b4803d0372384401280610dd21c540c0820b1bd613d42aa8e331116376c09a81f100b2060c13e40599a7606e4708802500de35a401e80610486082c6f585551c661534373879f00b208ac0a681b10c62060c1d985928607155476142458a32197a121cdff048601bc69d8d69007a06e4708802500c21ba437880f11abe018c03883971c4d090e0378d3b1ad200f40dc8e11004a018437487151cbe060412180331bb614d41918e7d0269090e0378d3b1ad200f40dc8e11004a018437487151cbe060412180cf1b5a01fc75f830307ba376c191821d0a6238da121c06f1a7635a401e81b91c22009403086e70f3e1ba472f8181041637ac05085eb07ba36b427e832280df06e40378e10842706041058deb1a76058c0b3816b1bb637fc1218e328373357c0c08035041637ac6b48d3b037238cc0b5855507fe1f6471b8525042638bc1b78077048a161a109c1b91c66060401a83ff0fb238dc292820b1bd634ec0b58d6900c6007c01e83fb1eb60cbc2a4838b1bb610943748212884b34ec00f86f10e2a01c409a80f11cf10ffe1058deb1a7606e471985551ad205ac1a480770dce1e7c01e8f5904b61ebc21283ff1bfd10961058deb0aaa34ec0b58181006a08bc6d6858700fe14a42928ddb1c6e087474343ff841637ac69d8d69037238cc2aa816b00ee096c3d785890b0d06e669d801f030200d41058deb09ee38bc1ff8e1d0ac20d6476c816303710ffe29d8181006a3bfc1c081810a7600d41b98f5b07fe0eb477f41819a76362c0c08e94804300841b287a48303362c0c08e33041637ac2aa8d3b02d600846b4803d084a018412d87af1c4e33cc708886b0b13148429485251bb638dc01b8e7e882b15244ec4213882a01820c0cd3b042638741058deb0302376c0b180211ad200f40c18eed00c20164318863f00b218c43738ecf0dd2397c1058deb0b121c0c70e45898b1238bc1ba85988b1334ec01085890a4214ec65e418180b214f40c08dc8997b1e94708488b8066090a31fc3490b310c0e29a830283df18fc0f7466989be1a921dec37111150c7e2a48037066906e60dc8dda8483096c759423d8a520ef2105c0590ade34ec65e8cbb037a082c0af815902ae003c003831f0c6238cc0b981711bfe376c120823d1e020ab40d285ad8b4e) (ReplayFast.packedGroup 6 0x541a4802716fe1c0c0188b97069200843b287af0fd62e3a022c1ab16da2df40148788804f00b40a981290b3e0a642458483062615047538f070bc100560188b97171e05545c78031172e18a40ae802118d63cc41b485f517262db45bc8b710852018c02287b9000e015400a83bd16fe2e8c5ba81210aaa1494013807d0b06235436f415d971e00c45cb802d0a8231ac0aac6291621054e5c58031172e00845c38f1f0a4e3c0c3d48d4516fe3a4c7608b78806339740168495091600c40bc8dcd077500c65bf8b71008e122c24a80310775034e2308b6c806300b46e6815306e62e1c1ba8b93069200b42cf8b8f0ace0c5429b80210916120c0bf818316fa2e0c1058ba300621c747578ba70c7613cc786851e806300c472f871502aa034c1c581950425054e2b3802d0c661eda07ec04f0f1d034e01885351d95031e24582a11ce902f679b8c18807b0904030403989160a843524021805a057c24a848b0542120c2488039004214dc319803d017a1f3406385ed0d7a034c07e85930ace10ec0ae82a1091617b435e8c4902a630c20aec1630fa630a40a9c40f0d5a2d4a07ecc3702c63082069c15f01a5035e35185e281a714dc0d580790c66034c2888ecd0bc9034e29b87ba818f057c6e680bd007a14dc01c815f188606d46508cc302c6059c07e81ab00f231845f1801d028231e42e881f106ca32fc79186390ab502f60af85370c663caa01ec6330a6e02f401e856902f502f601e80bd16f201447a68f34817b00e45c180d3172500f601e8b7916fe00e45c986330a6e057c24582a1054e12447ab843f04ba2e9c1198413156d00f65bf815f007a02f410b803301f902f601c86330a6e057c076848b092203ac7ab80c7017a363c00380bf0876159c2c940bd8456057c29b8f57174e157c4458b7d172603b40748035017a027c04e8ba307ba07c429986390c9a1f0435b866f084e103c5c540c7891612440758e6d0182014c21d403d80722e4c319853702be0a6424582a109060a9c2488b75007a01e45be8f57017a089c5d1840707c6080454586a50d462a4435f8a8e817b057c24a848b05fe3cca03cc03701f900f65ba8039172618cc2418491080a2e1c1f08b930a6e057c24582a109223d5c5d385931b9a159c5cf86bd171610ec20786ad16710086016803902be03b40758153007a04bc2a180fd035600cc2e88007003a05040f8802100f23bb45cb8b9316ea2e8c29383630f4a1d6c3e380cd09f62de431c80bd174d01e603c80c701ae2f6a063c16b01ae2f2a03ccc9902d630da010c02d007a150c0af81ab028207c40a985d1007203f401b8033000e031c0ae807903762ffc5f88bc917f63034604852700420f8431c8f5e837703440648bd680f32e4c5ba80cd16f100f60af84950916140401e8078818f03b4245849101d6014405382470ebe10ec063415382a606ec11e86d883772e0c1258b9682a713d401c815f025e03f401980070f46054c7768b75173e2e5c5c98527086e153c1b18e5f0f5606ea0a9c1531932036462c415382e62f3c06b8c548073057c24a8483007208a42a180fd035600dc1d48153047e13d20a9c63302a6084a27ac4f5172e2dfc0b48b82847f1254114815f01fa001c2458078845300e40af84950916085c11f8b83049608a45cb423f82be00e410b8495091608fc11486d8847f057c01c8217092a122c11e822984520dd41db42178dd62df45bf8161170500e60af80390a6e08fc10b403982be00e400380fd007b1254245803d0a0106d66218163184d00e60af80ed0532120c07781b5007206ac74185d11d9a3ce47804039836a057c14c84830c6e18cc2cc859306ee144c28885151d9a178401c8f410d4518de280815f0f463cd20dac15f0a12142c2a085370a863b342808159039207040da45018c6e14045cb455b8dba13ea27ac4f50ab51bae375816d02ce3042375cc2b02c6305236ccc5902e2305211ec173047918de31b8c3b02c6308a31bc16b02e230422adcc5902d630aa280cb7f02ca2df227ac17302ce30ea125c16f02e62df211ecb9702da308a114c6330ad2165210bcdcd1e35084e31985370bc906d614c84830bce179429f86a281fb06ac6b4402d805a323a05ec24b017902962a38e7e80e301c437986ea80f31e8c1dd402d97722f1c0168b9a807b01541db402d892a122c1dd807918ba00f400f80ed01d208a40da815f02ea05e403b8c2519521ba42948e5f0e2a04d43b180fd005a07c463a8cb717be00d420080a4836b1e8c02880cf180501e601e849509160eec0bb8495091606f477b83b6807b007c01e8063092a120c1d68c3f024213d460181b502ce3d140b18c5d184a222c29e8bdf1e8e01f403c830d0616320c10b8c74836b30fc01e8063036a32cc11480771dbe084a114c35506da0d846418ca918ea18c4213421380c600f461f81b5196613d46018121003e125424183ad05420a9c03b86e90dce397c38a8ecf0e06320c2b6823d1eb208a42808ca90db218c403e855b17be31741298213184a05fc12189c1072e31d2109c49509060eb43b180fd18ea084c01a8efe847b007c24a8483075a08bc62e855b19521ecc63a8217184a18a411e4217890612440be8151006e152418f8371028b39fc0a28217080d156e2b686310306090c2c98c750a421f4227acc3f003e00f46e4863700ee)))) (q (q (ReplayFast.packedGroup 6 0x391e39b87449843308452082e314d530c661886fe83e71bec38084430e5607ca0a4c255029206da0f9c28f03e6066a71ec2db05f938ce1388a949c4f18c43014dff8576129c04880f6892b0b8424a4dcd937a09944e14dc9806e3a926e3c6ff0e6e080a6c7c7370e1529d6135827114e9181e72b820680fb01f411344ff8c0e13fa6c5c5a107750efe2d083be9ad3001c04f4d05859a1b743544cfd9d7e050a676c4cf05d20412661c2cd0cb212e43544cbf8b1a0cfc1bd4a8f951e2c3a381c70315e532ee3c48aa104d6273265bcba50d322e72659c4e31cdd32a616b82fc96b32d645ae4993816202b44c94ca18a3214443424c9d8a7e178a64ccdff1caa136c2b98684991f21d436188ce9907063c6c54c79870e18623ecc7d90469050e10f8c2b028531d62a185e28c1f1a5c76e46098c12183c28f4c6b87a6116c25b83250805318605b80b50035174634a85d08a2b14545794c5d896e3a0261fcc3f16b9315672884c101d2338c5e5859f0c05312625e86ef0b922f2a621c3810bfe0eea61fcb5f0d862bca61dcbed0db530de3858c318df2037a31fc3bb07720e1c31f412f8c8e04ba615c21f0a8e088a061c05301852e6e266844b17351b7611085430db9036e38586f901b511de22a831d07ce11dc1cf4c298f1a0682613cbe315e5309625b83a6984715c43404c2185be0b9c55f4c1197723402606c78d0335302617282e71341300e176876297ff14fc29c863497e333f4676816f1a090ce60c4833897c723045af4b8b8ac62e2a5efc3d1042f133410b4bb98c0a2ee21d9c3b301c52f5e2538bd697b7129c15a8bd7811a03da5e5c6910376180c271856b0fad27064e08af2979302347174bc789be39d4352860509f92ee63058e94974f0b2432b85dd0d412e8e1618e44973f0cfc1dc45c78b8e190428f4b9b87a2085a5c9c34d1a392e3e18e8e049717159435e4b87867a13641da4b838b263b4c2b28e5496ff02c46c94b7d8e721bea5bcc6630d652dd63a18ddb1ca92dc618d83e8961302a40ae4ab188963922548c0ad046d2a3e22a8b3a813712ec04d49d9899e3ada28ac51516b91bae27182f90dd5275633d86bc938309cc4f64911859a1f32462c2b5056623f2460c6c716ad0de619f83788fd7175c67147db867a0de23ebce4b1d4d04be09782208fa7198c38d47d189be39aa3e6c5d50ddd1f1e19e83b88f870e746f647bb88f627623dbc697031a0ab23d3c5b7031206723d2c4df1ce91e3e713878d8e561c023c4c9ed04ce2aea3b9c2f30ec7137c2ff8e748eb701440ac472588962cea04bc65b0445024e049809700351c7e32d82248e0709a455d46f3864a0eaa375c78d00a2041a36fc6cd0db10a9615282970441191655a80af12e107a60f486448dbb0884111803302851b6646088c50a3d19061c385a88c6f12fc07f44fd8cf213f2300c383070a064a2fcc2db05ae25c22efc2d905ae29022e8c1e90559143628685090d09015e2b880568ab738f417e4535802e030a299c6410a3d14563668b568137026c07f44ff8c1a147a27ec6750a3d13ee2ff863489eb181c2ae449581661246266810488df17e42fe851e88c313641dd443786961dca213c4d30415009e1a98026880b155479f438d88de0e3202ec35300b90fde1a68e46834715140d1423b870208ea06bc54f01ad0f8e2928f1287c30aec27e430382d20c0a1d7c041075d0ef60148762874b0afc07c43a389a639aa1bac4d31b8d0dce258820c81a7151c06943458a8e1742121c567048501be1b28f74805f00bc0374305806a0ef211ec4e1047902061078080829f15140a742ff806e3a8217ac4c11c65092e01b872481f312ac07c424789561d7407c4241894a023416180f6847f135476d41a3865a12fc0d1423d85ea041a11dc7db075108e60568e388453180430140b981721f9210bcead0209082e1dd847f09e507be26680af020906ee27182f90d4906d62ff8602836300d41fb89d482f7177c377417985ee180472a415d85f21f5a0aac3a3074a125a0a9c23b051608e2040c08103dd053e01a8e4e81af148c27f4045896e00c61c08618802b00b479c8014804f013c02e40159cba00541a28015008a3c5c5c9856d173e15340188b97171e187c1b48153002a15b45c78031172e011478b8b9306d2009c2888509005a0a6424180d6808b005428a801d0ada2e7c1508571174e15d45bf85110a1200c45cb8021005a03a41538b7904ba08cc793871d1cbe1c5402285e507162e3c30f8ec912222e1c7768035065614a409a8b7501222ac2069c17d0ba1005600a8f3480fb05f4111402780622e5c5cf854f171e187c010802700fa2e1a013c02700622e5c5cf8b8f0c3e034c0a7415380622e5c010802d0356011475c8b7c829f0fe4074830512462c240468b7481a7125424583710769009e5cf8031172e2e3c30f848b09062e4c27984eb16ad00560188b97002a2e9c2a8802d0b3e008424582a10d4a184c0d881bd16fe2dc4023814f0e3e3c540698b70802b00b42cf8031172e008414c848b090600541a48027062a054c2a0837117262e3c279862909d6162c46087ab1d4e1c5402285e282a7009c00a8031172e2e1c1bf8429171e0d24075862902a615545bf8e9316f22d3405789a282a700c45cb8629004201f63e18b6c808b00c45cb8021005a065402240279716) (q (ReplayFast.packedGroup 6 0x147a4cdc457162d118623083468b8f147c0c685c68ca7194c1104993859a1aa24b8c4c10d51258624484930769026e165809a92af0d9c70246ed8a8617a2112c151065a1bb42a28224927b127c24d8ae492731e1437248fd856a0acc47f48ef88a6113c56e4247857e091a45fcb5308922d123f6c2cd1d2a1aa2131c47b04c51f9e11889c6874f12f41d347e1813e050a3e1c5cf0baa0cd20c2c127025206123d3c1e705e6094a3c6c5091e091cee227845716191cb63e18df88dcb2b5c50b83a512391ace7098e1f06b63492343c541065918a614e8293044d08ce4be8233129d174e04c81048a6b1a4c0f38dc482c3058429d853502ca05c45f8453b82c205cc0b48bf08a6b33bc0b58dae82c314d429d816102da2fc229dcddd02c6344229acdbd1b6a059c67b4417882e14d40b281711a0514d667a816b1b65105e6e98d2d02c6378a1e5c49f093a2b62133c5130a12196a131c47f076908ce13389728403114c5714097844618ec615809683f3113c2298b3683e7131420b41b7889e2bb2007c00f0a69040e17280e70205052617c8c48827f12e426f8ea907b6398475a82930c1639d207dc4cf1c761fa439781050d6606dc05485d281b70b7416d89a080cf01b42dc878c800b2a5408a81d103ae001473484df1d621814305810f03e6036c5ab82ed0d4a27b409f867300ce0abc16380fb1339019e17686a50cc627b413e8a7503e62dd44ce814900ce299a0a4c2ed0d4a1a4c0a48edd170639443eb84b9014224b46b9406785ca080449e8abd00ce28aa09fca7505da2dd434980c10c8a1cec163830917d6364c672868702c604fc6c640db822a074406d41e585ca07ba06dc0051cd2043c78680da81f728a4533893b1b9a232c4638b5d03120b943d3851f0d1a16dc256872d0e5634ec37287e71d4a07e432480fb167601b459183291835036e0eb80051cd2137c75886050c16043c17686a513da192c3498993133a036c0a48edd1ca21f5c25c80a1125a37341848d6e81b7036c1728a6681b724ec3f08b5c80d70bd465e8ce2800b04540028a94806306240db4005800a043c0eb81d1038a07946108a75006227c449f8a2d14d62afc033c1310312078c7234031806223bc48788fd04662412018c26303e6019c018862912c100c615d868f03e617c41e5803101b6282a018c1490d220aec09881890a7601ac2d5819d0e4e1cb471d86e503de1fb46ff84bd00610f2e4ab8edb12e1019e03383cb0c53036c52043cb87961afc51543cb8be20aec34786bf031214ec55e4263929626b44d98233138507965ad893913d6266c55c826301b500160028a9483670bfc67983aa800b00140eb89928293120c727802081f312e475a86a280d70b1c04582bb0d4236b432384991cae0822002cb5f12760c24002806b03ae074404580f9058e3b7451481d7026235bc01d8d4301421884314806d097237046de8b2304763b4a07cc1d713d901ae0eb810f03a207140028067099e0ba417581f306120aec35f8a69145606242f8806b02623ae472383e101f2052424c8b250e52396c106406b8d7e27ba033c6bf133d00160e281d1021e075c45f88c31272266c76f8a65144e0ba40c48e4703ca2d641638edd0612350c01d8d6300da019c035807507961ddc00240db83c6022c54881b302c6036a6c7c0911b8e37fa548c1e30576022c4ec8d8f040506ce17480ad03651cee533899d16ba0b9472242018d1a0b94100890f11fa2a440f18ead0e75080655d820114513c36163899d14ce2d74172864b1c8b24ec3f0c4ad07c21bec221ce3b03de2d22100c1890576039c16f81e30d1a12b42db84431a761bec3f08ea5040239123f6c90f155612ac1f047d98df61cc671d8eb683671f644ec41039c761ce42218103036608d2119c5f1099e039c0f182e30d1e3ab40c487ed0e121cc43598233036d3ae6173868f0df61bf40a484428d0f002400581930d0d373654a8131145129d653a8dcc9c6703a475c49939c6627b2322c9930c893ae626087d683d70b8475c41818a8e197200bc01703d6060262ac2f901d21a4c1698c549c97136c73a45339c9614cc24b4f0184da2bca6b9cd731af205946b74eff85261a8a1ffc3ff19e60f6a624c0eb0d2639446244b8385da0b1c5c185390a6e1a820f9c0e501ce23ba0cdc0e503e6066c07d4eed859e18da496c08b12593b7e4f58131144d3b761ff8cf30d41036e17184cf015a036c0824edb831214ea303c1e30c0d39fe17d8e7f152908ce11981049dab03a40224ea18e12021c7504ec18ae23b5275fc08f1c5d05263f687310d66198c0a44eb98e161cf45484ead83120ae436d4a9183c609945484ea5857a1a72750c735040d07de39486db03ee0672749c5430bc1181e15d86071bfd2abe17984df155e181435e4bcb85f21a4c0758e511796398211bc265046d2f2e2e58bca9c8f022c15d80e5191e080c2388e469caf395c1f04e8383c60812647c2bb0116371c1f04aaf89be147c27e860b0d79155e23d85568a5f0a9c2974031955e00c455a492d811e24b20bdc2d102f50a3e64788cc82930a3c0f081488c0f02443034e818baa0f6a3a2c6c7164d081610287449cff09bc5794e4f8b5636b24eac2c70d451f2e17989d483f7159c28f41f5897a1754106419b83f607d43e5819a83e70ae40f94e49857e1e36673878d01f1) (ReplayFast.packedGroup 6 0x35cc2b68ba109121524093831309021a5c24982ab1d822ea434986ad158900f603d815f045e0344619804118fa2ec41b6801f007903460e5807b045e1524189869709260aac2448481024e3b04068830503b610c2182cc4100b2327c020836f0f21034614d82a9060a0dc420a83f900fa092c0d580d08397057c03d822f0a920c4c34b849305560a6c24482a309020aa409383af1d8209542b0830506e210541fc807d0496073c0e58a9915f2098456045619ae612242a481270626120434b849305563b04291854d0ac20c6c2bbc0d91871158606c8ca6875f148c0af807b045e35cc2a6803f1866010418d8c89075e1ea43cf8f590456158406c8c7e8ac31a4c2168682875f35cc2a68523063632242b58dc1190d0c6e7928f7a845f35cc18d86150862051c6198c850082148c30b8c870ad6322405d834906de105411783fb01aa2f4a0a3cd730a920c4c34b84930556122424081271d8215b40a38cc50c2e01620a3cd730ada0c6c0a38cb5188a148c02080bb06de08bc18280d517c9051e30b80d9193e0c14068c0d517c101ee0af8b85185a01ec6268d7301a2313c2b3856d18b6318c3358d730ada318c2b38c5b028e1ea43cf83af1781051e6b9856718b6162c1b68c5281a303440bf8c5a81a32e14616804102be0d6c0a387dc80c3007c030407b985a0344627817f18b6149c5c2834f0ac201040af807b028f1854218862318bd034634b8695024e0c540688c5b0a7a07ea068cc2d007e2e140688c670abe0c540af8367028e15b463185770f7e19ae30a86170862317a2bbc367004a01043d7825b00c1051e5c2802502be1a5c34a81270a3e150c09d8c5f0d3e1eac72f8dcb18a5034634a86930872025e2b8867e807f057c34a82a30d260aa4129817f007e2e146168c5b17de15543358c670e3a025c6268577028e313c2b880d10d1210a462b45778d2a1a4c3df861508621ef42bb8c5e828f155402087a90f3e3b3c4c18756812f35cc2b58c630912049c18984810d2e124c15585491d82313c5c2817f18b6057c34a8691028e319404b81370301051e292802718a5025e125829b0d220aa40a380d118ae0fe404b471d86ce0d6c6268c4f0ae235ca335c03f170a30b45f7817f18b6057c14d82a91e4e1e7c3d4866b0e3a0d241b7836706b6315c6268c4f060a092c54884148e3b0f8c632814701922f42335c17f007e316c616815f17de3c9c3cf87a90aaa2e140d5866b18be0db460f469f8d2a1a441b383e303023192335c17f007e316c616815f17de3c9c3cf87a90e3a397c2aa8b850356317c5d6833b0cd60d6c627869f1b82318a335c523185a2fbc793879f0f52198c2aa8db30b0a1a7c2bbc61718c50cee00f85231de1012e1ce8ed0807f05fc01f804b067615da27cc3f90cb50cee01f804b0e460cec27c84310aa2012c0af8f7b0f3e1ea46e0876089f31544025815f0c2a1d942c5858306da13e461a82311ef61c843bd86ad0cd51d963d4879f1ef60cea391c03f0096057c19d872300821e441b680cf17f11d860678c048e470cec30a84310aa20104757879f0f52033c6038c051e7618941b3835b0d3e2fd2218c6970d2210c234fc56d1ae631b2117cc7f18e2328c2b68d72809705fc0af8b9917022dec117804b087a2e842b68b8d0d3e37141ab8b948097057c793879f0f521c843bd804b046215543c88583069213e429385250cde2e245d28413082a0fe45ca443d8d2e1a4430a8617173a10c60d58c74845f057c6b98b8908620d7c5c8403f82fe0aa4151825302be1a54349803f045e308c5d4422f867610f42b8822e887b010418a86970d2a1a4c0938d730a3e148421e85770ec21a2421487228ec33a6c60747238d2a1224349848f0d0210fa2bbc0cf180110f634a8693087a32c4639868906ca10a464d443d8d2a1a4c1b7836718f631c42148688807f0aa41518253007e1a54349843d0d022ea221ec0cf0d2a1a4c3408c0e807f00fc5c0833b819e2fa201fc03f0ad62ea4117c0cf181d00fe01f817f05520a8c129815f0d2615dc391822f16f630043418bf506b614242a6869509121a44247840d087a0cec3b087651cbe1ebc60c8c0b0cb60fe41ee8bf30a4e39ea391c54d02fe057c244848f1eb21c8c3b28daf081a10f46de833b069237141ad8c011ad2032c20a83fb17b937161a48b9916f60d340658b8916ee0fec20a4dc18a46185c2c14dbd97ea033c5c64db584621a443498aa315861b0c5624db3985a2fbc627869f18cd0c162a483049b5f1a4c3414d938a4a32526c6c57108721a226b9c6970d2a049c18985490a3d35a66408c73069e2e623b8c7710e0a0e926b1c527069a3c0a699c5550b0d340e16d82b103c60bf4081874c99ef02346188bd699eb02b475b8265186d1f261c087c899df15847734ce58d3233ea65ec0111ad1312669786991a6530ae3c284ec98430b1c35046bb8936131435d8e2e983712bc22c8e3e97472e8c7bb810497e30f847bb81ee97d70b1c3e64b8385ee39522aec5c90ab92d6e2ed86550d51118623083b891831b2446044f5832213d25acc2bb1d852c9626c8e36947f0b8c51f4b0d8856282a56ecd1906be34b255fc5710d11266626384c9098a266255cc489076d2a461fc822294eb0b6c0f7405180a23bf2532c48909260eea520c4d90879289e0a782a49417014c1a349a18aea))) (q (q (ReplayFast.packedGroup 6 0x1a440938bb3068a32441ce802b1cbe1eac07e8c950a8e0c0c03d89dd135630d42db840517210d1634b86910dd903f66368527073a00ac72f87ab0d320d140378c970aa203f21a2c64718da1204348848f1916100c1ef8b1c867705ac5c84303804e0d14629825182e62e42118c6970d2218b42f041ff812e012a0fec5531c8107ee34b86911d25073e2498ab883970e641e4404b8d2e1a44025404980923a22025c543009506061cc8bae82433b3c3cf830d02421d5c67786650cce1b544fe85af13bd05fe2b1896082fb00ac5d941518912124c19b83b6809706ac2f4402b8056012a09dc3d11d7a38ba09cc097004e276a09bce5909d903f63118580815730f433182a30552316c12a816704622712019c03303f900fe62f8173173900f61a4803d02a200fc0558355069e31b2055cb9106962e2201fc349007a054401f8b8d18d20d8463e4097892612041d4403d807a0d240138599004e124c240809705fe0ea204bc493090217641d6403d812e00fc01e8b98812f00fc76b8b9106b631f201fc097007e00bc1a480ab18e603460a880bb804e124c2408079075902ae01f834906da0dbc05580bb02d631b4093854900f630d205dcc6d1ae615b46498d730a9a16f40a8838b004e0bfc0ca87ab0a5602ec05ec59d0c2e170205dc02700f23242055c03f062a0d2434b84930556122424081270a4215f403d8ec1186a31b401382a30552372420a8d9304320fe412a8c570fce329a04bc03f005e0d240138b9917120bfc0a880970afa148c2bd8b9d0bb227ca04bc03f171235cc2b68ba1069210541ee81510716009c6e481f105fe06540178b990156140c2828b9106d2187c5ca83f9174a19343e287b50b82025a055c127007e2e242a4807b170235cc2b68ba109120c54240869709260aac7608ba9005e2e645c88121069210541ee8d730a9a009c6e481f106d22e541fc8ba50c7219343e086d50b3a025e03c8b9c807f00fc1af8367172100fe017803f173100be093853d005d01fe0128dca80f71a5c34a83151341009e0ba817d004d01be34a86930ae210a433f40538e0a03d2020c6950d220102027ce531a65010610c8180807f0d84646403d80a63202013c17f007a009c03d803f02be1a5c34a8693024e01bc6b98c730616010418a851f0a42150c2a38139195632bc02784390cfd013e61e812105461a4415482551962157c1188f7b0c7209445618a0d0b62141a020c17f004e01bc6b98c3d02be32046b4804f0d2a1a4c33f8681081a08ac020406f809e15c42b5896080a70d54646404f804e05fc61e807b05460aa412a8cb10462013c0ec8db4809f1a443498ac1158a1afc5614047955209a456540418ce233ba01ec02702fe2e62017c6970d2a0c540fd402780f600fc013802f17022e2401e804716e500f601e8b8d0aaa057c34a869300821ea43cf8eaf1eb22ea41158d8c808300f45c680530a4e15540af8303172a10ac0208ba90176160c1a4843d0f722e82020c6950d26025a01ec15f1ac60d3402785f2805f009c0af802f00860fdc1ad8553007a01bc2c5403d86b6010c2f9402f804e01ec01f815f024e00bc6178041007a3dec3cf87a900fe0db4636407f8aaa1e44037cf3b0c2a10c463b403d98d21a543498c7b007a10e42b885f50a421a241a48c1c805f057c2938367005e397c3d5858b1a6618542188c410c4a30d2017c15f007e01ec05e806f06ce01fc0e580ab188e00bc5e640ab86ce149c34a8693008202ac11580d501a22f4c2168abe80ff149c01283671da20e2c73d83dd02be00fc03d80bd00de1a5c3488127006601fc07e804101b202ac11580a3027604dc2f481cf190a0cec5d841cf8d2e124c155848909020c540618ec10856329a07ec07f00661a5c24982ab091212040938c3318960c54760813b014501be1b3852705460aa4331855104aa161c3d587a91cbe1e7c7bd8c33188e014c037802f18722f342158e84817b0d9c293815f0d2a1a442a380bd0aa2161c3d587a91cbe1e7c73d8f7b07ba03f205ec54706ce149c34b84930d2a0aac24484810d22049c05e83150a3e3b042a685870f56397c73d81cb07ba087433040bd86ce149c34a8691186634cc3d58e5f1cf60f7432d403d8d2e124c1558489090231ec63483151d81009e03d803d004e02f40e7815f0aee07fc1d7852501b232921d7c35b1a661ebc06c825b00ee2f120e7c0d10802073a0ffc1ff045f14945de41ff82be01ec01e8027017a15dc1ad8d651a65073e2a486950d22198410e80d181b203545ec40bd807a009c1ad80430a9201ec0af86950d22034405e8c4707f203f6330821d01f902f66b9854d017903f606a8bcc81a3009c01e8d730a921a5434880d10ad613e40af835b1ae615340e78c9301fa2f0a0e7c35b1a8a1ea460c8cc10ab22ef2068c03d004e0d6c6b9854d00f6057c06881cf198e359460c41cf8a921a5434883f90cc208740e5c0d517cd03461ad815f0b65009e01e854900f61a543488b8101a213e40278d7302be0a6c1548ba50a4a009c20a83dd07f62ddc03e81ff0496073c0d58b9d03961d045d441cb8d2215ac5d0843d0d322a6a013c04f069202ec5c88ba9004e15ac5d040d19ae6057c5ca83571d8e2ea42b58ba1087a35c201ec549062601ec34b84930556122415184810552049c01e8b81171a3b0412a8ba90462) (ReplayFast.packedGroup 6 0x25e1a9836d1a2900ce0198097119501ee1e8808d071a1d22019c07b006607740fd40ff814603fa0ffc55b14e907ee44086c911c901ee0fd84df00f507ee46b8315062e0edc26988cb0d8a2392033c2bf00cd05f6250817c839f0d6c68b41b985f604720c0cbd7011a0eca04cc44f013229d20bfc08f19e905f6276878516b1026604c84ec82a30b945f8414784d604c40f18c8e828b022c06f4033862a0c5c26f803282731754671412585a2175c350412385a21622090cdff0e320faa07ec45500be038a06cca75015e30da06bc5d71b59034616980fe817b079c13a80bb85d6094a052c4b31e85025e269807b862a0c5c1db407989661f52037c4b300bb1344279405989b6125a02ac3671725012e37f877d07d100ce2ff83b4805f142428885e4805714a42c240278a5a00aa012ce6119c612cc08e4001804a0004629802f191603645c84001805e009c0008dc90a92120424782190066101c03740418d8227e201ecb170d822c5201bc623086900be0128037005e325201bc0010a921a5434884f8805f00bc00080271b920a6c154864704460fec037402f804a009c0008dc90432325401b8d73005e15cc64b85250c721a5c18986950a923b84649854d03e200f430e85810f563bbc32683dd00dd00de0008d73005e15a401b402f805e009c0008dc90432010401b8027000201e40128d730a9a37240f8803d0d221a4c64a8c3501a202ec6488c970a4a18e41b8831f172231f41ee816b0c9a04843e0404180020ddc0684037804a3232017c001004a35cc2b28c8d000235cc2b58027000201e401282ff0d221a4c61a8c9301a202ec6488617063e2e4422f816b03aa025a012c027000200dc012802f00f23212017c02f0002034405d8371017a0c7a01fc0f1023900be01b80250002152418980270d2e124c15584890902049c0688079190a2e7462f802f00f63b041b88cab028e0c1201bc025000235cc0138079173a2eec01b8c5f008232d42ac803f02ce32ac2b48c408083317c5ce82a30552158c2b7856b1956310412a805902e61f9a01bc0250002009c03c8bbb003e02ec18f80d11ae6153401e80bd06ee32ac01b8cb50ade31040b58ed8806f009c0008079004a034405d831f017a0ddc655854900662f8401b80a5008205ac0648c41180a0c247a4404180861564117805c804b00046b980fd000202ec18f80d1004a010402a804b06f902ae22f84f2809716ac34883f916de2e641cc8625196e2caa020c00101760c7c01380d1004a1524093807b06e22e0405e8b6f17322e141cc816913b500960008d7300820094068858d01ad009602080011ae6034405d831f017a009430d80ab06fa15b402540ab8ac6328c06c8c62804b010400080bb063e02f401380d1004a35cc2a48313024e02ac07ec02f02fd02ae34b849305561224240837d00f63b040558cb0804b01040008d730af2009406bc33f06f902f60008549006e009c240848f028901060008d73004e1a440128377008215bc02a80bb063e117c1fc8627017a035c0b58435188d035e3138691176e32bc1cc8699165502f63488693012f27dc4fa86c113d501be05d831e80ab0004013804f83aa0bfa025c6250c3632b2020c001004a0dc44b0402581a2000601381cf0002015407e40018096073c01780d7000200f40208c73004a14b41ca8ed10eb21ddc6e140418096035c0008041185e05ac0c08138808300040258625039e035c04b803d072a01fc72f87ab080a013c0b98c2d008236c42a88c4b00de02f2027c03d01ae012c00086251cce01fa025c001009607fc63b83971775012e04b8125039e00bc04b812301ae00940e7802f000205441bf8ec91cbe1eac0ff8527009600f40278d331881013e293804b039e00f4093807b0a8e32e41f1804e8097073c06b8001012e00f4013816b0096310403780550f46016465a85510c3e16020a8c1cf005e035c04b803d004e124c4e9804b195605ac620857500aa1e8c23040d78002025c0a8812701ae14f40178c6902fa32141ca89610d2e1a542b188a10a3d05f60a8802f18d214f40008097007a1a5c34a8693024e07ec1188bb1190e0e5c450851f0aca16345838c8881af05445c6809701ae012c5ce4125809631da091c04b195503f63d18a64817b311c2408691091e100c05e8c3881af035c000803d004e2e645d08b8916de189429187b31cbe1eac2c08555170201543d140d7800200f45cc8b890a9e2dbc3d98e5f0f5636c205ec3df0d322c72027c06f00b1000604b800100963242000cc6d02a231f40178c8d0a4e00f40008c9302fa035a000c00118a6054463e802f191a31b4293803d0d2e1a4c2b68251017a185430981bd176630d4027802a817b054463e802f191a0004629825118da149c01e817d0b1500060a88c7d005e32341818c9501fa06546368b6b007a009c345831b186a102c02a822b0492325c00087a3192500062a886390a4e0c2c2ce861701ae3c2c3d587a90d621abc2958e5f0f421adc05e85bf02460004092866f07220e6c34d81b906450c6e0a88c7d18da00bc6468527007a0c6c0bec7ab1cbe05f218dc33b1a650c0e0a88c7d005e323418a8c6d0d2e124c34a82ab09121204093854700f63b0428f854d0ada324c30b8041192e30d42938c5302d20c6c5c840fd98da054463e802f191a149c04b803d004e)) (q (ReplayFast.packedGroup 6 0x174c3a982cd1ca20b5424745d3824e04a42de45c783ba076c17a8f2f01a117160ed88348a0701b43c783a480c7146c2878707097a155c31785e28053018c01443f18a0e0cd2129c4bd0702134c1ba83b7092e0dc421083f108c904b60948013003204b412f850304aa094c21680be8b8321b404e88988b7f21e43fc883900ce21322a9c15f0a2e143c09481270b26154a2dec28102c116ce16c82db102916c641c87f900da21b2291c5b10d9e148a2d8c8830da22362295c69305e63942292c52510f90a3e295828e8b5f16bc47386c511b116be36586c111b5120624084831ca102ae25780aa8a9b17fc3e8452b8a561534443459d895e3d0a2c5c7431bb61ad218bc35b062d16262438eba87ab0f543e44587897214e22c2c2d312e114e629c853707b5160e25780ab0b2d0dde1bb823c8ab3121c2ac439d88920e7207ac4a701e901561af80548a0f12bc283423185d608c22c0c4bd16b503ee17380fa83ef0ae40fb419b857e066a29dc6910fad03b63488e32802f03b400b434385ee326219dc4d9067500ce19180328657097c29d421185a22f2a077c2f30421006e0228e5d01de03b41a1801b06563b320c8c4db1d460644201457d89b6100c352457b93e61b144fd457989b615de16382ed080910061e9845b080110162028eb08aeb1a4476a4215842a18440c881fc8ad30bcc3b189f28ac304ac096869305da0ab2014c0290e2e3b2a2afc2d1035d156624683b1087514b629688870d8a21e22a9c27f02c1140e433826110b9129616e82d910a5123e405855310850616094812702c2061441a447791c21b1c4694461856a12ac07b409d88ee157c04e848f0ab21182247c50f001a006428e8127013e1c7a04ec55f08ee0bec04e848f0c96118204ec50f001a006428e865d013a306c28184a48abf11dc17d84610c9609ec23b84610c9614940068019025a049c2af84f9013e089c0ed8ef88abf143c28e84f90cb5157628b851d0e36383c3b144779016118423b81b50a4911de0098019017e157412f826908ee219a2aec2b51172208c0ffc2db03fd12962528d7a877b02341de455b87a20482230c46111c1156625784590fa915562648eb68aa70ad412382fd0e9e1bf45ed88ab0f9a22522a8c0ad19ed153e25e8e8089f3116427c454d8d82220a296c6d10d92236a295c6cf0d92239a293c6c911c1149646e86cd11a513fe36888d2894b129427f8858886f10dc46340d189820342247c48f10aa09bc43145238d9621e228fc6bf0db1141e22f8f428a0b141442388410b6a20ea282c50511b216e445145058b7616dc44d450391ba217432488ae89ff022c40040bb825204b405d44fd8cce08da27cc4af00b91296046808f0fe5124e36d8f3c891f099413488568913006400680e9013a1fc4415882d011609945e744778a2e04a428e812d04a60964179867e88df135470844618d86237221ec67b042910de43e86cf11b908de0f18236853f170c14f8e7508f6121c73082970b510a7e149829f1cc211fc2d4443583fa3a62218c67707f5033e13086068197032c6748d9b01aa35aa065c0cb19ba033c6ba40cb81960324687440b89b20cf478344098d1a12943a3419183221572203c4a308ed10161d986a4880719dc339802687eb12f45ad869101d613843e483d507020eec7838403075e0fd4354440387020eec78383af18490ef671783bd03dd100619e8a4087f7136c35a43f79cd2290a1f2c2db07c730dc08243df859a1a8a1eec4d509661a941d98e748243129c0488120879302bc5cd43bd8efa1c2a1dac60b0c0a009a030c36100c101de41788330d8e20da038c06300e201da1d9c56b1cc2167c01543af8b3e15b4013439d87a2131420c439b8992174c276438789be0e1c30283ba87231a1429a867e806700cc2e3438d80661fb207cc03301f1024e0198092827f00cc09f4377806631821a7c033155d0d360198608868b00cc27f433f80662ee219dc0330c7d0c8e019846e84b700cc608421180662f1a0fec03309f9072e0198f18826700cc74f40d38066171204ac0331d2901fe019809480e700cc39f404980663ad2021c0330d4d00ae0198ea6804f00cc28f401b8066006a011c1db0392075430a8e23004638b43198e2b004e01cc6ea82ff1c1a34c46ae835f02d6379477b81fd1c35009e6988e2b1c46359c6ae836d00ee1ba4373825b1cbe3b3c3d787b30092383470d82ff1dee37546f285550055008e71181db03aa359c0218d31004e37540118d5d0732018c03f402785fe38346ae8361004e19b403b407f83321c5c09940438b56388c0ed81c903aa01fc7158d3100863bdc6f2816302ce37546fd82ff009a034c44582111c1a0c141d58e311b0e1024350869907ca2c7203fce2300e6375417f8e0d1a620d7c0b5807f1bca1d5477b8ecf0092386a039c1711a61010e70d804306aa18cc71686151ace35740e5801f086e0e6403187751c1a1bc417f807303323752030c3bd0cda018218dcead0e9d0c5e2a9802a81eb023407a419f8262067a18ac9bf04de2742005c00b1e210c4e59886c915ad0c1618283131aae0e546a9431387320e7470243059c42356c1cb8e0a86071df43b642ab89aa1ad2154c1db0b2d09461798e748493138c758422385d6088a118c2751d1908be15f8bd6844709d412b421985d207ba0fdc2ed1ca9) (ReplayFast.packedGroup 6 0x12b622c88b1095a045c40644ad888e012a240c48110191296252880889270cb4343854507b510962498424894b012c45644938d1e111c26786c3092622c422c84891175124e0738447021a0c2c188830f09461d2437d877907ce191c46a88df0ede0bd442283a51019043608b8425101a04342238489117611642404489899a0efc5b08a74884b0444412410d8d9a1b1c08688e2881f01b421283a4821b029426a8079112213cc257810c87e30ad4137875d07c1044e150829904d904364598455101e012c45940a5821a103c1f88113014a209a089c4d7021a044c20788de822712cc279410d8226111c22f810d090322c4025c30b0622129c046804b17b504361f8810c881f0fc44128113081e1b3446a81b511c5103e3618112821b2094086880c88130e343c1841888071de41f3411390fe044c41283f187e212cc20143f187e2237c28388bb116213340738311061e112c204840e87e30fc423bc4d1086f13cc21ac33d0f35104e0738311061e11e43888104881f1e0c1df44058b1213ca201c3f11e850fd6188830d016610643c3871109290fc622e844706160c441f88411117613341df87870e2229d41fa8403080a238c021840f0ff6129c04683e8881f13341df87870e220b4c13682d503dd101626683bf0f0e1c4410c440387ea117422f88bb088e13341df87870e2229d40578871008633b445a43f588ba117c1f888bb088e13341df87870e2229d41fa8403116621c425681191005100e0738311061e102425388850232203a1fac4cd077e1e1c38880e7071a0a340f743f188ba0fc426688ba87e31e0c22383bf11750f76179826c877f0c4418680af08310ece61f83b3076b1b3c3648b68876730fc57f86c116010ebe16e868f03120acc249423787c22df411b438d861e0c443a3437784ca09a453e434f9236247c35f8920801b0bb416384bd00190d36209840f1b310d1e2cf83be868b14fc2d08026801b0034202433f801a15da19dc00d0af10cc6006857c832300340c84215801a0852195c00d06ed006e006801a864b00341fa4323801a10d218cc00d075d0c1e00683b4855f0034201428f801a0eca136c00d07b900ce006803284b700341c64253801a14ca07cc00d01f1024e006809281db0034076413f801a04fa109c00d069d07f6006834c830b00341a24157801a0cfa099c00d067504b600683228257003412d40ef801a03ba094c00d03f9049e006853a81a7003409940bf801a034a04ac00d012901fe006807e80e7003403940bb801a1e2a024c00d0091010e0068042805700340154027801a009a04ec5ef0d4501de17b82f302ad00a6294802880c736dc0318de702c634d2031c17102ca341a00cc1310411004e166865e801b146c287809d024e00342f181d10a49003609380630d2204a400680130032094c295401986020c1c7284013801a04a4093809d0b56146c28b848b004239ac30981c3038a01da006c063013a04a409386910a1e003400c851d09be3c1c0958f5b08160dc418c837502aa03ac15086a50a2e004c00c851d0a461a1418480bf017504ae26f812702523c1c348809d0b56018c28b8013064a1d4c1a384f9008a192c010852303ae0c242444129824e0274031851b0a1e00342f28331066a07442838522824f0274031850f001a18bc09485d50662049c3e3855c824f003404e806302521f0c28785d50662141c0ee81268253027431781dd03aa146c28785e90a9a0e8c147412784da21f204ec09d024e083424184bd0252084c23b83070ac104a6093820d097a027427f4127813a018c287800d066a049c25c84ff0255049e04e8127025204ae2828212825336b40954127801a018c2878335013a07240ed81d503ba10dc671832b1cc209b43a982af09010276031850f001a3bd410683f10661018e031812d03b607540ee8185094a147c2728129024e045c04e85c1110620e42d8882f0b76351c6a4816319ad147e0c2812d09ff077421b44a580c60eaa195c5170a1e17fc3b1863505263984131855d067a165a136c527118d06160318ce3025a07740ea81db0392145c287851d07560cac14982af059a1d8c240826d09a612cc14083db0cbe160c0c2448190da1fe441c85b1109a20bc42b83a5031204c4606426d894a12043648837114e2044424886104da091a240c83110b609b42e9432b80c60eac671812d03ba07540ed8129024e39842598557090217fc31882d510fa13fc36488310656174a27fc129024e20dc453881110920cac123412d80c6147c1d5812b06020c1c2408dac825704ac09684fe825704ac093855e89ff338c44e852b1cd213fc2df452b8a5a309a096cce30a2e143c094851d024e044426984b3004a0f6c2798293059a0b4432f85070b22227409681c31cd20a040b08076825b16fc09685bf0b66202c12388428a3f018c1d585250a0b0c1c0e8811b0a0a11dc016856088ef16bc28d85170a1e1474467851f1199084e28d85170a1e147410940638b56018c0e881cd03aa06b443e8477106a008429585528a4721f427fc4ff118d123e15a875d17b5084e29188750dbe2332031c5ab0a36143c094812700c6179410985e9039207742e281610b8e123c41c886d0ff221342d88e48891f146c109850f0bca07740ed8615091e17a22e9c805107e091c44c448f824e04a419585010d22))))) (q (q (q (ReplayFast.packedGroup 6 0x35c09284b90c8e22c425183e6812302cc04885ff11a9024608682ed01660c0c048814f026e209426483070a2614640f983311162112445d80cd07ea27544348129018904de08682ed01660c0c048814f09c608540dd828d113e198c20183c5026e092445d4137829e131409b42498c0a0cc20fdc6630cd102ce048810d053e0e7c19f82ed049207ec19883230cc6209445d80b310d10a7e086829f1a020cfe4718499029d0a7e2888519060604340a78beb01a60a7c6108dad0c8e11fc25c85a9031a100c19f84c70711100e251814e8713012c0a784a101ca0c2c188830f067e1a3c3a4840311610cfe025814f09420c2c18888a9116a212c1f38719074907ce16380f88123053c04884eb0a161424086804b09420c2c1878303058e03e445880cd184216ac2ee85db108a07cc44f40cd8096053c2508647012a033442f4303881e11e2048c303081e0c0c2858509021a0b1c19f80f9012a024445843038a1614240868479058e03e4458830318420254048c09110bd0c0e28584790a12043416380f911620e2402585dd0bb6211444f806d011a0c0a1c4c39f071211e60a788df0d9623521c4c39f021a053c16388d5078a0e2444f440f91be04340a786c11806238a1cfc1dd02190e2625e85db1cc10cfe2e78c20821b21fc086814f067e1b243b188e284c712e402483da821b053c19f8615052621fc36786c911be238c08682f905e6227c412886909920e2427583c107ea223c13188ba8713053c02584a106160c3c0ea840f1089098e2ff871b067a10c414f826300550c36025814f09420394188830f0d1e131c23c41f38ee20e7a09bc04b029e1284188830d026e07ca059c14f098a0c4418680b28123053c0258dff01221bfc3be8388883f3bfc3b143ed87023aea066c0cd0efe1c146ff43bf87ae07a2093c6931cea031c1498127092e1684730438d8bee0a7a085c329060e39aa066c04b06160c4404883ec8097012c06688c8816702cc24a8b61083d013e0278160819b203406684a3071a237c066838d094a1224263868f06160c441878575113e127436484eb19c621fc2d5810b073e20941df8768894b113c45d4489889e237c47184891175128e22988b0871b1b04066838d104a042c367887e871b1b3c264868d093e039c1c68709022a22242278eb710e6192c43244499176112445840cd901a045406644998d8a23521c4c30b0622126c1f4407f81d2186473c838900fd0336066814f0d9221fa212c0a908890336066814e881319ec21287ca819b203420480cd11be238c260833b10fe1b4426b88d4891312ec19d833f19c60bd42e18049090317ec218442587621112066c0cd1175104e26083348813238c0a786cf0d962354601887e877f039c3a4433f90fe1b4446a40cd819a2032086c7cd11a9033606680af067d0336086814f019a203419fc10910490a3625c833e842b138c00640cd861a0c4426284190f0e1c440738489020a1254676828d019a126424e849f042a204c3fd87ff0742203a10acced042a21c445a889711660e8626f800c842b04141728ced11c6085419a8851114a0e0e26f8e6e866b137c19f4215910a2194427886f05a6160410a414f8096232201ac0d1006a053c19a85410b090436086804b0706207c0848806821b0e84265838306220c341df878103e6106433380a9021a102408486c9103110263f787e50fed043617d811502190efe24d830b06221de41f386470d921b0408682f5104e043c44243a187060e84409804b100e126c26283830fde0c2c188830d0376198c0f987830dc210443cc83e909da023c3fa8409101e0b340a487ff078a0efa204c04b100e1b2c1dfc1b510110e8602583a111be0efc46888290d9e10221dfc3bf0096207c36586cf1042300c40c43bf877e1b2c36781b5021621ea1dfc04b036a230c366810b10ed054e0a5815287430e841df8109105110260858888877f126c262830b06220c3417a8ce318aa191c29f83e70ef21e0420c80b101de205a1d0c04b11a2315440f438380960c4418780e70912133405783bf0f0e1b843888105051a1d9c24d8807022a21da181c30b06220c3c181404b8236012a181c4a307420c0c1f4404b809621fa0d1c383004d04363fd810f0fdd0336188830d0811029617a82d30345017622383748097012c22380a5111e044408b8825019a13e4240404b8096227c25880a5111e0444412805d019b22ec066848880971094025810d096a1f52086c10d095e130a086c10d0826029444688ad08aa1292209c04b084a082e26a85ff0415012e212859d0095033622888ba80970444025868f05ba12b427f881d099e039c188830f022e200c255874908261bec066846089ff13fc0528517099e143c22a87fc8a2f115440d450f856a0394251868f06220c3c3a486fb17ad12b608684ad022e1292256c04b095a207428781171005143e26780e70d1e0c4418784ab0e921bec1d2883d0ede1b0c45944ad8946012c2128825090212b436188de809722d427f88130096029422a889289ff12d4261c4251e8512b625a80e7014a0c2c188830f05a60bd432381a307ce31bc3bc8749098613ca212c4ad084a13fc45e844709120444414450585b20fc227fc4ad088e22ec24484ff036a209227fc10d088e12b445b81110912208226bc2f519c614fc2e182af0e35) (q (ReplayFast.packedGroup 6 0x3ac19e84350f8e1eb40918ee90bfa1004580868f07b2293c551891d14fa285c37280e50671100616680950d4508de2958201846e10c4066820115f108de0da80cd05f206ec1008ad507822b2419e8e430a5210d4216853906f908061e28ad6819b033410086cf14de080436480cd14e2080436880cd046e13941db8a6c8403293c066c23709ca080406683b3019a1b3c4d3864b05b21b3c2998b2f15861274056839b08ae0fec58a40cd8da21b2406689a909920b643648313093a101c3a98a9f04de0ac417e874d0ea238ec3a5810509da02a4200899a880f127436484c905b22d1427f839b09da02a43cb86fd0ed610445ed894709820b4c17a8ce30b6a191c2d58407162d0f2e13782b105f903361e582d909360f4c25c80b30ea616fc1c685cf019a157c28980f88b7f132432584db16522b0454c849d015a04341cd8663088e115c21d833d1621126e27283cb0c960b6424d83b70af32b042a98b3e879713941db89a2840308041e5823709ca25f41d9853305ca192c55180ad0736115c56583fb8bfe1f1a100c2370af20fec17283130a56373c17a8ce30b8616fc223845704022b2c1e985258092149478745bf99c6170c2d582f50c8e0b4c260849d09920e6c27680a90f2e1dac20885b51596101c2df8ae28b8b16a402445bf809217f403f45b589b20cf43e387ad051e11122acc3a514310fee56b857905ca12742df80e909820bd4671853f0b6a127432582e509922a8c53e80ad021a14c41cd8663088e15641fd45b58c96026c10085b48b7f192c26485bf04022a8c48e87531d6e0a7c53e45bf893a192c17285b5873602b45514579846e25f227bc5fd01f101fe260869100fe034223fc6570ca204ce096813288130cf472e8408886313941dbc5ff071a136c1fd8e4b08620a4c076811c846f139411b83b3036a14ca11bc3b7046e11fc3648a7088ff0edc11b83130d920b6408480b9128e2b14134847f09cf091c51b447f893a1b243688b6509ca048c2df84b90f3610d42738b451e5202445c78b16846f0edc0da823708671b44536423782ba02a405c8109036a0edc16c86d10a5206ec4a08b291582198c25085b5046e2e9c54c43b7949e0edc08480b908660c4c24e891d01ca11fc3a9837704f6170462886fb0af20b9c5518a1709ee29f22bcc0e5154a286453f82df09ef062415f84f688ff0c4c24e82011602131c49c84ec8867042429481bb0c06057456b842d086610e424e847f0af212e4775813e8af302e413d83770af206ea23fc2cd0f360a3a1dbc3b703aa14aa1dbc4dd042206ec0ae847f08720eda2e0c3a507c2280a2dfc94716ca048c25c84ff168a13b43c28bda8af3198c0ae80a9085a15e42298df48b6b25045608a2f04d2091a19cc2bb03c60ce22d9c2cd0cae1a822d8c71b0ce6157a2d7c4e50765162e36886c916c915de51985b51471024e04980d08a6313642bb853086333bec18c44b589b6192c2c5430182f60c0425a80d08b531a5c63c409d8d22338c260809c8b4b268c36289a888f329c43608a6e808301044fd409d813a11e22cec6c1165d16262298b1a8b0b29bc3658a6c8b072d0c3658b3e8af324c45598a8d0af229722bec9f30d9627e22bcc2df046d15de34884b90c31016634980588937127424d8b1a8aeb136c3e54565867a13641be87db17161f3a2b0c31f144d102626c843507720edc3d68445081219f477486128abf0e3415780270bf60fea1b1c36f06c6345a2aec4570735154e22982148a6714cc2a0c6d10d9e2d8a296c52d0da21b243678b668a77182c218453395f21b2c57f452d8a5a1b043628afa8a5b2bf43658b028a572c043628af8859f0b3c17a8ce30862172c04a45298c0606ec33983068a4f136c70845258ae215941be452385ba0b5c4bb425b897a096a0c2c1850321147e54f8b451bfe251a28ec3b10841146e1eb84788813136c20445198b9638d42c242cf89820b3c0ab860b0b0a11e414783be86ef14641bb8aa28a330ddc1378a768a2f09a4561451194fa2bfc3248ae2875b079c12e41b1875206c41d641cf9cfa01540e78e0087b30b9c51f40ff88fa0f6407f450f8ae203e20c6c18d035d028e00480a301a113fe2298b44846b052c11a44d7934e1b2c4d144cf93521b044d34179825205e2261c011000e028a19ac33509772d343628b52896b130407482c70d2236b417a853f0b96069c3c9809d041e197a256c1f9169112961238936894732fc04a44959c760ac424a44998d8e2d4a24ac74d04de0bf2244c4ab07e1030e7348a48810b021406144798bba172c013410b8d26138c1ea810a88930bdc3b1440f834a06a4156408381063a2a201c2b505f90fd61378a9287cf1a54748439f825206ea025c04b0da50e2616d82d912bd0cfe3668b4c8623022c0468a88861f02b4186c08d17450c2e2e8839086071b045a941f383e62d5214fcf7716b109265a886cb16990856056839a83e71b045a840518446014411841eb8b56140a0a7c2d104d904de3ec83a4821b07ac75b40d785020962019c1250bae2e9c328812d0066163431a40cd89b60a4c14c8e751dd20cc2059c4db07a612e434883db1cc2195414982990662169473a409185a205ec19686870a8a1a82025c04b029e128418783110122238c26380e50d1e1d243bc830d0e0a0434181833f17d6227c18583a5108a) (ReplayFast.packedGroup 6 0x13940ee811c86072514360894683e7139408783b283a704541d9413b89ca07741d94121860607ca029c0710b8e17442da8123097207e409286470bae338c0e9805312422b9c1e8808d02420f9453f83c100662b32029c4c5093a1a3c48e8ae301ca023409d83e51c5e0e3c029877e8ba3043c57645c78b6a175c67184e503a604722dac4e503a60eca20fc2d3098217fc20f8e610e3618ec0698571077105e61c681790b9e39822c4cca1170515e63a989528adf23c4144898e8acb0bec6e7400f801e0572188ca7d06173afc57142df85ea195c67180e9058a14d42d184ff0c5e0c8a164c2c50182002c0f3827503ae33f2152c3111216023c495423585be08d20d2c2f901d60b240dd8603194214342b58027061618ec0d282a4851303941e88bd701ea023414441ed83da084a11ac26b04690a261f482891e590e4e20886fd089e12741e8808d01ea3acc1c983e88a5709bc1348a72819b033456b41058d8a2ca2038c1050a5601c473484f68abb28dc3648a168ab328dc3628a2e8a47148c2b74553946e1b0451a42ef85de3b92295c1c900e113fe2608ce3005e100227ec3a5145d13de272852b11821b445b244e993521b244be44e78ab2248226ec3a514322f6c5114315862a126e1388f088813253c098895a82ff13240bf43d587c20e94503420187c20e944a84105838a01c2018c2df029600c203fc6c5128101c60828a59020a01c41ea84fd09360cec26084db051a192c0e8820100fe1024087896488131274264840909d9080627e849b07aa041403883c1078a0804529449b80e20f540828c030b0910263ca87971c761bf475b849a87b30e941e08c2a87ab041427e83c794da1b1453842e7893a12844944105820a01c424e84a109d1085660185be826f16ec5b3410585ce01c426e8105026e077427b82df042a139c038421589b60a340568589073608041e3413785ce2cc4082c07109ba041419d84c1026e085408788f2842b04dc03884fd042a019c0e88564842b043c4d1413780e2041426d84dd06761304325828d09fa0b9409b821507820f141008922842b244c2a98930826f01c408284c909fa137409b83c1078a0cec32581d1145e0e9437d8e3b1d6e10d455341378676130426d828d03a20b94325857900ce01fc10a8a0c820b01c41738105021e26a2082c4fd09ba0b9c038855d03a20b9416380f1020a2a7c3a984ff026e075c1ec83c507aa28cc21a8189057e38742d443d984ea0e6c05480bd0446032c65e8e70826f132409b410585ca13241f086fb1c76041475b80a9158a0f640be840913350f661ec83d4826f2b1409b8a3689bb13742da85bf965e1b2c59445b589ba0b9c0388c03166116a61d2806d1851137603884fd09ba163e08784d68a4b28d43658a2e89bb01c417384fd0ade1454292811509b9149632584c90d962b0475b87090dfa0e9429245158a2a074451a45158d9614522b7cb650d962da22afcc030abd1596087895a8abf043c267455d822a251a0bfc45302fd0b9e17386c509fa2ca2291c6c50d822d8a22bc3c10ab90b9e27e84c70d8a01c422b8b11021e268c29284c705ce1bec291445788ae149608a894088af0f0422b84ed0f2e1bf4291c3a50a2b0744517415384d6054a27ec1dd00e113de598864b155913a608a892889cf043c4c544dd96c6019c4a244a38ade1d6a24dc901074a27fa1eac3c1078a2c4a11bc959074a23c2100c435067501fe2298a5d1262287c0338b3e80e301fc10082370671007e00f807080ff0e2c03f43199abe0c62085c0eb02150f4e34a83d4862f05c418b42e385c60f4a22dc5330a2910962968af087f70b6c29143ef84c2340a1f2c44f0d750f4e05884fc8133133404c40ed85a603b21e3cb05078e2ca211bc07f09ca0f4c11b831287a701fc0668200876f0b6416d895c819b1b44594407f819a0f141e0820109ca1b24367807f162e2c545888237836a0eda03fc2370402033427584e9078a13941e9807f07f60eca03fc0cd04020f1427484eb046e0f4c21886c9093a13941db89a907ca01fc3a983ef128d0f9619e84d9168a116c4a382d309360bd46718a9f1c6a0a1c069826f011e03b431e842507c9116e5ed86fb1c7638e405484350b6a0b341f7c3f1153d0f4e36484d90a66268c5b2864b158209a4056823907ca1c2437e83ef07a6116c25c813f1e1e3bac33b8673060e049a1f7c087167e2f6c0688940846f080406683c509ca0fbc11b86c907de06d4538810905b202e421a8947158a048c13484e687df1b241f78b6488630b6416d8964885b0b6416e82db12d1101e16c82db12c50fbe29481bb05f20cf40ae842d06fa163c2b241e9871a0b34200809508fa1a842e780d3055e07a219cc6cf165d080656b80cd04020f045654201840213941d9820107f614ca173c2e9080d08de0da83b280ff0b4c26080e90b5213dc03f420184020c4c06683c1159603342758431019a080419c849d046e128c67185c309820bd407485cf093614c42468e87149e25f417384070e4e1de41f7845b0a490fbe2608123142e29f415c8a4f0312338c2d582f50c8e2b8c04783ef072e0682251c2011601126e67185c305ea026c01a84a288630ce46e74407867a136471d87e9020a02a43e387ad0bda2de422243d9886a16d219cc201062603341e08acb01720424100823709ba))) (q (q (ReplayFast.packedGroup 6 0x44003809f1ad9052e0a881c514b105160a985ad006104160118215000503e6132822907c103d61c684010a1203d2069c6750252034c2d940f58bf60c8a061cc030007008c0018b30813b12e432c8d048007000c011810481333ddc11740038006008c08a83128067052c37d40038006008c0878312800700cc011861505ce0264494898b013a1d4c59880af089e0c4410c87090e162c6c37e84110dc20f4404680f5073a08bc00183e8813b2cc41748bf1150902662ce8b30806701c4590802389ca008c17d80330b16026404e8c5508b5027604c8071004600cc2c586d1169a113c36882fb09ca116c4d18ce305ea14fc0778ac104d2036404380d08133008c019858b0da20264061809d089e13140dd86630da20bec272845b12821d4c59f83d117b61bec3c08b0908350276227894115322d6437f86f916120272061c071004600cc3688b4c81331594011403381f200cc20f80330186008a019c03302120262019c09901f2008c36482fb093a01c4272894716a61314227814507822c5c019855d00da0e9437f86fd0df21d3c0be8a9f0ea62d142318bb500a505f6137809d027e02a411e8a708067048c09280330972191c54f855b16890516276817d0f2e2a7c37e875317b62d1204cc0f9028a338c01186c9093a01c42728b531352026453a80af07821c2c58b86e105c62d14231839d066e18cc1be414580e203e4011814507821b2417d849d128e2d4c4d48b1705b629d45f88709153e1bf43a9803309b9051603880230d92127404ccb53013226a207cc0f9036a008c36789a700e2008c36780f903aa2d4453a8e3b0e9a1b3c51a87631cd20bcc5378517027f0acc16c82fc81f30ed401140c3836a159204ec26f0289008e011807b013a030c0c58c5509ed030e04e802300e2062c0db813f0d8a0f1407c891d078a127406184c5089e13b43ca87970dfa10442e083a505121d4c50740f9893a03e45778c2b09cd04fe0db818b013a01ec011807112362bac50a84c5074a0afc37d878109ee06ec734815d0cc62934054818915622b8409f85ab0b5106de0c5809d00f6008c03881b7078a247424e84f7042212e44778aed098a13b43ca87970dfa10441448ae2836f02740118af883170274011853282971e04558413b82962dfa029c6fb00a61bfa03fc07f128d0276087807b80f604ec11b841312fa008c03d813b046e104c67182f50a7e0b4c26080e90d261274038809d0bca168c2d0859f03160f14576844f015e0e6c16a82e51caa0ab40688081049a06fc527418b8d262bac22780af09be1e9435a849705aa198c1e78216813b01ec09d823708261274038824f078a338c2e582f50a7e0b4c07481b715da02bc1cd82d505ca0b845278aa303160c8c306809c849f008c03d813b046e104c57c4237804604ec100c1150a6504ee03d802309ca04ec100811c8187284403380c2840301c40e8824f046e23cc1e2849d0506131422784ed0f2a1e5c37e841104020e941448578850725540338e6912bd08de24e88f112b2265411b832109760afc22787010dfe1cac3be84df1cd20a344b1898f07a202341f4839519cd093e0e8849d0992131c22780af049e0f14276839b0f2e0a0c17286fd071e0714484438f893a0e941ea8bd709d1093e03881d1098e0e4c057844f099213941fb84570ea6118c127838f0e121bf427e424f8ea60b1c3498275059233ac11180bd1a822fec6ce80d5049e0e5c6b685611b41115e22b86fb1c7607bc0e282e514d90e4e057844f099212741cd828305ca0e4c73489088727127427687970dfa0e4c5eb83a509d31d4c50f44c780e207445a68a25126e019c7348a62897723c422784c5093a13b40be87950f2e25b437e84110ea615ba1fbc2ed09be39a414686a512120fdc4974457815e113c176849d07c2137c734828d0d4a28ec54583f78cc60b945ef43e592f61b2c4bf413b804601ec6e781d100e204ec1244393893a13b43cb86fd02fa0e94502413b8a4a135c09d83c51cd2161417281ef0e121bf41d28940827702bc227849d02760e6a1c7ceb703de0b941fb413b85ca39a42c2407b804601ec08a84f680f701c4011852301f2266403d84bb071e0f145b285a5078a04ea1c7c49d071e13b43cb86fd128e0e942ac438f893a1694188c0af05d20e6a03dc0230b4a01c401180f900f601c429183c5097604ec5b24229811630c209dc2190e120ba424e894107262fc459f8753153103e622784ba80f712ec2d2849d015e0e6c17281c1078d008e01181b500f5003e30185f7045206ec17c80eb0d2618ec3218125001e0ab2051c2c30b7606242d4400f801e064a03dc0231cd201c4011807b0146113c262811512fa293c05785ff0e360b9433181ef0e161b8420e83370771028e08a8aec802f0c8c2fd801701f2034c1f380a3032501ee01184e518060472029c77d01ca01ea011c0530212014c01181151601008e038813b00a60bd43238ce30b9e1274272811509d206dc57680af05d2086422b870915961044171846306222b8c3288bdf025a1ab401142e399c6170c2e782f50c9e01240968b9e80a70e3c029810f1601014e1c7807100a604ec24e868f098e1744227810f0dca247427086fb0dfe1bf407287390df21df43cb84ed05c61d4c03d8ae285c729f404582e315460bc408380a901be126c0ed89d0871f) (ReplayFast.packedGroup 6 0x5e00481dd0012072400b8af2803309bc4de4017810a270400b80b70032005c042828113820bc400481b513e229ac5168a97127e04c416c808b048e2c9c0d985d50f760eac6b785eb020d006608e801780120bd404280170212036c4e080d11452021c32382b305fa393454a801913d902de00482dd152a28a449d83f1048e129c5918b3b0baa3aaa04eca75169102160ed800980122d5a03ec381074d004626c807c801300440878008802328a44ce8009013a021400881151576276438486fd0ea62cec117893a802300445af409d80120714004808504ea027408a87531276299c59d81890be203ec37d822e813b0024042827503ce0b1c0088a6b0312302408a893f057e019c59384bd013a1bec393822f167a196466182210b5637aa04ece3b03de06145a54085800a002201fc0ff0c6d0046514899d0012004401f82ed09b61a943318d950bda003408a8e6903ae02141268b22810b243c48288f7015a051201fc00907420024008803f05da0b3426f8d0102561a9430286a10a1a1792004c00915e5004601f82cd03ce021413a81150c96075c04e82c9038a1e9c1118e710022001c3f0408581ca00244bc803f059a0e0c01c80b714962ba448c82e503de1c2437e822f010a2b7a072c00915a616e400480b7123208dc15f83a500ce1c04525872b0386061c4e640b7807e0b34041c4c1032500fe0418005007d020e0028009016e12f4348891901d20b4c31b84df070206c41d4849707da020a05bc009016e001450940b7816e0024072800514f5039600280f115a616e411b83a500ce1c04525872b0386067c4e640b7801202dc072806b19c60bd429f85e519c6168417a853f098203a426f86b50a623282072c009016e13041698192816f001448c405985ae0acc17e80590e9d00265ab80091451021666186590b02083c0f6400980122f8a03ec3811d3a125c1eb81fc801306e4042807d001203b465980b680b3039402c40b7918a249c55580e505ae09a40fb8196810b01f40dc8009118a03b40428745097a02dc73184e101ed02de2ef80b7097a02d207bce6b06323c1a05bc92701ca065a042c0b7097a01f40dc869100720be404240b780fa177c00488c501da249c5558a5701ca09a40cb81cb027d01f60dc80ed164612f403e80b909c208f41c083bb016e3c1c3dc8c830e0e0c9c195407d837203b459184bd00fa02d6270838101ee0eea03ec1b909c603b40048b2301d6231417d810b059a14d434884bd01d618040f382cd05e2390c05c8325016a0ff43838ee300fa077a085c93b02160b64533410b9cfe12f417e874f0dfa2f6c0858b3a80b3022c0f18058832f249c541852b1556022c1e581e3032d06e600481b883ef0bf40e5c74f0dfa2f6c3a98b18832f01643a74191859a0a3c73081cb1d19021627080eb0702390c24b80850f59042e0858706830b136474e80f79e0e0c6410640f381e617242ed8185055e19441df40f3897a264c27a825b0cae18340c840598e6a1bf407b80f30406081c2388199032e07da01cc4db097a0e04735838704760c1c15783d700720162109c58109be12f473583870c160a3c18380490a5e0f4a107c5c90bb604a20c9c6a31cc214fc0774009945200245f140ff89b2083a004c0ff05a60ab431b800905661304348819309b6083e0748381081606c20c9c1090bf20bec38182fd08861d32004c00901ff04244ce4009841e10f416982ad041e19ec26d84c101d21a4400485350c02125c1eb80fe8013083c33d857509b60b4c15682f3098203a4348800907ce03fe11d8212801303a430085a7092e31740c9800901fd083e16982ad0c6e0bcc1448ce305ea2a542e485db0ca2083c10d81290646072c12a42ad81da2c8a132c5db04b5093e2258cf682031d3423a873081db2d5c5f180ed14522674084893b00ce39a453340ed97c60bec1c580ed0e06040416d869109be28a454a8247059a24ec07484c119c60bd427f802f0ca2055c1a285a3068e1ad4217839081db2f8c17982fb09be093c07786a50a12142c076893a82032f8c17d8101007e0992146c28f0d4909961c581f1051224ec29d80e909820bd42e2826485130b6c5a4849503dd0a0e3a68e3b03de192c5a440cf9576033c59d41e980760e646df41a189be1c6c2428557077215c409340f58bfe16c45ff85cf0d41034e24081e8818b0e3407a80c50cf2034a0c3c0210d22067c0c381a084db1aac613425785e63a3412b84a30d790996671824505e9093e6138e6916ae28a4126c06714cd08de509806d1231061e53d8187059a0bba114c5e90c690856166826c837f0b6413081e3063604fa0cdc4ab00da066c12341b784c2078c1d741af8d46398429f85e50b3e362a0c5c45d0fb505f618f81ae82f3381c70f83651a4d054e01185bf01ab0414001841f01a9005e67185cf0fd613041c682d301d21a4c17980f502f2005a06ac02301860352082c023013e033408281b50005041604f8dce81ab0ce456b400f8376003c342409f80e2000c082810f0046139449484a11642113c4c580af013e030406a8a850ea6118c734844f131602bc176814b03ae2dd46758d9702ce276a0a5c3091b39035607c8aac813f01c40118b2100060414087898b015e113c49484a105da13940eb814b150a1d4c13a846303a207141648257017a36746758e7101aa)) (q (ReplayFast.packedGroup 6 0x5cc2c184c901fe1b2c4a0830f158103fe4a28ac30aaa1c2437e81d101fd05c60a480c702e201c45f580c71806133a0b8c17109ad05ce349801a82e301c425e833b0b4905260a4802302e20524590417180e205260a4891109ca15341d9416f922205b64be86cf134d0576272815c82c713240b18269015a08e41f18e3b010e1d34776813f146105ae1f286cf1349058e2298b4082bb026c08e414982922d340adc6d115d9052603884e508b600e427b41458a761002099c4bd00720612095c12b1479030e5f580c28257031c095813301862fac0a0cc0308f104ce17d813300f62962099c58507420f1a095c12b0866293a095c0d51222049652786cf14dd031e08780c682171b2c54e40c7817e031c53e4107953e1b1454c40d3953e1b0454e40bf81a602fa07fc22f1469034e084810f09ca04140da80d308b500ce0198bd681f70f445b840bf83e60b3408780bf000503b6166817b0f9a156206fc40b0079031e06f80ed0d9e031c0118a8681db03b406f80fb0da22a64042c603037615ac17c838d0a9e175404240fb81da037c36886cf1536138c62140ed81be1b2454f40df81be03b41668149018d03de366894081db06d42a040eb85f6116a06fc3b505f613dc16687cd018d036e3678a9c81a70b340a440c7820a315400140bf82921f3427b40a78d9e251204ac6790cea02fc007405385e61d8c22d400580a6001201fc381096e3a3c2cd8706800b0024002845a802f12fc01f4005819e001454a400f87563a3c19481a2800b06d400281db001e18542b4400f800a076c4e6800913de252c07381c913661a340ea89ad037e270a002cf01000a076c0ea800f0b5603b4004801714262bd40988699018e0be40ae81bb1c4e180c053856b0bee021404a8ce4818f002457a868d0392292c0ea8a1303120ae4098897901ce0b940698204802f06d4004801703aa28ac098800f133e1dcc073800503b607542d580ed001207245348a2b157a09e460b81be815302a467d80959bb205ac6dc4017801e1a6434681d50b5607245338a290ee6062409882d900120754504800503b603b413c8abb18263a0a007c1db002e07240ea8009012a2bd45158a691412003a04ac005012a07240ea868d057a031c5098a4b12f204c40c480e705ca34ec069c1e30ee62a82063c1c9018e299a04ac1c903b607540ae81bb0172389c04a815b01da018a063c1d514520af4007c1310312067439480da800b031c0078009000a109200cc0810031033e00483b2818f00240ee800f0765031614a87b0812b01dc04a875b0a12050205cc62f0c0502a6054816502e23422054cde902c634e203bc077015205a40b98d068153379c0b38d34812b0254054816d02de34d2054cd1302e237f2007c053001d02566df8dd702e633e2040c08106c605e2040c35d06d20dac68d400f8012003c22d40779bfa344c0b58dde809b349c35983571a39006656e8d24802f005c00c89cc801f003c0ea81db00ee025402689ed152a28a40408b22812b003c27d40839dee0ee2040cf01026207a46a1407783b60a02007c00f00120a040e681db0bcd003e004800f03aa116a00bc27104e629ea007c0090bce1e340ed863319e627b40b080770ec50026004817b002e043c00481d50152020413f8c27001e00245d380170a520692040c00f00122e9c00b80eb05a2079c17887b7073e309a00bc00903a204740548017197600242608123133a309c00480d1002e0bd4040800f19c6172c3a98083001e0bd40048ce30b96025432380d1010e13040918753006a03a4348879301720b5406f83e30dee11ac23984cd08220fac1678b348173111c1bc8a8e8153073400440838152002400b80830c89005e00481d1002e00240ea8c26802f005c08e409d8906122c14680c6801f003c029c1dd0009003e00781c1001100ae343817c801f2bcc54a800f001200ac3f581250246191c25c80cf127500ae007827b04de0024015805317c6267410884b900120284496811d05f208440dd809d1c8610e43cd409d88c635dc39284ac80a739cc015c109133a0024084800f04f600ac5f18ce305ea172c024826f0a76137c30580530d6a1334331810d1575014e0608645156a297c5f683ee8057338c004800f021203442618e6d0a32130413d826f05a217745f182f5050e197c01582f50982002408480e90106137c322846300a63b1435a8d9f1b3a0ec41a6408389b21774157808308d2110421f83410a35020e26c833d088a12341eb8307170d014e3228463095a3672007c00f03aa0022007c26d001e2bca00bc00905a2020a007c00f16462a54533899d05b20424244893a801f0b6c5af8a9505060f2a004c009002e0b343e68a29001e0774004400f95e6027400782dd00a61c0c5918109048e24ea029c00f013a0424591893b074a01b405c80170ea62cec255868f1692118c265844b00a6355a007c017013a00240628b5f059a180c06985fb001d031600b8009018a2d7a05bc5ff03410276579809d016e002204ec11d0012005c17a86570ca2076c4e08133133a04fc3a68e3b013903b612583aa81cb062415f85a881b71d3c09f40858f760eac05d86a4802f00240ee8a29152a2bcc0428017157609bc02c893a816f072453340859452002408481c9152a005c0428b5f15e6299c4ce8abb01ce06da042c41f0011) (ReplayFast.packedGroup 6 0x1f2042c5db0b920aba00bc06b09ca008c22d8001008a1a4c00b406b80460332022c15b15d5008e05b854d00461b3c000807116a1008e0008023010a02740354023816e0004576864b1546008c0538b590df638ec2aa80f88047008c0008aed0c962a8c34980e9021205b40bf804515c5008e0008022810b036c576852700f5005e169801680d729e4024ce6900f5008e038802315a100062728049000201ac0e280d880d739a4000c04901aa01ac000808500fe041c250810b0d8a039c538410b810a012406a807f0002041c03584a114da039e0a8810f0b49021606a806b010a01ac000804901aa01942c280b5094205442c740b582162a62042c3a1020901ae02480d500d6000404286d10d8a247425080e70006294453f84bd02a202d44c040e781aa01ac04286d1123a12840008049019a293c2278a7d01ce12f40a88aa301fe06ec091c20f0419021602480d5010a2504250800114da141454c408580922be2035c533009301ac0e3804880d7012400080d5020a2fac0428049024603540828beb0282012406a810517d601ac0a88c030605048e06a8049020a2fac2af40859806034a024c00b024a07d40a48125010a050c06a86c9128e12e4189813902461574262812d089a012458b4139824615743648152825b12e4091855d0d9204e458b81530093052c32a864f025a12e47308635052e1634320804882a70f6c0a5c5ab0392140c53841498286035404286c9128e2a7c092840d168a22fc0a44143824a021406a84c5089e24740a581050baa050c3798aca829729f406a891d024a2b8c22781498ab6191c2a78104828712e4091855d027207d4189413989420f62092c0850b5d036e06d8a7c810b021406a8dd0810b035407c84e5020a021408e40f9836a05b2073c0b101f1035608a80e709ca03640a1800101ce035417a82d3098210342728c55032603fc06680c106ee09ec22780af0c6e3a5c6ce40e781aa04e4001841f01ab080427281d30286045406a8109024a05b41728149000207540f78e3b0e9a039c36783cb1539039e0b682e503de1c2420880af081a29f450b81890572052c75d848701ce0bcc04a86a481cf29f40b680e701822a8c1bb827b03c630ea0a5ca7d0a2224f41854149821204540b68143081a139400084670e7602bc02980c106ee09ec6ce41439cd2045427283b300060454272813901b104ae17082db1545049e15d8d8e814f029c48e40fb8d962bda07ac4a717910206223808081db07540d940d989ee309a052c2db014900060f8800080f707c403d40238716008a027c15f009d034609386b4818f2b8c18e8aca817f0b644b340bd8b6e2cca052c2e905ca294204ec763052603d204dc29907a60c1c19485db00f9024e16b897480eb15dc50e406b893e12844a2402189ce2b6a005c075001607c4000802100af0354066402189ca05ec1d9844908b5002e00580d5001624440f8800109ca008422483b28043002c0f881c70001002e0058153001607c400082cd000600840f382f7013a183c27f81048043002c001807103e2000408284ff00d61622005c00b097a0b3435186510dde1724200801f017e07c400084e500ea13dc08e80f30c1a00841918b830686024c060805680eb07c40e2800080cb2504365894480a32b043658ac2806b0fe41d54021831e0e14032401f8a12142c132400f86aa3862005c1f1000239a4291400180f6007c206812b018e00d41728075013602940a9840d0002198c33c8675079207742c182c504ea079c0eb81d10afa003c2d586dd004232742d18534800309d40f382eb058a1a94111823100a2122c005800081370b143a980c30136000c25e86ef02f617242008115059202f42b9822281371d4c1d0810506020b7a03ac07b0256031c00f8075013602960ee85228137300c176869302a6103401a82e503de1c2c37080af089e131404d84b709be0e04680860b0c0a1a94331850d083a094c19b8e5c81370bb4172858303f60f2203ac0c700f61034060812b003e00d417281ef0e121bf405780e7089e13943a9846317fa030c03080030d0603b46d58189022a01fc11782bf0db6052c1168ab280c30e842098104806b00d42678c0309ad00d601a8beb0742169201ac0231315000610f8001081e05d40a1401f803e01ec09580c700c2139408e803501aa24442278075010e036436784e50766014c28b406182ba00d417280d512222b8c1e4866300c101d6165863680c3139438d83b2806b05bc06a401f8a66007c0bd80cc803f01ec09580c7003e373c296803505ca0b2c27281530136014c03086d10d9e058c560406182a602bc22782e503de1c24208870f097e039c2628637010e0f8c0308afb15822b8450a868d05820f240c4822d0521018649e86cb15ca03ec383403582d61b441f2401f89ee031c272811d059a01ec09580c701d2130407f82f519c6195c328801f05e614d42d180d10646086c0c8401f881a13943a9846303f20bd406081df02be02bc6d280d11a82087400f838b072e00d46d0401f81e235846a08ceb1b4a364403a801f00c20d240528da0819b008c06640ff93461b444be407b829203fc03d81718186300c090407b818e05240b8838b05f601ea0b8c14901fe092459084bd066903fe0a4817103ba04ac17280ff00e204cc29140ff89b201c408a800d0c96)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf448486c7046a251c0c9891281fb041408b81d503a203f407f413d863a346a07ec1d503a22be401381d5165212ac07e8105022207340e0840707e22a643a9814881fb07540828111134607540828117128207440e681d50296273c09981d1029607340ea89cf0382041408b811102a62bfc172813d15d6134427c8ae10482023437f86fd0df2051c07e84f3086a2b2209ecaff03de02bc00287090e162b8409e86f9088e117c070805f1595052e0ea81d10382073408281170222054c17282b502aa052c4fa8b4f04e607fa0a5c2b5029607fc19f415589f205260a5848f167d01de0828111022e07540e681c103a201dc0a4815392c6241c52689b505b60ad4139848f03fe296c27c8a608293075403b81a9035604140888117039a07040e88af9004a101c0a4414b84e627ca0a4c9a302961bf43a7814913ea250c13984028297052c4fa894304e60ad45ed81ff168213e45a7414b82962cfc5ed8940829713e40a4874d1c76079419f414980f627ca0a3c6f70e12079457584f908ba2b840998ac9011a03f209ec6fd04822b8425784f309aa010209bcdfd1bee0e646a7407f8d8e2c7a03bc105022206a40e881ab004a07340a18077020a04440d481d103560094013811703aa070402084d509e612bc18f807f0d9a09cc03e843101a7123c5a1407f95fe25f45278ad715c60b94182810b08aa062c565407783aa073409b80770a7a034a03bc1d1038207340828111004e06a40d58025026e050c03f8ef7027a01dc31186271a4e37840b38df6827b07540828111035207440d5802500820734140827f027a03ba09cc6cd165d04de09c8105022206a40e881ab004a07540e681c1028611942cc81ab008212d4325827f025a04da09cc105022206a40e881ab004a07540e6845f0b3204e40a1c9d10d9a27e209cc13900be15fc0a0cd350c4e349a09cc0ed159504de03b86230c4e37da099c27315f104a604b83531a59025e026800f06d20d44690400f86da0dac00740298d260102013c10509620e2c0ea81cd038207440ca879d0746134c73b837304763bdc2b68319048606ac0d685cd060e009c09483ed07a6006c15385011416025c13f80290ca60dda014cbbf175631640148c1482530c6418384d3096204cc15084f3066204a2099c56d004e12c40aa83d709e604a61b88464820b00240ea81d108b5013602686b306de0d6470a40e981d22c4206bc12113a1025e1798129075a035a02ac105039e015404b413199fe346c0b28cf0825b09cc1358aa2824b37c46fc83971aa104861398269138d043e13f821e821724740028aec820f2be406383c31c0d04160e7810506c20d2c69041059a360d54701410185a2172c0c640ff923603ae07c800901d503e608b8940811f2a64047892e81ef12cc1ef40f38012043c22d40ed8d9a2c52074c6c7162d039e3638a70800702b4001810107dd038e2ca816081bf071402840bd8702134c3ce8319077501d603a80df0b7202f206fc1371659036e5fb8bd4819f033c035c00900a601aa06cc0c30136090405a40d584ce3c72069c5931da62e7a002c4cd015e0c32000c001000900260008008819f000438140cd80021e22061c00116b902fe0008b228177000455d40b580022cea059c0011691029e0008ad2813f0004509409d800228a204dc0011275024e0008a4a810b00045ab407f86fa01fc1bd40818d86251a03fc45f063d01f607b8944804f1a5434b802680f70adc1398e3c80e30bdc0a6406b8002033a00cc019010201ac0bc83611c1101ae1b6895680cb0004579406180022c3a02bc00113d901460008a66809300044ce40418082011602286cd0d862d92022caf90d7e2c02020cb6316d21b1c57f403d8d862d12011c1f50265005e26f8213013639aa006c2db0125002e16d80be800709841588ca88003000400b800b0046000c05a8107022a041400684db1525000e00b81d70005008e00b81d90006005c005802301a62fac03880011525000e00b803d008201142bd8003022a05ec138807f0ab201ac250814700f901160208061002d010601e80170afa015c028811500ca12840a38514807b005c0618017009204540f8800100460484020830300e209c45ac808b03aa03b437f85530df21cdc0988045007635bc32384eb014231ac071805f007901260f8800104be012413e806b0af6192c4f4406b802e015c163806b000604540bd84bd00fe156435182bb16b2022c0988647066501ae02b80170c960454035809f16b2022c0bd84bd0dfe01ec4ea87370c8e011202bc5230c96015a03ecac50d8a2b0203dc001144901ae000893680af0004124404984be07c400b804900e209f408a8beb03aa03b432583030aa601040988b59011600ec37f84eb0df2038c02f80de8093005c0008170808b0ae409882710411008e601801789ca005c06c83b303ea015a00bc00109ca008c22d80170da22d340358049008a2a62024c01700461b44272845b00d605ec5178001169a192c5608261009201644a040498046005c3688001169a192c560826103c6139422d806b02f628bc159810905a60bd407f86370c8e13247508eb6808b03cc03d4017802e00040248a7c802f000401180450c96005c03e80ff09922a8c48e829f1d6d01f6272802308b601ac25e81f1000201140dd8677010a02cc1ed8e350176) (ReplayFast.packedGroup 6 0x45c000406b946a25140338b2e80cb017c688405782360002029cd2707323352028ce6b0c5e0dca026cccf19a60e5466b863319aa01540b48ef71995012622e84768013037c02f8180800b0b0c16088fe8003021c00281dd00120ecc029800503ba076c02b80010392002c0248093000a07740ed827f0012015c00083b3023a072471380b90dd6013c1d54049819a0192000c00503ba033c004800503ba0ecc035854d000a0774032800b000a077404380910d1a000416581c903b6014405f80bb013a12a42dd818904fe0424024807b015a1d343a7810303c20132049c09b0126014416c810c8127027c05380a30125043605f824701390346317859a80e3037c571404380862474021800b142e01c403c80ef01a101c608984d5008612cc1558071029a293c149806710d62b5c1c08ec5060d034608984d5008612cc331810d15da108c33b82af1dd20342086caa3025613341e4810d15c61d4c53e41478bb6151c1ed414593f61b0c4fc413d929e268c015c57f005504be1b3802a82530d84015412186be00aa02dc05b005504661b5802a822b1144015410f86b600aa085c3550055041e1a9802a820b0d2c015410186da00aa07ec07f080103ee0ab80f781ee002207cc215001103ce03f899280b309a402c40ed96621b0c59740e984e6276a059c0b31699038e00581de81bf1154015408585c22be413480df16c60adc0718693010a25040058a2f03fe123c1238b4d167e006c5944085822e0212071c04101bf037c57c8269010a0b843a98b3f091e03e206fcaf91532037c5b28e69000629b206fca9915f20b8424a89d88027398400983da800b001404240d98552164206bc563096614e4277845f0b2218b41ed826307e63ba2061c6330b31006600c837f005502d64be86c7135102ce24c8aec811f0f0c015403f826627ca018ca9904de2be2013c3990e59001630a800908b60024061808f05da185401380090016037c06b8049013a0b9408a809b00ce02fc68084df0bda00fc35280b501b2001437d80b30e5e19ec01880ba81af075c02b408f8c2a002404780c2812f112c5714073825a035a02fc05f0055003e1be800f005501860928d4b072a353202ac37b00aa00aa023c31d0055011623f80f68057011458b804700562b2a023c11b00c1011607180731596011c0228b1480e7002c50d8061023224940748072808b002c50d8045160a16ec03086cd162211bc08b8a550a062492039cc031621011e4c282db05f601145828061012e286c08b8073124a12ac02383f1091e2a043a98b0a812f261416d82fb008a2c1403080971622045c49282470ee6011a04bc061012e03a60228b0500ce03a2022c06102362b2c0308375008a11942a6801701da2c42074ce6914a90116030804502362b2a022c0610962134417d802b022213e42798b17130a2c2c08b84470c9624945548047056a1542015c061012e1aac074802b03922952015c0610d5603a4015876f14360b743478189008a2a040cd81f51609011603080e900561dbc50d84b305f601141668b0503d63982071c11100c102c60588269049d01164888044812f045c4924091856e0b0404f404d8fc61ca4160869d025e0672007c04d012e003c0948d1e811f03ec04240878012030a03fc4b3001100a6348802880ef2a64045808e808b2b2c015cb150d862c5a013c61501e5009608b891c801707440e081cd03aa041408b8111004e03f4005802515fe01dc4e8897d15ae011452784d500560b94085845d086d01de0e8802503aa010400581d1004e2b5c00581d1004a03f408281d5039a2b8c25784d509e6117c0a1802b8b322b2c2bf807e804b0414005802b01fa01dc013811103aa07340e081d1149e00944e882d109661a8c323808712fa2b5c5718aed05ca12ac1de408789661344279845d01222b5c2cc8acb0afe041a03fc05f0786349a012c025136227244a484ab09f21d4c4e58151136d0096527897d02020b441728ad7010e00942bf85071595009601287530b5601fc53e40878bda17c41dc8b010a1e0aaa03fc4ab17e20f8438086e30c560f0c27c8507158d002e01580fd00ee009c0828111022e07540e681c103a20ad4005807f010e09cc0ff898b021e0ad413981ff091e12ac1f8896f0ea62642043c94f056a038c0ff407f820201fc4ed810f096612ac1f8808701c6123c36389e113ce05144dc40e38d8e048403989fa810f12ac1f8875309f226ea03fc10f04e601fc247813d010e13e4071413d931213e44c3410f85aa053c21640e392ca09cc16c848f1321021e25582730712123c1f8898d0ea625aa03fc27305a20ad416d8e3d091e1d3c37e807f095611841f8808701c604f415286c7021e2ce209ec2db09560fc43a98a9281c713e4071410f829e01cc14e810e81c7040436384b3168a0514546407f84e60b6c24782d1164213e403f807900e6009425a853b08ba09fc071400b81fa1b340e881c1039a041408880fd0056269c0a182730016123c15a81ff01ff2d4427c8b42805700ac082811703aa01f4082811703a22472015c105022e073447d82d1020a12cc08881d1004a069c07e8027022e07540e680ff09a213e4279845d0b3200ac4948931124a017c2bf813c81ff041408b81d1123a041408b811101fa0b4425988f3038224dc13982db03de02bc0ff870b050a)) (q (ReplayFast.packedGroup 6 0x2b5a001c01f004202fc0008003004a10c400d8003004a00d4009802100ae2d34042864b158100d605f894f03b6268a012c1c9038627ca009c2db0006007c01080010026006e0ed89e909f2045c4f2848f11f5004e0058001145e29b409f874f022e026c37e80591281000e00f8021017e0004012800307f61b1c08b8b5309f2251c2478b448007000c34980130d9a009400f80bf000227e400681c314de045c005806b128a006c06940138006000426a86930c2a002c259811300f213e422e8039035e2c9400984930dea0ec402a403385b6123a001c0250c2a008405f89e9132e2adc0e18a630d9a000c5a88a930106022a012c01f004200943638b53013a02fc010899705b6002c51280010146045c2528b20804b08ac30a801f0042002c00080250d9a1b1c325809716d228dc09f874f022e00d404586fd09f2147a012c1c3013d007e01080570066009400f81c3007e01cc4f4809f8d8e192c4fd401f804a09bc019802100ae007c1fa8a9906ee1b1c3258a9e812f298c073864b1489007e019802504d2008404b8a63003e2ada04ec6cd16a1026608b8936803f00840058a25169a015c0008117126e02cc03386cd01de2c8400f8b50812f015c0718269012a022c020864b15821b3428b408b8002134c00584b3059a06ba012c03300ae002c00089d115f2285c0e18a4f0116009404ac1c30105022e02b8af9149e008457683770116192c01a408b80ae00040058a17004b2b5c03380248047002c000809b00460272041c001001600d4054809c8067015c0ed831500e6000401089e90c960114048403185aa1d8c21640218016008403d88fd006201440ed803314ea07fc384827301d21bf447d83a5135d00ce03d803100a200840e481db017e002c019842d131623cc4ad824704e6253a019c057017e00c40ed81c9004201ec20685ff0ee61c6c3b180830466030413f8ca10a1a0b540198991091e23a4475813b11d900ce38d85ff00a2076c000800b0a0e1f7c05b82288043022c0578031004233b438486fd00f6025a010c07b0042025404580310392000402b800b041600cc50c4021806201440104033815e0294573892101321242010c09f088e025404580310392015c0058001022e02bc266803305ca079438486fd00421c6c3318bdf016100ce4818a0114a2291c15f87d3006502c648b8a0f074a2b3a04fc07b011602bc67687090dfa025c01840958062022c057807b013e000425781c903b6015c00589d1149e2c040f284d50e121c2c27980ab0dfa1be4223805f0dca038412f849b025a025412b409f99da1c2437e809780ae002c02886e4811702fc02b897c80cb0dcc06883a280b30e94594403581360002018c0bf00ae002c0008031134625f44ad803500f623cc05a84d5022601e404b896f04de01644b98251013e264422f80d700ca070c218808b048e262a032c97d12de09bc4a78281027a019204fc057017e25f4137800b091e0a2c21881270386102204bc057017e25f4005895b05660004166875307ba264405889728117015c05f897d0002002c4ad8059014625ca01ac0bf0062268c4d380570d9a25f2018c09f00ae00d457f8001011600c400586bf013a2c02045c0310016015c04f8a17006a000456b81170087247403380411cd2293a01ac09f0062015c00080250016015c50b82bf006a010c3a98ae280872f5c37f877d01fe03d201ac00b00ae285c15f80af14fa00d404b8ae319ee129c18a81510386293a01ac05714fa03c400084b3001600d437d8e3b043207bc0f28b0105aa293c26a80431cea070c2c381bd13a20ffc2de40358116002c02b800101e212cc37283e108da03ac0218b0104321c3438586e30df21b8401a85ab019a117c20240cd85d202bc266811501ba085c20c810f0d5a042c3154035800236ec01a80cc81d7176c19481470caa161c2a5409f8062002c16d8a750e1238ec37e874d0796027c07c82b517b607fc13486c701f60e940758a9f150a005c54640eb8ea62d140758ab281f713a450340f98016000407d809f05b629d471d874d079600c415986c703fe09a403d8947121a244c075c2f301f1027e04f8001022e01f204fca750e121bf401880570016000415a81ff04e61b340a18a3503860e9404f81388063015c005800115f228bc0758a7505661c240ff86fd007e00c45ed83a503862cfc5948753013d03fe32380f681f7045c47f405180a20002066c00109621eec27940138026033206ac945019f091c51a40bb801602ea066c5390b21031e09481191c15004e2898509005e004a05fc111000101861398008804f049401380608153000404d80fb074501fe7108e17161a36a2029c0531a69011e03f8001023613c432580a904ee011c053407181da024a023c4af0962103400c856701aa165c29b8091008e037c038803d01fd011e02f8d19189202e402380fe8153000432584f1023612c4257807f08f611f420686b9065a152436b82250a8a003c13b809100c61d7c3994063882e02a403180df0d3203fa05ec00b0082076c0e48ef70172097412c804705aa097c063803d017724cc1238a20817303b456b40a788f611f4779843a814712c4091823e813f002c04d809d89620dcc11d83870bc501462698050813702f41b94093959e272456c891505860022048c14513a1021e343805480f7) (ReplayFast.packedGroup 5 0x18cc02a8ef7001617a42a18057012202f402f8130800b000408b8003000e0014000800903060154215842902ee015c00e8e6504f5007625980c51cc1002602b80011cca0a02002c01d000e000422c845d00ae002c015827f0c96009c57f800515c60244004891c804f02fc0058035039210b4013848f01020352013c03d0175007600080111652001c02b81db04fe192c22e828108b2399408b80708007001c008800108b2117402b832d0d0e151408b802701e6000c59481db04fe024c32580ec8007000422e8459065a15143438007004e03cc20a83cd0c5207c408b85090a420cbc00e86b90022002c0188003007600b402f805b019204d438987150f5600e418b8d59006e389201cc44700fe00dc69f842b1aa900de08f819911fe01a4044804a805b105401d832d0a8a1a1c6698d291a56066447f808d0d322882001c00108ba015c0018101020e00dc214803f073200b45ce8038807f10a45b68b6f007313c428e814d0c6a010201bccd10732348a001c00108ba014c02f8002806303cc000845d09e200c401b8039020234f41cc8d88807333241cc8ce0806f36046c280371b0500c6079800108ba015c0ed863504fe192c0f3822705320a6c28e803119ba36040878d7e806300c402f80908063337c0838cda804f000402b828104f6076c22e845909e2124c3258040800f0044000845908ba009c35c83cd065e0cb434380070a1200c409b803f1a1e032c0878038807f040466683991a2500c659481db039205640278002804f00440138b290392076c000845908ba02fc02b811709e200fc0188d0f00be23d44e489d7076e123a018c011165218c40e481db0002116422e80bf00ae00c409481051a1a10a42b382ab01b214e405c40319a16017c47a89c913ae00c4247403f80ba016409481211a21009e000845d0016009c01f86331e4100fe000845d007e01766f68d0f025e37da01fc03f0005016668581011bdd00fe0af805f1a1604841ca8d110186344a01cc42b1be5004602b86150022038c015c15f0005009602a842b004a03246be81291b0100966d381291b45004630a800108ba070c2cc80030002117402b8615005213c422c805f005600945cb81410c4234dc008851d010d00d60058001022e23f42cc80bf00ae00d401f80331282002459f403393c623e4019894c806b023c001802580be00ac693401b942a273c570891b007e0afc004401184760042009c0490001000e00f80570016000400189d1142e076c0e18af9149e004c03d891d00ce026c56b401380ae2be40058057142e02fc4be802115da00043258aa3015a045c27c891d15c60afc0338cf700ba))) (q (q (ReplayFast.packedGroup 4 0x4c21a80de8027245c5678a0f01ca291a008c009002237e4689843502310046002800303b6015c13f8281014e0cf4023400d8002002c258838100ca0ea2004c273003d001600280030002134402b800b000e045c27984b309620024024800d0d9a1afc50c834f15b62b9c036808f01be355a006c00b0bce015c57f86c700ea2d1c59980df011e3882004c00109a2000c27984b10966045c00280bf00ae002c325800915fe04e403e800d0a2e033a004c6cd15ae010c50b40058002045c002800789f20002002c013005602fc02b800900ae001a001c01100ae001400180078266007a001c005002200040018007022e117422c8095017e015c004c00b003600cc47e894100c22cfa003c001022e001400180110002116422e80a100ee001c0e18022800f015c2cc82811af235d40808cd8800b0144001c0110002116422e80570016000c12f801f0936057c02f813304e608940e48ad7142e045c026806d1239000e000800b000a00242f384b3005e117479080570052000c003845900aa10a42158015050209ec1228177018a21aa00ac055085616ac07b80fd04361684210801501b604040124009800a000c003800108b2117402b81db039218cc13f82810c96011c0f3811700aa3ce4214842b1dee097415184210b4201140f381db0392) (ReplayFast.packedGroup 3 0x8405f805700562bb44f48997166e09cc16d848f0131000e000800300de003400084d1000e02ac00880030002001408b806f039202fc02b800b0026003c00a843101aa16ec47f848f143d005600281c90006000408b806f0016015c05f80110026003c1db8b1b091e24a2009c05700160024007caff142e16ec56b40078006000400280070c62109a003c005002216ac0008635000e000c00c800f0bfe0cb42a281db03923bdc00582ff00de008402b806301210046001800109a213cc0018001000a004431784268023000425780030022388469784350202031c35c8e28802300042578005022e072402b800b0022)) (q (ReplayFast.packedGroup 2 0x600280030042001c04e80050012002c05f8021000601ec0008997126e2c8416d82468003000400b800c800f0014000800d0012002c05f8021000601ec49a899505b6091c5948017000d0036010800300ae02ca005c00b000600845124007800a000c010833f169d0016010800300ae2bb2000c0010006) (ReplayFast.packedGroup 0 0x84001807b126e001405f8003004200040e483890016002412380511641))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25919 : (runProg 6 (evenMask 217) (s25919,get4 s25919 0) p25919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25919 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4162,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,⟨Z2822,(R Z7733 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4544 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5614 u60 60) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),Z6580,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z724,Z5103,Z724,Z724⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5751 u60 60) u124 124),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2497 49),(R Z6809 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3455⟩,⟨⟨Z1030,Z5267,Z1030,Z1030⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5980 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2649 u60 60),(R Z7266 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4239,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨(R u64 Z2848 64),(R Z7798 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4612 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6638,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5147,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5804 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2522,(R Z6850 u68 68),Z2522,Z2522⟩,Z3503⟩,⟨⟨(R Z1119 u24 24),Z5306,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R Z6016 u68 68),Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z7355,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨Z2239,Z6432,Z2239,Z2239⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z561 u76 76),Z4694,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6692,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z931,(R (R Z5187 u60 60) u124 124),Z931,Z931⟩,⟨(R u103 Z1808 103),Z5848,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2554 113),(R Z6925 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5354,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2041,(R Z6128 u71 71),Z2041,Z2041⟩,⟨Z2757,Z7518,Z2757,Z2757⟩,Z3842⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4466,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1414,Z5573,Z1414,Z1414⟩,⟨(R Z2290 u76 76),Z6518,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2997⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4726 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1565 29),Z5734,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6759 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3333⟩,⟨⟨Z991,Z5230,Z991,Z991⟩,⟨Z1831,Z5868,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z7061 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩,⟨⟨Z1254,Z5397,Z1254,Z1254⟩,⟨Z2151,Z6216,Z2151,Z2151⟩,⟨Z2781,(R Z7606 u104 104),Z2781,Z2781⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4175,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1333,Z5441,Z1333,Z1333⟩,⟨Z2186,Z6282,Z2186,Z2186⟩,⟨(R u103 Z2829 103),Z7748,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z460 12),Z4551,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1472 29),Z5632,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3051⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5112 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5770,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2506 113),(R Z6815 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R u29 Z1044 29),Z5279,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5992 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2653 u60 60),Z7278,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,(R (R Z5500 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2223,Z6394,Z2223,Z2223⟩,⟨(R u64 Z2857 64),Z7818,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z512,Z4619,Z512,Z512⟩,⟨(R u93 Z1495 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3209⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5162 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R Z5811 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z6858 u68 68) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3528⟩,⟨⟨(R u88 Z1132 88),(R (R Z5311 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6024 u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2731,(R Z7372 u104 104),Z2731,Z2731⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4366,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,Z2965⟩,⟨⟨(R u12 Z567 12),(R (R Z4699 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5713,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z6714 u68 68) u70 70),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z936,Z5197,Z936,Z936⟩,⟨Z1818,(R (R Z5854 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z6966 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5364,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6170,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2768,(R Z7540 u104 104),Z2768,Z2768⟩,Z3848⟩⟩,⟨⟨⟨Z256,(R (R Z4503 u60 60) u124 124),Z256,Z256⟩,⟨(R u12 Z1419 12),Z5579,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6536,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5057,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),Z5738,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2443 64),(R (R Z6771 u68 68) u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3352⟩,⟨⟨Z998,Z5234,Z998,Z998⟩,⟨Z1835,(R (R Z5872 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R Z7165 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3671⟩,⟨⟨(R u93 Z1287 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z6244,Z2158,Z2158⟩,⟨Z2785,Z7620,Z2785,Z2785⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4186,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1344,Z5458,Z1344,Z1344⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u103 Z2833 103),Z7761,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z478,Z4583,Z478,Z478⟩,⟨(R u29 Z1483 29),Z5637,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R Z6612 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5134,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5783 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6833 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3467⟩,⟨⟨(R u93 Z1083 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,(R (R Z6000 u68 68) u104 104),Z1930,Z1930⟩,⟨(R Z2675 u124 124),Z7313,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4294,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u88 Z2873 88),Z7827,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4663 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),Z5689,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6668,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3229⟩,⟨⟨Z894,(R (R Z5175 u60 60) u124 124),Z894,Z894⟩,⟨Z1761,(R (R Z5815 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R Z6865 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3538⟩,⟨⟨Z1148,Z5329,Z1148,Z1148⟩,⟨(R u103 Z2015 103),(R Z6068 u70 70),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2743,(R Z7493 u104 104),Z2743,Z2743⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4415,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R u12 Z2251 12),(R Z6503 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2979⟩,⟨⟨(R u12 Z574 12),Z4707,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1535 93),Z5719,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R (R Z6722 u68 68) u70 70),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3284 64)⟩,⟨⟨Z960,Z5209,Z960,Z960⟩,⟨Z1823,(R (R Z5860 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R Z6987 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5370 u60 60) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2772,(R Z7544 u104 104),Z2772,Z2772⟩,Z3853⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4527,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u12 Z1427 12),(R (R Z5585 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2300 45),Z6544,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3024 u60 60)⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨(R u93 Z1591 93),Z5743,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2474 80),(R Z6796 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3373⟩,⟨⟨Z1005,Z5253,Z1005,Z1005⟩,⟨Z1846,(R (R Z5958 u68 68) u71 71),Z1846,Z1846⟩,⟨(R u113 Z2615 113),(R Z7207 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3679⟩,⟨⟨Z1307,Z5411,Z1307,Z1307⟩,⟨Z2164,Z6254,Z2164,Z2164⟩,⟨Z2796,Z7692,Z2796,Z2796⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨(R u64 Z2842 64),Z7776,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z503,Z4602,Z503,Z503⟩,⟨(R u93 Z1487 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6630,Z2329,Z2329⟩,(R u64 Z3169 64)⟩,⟨⟨(R u80 Z819 80),Z5143,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5797,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6841 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨Z1114,Z5302,Z1114,Z1114⟩,⟨Z1940,(R Z6008 u68 68),Z1940,Z1940⟩,⟨(R Z2679 u124 124),Z7344,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4326,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1384,Z5508,Z1384,Z1384⟩,⟨Z2235,Z6424,Z2235,Z2235⟩,(R u49 Z2895 49)⟩,⟨⟨Z557,(R (R Z4682 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1505 29),Z5698,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6680,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z922,Z5183,Z922,Z922⟩,⟨(R Z1788 u39 39),Z5842,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6871 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩,⟨⟨(R u88 Z1175 88),Z5345,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R Z6082 u70 70),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2750,Z7498,Z2750,Z2750⟩,Z3823⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4442,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1410,(R (R Z5556 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2269,Z6510,Z2269,Z2269⟩,Z2991⟩,⟨⟨(R u12 Z585 12),Z4714,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6753 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3320⟩,⟨⟨Z985,Z5218,Z985,Z985⟩,⟨Z1827,Z5864,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R (R Z7010 u70 70) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩,⟨⟨(R u88 Z1245 88),Z5386,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2122 109),Z6208,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2776,Z7554,Z2776,Z2776⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4538,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1461 u124 124),Z5602,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2312 45),Z6554,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3043⟩,⟨⟨(R Z695 u16 16),Z5084,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R Z6801 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3434⟩,⟨⟨(R u88 Z1022 88),Z5263,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5966 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2628,Z7242,Z2628,Z2628⟩,Z3707⟩,⟨⟨Z1317,(R (R Z5415 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2176,(R Z6264 u104 104),Z2176,Z2176⟩,⟨(R u103 Z2816 103),(R Z7707 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4163,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1328,Z5432,Z1328,Z1328⟩,⟨Z2183,Z6274,Z2183,Z2183⟩,⟨(R u103 Z2823 103),Z7735,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4546,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z5620,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6582,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z745 u16 16),Z5104,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u88 Z1643 88),Z5752,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2500 49),(R Z6811 u68 68),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3456⟩,⟨⟨(R u88 Z1033 88),Z5271,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 Z1905 109),(R Z5986 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2650 u60 60),(R Z7267 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4242 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,Z5493,Z1356,Z1356⟩,⟨Z2218,Z6378,Z2218,Z2218⟩,⟨(R u64 Z2851 64),(R Z7799 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4614,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6640,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5153,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R (R Z5808 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2523 49),(R Z6851 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩,⟨⟨(R Z1121 u24 24),(R (R Z5307 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,(R Z6018 u68 68),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7356,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4358 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1392,Z5528,Z1392,Z1392⟩,⟨Z2240,Z6434,Z2240,Z2240⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z562 u76 76),Z4695,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6694,Z2382,Z2382⟩,(R u64 Z3268 64)⟩,⟨⟨Z932,Z5188,Z932,Z932⟩,⟨(R u103 Z1809 103),(R (R Z5850 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),(R Z6948 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3591⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5358,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2042,(R (R Z6140 u71 71) u104 104),Z2042,Z2042⟩,⟨Z2762,(R Z7523 u104 104),Z2762,Z2762⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1415,(R (R Z5574 u60 60) u124 124),Z1415,Z1415⟩,⟨(R (R Z2291 u76 76) u124 124),Z6520,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z2999⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4727 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R Z6766 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3335⟩,⟨⟨Z992,Z5231,Z992,Z992⟩,⟨Z1832,(R (R Z5869 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R Z7084 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3645⟩,⟨⟨(R u29 Z1255 29),Z5399,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z6218,Z2152,Z2152⟩,⟨Z2782,Z7612,Z2782,Z2782⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4178 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨Z2188,Z6284,Z2188,Z2188⟩,⟨(R u103 Z2830 103),Z7749,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4565,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),Z5634,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R Z6604 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨(R u80 Z806 80),Z5121,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5771 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6829 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R u93 Z1070 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5994 u68 68),Z1924,Z1924⟩,⟨(R Z2654 u60 60),Z7285,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z5501,Z1360,Z1360⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨(R Z2863 u24 24),Z7819,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u12 Z513 12),Z4658,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5675,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6656,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5172,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5812,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z6860 u68 68) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3531⟩,⟨⟨(R u88 Z1134 88),Z5318,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6058 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2734,Z7381,Z2734,Z2734⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4367,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1396,Z5537,Z1396,Z1396⟩,⟨(R u12 Z2246 12),Z6444,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u12 Z568 12),(R (R Z4700 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1532 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R (R Z6718 u68 68) u70 70),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 Z3278 64)⟩,⟨⟨Z941,Z5203,Z941,Z941⟩,⟨Z1819,Z5856,Z1819,Z1819⟩,⟨Z2574,(R Z6982 u70 70),Z2574,Z2574⟩,Z3613⟩,⟨⟨(R u88 Z1238 88),Z5367,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6182,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2769,(R Z7541 u104 104),Z2769,Z2769⟩,Z3849⟩⟩,⟨⟨⟨Z264,(R (R Z4504 u60 60) u124 124),Z264,Z264⟩,⟨(R u12 Z1421 12),Z5580,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2297 45),(R Z6538 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5059,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2452 64),(R Z6772 u68 68),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3353⟩,⟨⟨Z999,Z5241,Z999,Z999⟩,⟨Z1836,(R Z5922 u104 104),Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R Z7180 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩,⟨⟨(R u93 Z1292 93),Z5408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6250,Z2159,Z2159⟩,⟨Z2786,Z7625,Z2786,Z2786⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4187,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1345,Z5459,Z1345,Z1345⟩,⟨Z2199,Z6357,Z2199,Z2199⟩,⟨Z2835,(R Z7769 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z491,Z4587,Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6616 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z813 80),(R (R Z5135 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5785,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6834 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩,⟨⟨Z1091,Z5298,Z1091,Z1091⟩,⟨Z1931,(R Z6002 u68 68),Z1931,Z1931⟩,⟨(R Z2676 u124 124),Z7321,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4298,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨Z2231,Z6416,Z2231,Z2231⟩,⟨(R u88 Z2879 88),Z7835,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z531,Z4667,Z531,Z531⟩,⟨(R u29 Z1502 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6674,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3237⟩,⟨⟨Z906,Z5176,Z906,Z906⟩,⟨Z1762,Z5816,Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R Z6866 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3540⟩,⟨⟨Z1160,Z5335,Z1160,Z1160⟩,⟨(R u103 Z2020 103),(R (R Z6072 u70 70) u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2744,Z7494,Z2744,Z2744⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,Z5547,Z1407,Z1407⟩,⟨(R u12 Z2255 12),(R Z6504 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2982⟩,⟨⟨(R u12 Z575 12),(R (R Z4710 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1536 93),Z5720,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨Z962,Z5215,Z962,Z962⟩,⟨Z1824,(R (R Z5861 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z6994 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3620⟩,⟨⟨(R u88 Z1242 88),Z5373,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2773,Z7546,Z2773,Z2773⟩,Z3854⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4531,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u12 Z1430 12),Z5589,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2302 45),Z6548,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3037⟩,⟨⟨(R Z692 u16 16),(R (R Z5070 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6798 u68 68) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3375⟩,⟨⟨Z1009,(R (R Z5255 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1847,(R (R Z5960 u68 68) u71 71),Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3689⟩,⟨⟨Z1309,(R (R Z5412 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2165,Z6256,Z2165,Z2165⟩,⟨(R Z2808 u39 39),(R Z7697 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4215,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1349,(R (R Z5470 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2212,Z6368,Z2212,Z2212⟩,⟨Z2843,Z7778,Z2843,Z2843⟩⟩,⟨⟨Z504,Z4606,Z504,Z504⟩,⟨(R u93 Z1488 93),Z5648,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6632,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3176⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5144,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1712,(R (R Z5799 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z6842 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3498⟩,⟨⟨(R Z1116 u24 24),Z5303,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1941,(R Z6010 u68 68),Z1941,Z1941⟩,⟨(R Z2680 u124 124),(R Z7345 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4334,Z88,Z88⟩,⟨Z1385,Z5517,Z1385,Z1385⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,(R u113 Z2921 113)⟩,⟨⟨Z558,(R (R Z4683 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1506 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6682,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z924,(R (R Z5184 u60 60) u124 124),Z924,Z924⟩,⟨Z1789,(R (R Z5844 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R Z6876 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3574⟩,⟨⟨(R u88 Z1179 88),Z5346,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z6084 u70 70),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2754,(R Z7514 u104 104),Z2754,Z2754⟩,Z3824⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4450,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1411,Z5568,Z1411,Z1411⟩,⟨Z2270,Z6512,Z2270,Z2270⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4718,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5724,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R Z6755 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3321⟩,⟨⟨Z986,(R (R Z5219 u60 60) u124 124),Z986,Z986⟩,⟨Z1828,Z5865,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z7017 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3637⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5387 u60 60) u124 124),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2133,Z6210,Z2133,Z2133⟩,⟨Z2777,Z7559,Z2777,Z2777⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z4539,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5603,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z6564,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3044⟩,⟨⟨Z696,(R (R Z5085 u60 60) u124 124),Z696,Z696⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R Z6803 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3451⟩,⟨⟨Z1024,Z5264,Z1024,Z1024⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5968 u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2640,Z7245,Z2640,Z2640⟩,Z3708⟩,⟨⟨Z1321,(R (R Z5416 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2177,Z6266,Z2177,Z2177⟩,⟨Z2818,Z7714,Z2818,Z2818⟩,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4170,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1329,Z5439,Z1329,Z1329⟩,⟨Z2184,Z6276,Z2184,Z2184⟩,⟨(R u103 Z2827 103),(R Z7741 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4547,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z747 u16 16),Z5110,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5758 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2502 49),(R Z6812 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3458⟩,⟨⟨(R Z1039 u68 68),(R (R Z5274 u60 60) u124 124),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u109 Z1906 109),(R Z5988 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,(R Z7269 u104 104),Z2651,Z2651⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4243 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1357,(R (R Z5496 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2220,Z6382,Z2220,Z2220⟩,⟨Z2852,(R Z7803 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z510,Z4615,Z510,Z510⟩,⟨(R u93 Z1493 93),Z5662,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6644,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z5809,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R (R Z6856 u68 68) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩,⟨⟨(R u88 Z1122 88),Z5308,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1967,(R Z6020 u68 68),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7370 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4359 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1393,(R (R Z5529 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2241,Z6436,Z2241,Z2241⟩,Z2942⟩,⟨⟨(R Z563 u76 76),Z4696,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3272 64)⟩,⟨⟨Z933,(R (R Z5190 u60 60) u124 124),Z933,Z933⟩,⟨(R u103 Z1810 103),(R (R Z5851 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2556 113),(R (R Z6951 u70 70) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3593⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5359,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2044,(R Z6144 u71 71),Z2044,Z2044⟩,⟨Z2763,(R Z7531 u104 104),Z2763,Z2763⟩,Z3845⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4471,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u12 Z1416 12),Z5577,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6524,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3015⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4728 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z5736,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z6768 u68 68),Z2435,Z2435⟩,Z3337⟩,⟨⟨Z993,(R (R Z5232 u60 60) u124 124),Z993,Z993⟩,⟨Z1833,(R (R Z5870 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R (R Z7087 u71 71) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩,⟨⟨(R u29 Z1260 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨Z2783,Z7614,Z2783,Z2783⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4179 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1336,(R (R Z5451 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z2831,Z7750,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),Z4575,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1476 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z6608 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z807 80),(R (R Z5124 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5776 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6830 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩,⟨⟨(R u93 Z1077 93),Z5292,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,(R Z5996 u68 68),Z1925,Z1925⟩,⟨Z2660,Z7309,Z2660,Z2660⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,Z5502,Z1364,Z1364⟩,⟨Z2225,Z6408,Z2225,Z2225⟩,⟨Z2867,Z7823,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z518 12),Z4659,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1499 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6660,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5173,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5813,Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R Z6863 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3533⟩,⟨⟨(R u88 Z1136 88),Z5322,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6060 u70 70),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2737,Z7390,Z2737,Z2737⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4378,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1401,Z5538,Z1401,Z1401⟩,⟨Z2247,Z6496,Z2247,Z2247⟩,(R Z2970 u60 60)⟩,⟨⟨(R u12 Z569 12),Z4702,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1533 93),Z5716,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R (R Z6720 u68 68) u70 70),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3279 64)⟩,⟨⟨Z957,Z5204,Z957,Z957⟩,⟨Z1821,(R (R Z5857 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2575,(R (R Z6984 u70 70) u104 104),Z2575,Z2575⟩,Z3614⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5368,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6184,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2770,(R Z7542 u104 104),Z2770,Z2770⟩,Z3850⟩⟩,⟨⟨⟨Z267,Z4518,Z267,Z267⟩,⟨Z1424,(R (R Z5581 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2298 45),(R Z6540 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5061,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2457 u16 16),(R Z6793 u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩,⟨⟨Z1003,Z5243,Z1003,Z1003⟩,⟨Z1837,(R (R Z5954 u68 68) u70 70),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7181,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3674⟩,⟨⟨(R u93 Z1293 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z6251,Z2161,Z2161⟩,⟨Z2787,(R Z7689 u104 104),Z2787,Z2787⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1346,Z5460,Z1346,Z1346⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨Z2840,(R Z7770 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z492,Z4594,Z492,Z492⟩,⟨(R u93 Z1485 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6620 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5139,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5786 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6839 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩,⟨⟨Z1095,Z5299,Z1095,Z1095⟩,⟨Z1936,(R Z6004 u68 68),Z1936,Z1936⟩,⟨Z2677,Z7323,Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4302 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1381,(R (R Z5506 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2232,(R Z6420 u104 104),Z2232,Z2232⟩,⟨(R (R Z2887 u104 104) u128 128),Z7844,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z550,Z4671,Z550,Z550⟩,⟨(R u29 Z1503 29),Z5693,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6676,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z907,Z5179,Z907,Z907⟩,⟨Z1763,Z5838,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z6869 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩,⟨⟨Z1167,Z5336,Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6075 u70 70),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2748,Z7495,Z2748,Z2748⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1408,(R (R Z5548 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u12 Z2257 12),Z6506,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2989⟩,⟨⟨(R u12 Z579 12),(R (R Z4711 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R (R Z6725 u68 68) u70 70),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨Z983,Z5216,Z983,Z983⟩,⟨Z1825,Z5862,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R (R Z7001 u70 70) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3632⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5379 u60 60) u124 124),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2115 109),(R Z6202 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2774,Z7548,Z2774,Z2774⟩,Z3855⟩⟩,⟨⟨⟨Z317,Z4534,Z317,Z317⟩,⟨Z1440,Z5593,Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z6550,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3038⟩,⟨⟨(R Z693 u16 16),Z5079,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),Z5745,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z6799 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩,⟨⟨(R u88 Z1016 88),Z5256,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1852,(R Z5962 u68 68),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z7240 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3690⟩,⟨⟨Z1310,Z5413,Z1310,Z1310⟩,⟨Z2170,Z6260,Z2170,Z2170⟩,⟨(R Z2810 u39 39),(R Z7705 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨Z35,Z4227,Z35,Z35⟩,⟨Z1353,Z5480,Z1353,Z1353⟩,⟨Z2214,(R Z6370 u104 104),Z2214,Z2214⟩,⟨(R u64 Z2845 64),Z7789,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4610 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6634,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3183⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5145 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1723,Z5800,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z6848 u68 68) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R Z1117 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R Z6012 u68 68),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7346,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4343,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1388,(R (R Z5518 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z559 u76 76),Z4691,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z5700,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6684,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3263⟩,⟨⟨Z927,Z5185,Z927,Z927⟩,⟨(R u103 Z1796 103),Z5846,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),(R Z6911 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨(R u88 Z1181 88),Z5347,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R Z6092 u70 70),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2755,Z7516,Z2755,Z2755⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4458 u60 60) u124 124),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1412,(R (R Z5569 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4722 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R (R Z6756 u68 68) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3326⟩,⟨⟨Z988,Z5226,Z988,Z988⟩,⟨Z1829,(R (R Z5866 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z7018 u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5388,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨Z2778,Z7582,Z2778,Z2778⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4542 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5605 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6572 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3045⟩,⟨⟨(R u80 Z709 80),Z5097,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5749,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2494 49),(R Z6807 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3452⟩,⟨⟨(R u88 Z1026 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5974 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2644,Z7251,Z2644,Z2644⟩,Z3710⟩,⟨⟨Z1322,Z5417,Z1322,Z1322⟩,⟨Z2178,Z6267,Z2178,Z2178⟩,⟨(R u103 Z2819 103),Z7718,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4171,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1330,(R (R Z5440 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2185,Z6280,Z2185,Z2185⟩,⟨Z2828,(R Z7742 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5623,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z776 u71 71),Z5111,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5760,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2505 49),(R Z6813 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨Z1042,Z5278,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5990 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2652 u60 60),Z7274,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4247,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,⟨Z2221,Z6386,Z2221,Z2221⟩,⟨(R u64 Z2854 64),(R Z7810 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z511 u76 76),Z4618,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1494 93),Z5668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6648,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5160,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5810,Z1751,Z1751⟩,⟨(R u49 Z2525 49),(R (R Z6857 u68 68) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3527⟩,⟨⟨(R u88 Z1125 88),(R (R Z5310 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1971 u104 104),(R Z6022 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7371 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1394,Z5535,Z1394,Z1394⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,Z2946⟩,⟨⟨Z564,(R (R Z4698 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1530 93),Z5711,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z6704,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 Z3273 64)⟩,⟨⟨Z934,(R (R Z5191 u60 60) u124 124),Z934,Z934⟩,⟨Z1815,Z5852,Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R Z6954 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩,⟨⟨(R u88 Z1236 88),(R (R Z5360 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2047,(R Z6150 u71 71),Z2047,Z2047⟩,⟨Z2764,(R Z7539 u104 104),Z2764,Z2764⟩,Z3847⟩⟩,⟨⟨⟨Z255,(R (R Z4502 u60 60) u124 124),Z255,Z255⟩,⟨Z1418,(R (R Z5578 u60 60) u124 124),Z1418,Z1418⟩,⟨(R (R Z2293 u76 76) u124 124),Z6528,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3018⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4730,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z5737,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2441 64),(R Z6770 u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3351⟩,⟨⟨Z997,Z5233,Z997,Z997⟩,⟨Z1834,Z5871,Z1834,Z1834⟩,⟨(R u113 Z2604 113),(R Z7154 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩,⟨⟨(R u93 Z1281 93),Z5402,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,Z6228,Z2157,Z2157⟩,⟨Z2784,Z7618,Z2784,Z2784⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4183,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,Z5457,Z1343,Z1343⟩,⟨Z2197,Z6288,Z2197,Z2197⟩,⟨(R u103 Z2832 103),Z7760,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4579 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1477 29),Z5636,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6610 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5133,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5780 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6831 u68 68) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩,⟨⟨(R u93 Z1082 93),Z5294,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,(R (R Z5998 u68 68) u104 104),Z1928,Z1928⟩,⟨Z2670,(R Z7312 u104 104),Z2670,Z2670⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4270,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1368,(R (R Z5503 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2229,Z6412,Z2229,Z2229⟩,⟨(R u88 Z2870 88),Z7825,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4662 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1500,Z5688,Z1500,Z1500⟩,⟨(R u109 Z2356 109),Z6664,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3228⟩,⟨⟨Z883,Z5174,Z883,Z883⟩,⟨Z1760,(R (R Z5814 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R Z6864 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3536⟩,⟨⟨(R Z1146 u70 70),(R (R Z5324 u60 60) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6064 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2742,Z7490,Z2742,Z2742⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4379,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1404,(R (R Z5539 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u12 Z2249 12),Z6500,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2978⟩,⟨⟨(R u12 Z573 12),Z4706,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1534 93),Z5718,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),(R (R Z6721 u68 68) u70 70),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 Z3280 64)⟩,⟨⟨Z959,(R (R Z5205 u60 60) u124 124),Z959,Z959⟩,⟨Z1822,Z5858,Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6986 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨(R u88 Z1240 88),Z5369,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨Z2771,(R Z7543 u104 104),Z2771,Z2771⟩,Z3852⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4519,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u12 Z1425 12),(R (R Z5584 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2299 45),Z6543,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5068,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1590 93),Z5742,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2468 80),(R Z6795 u68 68),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3359⟩,⟨⟨Z1004,(R (R Z5244 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1838,(R (R Z5956 u68 68) u70 70),Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z7204,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩,⟨⟨Z1304,Z5410,Z1304,Z1304⟩,⟨Z2162,Z6252,Z2162,Z2162⟩,⟨Z2791,Z7691,Z2791,Z2791⟩,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1347,(R (R Z5461 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2210,Z6359,Z2210,Z2210⟩,⟨Z2841,(R Z7771 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z502,Z4595,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5646,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z6624 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5141,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5787 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6840 u68 68) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩,⟨⟨Z1101,(R (R Z5300 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1937,(R Z6006 u68 68),Z1937,Z1937⟩,⟨(R Z2678 u124 124),Z7325,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4310,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,(R (R Z5507 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2233,Z6422,Z2233,Z2233⟩,⟨Z2893,Z7846,Z2893,Z2893⟩⟩,⟨⟨Z555,Z4679,Z555,Z555⟩,⟨(R u29 Z1504 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6678,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z920,(R (R Z5180 u60 60) u124 124),Z920,Z920⟩,⟨Z1765,(R (R Z5840 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6870 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩,⟨⟨(R Z1170 u24 24),Z5341,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R Z6080 u70 70),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2749,Z7496,Z2749,Z2749⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4426,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1409,Z5554,Z1409,Z1409⟩,⟨(R u12 Z2260 12),Z6508,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z2990⟩,⟨⟨(R u12 Z580 12),(R (R Z4712 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1554 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z6726 u68 68) u70 70),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3319⟩,⟨⟨Z984,Z5217,Z984,Z984⟩,⟨Z1826,(R (R Z5863 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R (R Z7009 u70 70) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3633⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5383,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z2121 109),Z6206,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2775,Z7552,Z2775,Z2775⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4535,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1441,(R (R Z5595 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2306 45),Z6552,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3042⟩,⟨⟨(R Z694 u16 16),Z5083,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),Z5746,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),(R Z6800 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3433⟩,⟨⟨(R u88 Z1020 88),Z5257,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1858,(R Z5964 u68 68),Z1858,Z1858⟩,⟨Z2626,Z7241,Z2626,Z2626⟩,Z3691⟩,⟨⟨Z1316,Z5414,Z1316,Z1316⟩,⟨Z2171,(R Z6262 u104 104),Z2171,Z2171⟩,⟨Z2815,(R Z7706 u104 104),Z2815,Z2815⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4235,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R (R Z5491 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2215,(R Z6372 u104 104),Z2215,Z2215⟩,⟨Z2846,(R Z7797 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4611 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6636,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5146,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,Z5801,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R Z6849 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩,⟨⟨(R Z1118 u24 24),Z5305,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,(R Z6014 u68 68),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z7351,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1389,Z5521,Z1389,Z1389⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z560 u76 76),Z4693,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),Z5701,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6690,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3266 64)⟩,⟨⟨Z930,Z5186,Z930,Z930⟩,⟨(R u103 Z1797 103),(R (R Z5847 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2553 113),(R (R Z6924 u70 70) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3577⟩,⟨⟨(R Z1200 u71 71),(R (R Z5349 u60 60) u124 124),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z6126 u71 71),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2756,Z7517,Z2756,Z2756⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4459 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨Z2279,Z6516,Z2279,Z2279⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4723 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5733,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6758 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3327⟩,⟨⟨Z989,Z5229,Z989,Z989⟩,⟨Z1830,(R (R Z5867 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2590 49),(R Z7029 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩,⟨⟨(R u88 Z1249 88),Z5389,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2150,Z6214,Z2150,Z2150⟩,⟨Z2780,Z7583,Z2780,Z2780⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4543 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5607,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),Z6576,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z722 u70 70),(R (R Z5099 u60 60) u124 124),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u88 Z1637 88),(R (R Z5750 u60 60) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2496 49),(R Z6808 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3454⟩,⟨⟨(R u88 Z1028 88),Z5266,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5978 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2647,(R Z7257 u104 104),Z2647,Z2647⟩,Z3715⟩,⟨⟨Z1323,Z5419,Z1323,Z1323⟩,⟨Z2180,Z6270,Z2180,Z2180⟩,⟨(R u103 Z2821 103),Z7725,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25919 ok25919)
