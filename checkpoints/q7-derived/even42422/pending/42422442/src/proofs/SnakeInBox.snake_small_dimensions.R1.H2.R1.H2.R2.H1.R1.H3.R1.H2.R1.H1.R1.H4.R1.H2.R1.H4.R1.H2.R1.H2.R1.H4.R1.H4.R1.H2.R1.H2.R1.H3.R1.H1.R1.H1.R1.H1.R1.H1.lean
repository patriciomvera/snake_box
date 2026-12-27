import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s43134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276040562678857908) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 109960827043856) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 7379562412976084877352) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749))) (node (node (lf 9740205152083120300038) (lf 1139544861982818492) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3154485291) (lf 109961632350236) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 7822338320538517733428) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 107763280150566) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 3162407) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638579221) (lf 109963242962996) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886871749) (lf 90169080578056) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 8560226100085774745656) (lf 16040960235) (lf 16040960235))) (node (node (lf 954848892909928580) (lf 3490139) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 86871887822876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 1146892) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 134156257230956) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630585349) (lf 140204310421687) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 9297861653864642740240) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 9298113868637915480104) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 7674737329858134196246) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 112160789856286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933703852041) (lf 9372026953419035902006) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 134152767569976) (lf 7986798663) (lf 7986798663))) (node (node (lf 783705509597364358) (lf 3391797) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573477) (lf 136351656640566) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 7674674271766769500168) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 9002947964452679057476) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100066162565254) (lf 3539301) (lf 100066162565254) (lf 100066162565254)) (node (lf 101717107974313) (lf 8855301932278463594524) (lf 101717107974313) (lf 101717107974313)) (node (lf 9003002018649834291348) (lf 90169483231246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507124957392))) (node (node (node (lf 13221666949) (lf 66528306077753) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531660455) (lf 9150395787665754980368) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 118758262374436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3227913) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810447) (lf 123156577386536) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 8855355999663247949896) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642343) (lf 1622086) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 3440961) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912724066449) (lf 7969930263337716285448) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127590605) (lf 114362497499206) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1288081174635470862) (lf 3195253) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516147) (lf 9298239962830412316700) (lf 516147) (lf 516147)) (node (lf 8120967257) (lf 8560181040999756775438) (lf 8120967257) (lf 8120967257)) (lf 68727329415221))) (node (node (node (lf 13355786375) (lf 1121531563521933528) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 139647641436176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964864197) (lf 105564793733166) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3375389) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 138550008840236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128656552321162) (lf 139654083887216) (lf 128656552321162) (lf 128656552321162)) (node (lf 132506789388457) (lf 1900648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 2080894) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 135249057988616) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666995246) (lf 129756331606096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 105563720745104) (lf 3539325) (lf 105563720745104) (lf 105563720745104)) (node (lf 4094074925) (lf 131951999451166) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 6789140490831622602772) (lf 778323) (lf 778323)) (lf 134706483601589)))) (node (node (node (node (lf 1161938600137375748) (lf 69827109511223) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125906229469349) (lf 123154966773776) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 91269531746326) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111943) (lf 1720444884026638398) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745468587) (lf 123155772080156) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 8855446060660679245876) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 114360350015526) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 3326247) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323589) (lf 101164197019656) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248516) (lf 3408225) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 8855193845887406506012) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237781) (lf 7969930265536739541004) (lf 121510599237781) (lf 121510599237781)) (lf 1657386792662171752))) (node (node (node (lf 2483200005) (lf 1144050661371822262) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192706764806) (lf 6715371526736136437776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 17114325167) (lf 7084360466799689891884) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 8707800033984021921814) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 136350046027806) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 8855337980866691924032) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 114362363281476) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3424567) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 112163071557696) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 7305793433487435923464) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091627) (lf 8707836088069808390212) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1279072875734867988) (lf 3309929) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 136901614297257) (lf 7822338307344378200092) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973270551) (lf 101164599672846) (lf 5973270551) (lf 5973270551)) (lf 13651122103080490516530))) (node (node (node (lf 1006706695) (lf 13872496543862660726840) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 9150404794865009737744) (lf 1384489) (lf 1384489)) (node (lf 11953940565911115726917) (lf 9298023798844391161900) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15101321425) (lf 1343524) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217674757) (lf 3326221) (lf 42334217674757) (lf 42334217674757)) (node (lf 11142328842320922066958) (lf 139649252048936) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013001) (lf 131955086458956) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820872) (lf 130855843250256) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 936828446616682632) (lf 3547567) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 1671244) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 114358336749576) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 129755660517446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 122606218043535) (lf 3252619) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564861) (lf 8855193846986918133790) (lf 1564861) (lf 1564861)) (node (lf 12691900407449987481672) (lf 8560226076996030562318) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 66528305913909))) (node (node (node (lf 11208417415) (lf 1121531562716496056) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 9150666003643397701648) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276964839556) (lf 139649654702126) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3490077) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 59928551710789) (lf 9372063014101892137072) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 135255903092846) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182836931262867980292) (lf 3178833) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 139652204838996) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610195) (lf 90169349013516) (lf 64327403610195) (lf 64327403610195)) (node (lf 140203907735783) (lf 8707908156658962727000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 123158188490896) (lf 3441023) (lf 123158188490896) (lf 123158188490896)) (node (lf 8389107757) (lf 9150666011339979096094) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 129752305074196) (lf 1827037) (lf 1827037)) (lf 136905641205973)))) (node (node (node (node (lf 1138823) (lf 8523800679) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 139647641436176) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341879) (lf 7822338313941447966760) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 134150485868566) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261177481) (lf 140204243271902) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 135251071254566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96216999387275) (lf 3457325) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 139650057355316) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 118756383326216) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930667) (lf 135252279214136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2080563207) (lf 3514795) (lf 2080563207) (lf 2080563207)) (node (lf 66524816023607) (lf 9150359765465805717532) (lf 66524816023607) (lf 66524816023607)) (node (lf 134705007206597) (lf 129751768203276) (lf 134705007206597) (lf 134705007206597)) (lf 132507192107241))) (node (node (node (lf 9463472261) (lf 2039929) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 9150341744470226436112) (lf 127005338443943) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 8264952087519248678956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 118757322850326) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 95668786282536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 8855355995265201438784) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1605700) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 3359035) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843385361) (lf 8707745983091911983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639725) (lf 9076843027138708570180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12684861589) (lf 3211631) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 9371864809538799108124) (lf 136902151184553) (lf 136902151184553)) (node (lf 7986536471) (lf 118756785979406) (lf 7986536471) (lf 7986536471)) (lf 16577880275))) (node (node (node (lf 1543626759) (lf 136905775554745) (lf 1543626759) (lf 1543626759)) (node (lf 31338833174537) (lf 9150449830861283524624) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565911115702276) (lf 131952938975276) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 843877) (lf 9002839860469435924516) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 3375377) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971431) (lf 105564659515436) (lf 131403384971431) (lf 131403384971431)) (node (lf 7969930299079227113608) (lf 9150666036628746534988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 127557845188696) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570207763) (lf 3260741) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 136353133035596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898653896) (lf 9003056017858387312648) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298226494919463764140) (lf 8560262142076933308496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15100797085) (lf 3187075) (lf 15100797085) (lf 15100797085)) (node (lf 1564843) (lf 9150404802561591132190) (lf 1564843) (lf 1564843)) (node (lf 136904298930377) (lf 8707836058382994440206) (lf 136904298930377) (lf 136904298930377)) (lf 112434676557187077582258228))) (node (node (node (lf 1122313) (lf 1711436585663037500) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 9372080975723843518480) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 7822284277342989189172) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 114360350015526) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3440927) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 8707502788712033533960) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 7305793459875714990136) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 101164465455116) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 134154915053656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 55528357437477) (lf 85771570872336) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559197) (lf 8855211866882985787432) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 8707691946493453205524) (lf 1827019) (lf 1827019)) (lf 139104664461493)))) (node (node (node (node (lf 1089541) (lf 136905775538359) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102788) (lf 7084252365015470014480) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575607) (lf 131952670539816) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 9002839852772854530070) (lf 14832803997) (lf 14832803997))) (node (node (lf 900812293645844612) (lf 1148553160883421374) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964941) (lf 98966650126366) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 136351656640566) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 118759604551736) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 3457327) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 1490998) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 134149546344456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662957) (lf 108864805060676) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 819742003734659206) (lf 3228003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524279119913) (lf 9371765730346996776988) (lf 66524279119913) (lf 66524279119913)) (node (lf 8117540287063797563540) (lf 7969669057857863204878) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1085498367919587536))) (node (node (node (lf 10000375941) (lf 66528440295513) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 9297933711458680799248) (lf 127005875364007) (lf 127005875364007)) (node (lf 175926223028280) (lf 9297978762848117375020) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297))) (node (node (lf 24740152582155) (lf 3547567) (lf 24740152582155) (lf 24740152582155)) (node (lf 8707709974640019669132) (lf 109962437656616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 138551351017536) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 129755660517446) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3522875) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 112163608428616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 7674737322161552801800) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823917) (lf 135253084520516) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990895282651824268) (lf 3457393) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1116998273120780456) (lf 8855392004271011168284) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510288981) (lf 1163278) (lf 6510288981) (lf 6510288981)) (lf 2007157))) (node (node (node (lf 4765048839) (lf 136905641238745) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 116557896908816) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 8855446056262632734764) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3522833) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 116559775957036) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 138552693194836) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915945) (lf 135254426697816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1835104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898621072) (lf 9003074032256896827400) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 69826572574823) (lf 9076843033735778336848) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12953297041) (lf 3416479) (lf 12953297041) (lf 12953297041)) (node (lf 4362575925) (lf 7822338308443889827870) (lf 4362575925) (lf 4362575925)) (node (lf 136354476007624) (lf 130851414065166) (lf 136354476007624) (lf 136354476007624)) (lf 136905641320661))) (node (node (node (lf 9740061023700435124228) (lf 139104597410012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8560118005452542083208) (lf 95667980976156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126457260597382) (lf 7822320306140008218676) (lf 126457260597382) (lf 126457260597382)) (node (lf 6778560549) (lf 130853024677926) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3195173) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308920467) (lf 138550143057966) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 7674521149379438624776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 107764488110136) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117108525670533) (lf 3490135) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 139654620758136) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 118756651761676) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144046262788374702) (lf 130857453863016) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10773132750418941878276) (lf 95667175669776) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091061) (lf 9150395800859894513704) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 118757188632596) (lf 6510321749) (lf 6510321749)) (lf 9298276040563618513076))))) (node (node (node (node (node (lf 90117) (lf 2023543) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 112159850332176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 8855301938875533361192) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 7969732112650693017622) (lf 8389369941) (lf 8389369941))) (node (node (lf 9740205152083120300036) (lf 2089087) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3020251147) (lf 112160655638556) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 8560181054193896308774) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3211559) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864371) (lf 112162266251316) (lf 64325255864371) (lf 64325255864371)) (node (lf 112713566560397) (lf 91268592222216) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 8707800052675719594040) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248530) (lf 3539291) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 9297870667660967264284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470319253) (lf 101164465455116) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129856946257) (lf 135255768875116) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1409392645) (lf 140204310323383) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 9371648630159615164432) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819292319) (lf 8855446054063609479208) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 108861718052886) (lf 1826911) (lf 1826911))) (node (node (lf 2885804043) (lf 3227907) (lf 2885804043) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 1294366) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 135252279214136) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206245908618) (lf 3424565) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322573461) (lf 138550679928886) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 8560117987306438590472) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792429613) (lf 9076734940747651481668) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (node (lf 136901614297269) (lf 9150449837458353291292) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986683987) (lf 90169483231246) (lf 7986683987) (lf 7986683987)) (lf 132506990739664))) (node (node (node (lf 13221798021) (lf 66528305946681) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583082487942) (lf 9297969740255699828752) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042086981) (lf 7822284272944942678060) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 127554355527716) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3293449) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 131952670539816) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502109321) (lf 131954818023496) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642341) (lf 118761215164496) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114908697043081) (lf 3473729) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 8560226073697495678984) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590573) (lf 8560262136579375169606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546511) (lf 3228021) (lf 10671546511) (lf 10671546511)) (node (lf 516139) (lf 9298275991627431346204) (lf 516139) (lf 516139)) (node (lf 8120901705) (lf 9076689875064563744782) (lf 8120901705) (lf 8120901705)) (lf 68727597867093))) (node (node (node (lf 10134610055) (lf 1121531563521933496) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 9150539902853831098384) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284611965060) (lf 109962840309806) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 8707836070477622345764) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3391773) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 139649520484396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1679437) (lf 139654620758136) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 130857722298476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004465171) (lf 3342667) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309182611) (lf 78074720927756) (lf 16309182611) (lf 16309182611)) (node (lf 13503584176538450182190) (lf 130855843250256) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 123155906789520) (lf 3359103) (lf 123155906789520) (lf 123155906789520)) (node (lf 4094074909) (lf 136350046027806) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 8707601874500905631764) (lf 778315) (lf 778315)) (lf 139104933028069)))) (node (node (node (node (lf 1106053) (lf 8121147447) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 131951059927056) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523358271) (lf 8855337967672552390696) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 101165136543766) (lf 8389369885) (lf 8389369885))) (node (node (lf 92918464454789) (lf 14093884494345342271550) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234443) (lf 131951865233436) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 8707836071577133973542) (lf 16443547845) (lf 16443547845))) (node (node (lf 81604190059559036492267526) (lf 3244331) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 107761266884616) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 127555697705016) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3440993) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 9371702679952213475356) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771141) (lf 114358605185036) (lf 134704738771141) (lf 134704738771141)) (lf 1657386792662171728))) (node (node (node (lf 4630683653) (lf 1117028513516142774) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 7084306408210998558736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325151) (lf 7379508371979579588652) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 9076734915458884042774) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3326211) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 138549069316126) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 9298059838636526469184) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 118760409858116) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3473719) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 1572928) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 7674728314962298044424) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873101) (lf 9002983993249698086980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1279072875734867980) (lf 3342697) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 106115288703145) (lf 8265060165114212745244) (lf 106115288703145) (lf 106115288703145)) (node (lf 7986683927) (lf 107761669537806) (lf 7986683927) (lf 7986683927)) (lf 16577896691))) (node (node (node (lf 1543577607) (lf 13872496542763149099064) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 9297978747454954586128) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953868503918762827780) (lf 8855337969871575646252) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101305049) (lf 7231952429390097743908) (lf 15101305049) (lf 15101305049))) (node (node (lf 42334217805837) (lf 3162383) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 95669054717996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 136353133035596) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 134154378182736) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 116561923440716) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085524113) (lf 8560262102494514708488) (lf 123709085524113) (lf 123709085524113)) (node (lf 9298240007368016167084) (lf 130855172161606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 999903581552427150) (lf 3424633) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548467) (lf 9297915704756752678942) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 8707800029585975410702) (lf 123709622493385) (lf 123709622493385)) (lf 68727329300533))) (node (node (node (lf 13355901063) (lf 1121530463204868280) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 9298239956233342550032) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7379517383576880857140) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 101166210285606) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3522845) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 109962840309806) (lf 3691421747) (lf 3691421747)) (node (lf 42336231399437) (lf 76974940848136) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 1949806) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981059645553156114) (lf 3211601) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 6789140486433576091660) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 127557845188696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 1212436) (lf 1810643) (lf 1810643)) (lf 136905641205941)))) (node (node (node (node (lf 1204359) (lf 69826975162423) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 5829873768000938803216) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 8855355982071061905448) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 135249997512726) (lf 15101304989) (lf 15101304989))) (node (node (lf 756683911430455428) (lf 140204243271870) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053937981860438154) (lf 92369580261406) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933703852101) (lf 9298059833138968330294) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 107764488110136) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3506477) (lf 87420906365063) (lf 87420906365063)) (node (lf 93089501971846011145191444) (lf 105565330604086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 127552476479496) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 7674737355146901635140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691241495) (lf 3539297) (lf 3691241495) (lf 3691241495)) (node (lf 66524279136297) (lf 9297933718055750565916) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330671253) (lf 82472901722126) (lf 121510330671253) (lf 121510330671253)) (lf 132507192107217))) (node (node (node (lf 10000343173) (lf 66528440393833) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 9297915697060171284496) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 127553416003606) (lf 15101321375) (lf 15101321375))) (node (node (lf 909820592747806859) (lf 3449251) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1062952877763674276) (lf 98967321215016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614601) (lf 9150503900445091135552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 114362497499206) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250851340) (lf 3391803) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859460773) (lf 136352327729216) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192721) (lf 9002893888271801679880) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900154029) (lf 127556503011396) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12684861581) (lf 3285391) (lf 12684861581) (lf 12684861581)) (node (lf 864792845495992488) (lf 116558702215196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12618104422856315781142) (lf 127552879132686) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 16577880243))) (node (node (node (lf 2617368583) (lf 136905775456473) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999399) (lf 109960827043856) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 136350985551916) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 101166076067876) (lf 942181) (lf 942181))) (node (node (lf 86321394720907) (lf 3408145) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 109962706092076) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 9298239989218691383372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 129756868477016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229187940496) (lf 9076842994153359736840) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298240007367613317292) (lf 8707836094666878156880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12953313425) (lf 3219847) (lf 12953313425) (lf 12953313425)) (node (lf 1466539) (lf 9297978755151535980574) (lf 1466539) (lf 1466539)) (node (lf 123159866671304) (lf 9076770939857856561166) (lf 123159866671304) (lf 123159866671304)) (lf 112434528969722038816768052))) (node (node (node (lf 22541129293831) (lf 1711436585662906428) (lf 22541129293831) (lf 22541129293831)) (node (lf 828755251310133384) (lf 86871887822876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15436677319) (lf 8265006135112823734324) (lf 15436677319) (lf 15436677319)) (node (lf 7315693637) (lf 118758396592166) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3473695) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 123156980039726) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 6789068426640514777096) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 7674728341350577111096) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 138554572243056) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 107761535320076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 135254426697816) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 29140078338053) (lf 86871082516496) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 7379508369780556333096) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 9002839851673342902292) (lf 1728715) (lf 1728715)) (lf 139104664330421)))) (node (node (node (node (lf 872488965) (lf 140204444672231) (lf 872488965) (lf 872488965)) (node (lf 1026919682362613892) (lf 7822122127965194256400) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953575599) (lf 138549740404776) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 7674728322658879438870) (lf 16980353229) (lf 16980353229))) (node (node (lf 900812294115631238) (lf 3162371) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 8855392018564662329398) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 127555697705016) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 3506479) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 116560447045686) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 135249057988616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 7969930296323065118788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86871553228934) (lf 3260771) (lf 86871553228934) (lf 86871553228934)) (node (lf 66524816023593) (lf 7379562406379015110684) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834406036) (lf 8707538820807587446798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507124990184))) (node (node (node (lf 11074117765) (lf 66528440295481) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223011896) (lf 9371765739143089799212) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 91270471270436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888523) (lf 3383707) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763625100) (lf 112161460944936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311039013061) (lf 8855392024062220468288) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 130855172161606) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956877) (lf 3350935) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 1638472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901350691461164236816) (lf 7969885227341442498568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104396091597) (lf 7969930297422576746566) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764072) (lf 9298113862040845713436) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 5973385289) (lf 101164599672846) (lf 5973385289) (lf 5973385289)) (lf 68727597867123))) (node (node (node (lf 9597689991) (lf 136905641238713) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 131951059927056) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 9372080991117006307372) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7969885242734605287460) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 3195157) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 123156845821996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486246156249423882) (lf 139652204838996) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 128108608430249) (lf 1769560) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161207443) (lf 3227975) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1966192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 127557308317776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15100780689) (lf 3441021) (lf 15100780689) (lf 15100780689)) (node (lf 4362575917) (lf 8855355976573503766558) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 135249460641806) (lf 778333) (lf 778333)) (lf 136905641320629))) (node (node (node (lf 9740205138888510980100) (lf 139104597409980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279962468488) (lf 98966515908636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15436669062) (lf 8855337974269622157364) (lf 15436669062) (lf 15436669062)) (node (lf 107598678076773038304034852) (lf 1359910) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7527046286980775231620) (lf 3260709) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089971177462849682) (lf 139649654702126) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 100344827939109294114897932) (lf 8559964864919107715080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 7674737348549831868472) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117110136348821) (lf 3211609) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 139654889193596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771155) (lf 127552744914956) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788341934) (lf 134155988795496) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10773348923201055662084) (lf 98965710602256) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12684992669) (lf 9297969753449839362088) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 127553281785876) (lf 6510321741) (lf 6510321741)) (lf 9298276040563618382004))))) (node (node (node (node (node (lf 155653) (lf 69827109511283) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1179664) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 9298023796645367906344) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 9076536757075279380502) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454791) (lf 1720444884563640414) (lf 92918464454791) (lf 92918464454791)) (node (lf 7181017131) (lf 1277980) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 8855355988668131672116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 108862791794726) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3227943) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 1474612) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871693) (lf 8707610875103090622472) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 9076734934150581715000) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087049461892) (lf 3318163) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 7379454319987958022172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510599237829) (lf 7969876222341210996748) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913489) (lf 135255903092846) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483134469) (lf 1144050661371822310) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012546469894) (lf 86871082516496) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325175) (lf 9298275998224501112872) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 7969930271034297679894) (lf 794719) (lf 794719))) (node (node (lf 5033287691) (lf 3260675) (lf 5033287691) (lf 5033287691)) (node (lf 11068532865973856010252) (lf 116558836432926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1507384) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908614) (lf 3359031) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447589) (lf 139650191573046) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 9076626821371245559816) (lf 62127843418185) (lf 62127843418185)) (node (lf 68726792233005) (lf 114362363281476) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1279055281468375052) (lf 3178857) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 106115288719529) (lf 9298023790048298139676) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973368855) (lf 91268994875406) (lf 5973368855) (lf 5973368855)) (lf 1990771))) (node (node (node (lf 7231862348606289805445) (lf 13872496543863466164312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999046) (lf 9371756716550672252944) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 46734412128261) (lf 8265006130714777223212) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323098192) (lf 129753378816036) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 24740957888517) (lf 3326217) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 136350717116456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 139651399532616) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 127557308317776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 3506497) (lf 14026940557) (lf 14026940557)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 9002947931467330224136) (lf 123709085556881) (lf 123709085556881)) (node (lf 130307497500845) (lf 118760544075846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14966579351) (lf 3277173) (lf 14966579351) (lf 14966579351)) (node (lf 417835) (lf 9372080982320913285148) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 108861181181966) (lf 53332287332425) (lf 53332287332425)) (lf 68727597867061))) (node (node (node (lf 11208351879) (lf 1121531563521802424) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 9298113855443775946768) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026932878649892996) (lf 131953073193006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 133056612319460) (lf 9076770951952484466724) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 95118293082253) (lf 3440925) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 98967723868206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388921925) (lf 139654889193596) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899561) (lf 134156257230956) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004465157) (lf 3391821) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (node (lf 133055135768722) (lf 81373255860236) (lf 133055135768722) (lf 133055135768722)) (node (lf 140203907735787) (lf 134154378182736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 123158188507292) (lf 3383707) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107765) (lf 139648580960286) (lf 8389107765) (lf 8389107765)) (node (lf 680011) (lf 108861583835156) (lf 680011) (lf 680011)) (lf 139104933028053)))) (node (node (node (node (lf 1138821) (lf 8523800691) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 136349106503696) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9298059825442386935848) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 108861718052886) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499205) (lf 140204310388959) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 136349911810076) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7527136373262611120182) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 118758396592166) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 3375405) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 136351522422836) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 108860778528776) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 129754720993336) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650327059) (lf 3473761) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136309) (lf 7084324429206577840156) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 8707836057283482812428) (lf 119311307415701) (lf 119311307415701)) (lf 1657386792662138960))) (node (node (node (lf 4630814725) (lf 1144050661371723958) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 92368640737296) (lf 100617059377319) (lf 100617059377319)) (node (lf 9371810785588483047582) (lf 7527082324569524437036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778271) (lf 114359276273686) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 139648580960286) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 127556503011396) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3178809) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 7969876220142187741192) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 118760409858116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10478164998020038557708) (lf 3244397) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 136902151184565) (lf 9150503880653881835548) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986634823) (lf 108861181181966) (lf 7986634823) (lf 7986634823)) (lf 16443662547))) (node (node (node (lf 2617319431) (lf 136905775554793) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 9371765723749927010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953940561512800755716) (lf 8265060173910305767468) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101272273) (lf 7305739405685070168100) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017446539126980612) (lf 3211535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594819598) (lf 98967589650476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906121) (lf 8855392030659290234956) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 135253889826896) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258007) (lf 123158993305676) (lf 65424633258007) (lf 65424633258007)) (node (lf 132505178546321) (lf 8707836055084459556872) (lf 132505178546321) (lf 132505178546321)) (node (lf 8855504637150434525356) (lf 134153707094086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671595665) (lf 3449251) (lf 10671595665) (lf 10671595665)) (node (lf 1548459) (lf 6715398556030482104350) (lf 1548459) (lf 1548459)) (node (lf 136904298930389) (lf 114358739402766) (lf 136904298930389) (lf 136904298930389)) (lf 68727329169461))) (node (node (node (lf 13356032135) (lf 2072701) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 9298275985030361579536) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912811079) (lf 7379562419573154644020) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3359007) (lf 112710479093893) (lf 112710479093893)) (node (lf 11289920813158069854226) (lf 112161863598126) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 59928551710733) (lf 5534662808028219293704) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 1998964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182981059645083369476) (lf 3244369) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 138553498501216) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 8707601870102859120652) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 129756868477016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29140078370853) (lf 3506559) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 7084324435803647606824) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 7231952420594004721684) (lf 1810635) (lf 1810635)) (lf 136905641074869)))) (node (node (node (node (lf 1204363) (lf 8523800631) (lf 1204363) (lf 1204363)) (node (lf 810742502202318980) (lf 6346382602065745772560) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341871) (lf 116559507521576) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1228822) (lf 14832804045) (lf 14832804045))) (node (node (lf 900799099506311300) (lf 140204243140798) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9371864823832450269238) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 108863999754296) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 3522861) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025198314593337380) (lf 109963377180726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 129751499767816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 7969885260326791331908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488019) (lf 3162467) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 7084369465202851627036) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 7231799294908138962958) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074449))) (node (node (node (lf 11074084997) (lf 66528440393817) (lf 11074084997) (lf 11074084997)) (node (lf 127005875314855) (lf 9371702673355143708688) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 7084369473998944649260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114587295) (lf 130851950936086) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 100066832859176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 131954281152576) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 118760544075846) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250851336) (lf 3473723) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 9076680864566774104072) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 129755526299716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14832345229) (lf 3375473) (lf 14832345229) (lf 14832345229)) (node (lf 1116998273120780468) (lf 131951865233436) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12618104422856315682838) (lf 130851414065166) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 16309182643))) (node (node (node (lf 4764852231) (lf 136905775456441) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 112159850332176) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 139649520484396) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 7969876235535350530084) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3457297) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 112161729380396) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 131955623329876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 130856380121176) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3342661) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 139651667968076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080978823225868432) (lf 127552476479496) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1957999) (lf 9076770976141740277840) (lf 1957999) (lf 1957999))) (node (node (lf 15100797073) (lf 3375485) (lf 15100797073) (lf 15100797073)) (node (lf 104466222563498) (lf 105563719991326) (lf 104466222563498) (lf 104466222563498)) (node (lf 136354476007636) (lf 118756785979406) (lf 136354476007636) (lf 136354476007636)) (lf 112434676557187076642734132))) (node (node (node (lf 40133315338245) (lf 1711436585126035516) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279962468516) (lf 92369446043676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13423403142) (lf 8855301945472603127860) (lf 13423403142) (lf 13423403142)) (node (lf 7852564549) (lf 127554489745446) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3490079) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 7969876246530466807864) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642742935) (lf 139654083887216) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 108861046964236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017710) (lf 129757942218856) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 55528894341157) (lf 92368640737296) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7822230227550390878248) (lf 12685058221) (lf 12685058221)) (node (lf 122060556353738) (lf 7969876226739257507860) (lf 122060556353738) (lf 122060556353738)) (lf 134705544077493)))) (node (node (node (node (lf 1409359877) (lf 140204444672183) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049348) (lf 8855139796094808195088) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575583) (lf 8855392010868080934952) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 8560172038198548529174) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812294115631236) (lf 3187075) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068316684945203691532) (lf 105563719991326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 129754720993336) (lf 7449927751) (lf 7449927751))) (node (node (lf 6420178585566483398790) (lf 3277107) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025331) (lf 123157516910646) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 1114120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 8560226106682844512324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100066162565266) (lf 3309923) (lf 100066162565266) (lf 100066162565266)) (node (lf 11511308765289750364200) (lf 105563585773596) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9002984002601856041108) (lf 9076473702282449567758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587536))) (node (node (node (lf 13221601413) (lf 66528440164409) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 7084360451406527102992) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 7379562415175108132908) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 101166076067876) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559941) (lf 3178761) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 1376296) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9298113881832055013440) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 134153707094086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956873) (lf 3375425) (lf 9731956873) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 116561655005256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 8560181037701221892104) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091565) (lf 8560226107782356140102) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1288063580368977934) (lf 3539313) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516157) (lf 9371900838335818137628) (lf 516157) (lf 516157)) (node (lf 8120901717) (lf 7674737325460087685134) (lf 8120901717) (lf 8120901717)) (lf 66528306159669))) (node (node (node (lf 10134560903) (lf 136905641107641) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 136349106503696) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 6715425586424339398702) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9076689887159191650340) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 3277077) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780147877691534) (lf 131952938975276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 136355548954736) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803301) (lf 129757942218856) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161436819) (lf 3195211) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 2031736) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 130851011411976) (lf 696403) (lf 696403)) (node (lf 69826438324271) (lf 8781713142954398154832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 15101075613) (lf 3473789) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 9150503881753393463326) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 82473304375316) (lf 761939) (lf 761939)) (lf 139104664576213))) (node (node (node (lf 79791760605864921497911300) (lf 139104597278908) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 100066027552796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 3309861) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 8707538817509052563464) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 9076689898154307928120) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 3359067) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 6346391615862070296604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 130851279847436) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144045712696983726) (lf 135255500439656) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10773348927599102173188) (lf 100065222246416) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16980091053) (lf 7379517376979811090472) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 134150351650836) (lf 8389402717) (lf 8389402717)) (lf 9150688575524852891828))))) (node (node (node (node (node (lf 155655) (lf 8523817079) (lf 155655) (lf 155655)) (node (lf 99517145063557) (lf 116557896908816) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 7527172394363048755240) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 91269531746326) (lf 8389369933) (lf 8389369933))) (node (node (lf 110510650499207) (lf 1720444884563509310) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736874783114616842) (lf 116558702215196) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933703852103) (lf 8855392017465150701620) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 8707800042780114944038) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750411) (lf 3309863) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 116560312827956) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510062301381) (lf 91268592222216) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 114361557975096) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 3375457) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 92369446043676) (lf 1515577) (lf 1515577)) (node (lf 134705007239381) (lf 108861046964236) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722695761) (lf 135256305746036) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630618117) (lf 9372063017957968363702) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794660253702) (lf 9297870661063897497616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 8560226081394077073430) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3293443) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118569510) (lf 108864805060676) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 783713206178758790) (lf 3408183) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 101164197019656) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016382146554406048989228) (lf 8560262135479863541828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1279072873654419468) (lf 3211625) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 136902151184567) (lf 8855337961075482624028) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986683975) (lf 91268994875406) (lf 7986683975) (lf 7986683975)) (lf 7986913395))) (node (node (node (lf 1105927) (lf 13872496543863466033208) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 100065222246416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 55531042021381) (lf 8855301941074556616748) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321433) (lf 130852890460196) (lf 15101321433) (lf 15101321433))) (node (node (lf 42333143932933) (lf 3178765) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328850567594852390) (lf 138549740404776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668971721) (lf 8855392028460266979400) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 129756331606096) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940553) (lf 3522881) (lf 14026940553) (lf 14026940553)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579089) (lf 9076734907762302648328) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104127393965) (lf 127556637229126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12819095695) (lf 3309941) (lf 12819095695) (lf 12819095695)) (node (lf 1414164371881738282) (lf 6346436652957855711262) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 66526963769429) (lf 7969930266636251168782) (lf 66526963769429) (lf 66526963769429)) (lf 66528306044981))) (node (node (node (lf 13355835527) (lf 9187586568371679461560) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 9371900831738748370960) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276696404100) (lf 136351119769646) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 118758262374436) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3473693) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162635) (lf 9372081013107238862932) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 1933420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 3539277) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 138552693194836) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 135253889826896) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 123158188507280) (lf 3408255) (lf 123158188507280) (lf 123158188507280)) (node (lf 4094009373) (lf 9298113863140357341214) (lf 4094009373) (lf 4094009373)) (node (lf 1558297154291384394) (lf 118757188632596) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 139104933028021)))) (node (node (node (node (lf 1204357) (lf 69826975260727) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 138548129792016) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9371846801737359360040) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 118757322850326) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111941) (lf 140204310388927) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745452171) (lf 138548935098396) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 127554489745446) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3391789) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 114358336749576) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 134152767569976) (lf 1941613) (lf 1941613))) (node (node (lf 2080563219) (lf 3490145) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558569) (lf 94568469331996) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 118756651761676) (lf 134704738771093) (lf 134704738771093)) (lf 1657386792527921232))) (node (node (node (lf 78582687194285503361908741) (lf 1144050111280365750) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 96218610196615) (lf 7822176171160722800656) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 8707836062781040951318) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624270987) (lf 3375365) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 94569274638376) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 8265060184905422045248) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 129755526299716) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3211577) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 123158187999296) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 8560172030501967134728) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639757) (lf 8707908145663846449220) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537312397) (lf 3162479) (lf 10537312397) (lf 10537312397)) (node (lf 136901614280873) (lf 9298077833243826683932) (lf 136901614280873) (lf 136901614280873)) (node (lf 7986634775) (lf 114358739402766) (lf 7986634775) (lf 7986634775)) (lf 16443662515))) (node (node (node (lf 4764803079) (lf 136905775554777) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 7822284257551779889168) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940565910847266820) (lf 8855355984270085161004) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1013431976714764496) (lf 7969822192339821985828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 81000834017453136398098442) (lf 3244303) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 9371900864724097204300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1704016) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3227973) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 131955086458956) (lf 65424633159703) (lf 65424633159703)) (node (lf 132506252353681) (lf 118756383326216) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007368015970476) (lf 135253218738246) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12953313437) (lf 3506553) (lf 12953313437) (lf 12953313437)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 136903762026697) (lf 8560262105793049591822) (lf 136903762026697) (lf 136903762026697)) (lf 112434676557187077582389300))) (node (node (node (lf 7305658333200028598407) (lf 1711436585663037532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 9372062961325334003728) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468229558448218118) (lf 7527136372163099492404) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7047258149) (lf 108862791794726) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3408159) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 1425454) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 78074452492296) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 2015350) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981059645553156100) (lf 3342673) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 100617327796375) (lf 139653010145376) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610133) (lf 91268860657676) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203773485231) (lf 130856380121176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 24741763391493) (lf 3539327) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953559213) (lf 7379472340983537303592) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 7674674278363839266836) (lf 1827027) (lf 1827027)) (lf 139104664461525)))) (node (node (node (node (lf 80273610948740) (lf 140204444672243) (lf 80273610948740) (lf 80273610948740)) (node (lf 1026919682631073957) (lf 6715317483540607893520) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523341855) (lf 123156577386536) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 7305739397988488773654) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 140203706269886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 95668115193886) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 123157516910646) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 114361557975096) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 3359023) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 130851011411976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930661) (lf 8560181070686570725444) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 100615985488007) (lf 3195235) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524816023605) (lf 100066027552796) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406084) (lf 7305586271203111387150) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057856721))) (node (node (node (lf 13221568645) (lf 66528440393785) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 6641602564839673528336) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223028284) (lf 7379517379178834346028) (lf 175926223028284) (lf 175926223028284)) (node (lf 139653010940062) (lf 135249997512726) (lf 139653010940062) (lf 139653010940062))) (node (node (lf 15944059559947) (lf 3514795) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763674252) (lf 105564391079976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 136352327729216) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 127556637229126) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250834952) (lf 3506491) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 107761266884616) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057823949) (lf 134153572876356) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 103914386137229) (lf 3408241) (lf 103914386137229) (lf 103914386137229)) (node (lf 1116994424628740264) (lf 136349911810076) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1777753) (lf 135249460641806) (lf 1777753) (lf 1777753)) (lf 1108019665060905138))) (node (node (node (lf 2617434119) (lf 136905775325369) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 9150503874056812068880) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 8855392013067104190508) (lf 112713432342661) (lf 112713432342661)) (node (lf 1594336947366314084) (lf 8707745998485074772004) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112709673787531) (lf 3490065) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 1409068) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 136353669906516) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 134154915053656) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161191059) (lf 3162439) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 1736788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898653840) (lf 8781713103371979554824) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826572574827) (lf 118761215164496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15101075615) (lf 3391869) (lf 15101075615) (lf 15101075615)) (node (lf 1548349) (lf 112160789856286) (lf 1548349) (lf 1548349)) (node (lf 136354006204616) (lf 127552879132686) (lf 136354006204616) (lf 136354006204616)) (lf 139104933028083))) (node (node (node (lf 40134926016521) (lf 14020088509751603462204) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044928033423917192) (lf 94568469331996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 126457260597382) (lf 7527172400960118521908) (lf 126457260597382) (lf 126457260597382)) (node (lf 7852564517) (lf 129753513033766) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3178789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 136351119769646) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 7231799291609604079624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150634525732254580904) (lf 8560172056890246201400) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 99516339626117) (lf 3424599) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 138555109113976) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 114358605185036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 9076870068527682142312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 55528357404677) (lf 94567664025616) (lf 55528357404677) (lf 55528357404677)) (node (lf 12685058205) (lf 8855247895680004816936) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 114359142055956) (lf 1810525) (lf 1810525)) (lf 9298276040563618513108)))) (node (node (node (node (lf 2483101701) (lf 136905775440055) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 9150287701274697891856) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 9150539916047970631720) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 107762206408726) (lf 16980353181) (lf 16980353181))) (node (node (lf 1138699) (lf 3195139) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059428) (lf 109961766567966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 9150666024534118629430) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 130854232637496) (lf 7449927719) (lf 7449927719))) (node (node (lf 711647915559436422) (lf 3309875) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 7231952413996934955016) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 8707800059272789360708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100065692762246) (lf 3342691) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115288719541) (lf 7822284264148849655836) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 82472901722126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990160))) (node (node (node (lf 11074183301) (lf 66528306077785) (lf 11074183301) (lf 11074183301)) (node (lf 819750800968704134) (lf 7822230214356251344912) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 106115624304824) (lf 7527136367765052981292) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348696) (lf 108862657576996) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3211529) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 116559507521576) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 135253218738246) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3408193) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 108860778528776) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057627309) (lf 9076734941847163109446) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1288081174635470870) (lf 3391859) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 499755) (lf 9150666010240467468316) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 7969885230639977381902) (lf 6510288969) (lf 6510288969)) (lf 68727329415253))) (node (node (node (lf 11208302727) (lf 136904835801273) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 138548129792016) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840311429) (lf 9371765740242601426990) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 108862657576996) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3293461) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 136350985551916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 138554572243056) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 130857453863016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 945853788350218387) (lf 3244363) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107957911) (lf 2064508) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 134149546344456) (lf 16309199059) (lf 16309199059)) (node (lf 69826438291503) (lf 9003074071839315427408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15101075601) (lf 3506557) (lf 15101075601) (lf 15101075601)) (node (lf 8389140541) (lf 9371864810638310735902) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 90169885884436) (lf 761931) (lf 761931)) (lf 139104664576181))) (node (node (node (lf 9740205152082650513412) (lf 139104060407996) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 7674728331454972461094) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3326245) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323595) (lf 90169080578056) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 108863999754296) (lf 7449976939) (lf 7449976939))) (node (node (lf 810733704834072708) (lf 3391835) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 7084261378811794538524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 134149814779916) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 130857722298476) (lf 1974385) (lf 1974385))) (node (node (lf 10773348927599370608644) (lf 105562780467216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16980091037) (lf 9297978760649094119464) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 135249863294996) (lf 6510321693) (lf 6510321693)) (lf 9298262528114529304756))))))
set_option maxRecDepth 524288 in
private def p43134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44661c58395162535f6586839b15fd20060a9817e8ff735ec6bb87851af91d4e400865d0ff51d3e3a9865b0e9d445e29e860f0a3d445630380c3213e1c94151911393ba24464dd8910922b252448a51118d2e1b3a887c281059544361858b10a2171a3c10e45818b0217d2884c0a701e50d9e1b3836107a9441e54e8a9907122a6a882c42106f5440e0a9819aa203158c2fa49ab927626aa87fc32302fd43f60a98184a1f705ec19d50f98e021d42416c0a701ed20a64148661105943de35c8246a1eb106c81250f38c1a183c23450f193de24e61e38949127143be1aa89e91253273449450ed9016201c59250eb85660aec14580f4a1d3029c07a50e78abe1eda4e0c9d313814396053811ea1c70a2c00b50e1869208a286fc6a508dd437647d89c59366271286dc2ef07a943660208180a1af1ad43324e83809a013c7414a658ef222f2521c15b0ac928fe5328a430f8628fa532c7c50f92299247cc1fb00fa23e486ac9d3117d26963bc89a492d342e44b4495792ae434e4e888bca0df004c83750d185120b72867c57313b625ce4e68972a19b130c865c03708cd432633287b10be9431e26086f0a18b1aa437950c387222c8a860d00303fd275e20384329163275c45889890c7d42fe1ee8434a17b276c4e5c847116722cc4e550bb87be21c2437c5fd10dd42e64e88956a16f017404a50b593fa064c4f950b387ca21c2858c6a90de142be336849508991eb63d685f492030e7448089d1125942b63f9887ca157054c0c040fd8c6a10ac44b40f981f2003407e5099a13218fa854c61508a6145a853c6e90a7e1e8a852c41f102e2252830c40720c1428e3f787dd0cc942864038884a13f0fa43928874a13b0f7c2fe86252137190484cc437212f263c4c88944a12b107c31888950d620fcc308909390fe1c040c444fb8c62423227bc4f70bbe13ea848c6170fca2202847c6070e363eba846c41f112d422e2d9908992ee23c2843c63f0ade06a2842c61b10fd062643e887f0f561a1433241838306003c0c4409d806a1a34196826b0435026e04e800b013522860808aa2913f0024450889ea1071c1c270507980d641e2840c817112a17bc3db507f8c8241f6444907b9f36261a83cc6b708f541de2148898a0eb1a0423050738d06098c37a507186d2099c1225059884a224a46fc58f0ba922a647e81690b2322a446f407380e6012c70a457f8afe16442fa4073809a013c82c8e6f20b2013c02480731b594136357824480e7011c0948073209a41740cc506f802a047a836c1e70c26078282cd059009a01246d28129008e070c08f8015033541ae17b83d4a0d3185428d50678fda219a832c2ef06f9418e0208184a0c30f7c21b505fa09e24ba82ec22d1579416e0a9819ea0b31aec023847aa0af0a2415848db93a6236a82ac8a9138d414e347804308c941464c28952a09f274c47c504d8386048a825c3891565412625890478d5a11da822c56d1679410e0aa83d491ff00fc19a81848333070c0cc48ad915a23fa803c0af023d23b680388eca0831acc35d82dea07f0c8434687af0ffd40f61e682e2a05740ac476503b8eaa0b8a45dc8bb11d940e6344874c8333047c00a8198a06f1c043b95035848e1ad435c8898a0671aec23b50318d720912817c153033140b654e81d114fd40ae4f28986a05305e40b98016a04f198c3fc502585120b8a811c6150b3140860eb81dd14e5407e8048640a03b1aec23d501b8d76091a80cc60f0a7a145a80bc2890e7a0ada46ec9b311b926b64e489aca02b1eac3fb50138c1e145a808c3f910fd403e4e9894ca01b1aec122500b91c62622487c9d9121d22ee45d89870c8140267d68988a00f27944ea4979932225e24bbc8b312ed40161f9843ea007254c4c288fca0030fbc7ee4fff8dde13627fec923139a23927fdc2891f953fe64a689d3134d3fde3e283e510e53fd636381ed1c853fce380874a937326e43c54ff1924627344ed4fef8d621dca7f6c28905bd3fae35586f0904f0a243a2820505651bee32c88268df31be432c86fa9fd3198433187729fcf196432d87729fcb23a44ef49e3816a1c3c7ee49b993c627944da48b5916a26e27dfc3e71f7d3f8e7cd89d49fa30f8c7e84fe1870a3f7e1e982e69fb73f6c21a4fdd85120ada7edcf9111113f6626f85f49faf0ff43a388809fab003408f4fd380c6047a7e8c60b0f8a21ca7dac4051f693f3e45a88d502653f3649f88e393b2238a46bcfb7086522de45b88d69f9708041fa82b0924327644904fc98b7a15742bb4fc781de083415c4fc586323eea4dbc9b70f1d3f0e0b087b90b353f0638e82a29f7f182c38e88749f7b0bbc7ddc28907ea0f527dcc60b03513ede7d6893e9f6b0bac1aa4fb38c1621ca3bdc68b08cd1de64e88900824b1de432f877a8247048c0088124932b27bc4a3c433117322e44a3489d913a265432b4919937624627d8c2cb136a245e4f289169f5f1e2c43a89b7936e3eb64ec89d69f57016c08f4fa988123e9e21b8fa583823e8e49e8fa193ca23b27cfc1c11f3b27b447ac99111e93e6e4f289e29f3302d415b4f9787960df27cac3f505653e4e21b8f9193c6279449e4f8f87ba10dc05f8945035623a645b88e89f1b04cc21dc8e313b2234a21cc43b077a10e27c5c5ff07ba06a27c4c629081206fa322c4dd0a29190e32285db0c85) (q (ReplayFast.packedGroup 6 0x38128fac42306fd46562b187b302bd16262c491949cbb1f5c33242ab85561c1472e51f3883210fa8f8c63f126a26228f7c6b9048547b617b90e6a3d70a4433251e992d211ba8f3c59508d1479632f87489ff31c2472ec0a90525380672e8e008d933fe436451e38b822dc24dfc6b1137d47860dd91df8c7207928eecfe72189476e354867d0f221bca8ecc67d0de5475e33e9176a3ab19fc355884d0de5474e21283d4a3a3068c8e7c63903c547367f4882ea373017404951ad8c2221e28c0c05d22052526359847a8b9317244a4513b8c1e14524f2c17502bd009e01389e4a23f19d4227511587920e12451c8a3021943fe01b868108c9399635588550ded38162d88e649c07380c2d38e04a18f09a402f8096a1631aac426918093530bd40af48cf935238f2451c8cf114542be2cc90a18be6145a72ec5a90b56397284ac96d129d421e2ca877aa05b018423a502180c2411a807c63503953f8626f80b29f8310847f04fb5914e241a366c6cd0cda00ac4d3900f089d3e5e7d081be8d2f1a5c23746cd8cda1b32584cf97087d279627890ae93b321ac3d5886893a7075458449d18d0e11924e6c6e510a621644e4c7b70cc9034e0698016937f3fa441249bb9fce42c24d9cfad1f7d26a672182531c71268e35a82428013237400449a18bfe421a4cfc6b1235920ee24889a88d331a6441d4901809a24024cec3e922290666031819893370fa47e0499980d246e2328c0570ca12646217911e931f055487f4985a12a13ea4c1c62b2141260634090c692ff4084816497d87123ed24a4c499227523ae4a488ea91b3252446c4937932224da49dc991131d22ae49d88aa919324ec46448c59276231248ec9851239229e4c288a691ab26ec46a46a7939a1a9a491c9cd12451ea64ec87a8926b276449a48af93b222ba4b2c9d912c925764f2895c924b279449248a593662292499c9c912650a1e4e4828692db27244b6491f93a6247a44dc9d111351ea64df87a88d4f268c353467b934219ea32bc99f0cad258e4ce865692c3266c32b495f9332195a2f3c9830bcd25764be85e6926f26042f3493592fe179a26dc96309b524ce4af84da923f257426d491d92c2136a1e3c937078d242e49a83c6915f24cc1e342ed923e0bb2452c91d05d90a1e4858286805f22bc0174009914a0022451c8a30011226e44d8008914f229c00448ab915600228e5c6630e9547263598472a38f01748ba514d80b2453286fc05921bd41ce35790729f670fac7d9503180d240c28c9c6b7232541c60349070a03701b480d4fd78c363f5a8e2c50b08c90aee1e983d106f90ad615a83cd0575470e01b84ad013147060308476a27700ac89d51bf82fe005407951bd8d6611da8b4c68722d13ef62108fbca373054c8dc51bb80be09948694909927624228dcc379033d46de26f851aa36b0d741ea51b3812646c60068120a35f00dc2618382a35b1eac89e876f105d44c612991309077094c41d8083134a1b3a818c37920613f567ea8092a3571ae412051a98d6e11ca2b9c573234f26244b8c9d912e14576428915ca27719b489d51a5804201fa8d1cfcd0861468635c836b225d467e3d68593948617d22c0c5930b0146761618226a3370fe41ea519980d20de487b51978b1a175a8b0c06708f545763d5868b22c1434e35c915c9197434c465501d80da40724d5c9ab118946562be85f4a32701ac23c51918dfe265e3b086571362274c4cb518f8c2a166a83fc62720fd46361348098a31719d42b887d2920309441a48901010546264e888caa30f00cc04c514b8d02452a8c2c1c30335460e09e8094a29716348a5493193ca24c41e3515f8d5a457a8c0c7ab104945fe3318776a2fb00cc04a517b8d5a12e423b45a18066024a2cec59d0bd616824adc46f021a233c4ad51798cb61dda8bbc6ab0de545d60188141012545ce1e682dca2e300c40a080948ca31944114c347045145a601e9168a2df0db40ce497b86da0ee24a6c32706360f522e4c94d0ada274c4bd85c88e4f1bfc393516d835e07828b5c94d13a622fc03f51698a261192025c04b00fd144628885030be9457e340915e935f434c4d75167902e19928b2c7af07a90dde1b8837707a941564e989970cad254e82a8952a2c7435403d51618b2a0cbc3fe50e1802a03ea041c6a321c10206380874c800302040008082a2bf12ac378515d86d609128adc021089d45663808776a2af1e443548776a2ab1e4481b515391c623ba8a8c29107a9435686a894c830f06dc0c3514f8d460d3c114514b8082452a8a6c6a5045141c63579070a29713042335131868e2104187890122614526005868b0b16119a8a3c00b002616340c04959a01e25628a2c82910561ac427d51438be214528a0c6b1105e44fe331877ca06701b4819513d8f561a2c332513b8ada113a888c68b0b1643324d4d111009e26a403f88c3930a230a1c1c05d01310e061c083cf070544e60188139105944de33f885b0ded44d644a877c920b042c48288cf9392233a899c00b033544c634c8057045144be3d58851105544b613884cd013544ae03384768683081c0be833d86820f2c19e51298c4e105c893c887224b3e740df500d80da4032619c3df07b20f6c61951238bd206862128894833b0684009819ca243207482c511f872a35f288ec03b0429446e20486292131) (ReplayFast.packedGroup 6 0x98e13186f2a74b1f5c43e5027a04e1d2a9d1c3a306754e86331875092b701544ad4073803601ca9cfc70121ad4e760a380948d9f1a5441c86cea737083415853998fca21f29cbc65f0ea14e56860844ca727113486a807ca72318a49ab538f8d5e090a9c6c409086942b630b83f921594e2e1968216a71308bc118847aa70f032c0d553858e561cdc33253838d0e1a142cb52e38bfa4b8a9c0c3ff0c3e4c5c43f87d726e94dfe202835126fb10d44948940a6f71c1c2fa537982fa1fb42ce49358c4e17fc49a5377851e0b8a9bac7350e5219929b9c7df0fe219929b8c627252241ec31f536f8cc219643fe536d89b21344356847aa6d717fc9aa529188224a429b4c5ff26aa4d9e805863ea6cb17fc9aa9363a01619029b0c64302664d7e46c8992a6bb06e48438518a6b71a2c843846726b303b40dc535783820a96815863e85430a941df82a0a6ab0f9c05f81aaa6a7156428c53519e3a350c2428f3ca69f3a4c74c849b1a114d3630c87e5262d4d2e11682e0a62f0ffc43e5083a10617d2966c61f262d17961ed93188aeb0f341e4822f25991396346821c85cb1794272857485c30b941e882e0a13f17ec958909ea69308b41c053478eda4cfa9a2c22d26870aec16f530b900e4c2a9a0c631267f10a444b443388664cf67c88886a677184443f53398d1a086299bc5fd1fed4cd61f9887ea60f019411f49dba60e276a999c75b2663105c3178888a65f1b1c770531d87324c72996c68904314af60b092bca4c31a14930874ca657181c43a525f8502497a878c80905d643c44435329845e08dc1db53278f621592992c7b324d940ee07f903aa64724c4486829e8597246c16553218d12085a98fc81d1129246e47a891aa63b07b414f83c506294c6e346868911014a4631392909397272c4c5531985020a8a98bc3ff10fd4c56303909ea6271f347f853118eda4482987c6eb04f94c360b08574a61715742de85b2a6131f9c43e40818d0a0202983c9730aed4c1611b9104914f229c4b153039042208c980c7390e5a1992965c62b25954bfe2058886a5fb0e544eb52fb87ca1f3443949cf9276273a97cc61107fa18c4212887f112a225c39892d0a51b18b420b8807251a4a6a96cc3fd25b14bc607092f0a5ef0a2421482e2a5eb0e5421952f38eb62222978c0d5002d4bbe1008272a5db0bbc19d52eb8be2146a974c68708cd4b9e401818b07014b96119837aa5c710cc970cfb710e94b7e2cd92dd8be6146a1a9c21f06a53fc61f28ff110e54b6e49488f0a5b3184495952d78d16119296ac6b504814b4e3b6842905be019417152d18d620622967c24d1ce94b3608a82dc92eb23ac4ba52cb900e221a964c2b1258f1a2410d52c58d8e1e3a961c3eb0c161c3c43a52c184020ce295fc8b50f194af63dc833aa57708841a952b980ca005a4dcc75b13714ade295908ea56b246449552b38e7a21fa958c9df127618ea957c73f01d20ada956c32f0ea526e64dc8888a39b1ac48e6490b85d608844858919058d4aae2e08642a553105c7cf8886a54f1ac44124ff19fe20c5a952c9e71f5a3fda951c33f07a60aca950c3d105654a7e30187c310e54a762f184f8a5371f0c7d9517fa28a1ac48bf52999fc621ca94bc57b0be94a5640a8886a5271044948c809110d4a3e1758930835b0f8430080cb02ce06b2946cfe3110d4a2e08b82e2a5133f9c35486f4a50f1abc120497992f227b2942c68d042d274602089d0a50700fc9345281807e085293fc18b10060dfa93ec22d05b949ee1d283a70df149e63418216a4ef01ac23a527591aa23ca939c68324e300d410c505fa4760c3482f526f8d4a089a8cdc7fd0fee0bbc8cd526d82aa0bea935d24507a947e603291f8a30b163c47f406380c64612934c15702fd01ce47e88c300e601fa933c42b0c6a225286fc52b21bd49963188894a4c71e5437a511f8ae2447a702c0651c09498633187fca4bf24c448682a2935726ac367525d8cc245fa92dc03b0431496634190c4a1bf11344acc95921bd47fe34791fea4af0f5492ac7af05f5061e01c8186a4a71a3c021920ca4a301a41b48244a49f00fc34683350435493601e8462a497210400e883aa4931a3c0218468a10702ac841524785260f52922c7090525490e331865b0ff901ce0398000a3ff010c23351c5a3fe07f225ec681097a4712843c041210d471601e91c4a41f098c90752418656086a91dc30d247548fe0359046a47b19e422652358d3e006c0959234a47719dc0fe523989ba1c3291bc2ef06fd417e82f839ca3ff47fc0b65235858601f45328226a467217c918c4c70df148be42f86f2a45b1aec12149578d3a013c00d813108de255c03d522b8282026a8d8d1b1012948a626488c7828e026a44dc6f70d521e7a066c89b118e0332913c13d013508a602b8228a44b1a3410d522385de10841bf5221806a026290fc3f51fb948760748518a437017c04c52198d0608624aac1410a3522b64aa88ad03f9485e124809aa42b00c404a5213806a0ad2908c67903f6400c227520f8d5e1a0c906c2450486086c7de8218a4171a3c10d520987a20ada903c68f043145ee030917aa40b413c0fe5203806a024a900c05b012947fe46e88faa3fb00dc26280968a3f00540c245198a3217b428f51fb8e7e1e728fcc2d923ef1ad41234e0585b2268a701ce030b52))) (q (ReplayFast.packedGroup 6 0x543e4ea89e12a1b50444a354f980b6025aa61c0f129853f3e49f84369f4f18b47d349139f9e23ca45bc133116e244a48bc925122e08841c794f8aa171bac100827485d30ba4498550988260702a83cfad10e954161788fba86b7182c1f594ff03510b1616283c506b5534e08d94d2aa0705dc9ac53079b524c1c7355501820a104ca3554ff9fca3ecaa7ec5e529f7244447354f9a5760f1416254f78a7e47eaa4cc4550a314f9e39c9498a10703f43b293e6836b06d40789082a9eb01a412154f38fee0ceaa78c17102ee005aa77c42505de1ba4a669121103a53243b290d706f953b63dc8846a9d73f3421b54e98c2a520aa73cfa3086d53962298518a9c7481c2ce50fb87ee43eaa70c7010565537e1fa83d3063e0ac2a6ec1231b71536e0bd81e8a06b466481a8065201d45e632c9178992f47e481a80690395305e64b838f182d536622a9488a9af08bc0448278a9ab0f4c1e68338a9a7046400b518b85e61eda88fd18b223d534619c833b299f00fc10c54cd85e61f6c8404bab8c0e182c5d554cb85e2005a95fd2bf128553263f58862a98f185422994510b2d53161108da4a7570fa430593ab2885530e30e81b8a983238ca2154bfa7920cfaa39c82328e552f61478016a97708bc08d82e0a9735224005803708f6135aa5bc2df295e0b8aa5ac4dd09be0a4aa59d1eb07a952c601d9218a21300ec88454af80ca0912a56c3b92957080413b54a98dd21e82a53c2f307a9529640b9300a94704140e054a1832606f2a4fc65d0cb220aaa1cd439067d52761ea949b851a1992a4cc20f0569525e8dc8384a92b46e48075493807a11a2a48c015033d523e2868556a91b016c807548b844239eaa44c4d9099e018423d423f80be08faa43c12d1b013f1614483f51f8a0ac2a42c0f103d1520e2298514a90302b4149547fa4ce4f1c07e544f8c2a513aa3ec3f5056651ee18c83d4a8f318d42158898a8ef05ec0dc54758ee21992a39c8210cc951c63929434a8df0a3491c54418b9e5102a36c40511ad51ae31681c0a8d33e84a33c409038151961fd80f1056d518e3b79238a8c30fec0788fdca8bf1db43cd499d87be4c544ce89e10786517645c8436a8b7108c1ea545992221792a2bc20125720cdaa2ac19328a718b40df54518be61452a27c1e9289b0fd40bd80f103714cae38d932aa89708c413a54498b9e05eca205447841209f2a22c28f24f9510e3059354a883114c2ce543f9f7e182c7f29354a87b1994a1b823906f950ee1048664a8730f4c15c54379032207c332543581860a8a8fac2ef23e950ce100827ca8630fd4107942f85120acaa11c7670ed619929aec61d26b926e620a89b8a1bf14c486f53df8c32508a822c4cb27bd177e24d904485cb177c17252e387be4b8a91ac0532469172624c85c8a7471fb49d1535b8d164d6a979c41525e5503630c940ca783013c9e052a98c5e4aa2960c3f52581255e2458956a42300b4908542d87ce4e1aa0dc62f28354a562089294a7f30fe49fc53f587d64fd29dfc061277d48f6016923ca4df0164937538b8d1a4e2a97dc60325f5447e015911ea167235c85953e58d124f929f0c32327c1479e34591e6a40f010c903533b87e64cea98bc61f262d49ce1379272a1ff131487f510b8086442aa15c4290ee208c47f654298bf6149c32053878c124e1aa13c609086a3f349c35425a0a645a41585423a7921a2410d942182f206e29d1c2ef02f64e8aa0fc9e1283b22e4830541b882e221a95ec3eb0c16238c7d681a9257a3ecaa0cc22d22094a563159294a82f206440f9384834318c40d054158c1e150c327541387b610c29adc4610c3a4d6aa08c62f1f423e6c0df834b110d4fae30493eaa81f189c31f540d82f61fb42cd5409a812502e33282f31f755026118876b1fd9501e31285ff0c7d50163b680fca117422c0df5403871e10e293ac1c124ea04d2004c0a100460022a00c6290c8241fc4c387551f4243d407f81c0a7ff18fc9fed07b110d49f6210927ca7f7102c4dc53f98fce21ea95cc3d30796080415940a785be0b8c05392b8a7ef0f7c94f53f58c1606aa9f9c3d107921cfc15b4d998b4e36629f8c0410b024ba29f7c74721094fb631c81e6a7d703040d553e988521db444951679036459a9f3c42b0c6a03f444a876922cd403e215900e868b0d1416253e580760abc10e53e38a02143c2fa43598d0a4e7a1abc35907820d5a870c1c70852048a0dbc01f0cde20ea0c3c039036e43840c353e182aa49529dfc4b3277d479e02091e6a0431314810444f805a19e422753df8d5e09a486385470de94f7602e905a9b6733bc6d982551b494f6e6d08da5049a33ba9ecc7010d661dca9ebc00b08ed4f4633c802d27a148be3578267245d4f56016867903f54f4e11782dca7a3113480181faa79f04ec87253cd93f6059c4f853cb8a26134a80fd01f10e94f2601d93c8a317254c8c553c98d120abc10c517790aa45da9e3c6b10eed4f160198180a2c711f48b151c58cee0c448e253c38252026a9e0c48508dd4efe0a18031012d23e633c802d11f14ef623e807aa77718bc0e053b9a12a11329dbc065024d4ed630583eb10e948b67d1843480db01b491653b38c1621d29d8c431275f24444a153ad858628ea9d5c8eb13c221d2004c00902d94ea633e86f4a2af1c048ab50d5a1aa112a9d3c7d70f6d) (q (ReplayFast.packedGroup 6 0x1f0ca7f49e3a7ea278c43a568184fe0adab3fc8e3035159f6021920a924723944918312a5b7238c7d68fb9061f0c3c7d94355832618b41aa92db037d59ee0f68e529ffb3ff418b5679801e004c04956778fd219926d0c60b07d636849fa5675856e0accaebc03b24491f5601d8039066d1f46aeb893c8ca71f5432987d0ace70f6c14f54758ede51d2ab3d65f2ace03dab38c197201d59be1ed82a2acdb02fc6c0566b80160602b34c3f92bc62202b33d0ab2c45599619d803f0671598e3c18e9eacc300cc139565f8022002c07b565d90523c42a08c41128222382b2dc62f082e06fab2cc3f90fe6185c44053bb882e4eeab2bc6150a3a17cc2cf5655806e1462b29d623006a0cda91ec47d2479594693f893cac9f3f34a09564d8cc21bca60bcc17165d592e2f781caac930a3c06d8fe0ac8f1a0c33f833cac8b1d54170564383263852b20c28f1f5558fe3aa80ff05c158f6331865f105558ee2299022ac73065c98256378d0a1d2ab1ac1772c67084c19e56318d7220aa3c4c8b50f1158be8898870ac5b3a7471e829b1ae158ae1fb947702f657cab14d2db06a1589e044827a9f3f4cc420b862f1f3d589617182df00ca4392b11c3372bde0862b10c05b21c9587e344874aac3b08c4170561b8eaa2212b0cc8151115585e17787eb0fb650f2b0ac41b2b89584e30a84530b2d584632f874aac1f14843ce560d832e065400b560bac0e01a416e434d882218bca0d834d037d582601c803b0679581e17182dd0d6a0912922c3f9261102b605692449ac75624018801101e533ae6758d63025604bc6bb56058d7e1e3aaf8c61f2be24b32b01c61b210a1cbc9685601a91a0252a81c61d07ee540aaffc5a12b1206e2afec8e326a954ae1fb81772a5557ee7c895f987b610daafbc7f321f557d63f690faabe757bc92d8336a4ff18bc20b8fa11f3649faaf8c0fd0e024b4298fc425263d57be19b868d067557b63dc886aabd707148cf55e980d6067a972c42325c9516e177945aabcf0ce41ea81eb04fe0a7aa1dc17b21f60cf4179943a8597041416594a2abcb23d41e355e386721a24a68527580e249d2af0c27504fa017c12355dfa96a0f52aeec1052551576e21f841d03c5576630d873b1101575e7cd941aabab53ec15155d38d123fcaae8c40b086d573e02d8092ab9b20741bf48419082375aae5c6e910d557267db8fb2ab8f0fb4ad255c587da10faae1c4ef2479570630a8514ab7f1b143c745b3901615742de81930b6556f647489eca9ff53fca2155bb8dd61e8a1a2c8ef11e622bc48c8344a60f08841c99306ab1f096473a4da191d6563a677ccef1b52095c6d049118ed2224a473c8e712220a82ac1c6a92b0556e639e92ccab5b202c967c55d211718b4845443b887604da0b7c3dd02dd390eaa081e89c7338e472192cf1a2538e6ad6825504b638e2adbc197032a438aaafc2892abe56d602d805f05b90c861e9832105654b4693392d101f956ce1fa8335055e06e2950d2a1087d56c668e8e7b2b5f0934724558d87ea0c64ac655ad99fe093c68155ab88d2492401e82b0ab53106c21f55a787ea0834aa5556d87ea0834ab655a5883e10faad1c5a10066004c0c055a18d5e1bca893c8030316449aacfc73d0f3556761f593eaab371d549985599900e4aa2acbc3eb1f71449620b862f224a4cc2acac4831a71555e20b9556aabf0fd4aaf559385de0deaa46c05d2919564668e805b1b7155de05a9576aa330fac3059518ab1f278443b558d85520f52a9ed53d1a39562e4ea8f9b2529562601880929b5f04a40f14d6399de358c0988dae99d733bc675812d1a1d561e36a8664ab0b431437995838d562262a26c619289956064f39294823b016c08e8092aaff1bcc86286ab11250476006811caafb15942fa557b8c5a105c94a81932249556620995589cfb1054965431f863e0f5271dce7d1a0e095c71d55798be2072aabbc8e927e955d61fa820d02ee0cda8d9c05b236555ce177881d06f955c602e819eaadf24a41ab556d80620ac2aafd55f0125555e14482dd1fda03fc3aa9557277555ae96a91ab112555a602e91b92acf003c0cf556584720b7aab1c2e305ba1ad4ab0c05f0489557e8ba939aaabb35e4688812b1b6143de13e827500be43da8fbc05f23ed556e019833caab31d6ca5195579f3a4cc2972c19725c9555640e9266a8bb51744f055538ad63be2aa8c62b25e5553e09481e6aa9b109c7dd54318e7250c2aa5c0eb056151de30c9476aa93181c2798874aa8f108414483f504020e8411682b31fda1e4413a52df8c2a4b7aaa2d0dd0fa5325e31a842b192d550e1ef8872aa831f9c98b42cb8eb60b2aa9fc73d27f154f66c0812b1b714ae639e92b8aa77481c19e55398d6220ba93ac52124e954de10082b4aa6b1fac104833caa671cfc15a55318bca0f6c4878fcea27344e413d552f8d8a212a9d7d3af0bc954b6a7593eaaa57081c19b552988521dc416f86b928f140d605a81aa992f40d464b9478aa4f1cec842552587ba4faa0b7c605035505ae3f5886a800b05bc002816aa4ff506c93f81beaa4717ac2f9851caa431bac3cd551f851210a43b693e9296e1ae47f6551d84723fb2a87c40b2a1d40ee998903b2775546e27a8ef2aa3321d47f293f4aa2f17a49755515851a0f52a89c3f5041e1fac19c54a38c5e528aa88c7550f39) (ReplayFast.packedGroup 6 0x17045e157b991c650b2bdbcf3b1ea212446a057b5884a2262951c3f525455ece3438460a9271a1ca4957b180660cfabd7c42510425c1a5c9c3dd07b60f7c5c957ad87920cda815d02b037d0a9631482a5037d5ea62048fa4a8f71704bd44325864a51ea8e9c2ef23a55eae55a8ac507222adaa1cc3f5007a0104a1c57a98b722d9273ac3d3079a0cfa129c2531cd639d412e8d0284a75ea468982531a115ea612a82511d355e9e31c81e8af4b1a0c73257a3a9960f52bd0c93b0c815e7e7db84389dab0b0c76a579d8cc219643fb545d87be5174aa1579ba7ee0f7c46b57999af20a6c72057978c8240ac0e05795a45a0702bc9c41327215e4629480c326c14aee20692baaf1f03940f3578d8372005c2f5815eaf172cb42e38b32af13170456f53578c5210249ab554f8c72553abc3c5c10b7e2d0aa79c33b0f5657bca7957859276190abc1ca0d072227f2bc0c3db07be28e2a48c011292140ee7cd8fa10512108481d5153ad16454ca2a41bd882606f2b3bc7d92ced56fe29295beaedf50b47e695f8932b102c4ca92caad8f185cb6348e781961c7c473942ca633032c38f93189c0f088470349ebaede072a3c4c78913d5020698b808125995c3e14082c6a643481c990911d0a314ece30b90a310f924961f588e31f5a4fd49d980b52e1d0d469798fe3265506f67d08925126206f415f8350aeff3f8c43a4c7383da31ca1aec3d506ba0b723e3c3f10f8d5df633e8ff29f530f7c7d447f98d1a1fe2bbdc1af26a55de61d283ab05f55dde1d4822d057649f2bbac68904395dce2d48dacaee3442c10e86890a295dbe1b983d4a4d7005417a926aaa6b0ebca9a554b8406552abb6c7871d9d57c61ff95f0aed755540cf5769ae2e5d7a898cdf71eca3a248988f5aaec30db41da437386e65d824bec40512f93f5602d8fd4a70f00349c35767801a002c08f57658436004c32e82faaec71d0c3f1887a86ab103c1c582eb06a95d860ac975f8f660beabaec2eb2eb7103c1aa5759932a4a52babcfb713ad43be0c990eea9870feca61575584aa39eaba9c3bb1d49508630c83fb01d65082ba8c3ef2dcd5d3e0dc924f05615d363aa961988225862a51c41529455d2e210969c98b3308c0f68c58ae934a14990911d22164a04b2b4315862a0f14b39574783da3922438d7451c910a5e1f08297061a0bfc4385745a50a4c8443d57438b4200cc0098184ae830fccb73573f85d63ff2b9ec3f327315cee1618e7aae730ed475240b9850602e41515737807e0ac2b9ac2f52e4d5cce1ef8874ae630a041f088aeae5f1cfca32572d899245f2b95c6590d125782b94c03b037144fe330913eae4f0ea4a0c5725802643921a9c3e106a5147e006851eadcf1064b7346378c6e17d2878c0ff21e1449e210822d082e18bca0c912706f95c8e48788af060e0a7a9f7c3fd27dd5c2e101970aa74b0ff49d257219f465a22b8fc3fd07a95a3e1d4837c9f735a3c7dc571389ba4f1a4bec38912f95a0630a851d2e26146aac3c0b52d014df637095868fd31fa49be571d85621c0434487489ffb0f8c7fe968aae37454ca8052d1a5a221fab8cd2552e2f00540098120ae2b4dec9e3571388a61562968c73125a15c4630a85f50a06167ab87c70f05694a3e206928eae1b05842cf47af8f5e1fe2b42c3eb2d095c2e07782b0ae13107cb6742cd88360fbc166570785ee0df2b82c22d0842555ab81c2eb06295c0611696ff88423fb27edc40b1fb55bf62b187b6a6ff0bac9bf56fb9a3a36040988eceadf35bac444537f87124dfab7bc2f907a95bd600a800f01e95bce7d08f9b20755bc61ec96e0ac3318acb0c552d87ba54b2b77c3e526555bb6b458fe525f55bae1f589e713de5ba696d8946adcf0e9c21f53998c2e4e627fec1671ff95b961f78804adc70bd41bf56e188165b7e1cb8434adbb1cec43c56db927a3e6c965435390120d4ab6cc29912615b5e8b396cd8c365b32b6ac6ed0f455aee13a96bb04f543c60c588030eaa3f021a9c411071a0bac317941b255243c44f480ff04fe24a41a982dcada71d5416f56d188365b3e1d8843ead9b1d04b65c7e310f1397630d908510fa1cbc3a08e5c900b10643e3c3a5087d0b2e20982ca8f5320143d489e728351ef63de87c70cad5b261e5837ead8f1f9443c53878016048298cd31929f64e1a182c30505395b161168fc09f6b01647da926ead871bbc13d56c1884208b41d296c111ea27b4a0d933110061d549a156c1874a105c31793bb037e03fc0c596bfad7e49f2584c419103a2c22b5fc3d3283146fe01c91bea5b70fac96d56bd87aa02b616980acad7700d427256b983d643dc43156b78b9e21aa877c411102a43bc94a56b582c6059445548719272278443850278d0a409ab59c7b910c55ac615896a18d125a82b57c2f507a95ab61448fdd2d570accb54c03b2d4f1a0c10d56a585ee5a8e3ec90e6ad4300d410d569f8cfe167ab4ecfa11f3649fc1e9903a859b0a244f189e711de40ea164c2cd07860b22b4dc6830569539629f94e4ad3358ec2f990a8ad2f1ee4432537d88b61a424bed37d12f95a563f487d928e95a4e35794aead233ee4729968f86223ecab46c7e910d55a2e1f1860502ce06a2989c60b02ce4c4ab44c4050869278e1f5860b11c63eb44f1503b882e40eab43c03302fd5a16ace8fe5265551562079454ad07)))) (q (q (ReplayFast.packedGroup 6 0x1a045fb9379109a2154341833d02f619f437186dd0dca39a45c498af1e123be41ef833d02c2312c5d38c232d123f34acb4c4b8902126c77f8d27188f018404c4c2398462dd440e8b1e9847200c205862b08652fde36e8b0b0dc61b745fb8b40983b189cbd092fe97ef1b747348b3110a62154371868117ee0e545f8cf090d562fc477c4c138d021a0c7338e59310a126c8bd8d0097ef1b9436e8ac297e3120424d8d2723823bfa5c4d2cd27f25b1cbb1887b2d9a21e43088b89197e32c463a8c471952300c65d844103da171472a4b899712302c5d38c7b198e312c660839502ce07b40658de1030e35aa5c4cc4f17122fdc60e8bf11826308c2e28167019611046fa81871b09313e62783951912321c642988a989f326c2028c4f18b23944725856b1772315ca138ccc989f3bd47278c8503da315c2208c4e990b321c2208c8499373c247268c9b0b8a3272726d8b11c9a316662c85bf191131660f68c590b8a315ac58c3c90796464c819837ab15f1b745b94e4d9c96120472658ad9d0a12047404e69909a19f4734988316bd62ae2ac8f56b15305842ce58a78c52190483d941a9cd339a436e8b5ab137626c69b58a5b14a34041258d26b14b38ec69b9033090234fac51c5f30bda165ac4bc60d0b2e62362f7864e9f0362347c0589387da607c21f52a1969e2b740658a8a9c8b095c7224e69b1261b94340867d0d061b8c42a9897254239a46ad809b028e050428c58a1a0a21142950c85310aa625c42686670dc61a0c33e86810dca624c9509894b13b10449fec62727f94a8638e92a1311e627456985bf15b5627e30a8596b13b1514c4352a18e3a138c04d92a1313a27dc38e80771a6e34046938d5f218300b42b5830d2181627638e8ad2b137396412b8ef8b12f19f43418855312e1c7438d92a115a943068608450b13339847b2830d1e0d625e33e8ee69cd339a412b8f0cb12b214c76d58938dca2af2b35c0132cd562461f795a4a5430fbc950588f81d20ad2801d00308a162367b6856b1e69622e2e28f2ca1bb43743295889a01618f2c43c60f2286193ac42ce5f09023962c41c3f310f542ce1ec871d2165620630981b8b0ff189c1ef840b0c82261c4c489931f363eb445c92ff10e610d440187b9070e219a41bc3df281e4ffc4c489931f5a22e4aa18837086942f685e9542b0fb0f7c38e92e12bf1608e3f39822b0f71e2cc3cc8b5131961de39d96c6b0eb0e5cc3256d7ad8e499c39796d6b0e70fcca9358718852224ac37c5ff13e161b621797a6b0d71ab423958698e5e48e2c33c39130cb606c95558638e821fbc4405861882e4b2ab6fc3d92dbd617e31285c10c7d276e97d87cd13b561761f181a8b0b701949c75859882a4ffac17d82f093a12447535857917210e2ab9c3a32ae516ce31685b2a9df0e8ca77550b875e542a0dbc25b036d51263f6944898930f74624576387fa5d8aa50c40f2941518e1489462975717f45d553a387ee4e8ab7ec2f92df9500620b940092171034485531d87c24c724e6c6d91399407e2fe901eb0ab0fdca7894cb067d614e62f984187ba610283ec62720fa18fac28c5bf168d317e2058407080a317ac27cd2d092a352ac26c339210e0cda76acdb11daa39cac25c3e910e561261f381aa971718fc4c389891f36238c44281a71715611e4719800b08b0f241bf4c4987ce3122a83c3df2a0d610e008800b01f561068d181aab07f343c1268e70b07b1634ae0583b8d1611a2bc9c1052f253f967f293149f334af49fa83d31f3142fe20490beaa130414a845839a3ce5352c1bc011001603ca815d02b0c8160d601e8464a927144ca4958338b7e2802c18c5c50a462d2a608c5fb0bf23042c17cead090a3adac16ced11a22097474c582b8fd660aaa1cd43908c560ae1078690afff5ff4bff582987ba426abffcd2d2ffe352ac13cd131a16120c68657d5afaa167ac12c5f30bda166ac11c3f911015e86bd089eca7fb4ff432058218c4e4bfac0fc3cf07920ce2c0ec6270816426ac0dd0970871606600a800f01ed605e0ab8180b02b187c44058138b9e135ac08c4d308aa1992c07d24909a56036205907eb0175824874580987a60bbca5b4c4987d6312280dd01b04f5601e00782f102ea588aa3bc3f728ed27962b089e4af870bccbe15805893a3c6ac01c73d2cb160061ee81aaaffb5ff479384851e855ffe2418d3aaffb124424e8f14aff73a6468882571c815fe61ef95d0afef47fc28c57f5807a146abf9d60910595e361fb94f129965e32bf8cd0f04a239c2bf7c67f0d060ce2bf6c68108cd32f62fe85f919795fae7d195f897230f741ed8b90afd316e459657e788165172bf2c5b916cd2ea62ff85fb0bf22ea2a1cc04328710c861fa8320afc717ec9b8542787ce509abf0d371142d5f7e1fc937311014ffe31393feafbb3904739824d1a2155f6178957ca74319749d057db8e6a1cec234557d85e655f2becc3f7299653c419d57d78c3a1452bead05306795f4e3ea80faafa3038c00b49e585e22792be7c68924e14e5e32c9396af9b06740af57cb881210dabe4c3d3079a594abe3c7f506715f162fe85ff0bf62ebabe1c7e121cd0cd69038599066a165abe0c7e129a14a5e2e08a0c8b0f161c94b57bf87ea0ceabdec33d06760fd410c551b87ea52725ddc5fd0bfe17e45dd4f03aa363c0abddc3dd07be) (q (ReplayFast.packedGroup 6 0x12f6429884d073a12f476d848109363d347b28b9b1abd08a6418885311ce1e541ce8edb090209242b586511712388c18682288ca320c442988e70f2a3b6c2b5849b0492194418682291c29194623e86ab2382340225ec521138a45ec32a439d897a3b3c4298edb10a612f41ce8c0f090e25421cec47d17f908a61a3839d125a08a43bc8650845324bc49689c10ef208a225ec47d097a2ff63558472897b12f46c0879510a62ff473d8c070f2a09bc60980251c91304e23e8c07006e1e5442688e70492304c776883120be0d1c70a8c2980ba4e72609c79504de3922603cd1d10a6304a5fec26918511e564298795180e00dc005847d17fa30a668e8c139d82123c76d4c0f981e304c7a2848b1ead304e24784a11e81303e6a78d49090e34fa604ce3b04a2092c68046558caa3d0478c84931e89301e3ca847d10a6002c5fe8c019db63b042408eb097fb1aac23b4bf789363b6a5d3cf1909363d124e2c9c51a6e353c2498d48938b2714250849b1e49271679684971ead1e5623e88530f2a27148d48ec0938b3b6c2478d1c918f231c6a784851e59231e240848f1a6d1e564298795138a195423e88c68cab1954796847f1ead195623584870ca92e26c428e66938b3b04355847d23811e5623e8795188e3b024a9c4dd0a3525468108ec08f2b214c76d847d090e4f0c76781ef08ca01c435586f5208a1e542a391fd29f20b8473d9591275a3baa473c8551d49195679284811e8107bec4a81870d0219f447381ef1e6a12047a441ef91ce62540f7818717121a04341866710aa213441898851d6212040168eff1e9a48ec4a9856b11fa1c6cc5042298fa6195411448e78d561f3c37191c08f9f1a0442987cf1e5a214c3e78d4f10a6215437181870f9e3c240f786e50d06213401084851062399c7b8905f06862fda3e7c1ef030e2e2437286810cfa1a0c371866710aa213441888e70f9e25446af8d011a4e254e016856b061a437491d4951909a215433386e30d061a043728b89030e07bc33e88e71a6e1f3e247849b1cb23cdc77c8831003e0c340fe905f11ee23ec1a18779138a1f3c32a8f192326403474082291c3d239e4738d5b09363cd2473c83111ce123c24d8ef91e323cdc72c9193003e387c82f8343068e403474048e78e3a1c6c6808d5f1a6e15ac9ea802d200507be0c386810d061b8c42a885303de626cbfd849b314907be42981ef1db5171634e889c83df1a0475881ef1712239c38e871b0b8a061c42688530902199c8bd8c1321823d32473c1870d0219f479a848112a117165d3818683df07bc2e28e69166907be2e281ef15c2061c37286810cfa1a0c42a8853056a254c473934f1d263a649df84811d29239e426868303de061c340866710a620c41ca8e491dda3ac476d82570ad612040ff8d1d11ce23ea4a9ceb11db6124c76741ff805a07fa473c9c50ca645ec7a641ef8d06239c724818717121b94340867d0d061b8c3338855109a214c41881ef1da63abc74e8e45090234544a8d17b1d7107be0f781ed0e3e0a6c5fe895112a63ac42498eda92a73b2c4a98ea897fb4d3c12b8d0b1a32254e22889530ca52546600845117fa254476b89c50ca530067498d730496050c01890c71cd92ff6240845112a227143298ebd277e35fa5cdc0612091239e340884d10a63b6c776856b1d6117160c38b891cd21a0433e86dd0d061b8c42a884d10a64b349fc96c72ec65b3443c861111ce2e6c5fe85c518020e546154c019906110438f8eae8b8b171476d4bfd97e6320438f8ee697e70e54b3d4b9b973632146174b9b9736313461685c5072a3c225cdc44117360e54c458c309737110429285511de5239e4738c291886311461f85c508823cac77a830d1ca9239e5cd8c71195a2e7c0f688e697372e6c38f8c6f195e07b429685511cc12e6e5cd844118de32bc0f685c51cc52e6e7948e570b8a31ca0c3cb891cd21b9433e86830dc621345f98bfd1956300496693f92d8e5d8c43d96cd173631b46538c3d1946059c0f680cb0e3e378c0c38d6c97fb2fcc5c486e50d0219f4371884d10a62ff460696c72ec65b346048bef181e301a5fec853109a2154371867d0d022e245f98c8517f930ae0f68e511c9615ac7274bfd97fa31f4b6397632d9a31e46158c77181f1c7c7c04bfda7f22d125f9cb891cd21b94340867d0d061b8c3338855109a31646528c0f17fa2fcc62b838f18d52ff660788550dc61a0c33e86810dca39a45c48ca518ea2ff41c48ef91e1a394c38d871d27a131d642a86e31cd232146524c0f9712213442a86e30d0619f434086e51cd231646528803103a31d463f8c0f190b0e547524c7f8dc639a46528c7b9006308a63acc2318fd316659382fd0cce200c62b8c59162a20741778b472a260ce4205862b15a60fdc443871d1502279c7d693b498b30e3c55c4c579df23c34729871b0e3a00b49ca4c4fa9d63e2a625c5b9280d308e205862b267a5fe25c4c6dd0dc62d04429884d10aa1b8c34186dd0d021b945c48f2d184616ec2df8b6301362dac0a398969847626c5614bf79e8a464c8068e31068e3a325c4c6e50dba62542408ac30dba39a45c48b31071e2c7c42688550dc61a0c5fb82ef067262c47604bf1871e2b0a5c4cba7109a215434088530dc61b747348f0919522e2466395531e1d2e9e42a86e30d02214c5f84b8990a6) (ReplayFast.packedGroup 6 0x14d44b48696a727008424b804d2725644632f83a305de198432c943cb21f481cbe78518b21b0cf4c85d2072cad64261fe93a52ec621fcc83c7310cc9424e3589092b20b20740d0590380ce11d2c80c7010d661992095c049003604aac7fc5d131fb1ba443058fba7325b1c1e583c92102224cc7cc76926e963de1ef97cab1eb17e431f4009ab2e00249fa58f38dd61e82c78c45701da145ac77cf091ee60d2474658ed9056474c41258eb807a524c234868b110163a638180ab09c15e9613697a4b1cf0e8c83258e58b1a418ac3dc5fd0c4e61ea4edc55d0c06276a025c03708c5007e00f804aa73b00cc9ce521b8d5e09a4ab04c7384ca486a631cc7318c5050e0a19214b1c7051407c58e1806e30a2c6fc6591049637620483dd0bfe636ea7581aab1b341847d194a2b1af14cc84d488d911a2092c6ac3d3079a0cda905c043240e487c90547cf8df21aac3e786f4b1a71d3c3438516afa307b415040df81ae5f42069c0df01a544ce55b8ac5072e2aca560cabf0b722b0286ad7e9165d3626344939e80fb008486a807c9b0b003c89944f5b1a613d46c484ef1b0913d627984f51e35634e7a98d8d09e23ca2c68c3950871633e20482a4b19b0e6c21c58cb8cf200b445358c987b24bd2c63c3dd118d631649e938cb18714fc2e958c18816189cae3c5fd2b8d425e2ff940f212e62d2c5fc5330c8562f608b8427204962ee1d1927ea517109c94558b987be446ac5bc6311121009e3368026b16b0f7465f58b3884a225a7bbc6c71eed62c631a908caffb1064bfe58af873e4192c56c62725e5629629998a1882a2fda802c41f20095cee6dc973b1dd5626e20d8fecb12b0394158588b8a9a52a2734c6271cd15ff61cf9236abfb1f0cc254e459d3a391468a530f87624c3aac7d5fd1311233e12e82591a01092e46797fd0496563ac44c6e910d162161f996cea5633fdc2e092b0b0ff107c449587b916221d2c1fc489094634a2c17c0e90a2d609ec1f8e60affb39ac1278e9aa1830fb486057b98c4e2212bd0c755301935a60f68d68af0b3e44bfc577faefe4cc2b90c4092bf15c26bbc9606adc3101c21b56dba8fa10fab64d87b0c8559ee0b080b5034d4c661f393189227244c0e055d787be4caaae6c11703d1571e1ef9098ab870e241ec972128a9568e1d493489cc70fb473155958326367aac8c5ff07ba2e22ab9c5fd07be2e22aa9c5b931125a2aa7cc30b1ccd4f462ab8f5689d313a48f853c3881e4efe0c992cea7731894603526387f6498a9d6c4911a554e564299266a30710a48c15379a12e10d29a7d7b913114cf61f683ad2b494c2621283a7103a5b24b7352d78c2a167a959c39f2b8d498e0728fdca4831cec96652218f923f2282fc3fd0e7a21ea7f8c3fd256525d6b4589750aed251e048905e87833fc44f083c1128d47f649f9412a3e70becb5e51b581ce51da8d2c617230f1cf499a4fe39fc64cc28c1c76d05c545ae39e942ea2b73edc9c650dd8c3a039c0dc502188164082868c3ff037143061cf91f2a143086419e500387da400a82fc54d09a5412630d9244a08b1f9c1fc833aa0570bbc21295cca0430f64b6d96e09f9b3f340d4500385de0e7c19d4fe58dd21e8a7c0c3af04020cf2795d00b0c853c3e20a907c9deb102c9ff4ed993123eb497d4ed78a52426a765c4252ae539a629486409cc70eb421f4e57a0f618ea72ac6111ca318c43274e4f9fc64fda71fc7ff10d51b263648eb49aeb3ae471f829b1ae9393620d90d09c975e144ef4e3b90aa499a6fad7fd091e129424d8f169bc712042468d2e9bc3186c43e4d73893234f26b6c629081e40aa6b5c6490be9346624e959499a33f94a164ccd87de5c224e0c4131381331e0f48cc587da304a660c1612b2d32fe205843499770fac4718fad2a924fd2658c7b902c20d6a657c70f195702d4a8c4ca98be657022b8c57108a11b2676c85b11c1d009e01384950d910d8e1b191b4994f1c0438282e2994b196432f874c825704ac03c4ca3b05e609a64ec3e90e3a17f443a4c9b8b324b5c2cd4c899d8a096474b495988fe2564ae14c878c621562642c87f259a18440f24c838c2230c246bc3eb11ae4ed2640c3a320cd31fe2948cd098fb14843d141398272562263cc1af2b4531de35a877c8d33016434c4c75807e4902639ccc50eb6330a638c6a924c531be030922098db2d1459c872515a531ae2fe987e98b31a243d14c57a0de018a5a1cb43162a0e445934c4da2d6456a623c49d2349311602d918298871ac43be4c3fa3fe14f49244c3d89de19cc9dc853a98630fcc43e4c2d84d6026a04bc05f006a098404b4c2b8a9e150c07c8d8098270eb4ad44c078a4e1c6c80f4c018d521ad413b4bfd8c2a42842cf41bd88120f641758431037a24f241bc40b0bfa20da5fbc75b20fd2706299810513812e9e2a38b9b8e7e1e7a5c4c4090c52426a4e2c3e90e3a407a4e0c6290bfa5e5a4d0c3ef13c5061e37c81870d561bd24a8c3f90c224c22497c93f128a24b64718fad127626847d948c787225a223cac41f1129194619695d6897b0fd47dd95150eed0e7602e91868453214c3ca839d045212f41348e8d22f662b225ec853073a12f42b5c8c7174e34fa25ec47d073a08a44298eb117ee40cc6834229873a3ac4429839d08fa08a48c98c008453214c3ca8edb093612f4114826f1a39))) (q (ReplayFast.packedGroup 6 0x39ead17d9e30705385e2d585a71c2d68b6746834f1c615efe17797beb4570e3c5934fdf879e3f7acb8c945127624f47cd840b0c4e17f4cb899b2b45310a47f65a27822e0b82d12c8151de9684e38d9a12b44714cc9b2554596022a040b38b3c86230c44aa281fcb3cb1edc87385eb0be6146c924514f8d0a1c0c33248ad855a0862227c44f0cf222b202bc057229d45968b2887c8087010ccf250cf8aba433aa88c70f2a216886a4185f32c75687e2d38ec0b3e700a4cf95a1d87b26072d0dc3f90ff968667a3824f1d09685e45c97f8a9fb0e54a134e3d819653f4a164c09981238f2d0ac7253427181c9704bf7882a17f45fb4e5b8c1a396ad08c6293279683e29989c4b41b16e484c5a0b87ea474ad04d29930c14b9e7d08f9b2cb64b9ca0d5a07884e5c7aa17c205285d6816903803f0b39680e1f98e5cb403186c44059ffa5aa46ac44859fd8f421c043d159fb841a532ab9ac11b0232005cb069734b3f31bac1bac27b006a09d21b7c37506de0f52451c0510142228acfbc6b505b24562cfac68f18e9270e4d689c2b3e705348e259f190320bdc1bf59ef8c2e1f94b6387350e5221f443083cb0da2439c332568d83de5a32cf6c865045221aacf5c63303c167a629e95c0b02b0ffcc0a59e78cfe19f443c4e5b8b96396a283c46508ce141c27e85790be967961969224989b008462659e3801e002c0cf59e187d25e7c43a4f97881257e47cb987cadf3102c31396f8b24359f428c4c8999123982b57c42105120b7411b83fd32425abc978592187fa1084144906b3241677e1ee9098b3bb0e5c9bc59db82ce3f32a73c3df29cd658e49e8436b1f7658c3f298fab26310841e982f7329d493e3a3924f1fad492e12e924aac2f0e8cb0b4917881a245aa41c615290563c630e98f0ab5b103cad64571805615c26f1c48f1bc5346624a8d18aefb1e44bbe58e987de56a2c57c00f3261618e20c98aea0570e8c81557238c36618a0ffc67903fd51be28298e8864f1ccca3741b1864e06c40c1429b87c25c8a14bc29b052d0d162068344a60f09249835409a86250221aec42106b90b1620682c4a87b1084a1e4fb987c63ee2ba7c3fb2e9d559ea489566ac2f1084b0b5531880e54c2a1cd7b3287160261e7980892fb0f644be537f87b24dfab95c67d2e5551c61f494708f8f10643e352d187fa4b42584c3a7161167661f9841f3269675e17b87b6b26b64d4846524fa49e0ad2cead2ab20f66182ce9c59d22d24342ce8d721155d673e2fe8ac6b39b0a24b975379a6f218faa99c0e92a65672e21483d4b39304ec15859c78816235ac4ac3fb312926c64d8938ca1df0bac87759c58c126102ac8c80332c13e961ee84090c52564421b812d1f49670e2ff83dd303945ae1fe916ab383189c4dc4c4f87ba313acdfc387087166f61ec98d6b3770f6c2fc981cb3730f8c9f559b7865e0ed2cdac42107092fde2998bf6af530414bd459b38bfa4b82cd8c3dd0c1206a2cd7c5b9054966b63e587c10cad66ae1c78434b35316fca0359a79f366082b8dd71b2885669642b884f0679668e2ae8604b3430ce4ccfccb1066d593e202964f28853e767ce965ab33b22e4c5a599b8c6250524d8c93d1f423e6cb1f476193621d82cccc38928db0f7ca368872a17b180c3e185bd2179665e2fe915b87be0e5c8ad8ff6b32b4024c2f59938b820a92cc8ce15069e3bbacc7c5fd2a855726ae48434ab5b064cad6563fa77658fc99856dd8c365b72cc6c5c731e9662e2908148b3133eb499b59878bfa18facc2c6271111660e42b9266b303150c3d1597f89a209c4267597d87ee62026f4c5fd28b9377e6ef8d65053637a2cbdc4072131434630f90d0b2f31f44c5a597787d2301acbac75b1dd536966d28db7069e364acb9c7550f3d520e29f9482b2e322243c186409c7b38f4684824d1cd565be1c48438ad233eb447183e525b65a42a54c549295165b6b1d81af215165ae30685cd0c9d4bae29e864e9cb715243274e038c2250542a1873b25d538067018e011cb53e5e49e85db1f2d65a62fe985eb2cf18c49a357a9af5210e2cb2c3c906f5658e40d881726ea5b1acb0c3892eb91c363949961112e17a42f8887f079a1c32cb0c3c907a221fc2f6870ca0b351cc82c595f87125cfacaec42105120b8c1fd83d505ea0bdcc8f995b81b203ac00b59598d5a4582529ca5332af14bc2968a5ab2ab14cc628595396b614cc502595196b6149c5a4594f85c64e7c16e594d9bc634a2ca5c66532021aa42675949a9a60b8aca3c011001603d2ad6c5bd2b5948b691681beb28b0984ab059438c120304c2059418e8e5192c9fc4072edd64f620494e72a11379e6f38ddd0b523792c34c29130d164ee2df852f0c8564e639292e0b26f206c3b89870b26b424c44a59338c4a63d2c98c01500265f62c97c0b51f9564b62ff940eb25755c400790b6b25318a4a845927817e57549b552e187be4b8421b535987fe187c0bc9358b24b189c2fc88b125f5648e2dc855d0c7a15de8d38576b23f0a24c8f592185124094c8fc2dd1fba3624158591d8c621e527e6c3dd1f9a62d27e1c8e31f5a565c7e18872b2370fe443e49758c62184444a9093112d1816302816712e90ab615482ad07a9646635587b30cc9645e35586f50de2215413959158c620492c89c87d0bd2459c44a4697a2ee2154a4f45358912) (q (ReplayFast.packedGroup 6 0x1472143c28712bd0b1611082c9058a1d54401987eb5e3115c02248bb8c5222ecc945aef8e3e54c2389c62f0812684c30383df25c2517421b87210e2624f47cd92ff26621a6cd76c7a7132d6b1e3758862b46b08047ca49ad935a257ab59dac708cd537608294dcab971e8c38794172d6555de23d9810a2e360dc8b8508f8f421b44a5b4fb18ba2572a1dfccc508360fbc39f8289346a55dcb5587a2877b1c6c295908f0f160efc1de8fb0b5d715247f25949884e1cfc1fa82892862487ca5380ef32916ba6307853d0ba239427c6cf8d27e95426138809aa53b133c35b94889e5b19346a748d38c9a3cb2468c105026623444698fa112ca4a74a845a3d88a6173cd1e5ae78b9e531a859c73f29c90a6e1ef8407086224fc38e8281053642caad3c28907f6109ca1894a72b4e6526a11950532916b96a8183f705de0e8c9769639315e53c4d71d4d32c916b860619530b0af26244c992db30ad419e3759066a5770bac95d5adf8f421daca445add8f721c3cd6dd6572d026b6622985d9304963b6a5398ecb5af10747315ad5aa2a27acb8b82fab5a71324b005ad186b65e1ad67c3e5180d270e2e7835a8fa71c9c4e187d2b4bb69744395a1187d2105c2fe864120fe261c4c48f9b1f5a506cc2588750f4e1a6c3388715132d63761ef9a109f4b3e94c6e5acd93c62622d65c2ef25796b263aa989a868b0fa41a2582b8e7e429a1a2c28106894a8e9809a46a30f187c8c350eb903662da01cc3f50dba1fac1078739056a4a8cc1587a30072142c87556bb8dd6254411683a904ea5aeccfc91ad0e6a0872b59d6b310ed6b1e0078564a9f75dbc38f80cb285a0f0ca7d966eb58b24fcc6359a187ea080417799a0b587102c7c992f2b5830564d5c5abf87760e02a88c5fd30f6544483e5abda53e4024cc65abb880e426ad5cc069033d6adea1182e2b56b083c19c589380a2210e083802391c63eb401140cd927a261c4ea8435330e210ccc7402387d6182cacb81ab2656053401180cc869b105c7d08f9b069a24c2942c7e73125085610a928534096ace17783a1224d6ac6a119624a5270f7c9498f91118d6abeb79893cb2830a24ca059718c5e105c1ec8437127a3e6c44488870d3637a4cd999710f8246463e59190b55b05ccb1d59ad87c610dc49f88e30c16517497093f52b2e1bfc05096b533596aaecb897f8a69f4d3ca145aa987565852a08c609082e6714a089800b54f0f4493f5aa591de279ca0d965b1006062cbfe5a958d6e6a52aa4c8e1130e27549fa95490c816a8e1fe93ef08c25ecc345887ab5430f74ae85a9f87e64ecad4ec6df0f456a6e39a9882b533185c8518878b52f1fb48015a9588f641e4033900eb527218c36e99d70cc95a96b3b88630dba5a9433253a7903a4c7c2f793a7224644843b4876526ea5b2c33253a785ee4e9ac7cd24527f20fe43f385eb0bd21cd4394991322ce0f3c3db98f911216a46147960cb51f0e7cb0a5a8d994a4562873c61710fa21e41e587410e5e51cc82c90e728e92266212882111311c0e44b83c9031217d4381887eb5171d943865a89880e54b2d43c83510e56a063158fdaa6b70fec07281b8a10f0ffc843935b3502434206dc0db01db03b400b5a8588a61504d41d8a30a2d678638e99e087830f7c2fe83c1331d421e020908725d26052d40d49330295d5ebab9314821f044c0878016b4ff43740f359958bfa66547fb5a7d927662facecc61733b125de4bb898b0c7d69ee31a9934b4f30ffc30f98eb21a201048f384690d0e6052d3bc85d10f969d601b92e886af08841ab5a73806e42dad38c4dd0cc9560eac186f0b4df1e7c3eb9422b4db00f43bd5a6b8b56506ad34c47308ea19640058464b4cf11cc8d49a6693a3183432785ef0fca5b1cc4b89d10b35699e3b498b6b4cb00dc0308094af3f10a44ba4fd19fa20e5cbcf5a638c22193acf5d9eb0c9d69863e48604995717bc2f8996c86b7114c1ad87b9298e628c3878cab2151697e1c8979ab4bb1ee443a870f298d696e3879814b4b319143325a5791725c82d2ac3df27194bae30792eab4a71c6c9da508b9016103c0c9908a98cb0fb486d4be198ca04145f05737835e5cdc0c25a51854e0c92d27c6af0cc96936a6981ca853b0a74d25c1cf16556926a3b817b07ee58ac1538336853b692455e9a4b28ee0fdc0e8817b349a0e6c21c893f121e3eb41ef80b508460bbc5ac998f0f724bb419f81eb064a09fc153829d15ad69369d18b5cb49751dc0bd9a4905de0fdca5f8b5eb49351dc17783f7074254aca2d80a9349258344f254bfacb21fcca5f5a4985de0e84a9592e5002d496e17792ed067e0e8492d5a4785120f2c17a82b31fba00ec00b5a45884208b416f89b107a60e1c8934991932244cace9c7e5302a5104ce95a43a8e2690680599b8aa430a24a1195212ce939a63038e68aaef0fbcb67534588424d12857c3eb203d0d6e30a835b1f6605844ef9577215d68fe3978664b47b1ba429f84d8b4770e441c68afeb473184442e885710fa0f249325a37961a0e24599524b8cd6492a952c5fd254a4a42227c02d089d4a6620c9419269208b41e988032c360b7a41ec40b07be20dc2fe8435107a210c94c982085330f0c14c98dab46b1cfc80054718bf639a245bc0c3050222dca385a3387b66072d18c73d0f3d64d620f83f30c3664d2128cd1d04a2) (ReplayFast.packedGroup 6 0x6f3e0479bcd88ae134a5f1cbe318cd6f2e8b29906adb70fbcb6d4e7196322d749488b60849f39c41278ec4a9c30a34a705bc9883241aade3c08932b56f16a438db89f6b05347da5bc390fe21ec30b936ea54708dc95183d4b7830a24b858289104e08bca3a96f724696efe2fd9400947f0a241f78a3eb77b6cf4a3253299c9a4ca491a52a385ee08e49515bbb846e3932ddcca7515762b0cb428ac6b76f29d4563929b157d5a6e33e969aa28717a48a1406d84a601b426b5bb587a6057c8715bb38b42480c19e5bb189ae134434090c4b0734924c1c46fb8cba1beadd7c2b70f3a0a346215badaa46627add5c25d1a1d6ea68fc827ab6e7073cdb990d0a03712d425b901ab40f09ecd038272b74f081413b4a3fa00228fc1594c699c8239cc1278ed097cb2f940828c68ad575aac15b57f1afe23a5add2ce7b1dc2093c7245ba3899e135cdd0c03730753f1ed9e8fc6b73f0a241f792c920016e7690182b0b73739a45b951e58cb24792dccc65d0cc21bd2dcbc1c303c5495692a975f10cd6e5610094d51f9546c602d91b0b7271e84cfe877cb7232bbcdc7c10515456e3642a87a29c7f276471f5b8b9a3a3ac42ef8deaac63106c1f790f51c9a58c47f48fe722a2435ab18c41b0512581c87a80132c616e261589b8518e96e1eada9174b70b0adc34482b0b70741acd9e5b818c4e2ab2dbfc01732b602ca5f1c10517c56df61f283e317496dee25284991a556de65928b6932be2a42db9db1b205d24b61f5892c98c3149cc50492d93ce24b44f64bd598c22f52822c7e736e64112bf0c7a10f3e1b449804fc787ea3f1a50fd7e1143d6dde1ef8286b6eb0cecdb9d665215551462f59450b6e31fac36e886aa0cf0ebc833545787ea515adb7c6b70d56135aa1cc4610d1650e2d9fc7f5367d6db6368879c8bc31784cc65b6b880a2b9adb4c40b080e31a2ce0c53333816d9e30d97deb6cb1f0ca2e4ce7a536171c7254c8b8bfe17e45cf4c61820a31825e2cc8b19ce5a2c5e25b63a3fe0ad2d03c6830de143a61449a069987655c2998cc294cf3b3c6dc812f1a3928fe01d90e8947b28fc51e4a638e7a5b1a522c5291175288e5118a6694833d6c3c08f60947b29045314a1994325a2c51e4a2394462914b768a70b6c308443485235a46a037400b53cda79a281adafd1ff25d20ae252aca5b0a4e2952daec4d709a21a042345b5b84ae23e2ce5c28933956d6620496deaf075e0c4ff57978c525e5adaadb55346e2c4adabd3c7112d31fe2998c7eb6ab68dc590839715f96d4e3e287c3160d6d465958b5d07222c62a86ce05369d0a1e20589872a1a264a051c2c101460a1a536c34b13f9290653687cd148168ee51f8eecb46f68ecd1b5b4f85de0e12d9ec7450e66199291adb3d002d3dbe6c78dd51d1a353c7338f6f049a48d2523ca5d26e2291a28ed2c70a396d3626f9028a90f521c7675b4b8fce3f5a9f8c51727e2146a664c5330a5233229d6c325056112ee26484bb00894d469a88d19275a3c4aa6fd4df07a96d262fe85fb16a56d1e592838916216d161d9886ab687418c01984d4b6831b5c3718664b49b109cd264ce18a663382912d67d244a165a9afc64326be04da66cc5fd0bf23362d9fc45b313d6cf68718fe0b67717e42fd8b4ab6730a24aa55b3780664342d9ac185002e03648685b33801a06148685b3189c21eb2aa5c3fb2a956cbe17a971eb65b14a45a45b2b87be60725ecc5f90bf62f62d94c5291995295e52b852714d16c9e87183d4b64b18e4aba55db8756576ad91c5571d9d586e401961b05c1234648985db11a16c861b1906b28460b7ad8fd3172702216c3b587a08c6f51bc31b5257887a0eac92b5b1da8e64fa2d8dc01300160612d8cd1670ed261fad8bc0ff194d6c5630f8c3108360fcc14498e92e3e45940aa9b14b607187cd815247802a05549235b158c3e5c7cbbc974eb627508c3cf5b11b3ce1e8ad87d2672106213c39a91acb36b08e4cda5b0d876a36a2d85c53d08a6172c268416f91c605bab5ad6b50cad636e11b8fc0ad976b0416e552187fa1cf482f97630fae5482386c76d0e1a4d1c2f493e91036205c4d793752d955cc6bb19166988f0f74c6d49afa2ce61c23b1c3db21310c1648783d9080e0a0418297308e331b043b189af188d07d638c81f5054107ce0f981f5114d6c26bb180fd12ce499ad81db0508520ffcaa09b03262e4b343eb87e3194a51d4a59912127c26c1e17d981921a16c0e1ff93172d9a39743eb9b02b60b5d8cc8493a5360751d440d9870b55b17fc7c74967902e51d248ac3ff2a824e640c245e38ac26ab227cc3db0a6617ec061871f360a50a42f184f912ce22e448a9b02b60b0f6c4c48993121e22e4d81db01078657e2d80c0c30e3e0a8ad7fc7b11485641e3a19906b5fb57c40f35575a8f6175476d54a587b26b0a972c3a104020bbc8e998d525ca55d41458171002d1f463e898c6a8bf50ac3b684290dd6517ca528892ac633fa417d437786ee1eccb185afb8ce21c9accec98913264b6ccce4e69ab3a402c734556faade27a2cf6c3e30355472e32e91ca830f2194cf6818710d56be6ca390e4a2271c3ca9149ad8a86545a393c9ad0e4d266ec7683d30979258e7df91131335247648e8962b5ef040c0a688a6b5eb17f4320900926293e664718f98b5e714bc9b2484b8d8e0e64425451dacfa))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a2fc76d28be4484a8f5c898eda62f2e43d8ed015a0a4ce42d491201d618e9e387770d6a618aafbd51528e53326177817b28ee57dc1d08cc8aa374b3430f8c310d0a6c649c0420f841e546ac89c3f50fce4fe4bb187313225720e82f9a8b24ce03f43589372a5a710a4a82828907ea460c969811125e24e6cbd15c81898e154212fc25f258d6a46177842507426a42107c201041d546e1fa945b0516109417795152a1a0cfc3f087f52a3651cc3b49478aa1b05f40ba960d021e403a107c3f528b60a2c21282ef2a2a083c10694732c1a51e4a86900eb5234b049b98823046a4192cfcc7712c4959ee46f90d0a5df1ac4c764bd1b672534ce09423381ca0e841008fcb31aa0a2ca78808504664bba4b0c2ef08465c7c14583f52a2a2f42452c8a512c14c361d7967aa3eb56dc8fa44eb816a13ac986567387b207b4b3983c5062553b645994ecaa570bbc1d0952b2c1a5062b9ac3a9045a67e4b9a927d35225afab71db392e6a704aab2d0fd2dc6061206cc0d920d61ce498094232ac9691e821818481b30a2421183fb1fba036495183d505ba046cd235c7f87866c02e3ed3f90fce578ae3dc2393135586e116961b2eed59ee1009b952cf60cf25e8c3a30fce544cb3294372c1a48da5e6d295179a39f45e8435790160d5ae3cc087029171dea539422b8eb67bc39a8729286d71ce434837f06fa711637586d129e96a1e7d095488533102c41e83df2a1e0d3414c93b4907b24f4afc48379672711455d40cd87be102c3138837107a033449f8f9b1f5a6a1cc104c958816101464a5c718bfa61f25efc40b08122f7ae37c0b537b901f6024807cb31366244c4558fab1e190ae36cad514064d945415c6ba15a2b62e34cb2b15ae2d6ce33d4fb150971962029a12946f0f6c1ec8a36b8c7081c13e5299874a4a62e30c0910291717e9789016abab0f6cbb783c32ba97176599972115bd716ed7a8ac6b8b32b7ca168a8cb8af2b5cafc8b2ab8ab0e1cba58aceb8a72dccb998b30b8a314a4d7a5c4f8ed65872d83d54103c549b665287e30fae52cc9369b06b89b102cafc50db8842436ae24c23904620edad8ac76b36291d261fd80e51fba71243a45c4b84760b82e24c3fb05120394dc2589585126252986d30d21a1547621083fb051203947ee9b8520d64c04a11951c82f305e40b99c478222045400b5c45875208b404896c2819303244515c4393aa4c52befc3ff08420bbc1ea828f22a2187c11c82372fbe4dccdee94f10e6a496acb9cfdb0e1e65cae20c0e5202d70fe1d19222b87b5bcc1e489e2b877149c38f92c4b8470fccad4841b0512417c8b590170e7a70ecb3a826d38453f16a82947d0e863f14a5392f1022a653ae1dc73d28f955261f585fb2a9170e622c859cb0f361e431d570f881a0884b8748858c4e395c44255d5a85a032caea5c33b8665f12e1bc1cf1541392e2998e4b193970d61f49abcb8675cf45d45c3190ea1c3cdf15c2f83b22e02e16c1cf155570ae98a8ad6b85305147675c2795564c5454a5c25856a708e0a287a2b843190ce0fc9871f3639c2e0ec1d315451c2e38584e0ac671fd40be9632b8372b7498a8b72b8331c6c38f8ae0b82f0fcc3f393f92a7e398c1d683cf2bc57056aa281831bd530ee2918b3a97332e64a168c3ab6ff2d1c2208b68b62b1b4c3d05a8583a62812c91c0c101862e3ac65c2a1319613da628cbb5285a3142385c70b07a92f962938529141529865f28a60ae170fecb8550e3a1c66dfa972db1521a131fe1fa92e494af31fc52b54bf8c2a6a12664c3f9297d22b634488ac99871894c914a539986294a198ccc914a90c7e198831eb6071c34d815b198cbe6c62942c3ad250964ce2dc9932932310bc4c85a4987a66922632c41918c967a622999e8911b1ac44465b7d87b26df280bc3fd202d5486a9f9520b4cb12b4d32413980b604e2e09c28924f9644621099108ae319d42b841bd871206f2983c2bd260d57261ee95c8b24717e4c91594b8e02652a916c409245924be1f5892ea38b00a48e2592787ce649ae08c3fd0e7a22023b1c5f90ec5703e2028b1eb81b631c5395c0b8bfa0f7c9bc5c098bfe0f749bc551187be5442e03ccbb127d701698a8ad0b8070fe49b9887c914f2a44a168ae2888b1c6cb994443888a110c4535c018bf62d22dfcc63937f16ffe0a688a2b7e3101cdf85bfd932622e4df45bfb8e3666ca647c28b051a138261acc8f262a30d2dfbc3f5124a6fdc7cc5bf9ab720792dfbc20107716fd6c3e99b30e362b52df9c1cd2f896fc639299b2b7df0fd47cc5bed870e3e62df5cad737d3101cafc5be7950a64fc56b5739b6aa5ce2df2c3f90fe221eadf1c54d1fc9275e1ed89d6aeaf0f7cbab5be195be4a445675b2b8bfa6caad7edafd03d128ee52d8a3b0eb62982defcaf707222b9adeed4f121a1087610e803f00764342d9bc031366d4a8e14492a2aecb5d94b035bdb93123e667d68f9884a309447525bd984b63922127c24f1cc14b0eca98ece9f334b0c7cc4c618bf63182787c75b1e1d6c9ebaf9b26b7af5cec4fc5a3bb4762832dead4e10eed6e26829942505655c2ea6180f137115bde1448362a6530eac1f782892e16209c20d90f51c9a4ca435a825f2dee53843325b9d8c726c8adc3c2892b6a0a24dc39b9cb7974b3430f9bcab7a71d943325bd18a161a424acc9591c91) (q (ReplayFast.packedGroup 6 0x3004c5b86b92e750d463dc8ae914f22bdc57383dd318e0e4449f99c5124202d415881eb2e062b941968ea482a32d640a88b5f06a21c6c5a78ad50e3a077c50193ab13691c6e0a883510e9e1c6c5af4adb95c6334454843bdb2460ef24e9cacf04422aba38dc71b15ba33440ee8a8a8e371c6c0ee81df01f236441de80c32d0a29da1dec9f1019627da1a8cb5f03be0d441de81d7154126d60ee8a82877b07745018b4f15060ef45aa82cd2ab22bb21dec1bb1406274ca6e8aec86a32d6c5af81df15b626d45af81df03ba0ef41a88a792ab227c21a8d68506a10ef65b68a9114f227c427d81050eaa0ef25b6d685140926d65af81df136a2b6e21781d712fe5a144f949b596be106c1448adb2de62754b7789b5059a1c6c0ef98e903ba27c453d852b075a0eac54692c537712b6e0dd81df16be07744e98a112d0a2a424e9c1dd31d20a2420d83ef09f66474ce5876f0ee20d9c3d98665370a651cb7a9af92e110d46317871b07d6694ca8c835113aa277c0638fa111d2596c9dd9bff2b2d234608288d082a32d7c5ac8151169113b60a6800882a3274c5958adb16da05442764fcf880e64e25b7c39715c92a263e283972b9113b60ea8aa282a3181c56d840902a2684cc9c8adc82a31024c82860707be076c5448b711516456c58582ef16de24f449f8fa111c63eb40d481ab38a64a7c276862d12ba06fc0e08151032200225b7c3f507be10d4c66838715864b04100999e96db274c5958adb16b6181c1ef932b13be278447488b920c22db45b78c1783aa2a5a5b7c1d515361014b4495f9071e441c54a8a9307ea08040ed9057206a29ca5b6c9e1117263da5b5d45515f92b6e56d8b4895e70fecce54adb96b60f7c99589df13c223a445c906115122b6c5b58af3152e27e4a9281d114f12dae1ef932b13be23a45b589f313ee50b40e889f096d70f7c99589df11d254944ce8a77165f074454a4af3b20a281414483df2656278445c92b708721d54b809a0b13212b6e56d83df2656277c474871b0c0e0744970840513fa549453e4adbb8ca2a6a544c4093425274e4e98a8916de2cdc5aa8b7516f6684c20481d115592a265af8b2b15b6274c5a78b6b03b6282c54481d1154d2a265b98b3131b21c4a4e9c9d316de2cdc5aa8a9116ea2decd29968513c2284445c81d531ee2ab24e9c9d315122bcc5a98b35151e2db420583dd2a5a283cbb78ae1165e2d360ea8aaa965f102c3179ac315f240eccb14af395e62b6cb878b2895b72b6c5a44af395e62cbc5948a7f34a633444ea8ad1169a075454e4b4d9f3640ec9998ae895e7102c56d8b4d1506182cc3e8ad515e607545504af387be18bcd618aed207624f4c7b4a8993a62d3c5988b6b1516102c544952d14152a2654481d5154d2a265b98a8b19a22b74598840b15e62c2c5448b71163b201c6114af388165baca0d933110225fe449e8fa12cb64eec0c899ac95130fd41ef9acb1f9d274e5a489d3166e2c945ba9c6516f5274e4e98a8915e62cd45078a8f081654b2579d70f15b71c6c303840b25c12a265988a0b16e62a2c58f840b35122674060994315ea2b74a8c8bf107120a243879a351615274e98489d303aa2db24e9d30f2612274c0ea8a8893a7274c0ea8b1c93a771ccd2989e11172274c38d9519016a3344c5a906103aa2b6c60b8ffb15e5274e4e99c7383aa2cba4e9d96f13a54c3e98481d516d54c269879308ae1f27fcb428a7ea61f4c3cb879481a9022deab87c6072e1e2c7c5928b130e36105c970570faaf62a445ba945511da694aa40d57b16454c3e5538a9d155a29cc555871b08161824970530996aa2c5cabd8aa0a56b24f44eb4ff9a59a1cd4adc861f35160ffc2129c25391e3fe287bc6dd075e082487b4b09a01e279409f813d02761e8c08786870d1205f40224677a4ce520441544e5a56a5c3a188d31f0bde20741d397512242107c3b4876d0eca4c24b738b0935265a946c283cb29ea1394e39930f0122174a07bc677062102a605480f6b9070cc49e85c758bfa5ccae12da8b380640e632c9038b82f51dc09d82e1269608dcd2480d306d22792df2c3a52b516c26410947326ea6f9281cc76920b112f640e94791d961ad4177842509791c16b2c87f30e0a0ce4156903892730f9480f48a5882a616449c880d102222924a3c947360d6b2e1d19aca91f3012447c571981fa499c358863507e61074aaa99132e626c248ac828d2a2a620cb8c89eab66703f43b4876524ce1cf482f9c8335321eace1287fca90303f43b2940524ce10ac3d587b320be0f54149948139093fe682c876924d64ecc9ba906b1ff26ccc14958fdacee173cc7e54ef85de109440e912129de0e8c9f487650ed25a942e99c72b63b6a2c3b69347363a17a439a99e70f35436686c833cb58f0fe43f393f907460bbc39a87292bc650dcd635285ad8e173ce3a4947ae825cf466287e7075a4a14e0b92490dd621ac2e9901b128d036621183fb051203628fac3f508460e8c17792ed2cca0ce4a8a9513063e50dc8fa561991ea27b4b0c56b78fda5adae48c3db0a4e2e22d48c4253521564e1d09592b91f6a2cd8e873510fd5e3ebc79476b91b57bca395a9187fa6a42e45c42b2d96403ad5cc42b0512541408b8fbd201e6ae416e5a9185de5454d485c258d1a19fce12551f87ea516a01cd0830e721b743d193e7028a) (ReplayFast.packedGroup 6 0xf3c19b815f378e0ee204ec3fd0c2221fc868946f055e0a2443e86850c921eb43fe82fd21b602741dc957d066d02761fe861110fe4344a37887d0c921eb4c8385f5055e11f40e881a3052a092436d823104ee022425993cf32b60b840a5815b2126380404e802d0cf24f5447d904f11ba269c0b48dfb1bf21b3c6ff409d91a63ce42d58e1e80230a241fe861110fe1cc443e8685215a4ecc3ee85cb002207e4327994b0bde16640d7974f05625c0404e9b550e3500462e583fd0c2221f443f8731276642b40e882890c9217240d785832e9e17d411884e1002202bccae82e1076a6d5481790930d661d3e7848e171e2117261fe887f0e624ecc856856708fa0a2414a90d10b320abc2b0995b04763ac4b9c8e4908424844ada95b08a4b328c55c439983b615541cc8b3a88830a242109b2e86a3369457741b78a562812039c15107fa184443f873110fa001c0399399274a0d4422081b6894f5ffc6fa994c836f20c434281510c2214942309ba124921744da099eb024a2bbc2538da51d763b7c68b81b71c8d14960a889510c221724cf585d10a4917260a88951030620c432685553682152e6f58eb11db61724770444183c218449d283fd273221fc398887d0d0a0a24213971f084e0a24319994f023213842fa815d0ac90d4630883fd273221fc43e868503aa0d442208461374263ac234854b001a2d0a220c3510c22642422088f90ba21d3c0fc48f987fa4e644a885248eeb29fc596816715fd1496e0a83998a4a3b3a1a8c611274a64241fe939912a221fc398887d0d0a0a24ad5839906a21a142e89b4103f2652cdd1813d0d760b821a8c3510e9f05045b6435187fa4e640c1887f136a69dc1a8439987fa184443e87b90c9a152c0a3813f2d5e0e642b5856d8d6613c681982e087332c545938b3d1502657c580407382a2001c039420396f20e6c56441f989b21ab426841bd95d22bdc1cd8ab080ff44cc4c88d7d07322cca039c1bd00e607e41b18ae915f6102c03f41f983c2108c31983fd0c2221fc398887d0d0a0a247de971f20d61ff4c9882f5320e04640e194d30472138416f85870afe424c35486b333d60e042aa83bb011e1352039c1bd07fa184443f887d0d0a0a54101973905fa42b43ba84f11d6250e48f395ab37424924c75846908fa635468e8e491b0200641dc824900e607e2278c6010e9e3a94cdb8deb0ada3b6c3268ecf0a5613c44ff985313e11d3e1b1874e8eeb2cb45438a0718be54b21b1c1251b6d080e0f0863307fa184443f873110fa1a1414484272e3e4594ca7811909c217d40ae82fb215a55f20dec3fd0c2221fc43e81bd040630041b188f916de0e1c1fe861110fa1dd49b7858b1ff636423bac3fd10fe1cc43ba93b31dd636946c14b6f87fa184443f87310c2221f48f38ea51bd62dbc631936f0b163fee32799151b6f3bac6d2c75b16c1318e3ba93b31dd649243ad910d1c9123e634286490a9650942308c8f0afd0d8e0de820318020ff4308887f18c60eec124836311f136465748af715f640845724d8395d229e457d8ae515e21824ced48f982520a547588ecf16da149409d8141055e36e468e88f91c910d8e1018c010776184432686490a96051c09f812506c608d423bd73b15dd0d8e1fe887f0e6221f4c8387ad191e13841b180112e7611dc2b58aea96df2ba45b78af6980307541fe861110fe21f4342829505fa42b46c1832f065a37ac7248029180204a475881ff11fa230c2208ecf16da149409d81411b723474024807a9b071a1463195ab23ce4924c6a4c6388820d4609482951d623a947678b6d0a4a0d42220c64d0a96051c0928eb11a3a3bac76d849b18c5080e1fe861110fe0a242108fbd2d5e4594b8f8111022a04ecc8382f5056208e400b806305be080c8499abe837b5ce422081d507fa184443f887d0d0a42b40de8c01a87256acdd098eb08d2152c1458b43829210b60058126837b0ff4308887d10fe42b40ea8441085a06f4cdb831d2e3e0aac5a18b6d9d6236042788ece968719342a58147136b6e2c76d41bd87fa18440de887e8e9f6f7c5744441ae720a241fe861110fe1cc443e8685215a4dccad5844103791c6e77c8d8309e23c1a0deceb1037a3a92220c28907720cb47e582310276050460082e0837b04a414a81bd1d9e14942788d8106a304ec0a082af1b723474724804936b506f6326854b028e3b6c5a1849b1a3901fe57489f92a5a29e2003c15107fa184443f873110fa1a1496889752f3e4be4318835103b6001c4a8990922ce438444886b50d662bbc58281bd00fe2caa0dec9f3220e6e3c6d48db71b5a69dc2d38db080ff281458c9b8f1b4a062c0de400787fa18444ba83d1079e4be4b9c83fd10fe21f417e90ad2b6669e415881af066e0ee412481a3052a3ac47248deb005a4f5447d88fd11ba230c0b480050296001c0a6844132b601fc70a805d1a391a665958a851632657c5ab435187fa184443f873110fa1a144ba83d10c620d444a893993212459c0c195ab11221ad435486b310623ac473d8eef1bd63b84760866d0b92120c34c8edb34723a921a8c61125a207841fe887f10fa1a144ba840307a25e7c97c863106a25ce4856871b2b560ee4cff89b502821d3a4dac3b91b023ac42788ecf028e1d3e1288abc8e370ff4308887f0e6225d41e8887d26e63f2c100813b0282))) (q (ReplayFast.packedGroup 6 0x5f441ca890f23f917962f28b2915aa1cc43d68b5332ce2d540ea8aa107b62f7cabd8b170842076c541883d0c165d2cb798387074609fcae48fcd16060c2449847ad8bca1cc4594996703aa2f7c550854f12a2076c5818a830f5a2d2c2e6887133de564458b47ad92a22c0c56a83db22a65a2c58b88e32d7624fc97a8aba8e63659c5aa8b2916a21cc458e8b528e632ca4cb38b5516a20754550854f0c22201c81092a90e622c0a2f2c5e51655004600884728bcb179456b473181fe1fc22f2c1db11ba102c2f29a1503aa23e22f2c1db11ba102c0ea854f0bca25443988a73153250b4a7e88e115263e6cb5d98f32e9a2a6a398c95108161cc4a1688e11f423e6c3d68abd29fa2c12438c5cd250a27423d6d3bb01fe18bc4a8854f2d761bacc7995bb389e2dac3aa937511161f5c40188610b9a2d5c8a98b188e63254453d957b14fa5aec53a81ed0f5a21c22f2c61111ba102c0ea854f0e622aa45469c5911c23e84b2d93bb031603fc3f89427070e17944c8473188160754398976f14e51cc6308840b0a9e1cc43f880ff2fd64eea398c40b03aa2434a16942711c20e5c398490da04229ea47cc40b151e2aaca1680cb284e504447083872e962c8a46ed96716c11fc61fc887d10fe1fc43ef942326ea1e8435782e090135bc45544731870e6d54ba58a988bcb5afcdaa439996b2001c4048b4915de2cac46e8399134e1cc457189f731b22cba1ccc39903a22b5c46e8a051546030c5af92cd0e1e17944868fa129462d8246ecb4911f223745748acb133a27e246ec8dd1655269e56b87251c7a2a1246ec8dd11f123fe9df8ad891f32cac57788f901fa1da43b281d1077a30ac56b88ff16be6c3c72a48ff91fe2d7c3089c0291ff101c5428b05284e0e5c5ae48f991f2078447d938116bd23ee3b490ea91f323e45708a9515be07847fc8acf2b8656b4e358acc91f3078447d88f91f4224f44eb9b511ff22d7a47dc3db080e2aac4f98aa91ff24b340618a9b0e1e0e449d885e491f35154a8089fd1ff2283a46ec73115ad20265ac81d510112346b458395234522a640a996090132d645a481db101223445748acb115229e2468dbe7165522a6204976e90132a7454a8a73327e2a5a3f1d767373d0d76144841b07de461c39e90173846417cad48a3f2db65bd4b3a835d24ad1cc63038fce8e333f6cdf689e68dfb51543ad961885970a241f98441379208e411b995b320e40020a8d6cb2e3d001e5ac8151000e2d6c16586fd130a04940ef82cb0dfa26140eb8123140a2bbcdc78da51bb11bf6641933b0d0a0fcc30881df08360a24c74971f22ca075c0ee831d329e6be483797672ef26e7a295c75b15dd0b2e0ee81df01f2007c09bca0315aa59b4541401f83ba077c064400782a2001c5ad801f026e2ca45748ad126321c7c53f83ff059657c44ba8a9d0806076c4ff852b01862342165cb2915d24c6453f8281166e074454e82cb03b627fa09bc137169119be0ea8a72826f2b5ce33801f026d096e0918db9036f6e4450241378e3e076c5029ae115dd007e595801f1691032607c83bd1b01007ee34801f03b60ffcbcf8b61259a4c5c3f1874d0dfa1c3c0e88ad708160f6cafc893d127e243c4b28aa31f363e844a882bd2cb6506c0c58803036e2c1450280c901862c64be895a3157903267cd941b26621a6c7d0965b27760144407818d069a0a0cc6580c30191007e39888a91692076c0e882bd003e2b8c5bc8aad14221c7c1ed97210a56030c49f8943121e259446a88b5360213dc09981370f1e4b143c5828502061c6200fc1d115462b5c00f840b0e3e57e449e893f1f423e6c487965b27764cc4a0d818b01fe1d544018809163210847e096c5046e5bccba5937704fe0eece37966e803f717456f8a0d127a24fc4a1871f0a56030c7d08f9b121e259446a88b50f1e0a8427b81372cb6506c34a866f093a096c4d5801e915371a45a447d18c1260023d6c40907920f5c1e69aaf086d1d0e205976e8e632d24bcf83ff38d11c6e2d48d868d9f0eec4c88ea48b930e6c0e88a928b070754554456d83aa2ab22a5c1d115450e665029a891509001e0038b5a86c720243e84007800e2d22157cb33151a54b450641ffa4920ae20b4cb3715226a24508414b9e3a3d4424d8d42813b0ff43a1942e80e70eec86d83b88023640c2b6400782a201cc00380110732076c0db8ecf013a0a2430893a507fa21fc3989b410ba24e64d3c81d13212076c43e864902965d3ca3785f502d21354b3c856482d31acc23886bb279e0b820a5c2890c224e941fe887f0e626d042e89909273269e40e889511062076caa5814b09aa0224d9a801509c217d40ab854a829708c4144954b0d6611c4170906f36690046008809d86c62bba008c1db07fa184443f887d002269e48f390d1036e51bc2bf86491d9d00461cc828903b61844008809d0c8e19341fe887f0e6221f434281b71e4a052c0d7974f05623f2c8c287fd002a6cc20a5c1a307fa21fc43e8685052a43446fb82af28de00ac73087ad0bea1ff42b282fd029622a40ff409d8732004414483fd0c2221fc398887d013a06bcba782b11f9623fc00a8157088213842fa83b536aa192438d409d8c22074414481db07fa21fc43e809d0c9e17bc0b4936f37961084b9c4169a1a20abc14487310d0a0ff49b990db0fbe07e40ce994b2c4a) (q (ReplayFast.packedGroup 6 0xabe55481d1055d17262b680c7073223741b1840b0d32172454288c7328517261ef85c913291a664f989f503a20e6c4f888d7338a2a2438780b5243e27ea2b6c0c7073223741b1840b051215b434c873115522c840e88a8d0182650ca8c9a370e1e68d2398c40b0e62074458c839132862a12398c87715351a66205954715462c140e88a8515122d721b1c2bd0e25031e144996725b2153c0ea81db06c61a6420587f1155229cc5448a990e622a4c1cd80c68fe34b64cb381d503b60d8c34c854f0c5e222c47c87f111f655ec59048fba526031c1cd8ab491f340ec49e9a55118f3ef44c8488b8c5e102c14497050fe21cc4daa9a55127a70f449f47318e6232bcd1a469996f22ab4548840915122c441fa869913c6551c49f820334a90d8e5bd8b7715562a3c1b1840b07ba5c1481d8ac7127a0e6c21a48778c564a4a3f8ca8d252629f234ccb7915222c944f19ac486c72dec5bb8a8f06c62c8a0b6c16d1691181648b893d0c0919be36e87390f45181620399aa82db05b459545838f9a1812107c3eb1f8505b65ac816d15de2814d44820f150910c6add98f30e1e1d54218456d881628344f981d113e22a244fd8201124a279c96542ed871e2c82107c1d102466e3c6dc416d96b2001c06492d903b605b410782ed0ada305c2a78b4d0fe219ba2b6c1db0a9e4b6431785830ada2be453c8ab115ce0e3c3dd456da5b215b434c86cf958e0e3c59145838c5e076c2a792d90d9e2be453c8ab10f760e1c1ca8ae507ea6b2c2c189e72b361e7a3ddc3df081665cc46b46cf8a9e1a641cc458385de544c1fa872d286e1b3cb5185828d9f0bbca89872d286e5f849cf879107020aec12988692ada17441c1458385de160a34cc607283e5ccc387879f0eaa5e14998456da5b22d7c317860707be507ccb9973285db083c0b681db0a9e0bb42b686cf0e72420c55142ed841e05b41768b610d322bba367c8fb0f3e1e8c3b286dd22ce199493283cf07920f44b5182b32d5608343ed918b302e17ac19d885f1ca11a6631899ff0376067455e85e59632064c70345838fb6462c9769665302d0bb6c828b60841f05b40ed854f2b7663cc3878755041e102c17685830c0e5ccc4ea8f9b0c5622222c1d2d916990bb6c7987552b761c3c176860708633f8cb9942edab761cb439c98f325b22a3c1768b230b0622a458742ed8dd64b641d4943710d2218c2db85cd0f722d9c2ae8605161e542c3ed90d6841f05b42a795bb0e5a1ce438798f30dd6076c96c82ed08620f7c10785830bca15b4396873911f6420c8b3930115362a64883926505d60f3c98996a315491796548908314e510c65bd908315550bb60b6854f2b761cb439c870f31e61bac0ed839907be06f4107858305da6d1c21845838dd60ebca8591f7286510c6204870f11ad0bb639687390c6223ec8b3913526020f3cb518b0516ae1f3434c420f8c0e64141d4943710c621a43dc85b70b9a174443b8b6936fe433a0dec1db150905b60ed854f25b210c40b681bd169a160c0ed866f018e0e6c0ea8a92818f102cc5a88d7338a24fc38780b509e6249406383bb2cfa3c0a0dec20f16ba181c205915b150a0bb40de8ae5338a02d406342ed8c5e4a4c1ef8607283e180443999b10f7205842f2838707362644bdf8ab4841f2be45bb8a8f158e0e6c2f2416d85da160c96c82ed169a076c3378c1703b64b6420386cf02da02d43e899c511d60e6c101839113c22a4c55a820f376d05b620386cf27ce031c1cd820307222a4c55a926701fa1d94a3940c787ea2a241ef979b11ae5724ce284350e1e1eec063893f056e238cdfb827f33620d0c0b642ed85da2d723f8d061380e3b3a176d2d903b62d7c2048a8505da02d4ce2839b15790bb61ef86cf05da6fdc49f88c7319a2ad2176d3e707ea0d0c17782ed0406068421295f685db181c8ad83df08125e6c46b95c9338a695438787bb018e24fc15b88e304fe66c40b6c8af029e0bb42c8816c8e6354dc398870f070e235a398c2011f966e5465898d48c03102ca7545e5b16a24f47cd8e7c8a9351cc0d04431873215240ea854f152e101c21885e48a930e6420485490bcb181c2a78ecf25c2360438784ef01c20c543d18eb10dc211922a4c4090732153c218c6071d9e13cc9704399a5b22d7a064cb59000e0e640648b48862b1524b6a40c996561794064831515c2659c571840b0fe227da18ac88b01932b5c2f2860111ba03244a881d1259a4c5c9c0870f0e6a1ee410e88f90da2102c18a843101862a643988a9291f31dac3688231389e52a413b87adaece4802218c6d1062a030c205862f08622af43988b0488631dac3688231389e63cc13b80ff24e90c5620583db13f627cc18a8431070e0e54a2589f4862b0f6c49e893f1f42243c49093bb01fe713c4fa839503da0c52300c5e532ce18043d68ae313ee2b8420587f18fe20af43898b2e91171794cb3888b081657e449f8fad262a2d7a445ca11133a2dea3f8d52d14ed180630885e532ce1eb457189f715be102c403902125962b344f389e913de0fe485688e312e222cc45c887d10fe2b64a9298cd0f721f7c30085bd1f9229dc557884526ea211c0b086bf0462713c1c3913931011eb62f288dd0f5a1fc2438c7df26e91fc620587f1055d1eb646e840b03a21eb455487f1abf64b2a3d6c8dd16ba6184d2b89ee8e63) (ReplayFast.packedGroup 6 0x25144fb8a03127664cca278a06897b265c3bf85331c862be45729aab15f6461c56584bd36d642728c3c625341d390e20385331c850cde10083f5066e4b040b091858f72330a721d09d16bd31f65bd9c7115c530be1ed8ae0937314cc31398a513726b0c2fc870f07ae0f6c8488c2e932f265c63e8b0b15ea2dcc2038a0b20922d3c5f285fb2a5a2a2c31295f121362dd41ed8c1d15ba20544b08b1e98fb2d7c63e89fb2a8254fc82493f913e227dc501870f2ba931f663e8ae5080e390c58185fb0a5254b4312909b14f60f6cadc8acc9c874fbc9208acd355a29ea63ec42f18f718e47214aeb8bfe677a4cbc99707be17f45758a0b15ea4184203909d127e2514312852117ca14bc7d6893b21322d3c5a099330b6e69745b14aebaaaa31ec57289f915f62bacd0b899295d7189c2fe9471281e1904c998aed0b6e16fc2908af115d60a741ad8a7898f731f44fd8c7b283a264a63dc3a32aaa28442fe940f326616dcc198a070dd21fb463d886698fb101c830893d127e25147cd8fad12762c14cd9870f2aaa108c1ef85fd07461894c99909d0c7e148429785290b6e31f444498210eaa200c3ce9237388a419263ecb69168e69745aa499796b62c6458283df0bfa10148c290830c4a265c1c39b710b6e42624cbc6250dba10141ef85fd25c65a243878945127631f432048138c4e10141ef85fd25c65a24a368fdb0ce224f437f8f9b30421e9c4098996a30b2d848b2c815184544f639f95baa273151c074873f324254ca89bc3e108260a5a89ac22d08420ea440e97af2eee4d249a2968f28ea044408a81590dca005c045827a85d30ba493f5133904620849c29080a247207489088630eca1da4b3b51158eda4fa43d0879b293e58f42a38750a21f182c41e88d72db26102886c40911a1441e2a39320a1d7456432c8ff2a1cf0bac1109455032658a217fc5cf08a60bfc85450cf89ba58da851c40920c224f449f8fa10382624c0df508988120c0e305987c85ff137428c9637297d0a5e140871d06060bfc14b925e86074c8c181962f053d420628c906908b669c281ad04b2069413e1e59114a097412cdbd814aa097124c24f84a11a5d350e6a197b7091a34e281ad84f1a8140be02084649ff735347b482551d153fbea5c983a885b00342164fe3811a021c00b4fcf83ca039430f93171f965d3a7e6c6b10cc93f261ee9ac29f871cf4d1a828d07a2600c39e953704020e84070945729aa42ac9b982352b252006cf188008efb490c3be905f0e7a567c3cf854d226d05fe005817e83ff5ecc0ff4f9982760ada33bcbdf07f203f43b486769e23300435c82e09223186c39d88790fae549c1e496cd3516459c488866491271cecd45952735320f243b488930d561e62781c11126ed3aee1e599649c9f39ec8d58eee9c7b4dbc1e48e3c9c8f442c13e4e3daa2e146489e88949c2f186c39d85472d9a69bc43c4e0788425b1c9cc87290e6a64c41e694372d46653a4dada8b207226d2700c0df0cad37feb16910b0a3137ee8ee9071344d36de2a08518855f0abc3324d91875a10641778d909b4b02442a081489b230fccc429c7c8fdf1fbc873872f0e821f74a3a90589b0f045c116927d2eee689c6c1c2911fdd1fbea3190e735321fbc3b890589afb0fe4b014cb198c6499a32bc5190a36117426f8016860b238c18281a483e307c432b491b9236443a657c61b212661a4a3949af88525b344d78e5d079632bca3a98690cc932be3eb9080935f197c3b889ae98c71cbc3a0947298bf0f541688384988f17a40e5421d87fe187c98d821c8b6716cc84494a098570f3c60bc3d305e6653a600da8b27d24d1c2f48188936b6a2cd4c90a30e6a26d49ba4bdfb5167094891882336112eae20597588c13182462348d187ba23425b7c3d3354d2db6372820504f92d3617783fd104651cc9b99ab496874b349309316965f10a4d8285e9267e22543b79730963b0a2421483fd2d5e04ec7ee9b8520d6641ca3a823934512ac6a3a933e947f0e5cbca48ed91da51524eec409175661f24dad47323d916f62ae85bd34c126ae3e283e5341117262e48a72934f2054590499587d60fa453b497587ca0fac53d40cb950a032c56b49178816393c965490d8736265246ec72511ba4c5247dd2ff11f3201c5ae48dda8b22772463c75b2efd222e44b889510ef4974358882a87330fe44ba4137a96e4e5c368879a818f1db49f4881b296d007ed459b332e62499a003c00716b2031c00f81d7026e2a8ccb381dd16c22a1416683988fe30b3453e41379692077c0ee81d7026e2a8a389c81516311a6640a8a7c826f4b645af8a85140a56744708fa12a022bba00fc0c716b207740ef80f9026e031c00f8b588a97201c56f4431900e2bda0b6c807151903264038b76818f2d6400380c902da031c59542af884208b41d494372e0d031e5a480c711ba0abc205854b0861181e53a839514f510c6502952d15090abe46e82bd0e260e62063c0c703aa0e6430388dd1546076c2a78431055e1a641c387310f760fd47cc893f2ff11eee3dd838f20951eee55a839515f91cc653e838f14e91a6631783df0f7648b42e4c19314f90abe1ef866f08420abc81d838713aa5ccc387879f0eaa508c892818b33e115b697882b486c75864a2a42afa0766312063c0c70732237420583630ada0abc34c85c90e61)))) (q (q (ReplayFast.packedGroup 6 0x3eb483e83eb30f66bec43952758bfe2d848f3d95331422d6a795c5331e564daa8d5c5c121ef2cd4d6b8b76a02316e45b448a58b6e16fc1ad8b46829f105414083e70bfe501c83e985930f6261c4c489930eba2054391893111c622940a781a89bd316dcd684d7d872246aa65dc5c1100e221262cd2670c36151c48896dd11261cec3d59b110ff900e601c8b0498ab03a439f97f72a65044e089967090f727940ba815b231d02a6a0b9499286d00e657780a910f600e2625c52737fa4aaa4dcc2012a6521ee62585c107ba17fc203862521311c6640398588cef20c406680c90b82616201cc0a90e3200e40e68407052619dc4dc887b0faa2d445b89275151921ee6be80388cef00e45ae829307f21f9c43d80fd2c066a32149d8f90ced00e601c829337e607344cd83df18aa2a0c9dc8a8a98ab101c5db9bfb16912ede2038c55169d266e5a98a8f16e6149c1ee91e685270a4c1fa803908562edc07e92670d62266a5dbcb5f1896101c8308c4f1bd225140b087b912762edc312892f16ad2edea2099a916750a4e01c829296132d4cc9f8ae0852707341498407176e17f45844bb7839a2a3a584ca8b30fa29da22cc54106b50a4e2ff840716be2b5cc3e8b5a80730a4c0e6803916b90a4e8088293249e2eda149c625080e555484181cd24ce43dc1498a83151e29dc3989756852707345c98437127e313c0b09b492132426c2db852105265f9465d892f16950a4eaaa908324ce43dcd4a87eb0dba196c31a842b16126094a4899e305261b7422c858918b2669222cc7eb36e20e1c4a684350b3a251422c893b070619046078c3b167140468088b5ca52706544f25261880e2baa808c5471c87420c36e8bb58e6e1e8a38cc0a90e322ed49309011039a390c94250118c361d1c8085285880e2d545488b750bf649d629386253051390e9308bb5039a390c5468627369625845418699151617ec293875b27f6221438785b92cb22a1a721c62707ba6b0c5b8862707ba6b0c2ff89610fce2c7c94a8e4313ce2b0c471930ca4c32ed492fd53f16b9495ec3c878aa3cf1894d5d4bb5976a479c548954116f1479e8f38b55327e2b8a8f3d04916f12ed68f39257039a189c5da8b8f3585495e8f3862707ba6b0c5ad51e7a3ce495c5dbc1cd176d495ed6395410fce4fe453b8a7d0e1e0f6c14092951c862eac4f38a75070e243c37596b9053d479e31391e7249e1cecb2c840728f62baa927cadf327e2d428f3d04923cd3156312860987ba17fc30492e109e6426a38cc71916c1043e08781492ae2072a38cc0a90e32312e0e68a848e3331545af8c4b015231545af862707ba6b0c2038b5b07ba189c1fa8ba70eaa1c64cc2524382c2313a625c62707ea2d245ae95491f36608438991f535961fb44c48c4b16ad2fc65f88b1ea3a7173cd2e4ed78bfa16dc2dc85bf150e69745404c558152073462a4c7d8b722d5a62ac0a9150a2e4c8e98c7d1dae3154d618adc98fb101c9218c7d16e9490edf4893d24233e6c8fed8ad16b5474e8e991e795ae64fc5a451d38a8e2b5cdf48b610bfe24fc4719801016a251449d8407189e0584313992d16be16dcbf392e1125e1ee438792df16ad02a60548aeea357202c85e40a981522c1263fc5fd019902a60548a04866f201c9ff41698a662ed2054c0a918fe05a431c833727de155c1988cd78c7242b447dc5d528f63d5a19bd86d0c4a19dcc018cd716ae64cc4c383371f3623ec5bc4cd78e7a03c4629d4c32a6e493a19bd803080e261c4c98f9b11724b2cc66843916d22d5456483870a524ae419b4b8f87b62e3a3eac5ff0bf62eb2054c16918fe61b420380a919ae31fc0b4986d0faa314cca9947b15ae6ff43214cd798fe05a4c3687d518a619dc66b91a38bf22d5a66bccd715ad3b5e3138c5499af6fa44a2893b28f6332ea078b6098a70fe43f99659053a51dcaec870f016a54c4caa986507222b3a3eac7d518a66fa44a2893b199617e466b4ccba8f662fca078cdd0cee338a3ead65928ee1c3c05a953118a502a63128ccb1dae6cec31c85d50b8218941fc985f2132261c4c4899307b63e6c4b888b915aa2b6496584390aba2b8c1c3839123e213ac56782ef23a635e43ea80a89daf596414e94770e1e02d4a988ad523462b3a665cadf16a20f6c2fd8ed698ff05a4665986d235618942038a0d141e17f494b8c7ea3575e045068a0f080e17f421b89451276617a63fc0cd381628441cd89f5072231fc4fe4ccb82d2332a8d1c52930cd332e203862516be17f41ef909d336637a484c85210a521c3c3dc85b70b8251ecbc394c71995461e7d69a5c9f6f6d2454680cd151d390e1c78baa97cb20549fe49978a5268ca3e9c281324d17de64e8fb737d112f620585fd31826cac2dc852907be189421b945d336624f47cd86711846222440687d282d32bbc25e89970efe05a42fb89fb3696280c5f285fb314228444dcc42b322517de0b484bd0bee10acc898b048bef12f40b483fd132e17dc58898a5338217e43879091160d17de5b098a5338217dc387901082d312f44cb842f0c726bf40b48a1113ee189c1ed9ac282d305a44dc8b1082d31f9c31283f9085e390c3879659340260545d498a502d22d52721c40733822b8c1ed82812a62649cc6b80b5152217e4a3b8b68897b265c2178639097a27e44fd8a0f080e17f4830987d37f6) (q (ReplayFast.packedGroup 6 0x2d2a46dc5f90b723c3c5b048bf88265504a3d88bf16ca2d2c2fd8a450a4e0a94503986503260e6c58c8233157d22fea3d841307ea17e4c9982a51326062c0c988b908720e1c58c82ef084a54545a647f381e2314a2fbc6392f1e2a745538aa50bf264cc2dc89931e1e22e455684392a822aa41cd839115266a4454d400595de00e400291df0bee104c31286390dfa1fcc3b1931b28ee02d445f8add169e23745b948bfb6926fd45709aef16a51fce31285f90b72426497a8c2e8ec72d9c5b19c7115b11bf631c8b3115a22cd44e285330a4e17f464e89ff1652277c8da893b21aa18fa2fbca9d152a2a9c2fb8aaa8ca72a4454586fd14f9164631285f90b720a940c985c915d62c4a1abcb172af62d52069cb1b2af62da2002c0390c7200140f240798c4a18fc1528993032622e45899721159d001601c954115de1d8c00295411992468ca3d84130c4a18fc4c988b938ad001601c93ed0252068c4368aef033a4c246259455032623c47d08929130e64cca2787f328ee05ec4f28e11028237740698cf5000a011c00e88db0b2222fc4e380790ca60e4c1ab544f8c7251ec2ea8e0e98972c7c5898b17159e312c5905309833a18e498d947b0baa383c0c98b1316364c245674763aa821d8cb2c94770e1e02d454e953115291d8e312947b153a2a5455284070ec542ce07490b2a8974d9ca164cdb89da06fa66ac5fd16bd296666a8a592ab2336aa1cd2390cc950ce129824b299e594aa17c79f0f42509e368938497034af45c05425a70a1912510ca9515562a945108aaca83b2a4c4f99b8f261f531454d523787da4c3a5e5cc9d179524be1ee8629080e6fa441e893f125e3e8447192371f1150461f5862927220a9431f900b09d94d16e04838726894d761fc95d90c361cec2a390dd01ce17540b8851b26ba137c26e8fe337ba6d9c23886d309ad4feedd487a0a7cf17f42ff8a8ea7ab17e454353c780722a8a5f0c7650cca1b743d14b838bfa17fc5c14a5b97c2296a5becb7d193a2e0a5f3c5fd0bf22f9a9dcd31b03c9231e38e83e9118d4ec629988ba997b17fc2098629054a4e4431f8051020e26247d68fbf00452ee62ff85f9177132d665e978b19694e962ff84090c52149cc145381b5966a929a2c3f537b6661a995c3df0bfa4c8e2dc911aa46f0704276c05109da06a25a6cb4d246d251e8248946a63746d40f34e579cae6182987c3ab2b494c362ea812337223752629c74718a54c261ed85f922354be61fc9526a5eb17f4c5c52e1939e212296fc7190be900e601c8aee94430fa451052d98f6a0bea950d47f051a6b5294dc5fd066d447e13a83752ee9444e42996a30ba500e601c8b04a013385476085b11ddd2e86d4a894928f12e364c499328d4b2e345d04039807229543524e4ba996588a5d2ce4b13112e365d28b8d173e327480499329e571b7ca6c4e4b8c2a238c7d6959727ea3ecc9da8161016a1ee4387851b0e3317cc38c4d8b828e5952673cc0715a9323e10497c698cb4fd49da80b5222530166028ae1151e3cac5b94c0590ee256460287c319ce53fccaa4c0595b250fc5b1495994ee392c545487796e22b7ca1f8a8c8e331854d6c859e8d4b1c649338c0510ee03f43589ad707da4a6cc48839f10561ec42158639039e576c8979a951006256435286cd8b822d72352c6390e3230140e79ad710ee0fb494d829324ce03f4358863531220e7ca4f8765085663b464790c90c426d2489783872bb6189431f898b1166159c93380fd0d6218d4a4f929b0eca432441587a5085663b41e9877f352a200c7278eed1d823b6c35285d90b12161423e833f1bd63ac4106911f1b16212468e82550d992566d9289590b6e584cbc349598e7e18e47278ee71d823b6c2ec853f08a653947678eb134a2256243bdad701fa499c9508c6510ed4a861f69ad724ce03f4860876525414ae629f9a9ca5431ac42159c8698cb618c3848c649b1746cca4a4c5198a22d3a4d9c0f91b16190495083bd13122a0c56a89b316a54ade545936915b94a6e21580fd24ce4f1c358828d31d932e614e9b24996b18fc4c48fad166a2cb456895fd166531062e08b32980b00e45954c03996a32e4d078c4097db28ac5f68c03341e3012526c80b14990cde2e08336a4eb6dbc4174c35930e26247cd8fad252a30d4646525fb8562d22510c62735791c6638c80391441479e0e189e4a357201c5064a2194422caa524c5b9150d28860e78a84943b201c40a8a48942b28745108c9d142943de8e98b409cd32c8494d8b1a996f3eb447183eb27ea565c43a80b502c21c3cc864a5fa52a2c4a38cc719007229560e98b2a92c33eb48e9471980721c642ff8b490c4a28145b08529082a479c4b0936527fa2b5c403925e92c325843138a5513fe280c507841d2a923e6c73e8e631419295652a85c1235639a45a89ad7165129563bf84150bfe41f4c2c875d0ebe203452a8b3535ae032252ac6270bfe18fc4c488e326d2567495b4961882a189c2ff8a55169e282c52f852926ca4ff456e8815100e2c7c4b08b7094ab629452a98a094bf2d3cdcd8a0a8e3317fc01c927516c2297c39d98732092596465b978b0e31297e5b084e314be16dc2df85b916be2d5c59d853f06b5297e2ff841520fa1d7c3ae98590efe201c40690f714be053c95b50f78c4e1dfc9b490f7256f189c2ff863f1312) (ReplayFast.packedGroup 6 0x2a125fbcb55114a2a42496d3e707da24b45fb8cbd1bbb2dd49c08a8a997b0fb465e9aa51e1e6b2c5244cbd9522404465e4bf796e62decbf28f0e925b18945538aab155a29cc552892d2aa1194e31281d927ce2fdc64294811bba194c2db85bf07d6364422c83572a92301c7d090a3a8aa2c7a6c8cb472af62c52642d3e7154e2aac5568a7318c262847878aa10a4214b42db835b153d312e82495412e7a70cc5fb97511b212fde72799330b72261c6ee8f9b154e55445564a59a67a0eb43128639360e2fdc851841905de312c470898732662964d4b93a302c24f9c3208c852b2e27c49d88a8aa1472fdc312859129023e842fe89872057654c3204bf7954e27cc5558bf715592c2600290c116113f0e4c389891f4249fc47181bf28d62a445bd8191031e0022522d3e714893e962e08cbc98973e8493f9501142130be31f985f23c650a45a84bcdb8362d3a5c0cb8115552ede31f86430bfa3212584c00515de00e45db8b0917ce2f3420994810bfa07646178567189655ec0c9999316f12f365548a9b15562ab4206929a961300e45778bb70c722f344c389d51612078a727c0d315492c263128b090c0224bc2908e4f290217f431f985f252e6ca4bc385b70bfa5134bc483e934b9393e554996915552f367d08f9b0b222f345564de9964255ec5bc4ddd8826189431f82a5130e064c7cd8b1f2aa22c92642cb730a66283a5dbc039033a0014577841f176e48dc0ec956b17ce2a8c2098c2f0ace312c0c98e0904422af2629c625154e2aac5508c0707d670ba625cb21164629f42e085fd282130bea3d860117760a944c485c903263eb47348b2297cf42b4d924bb7800a107c5778039161248dc091956b283a16447d0898716be17f45b7d85f16b92d36da4892f30be295a584c19d0c7242b42ea947b1c624c3485a4a45925e1484312985f0c7e2ddc6f48a8c90ef2ddc43b8a0c92c3654c497c625255619042fe8b768c0364cc312947b0c7e17f45b34591a8aa64a44fe44f387da5b9a119c3ad07da57d41e7843e800b2cac0028aef007218e411989610b2213cc9d181e489e72bbc5958961148a08cc01c80050b2242b458492f50b7e16dcc6e83df0bfa189431c892f2f1e2d3459289fd162a29f4a0f86010dd21164b99980118d613cc1ab4b4d87ea0f7cabd945503262a444779bed245924be5778b2b0466258401c80050b2242b45228b090bfa2d345b7957b159e24bc53e4b6f8bfa2b8c4978a90969b42b4584863926360d5cdf88ad696131fb45bd957b16460e8c9d18a8f0bfe0f7488d86010b7e3e2c5a2816128824bb41fa8b08948b0014119803915de2cac4b085910c72271c01c8aef000a2cac11989610c7253bc2c890ad148a07940ce86392636590c5679bf1162d291659194551f4224f40f29be92f1e2b822c8c59116be31f497a4591948a101ca9f9541358e16440694a458c4a18e4c7c94ef16be17f41ef8a450b6e16e42df8b1b167a51540c986e911de48b47d683872bda550a522c5fd080e2e0c152496184662bbc5958407000a189401c8639148a2ab45a68aa5215a2aacc6085b70b7e2a7c3748c6b0a42258454a978f14e60d6c3048aa092c30f7c2fe9be937e224fc4b08aa0969b64cc2dc899311726fa454a953f31822aaa522c03904662cac002862515de18e4c7c94ef15562a6c5228aa50fda2d342db85bf153e1ba4b5b8861075e200c54982211c9d29161ef85fd080e1894d0642339656001457780390c7229145db823316de42b46258b7697bf493c5464b6f95de00145958039148a2edc1198639185e2dbc5bd8bdf0ced2dbe8568233a8f64bd4a3d8be716ee2d945bc85f9326655ec88d98592f26261cc0d8b2107ba0f6c5068387151a152c1198b6f0c3e7044072974e97cf2f9c5b38b7b0bf219da5f3d47b0c722f9c2ff85fb0bf22a1c5a58b6926ba201caee8a0697cf101c3129793066e18fc1528a111326064c45c8b2537d263345718ac9046708cc7e14bb780722bbc0028b2b148a18e45db8be7185e312e97a81e50c724c6cbc78b5137e25e22617c5c125e92f9e5db90ad16bd2f7e2ff9b4926362a3a5dbca4528f62edc97a8b5e976f51ec31c85d517be06747188b8383262c62522c625155217045a68aab215a29125a6c4072b8d29165548aa5326626244c98fad11724fdcdf48aab152a0fe439e8c84938f5e3c0f2499b965a56b458948bf917e54fcd6398f911bb2c4cabd8b36917f2ccc45f90ad1659236e2fd8336917f17e4ad6833716262f7c59b45f787ee69fa002c62515de00e400285f71656101c46d88bf11ba2a2c5b98fa5268a282c2db85b90b7e2d8c5a08459176d237620382950c4a23742db85c10b7216fc4e3899b0bfa0f7c83094e72ae66fec49f946b037e14844718fad09da3b5c541499b951e2ddc5a285ff1f4a1fb44cd8a0f01d252fa4e3c5b90c4a2eec9d897e521462a1a46ed2f515d62a3a45fc4070c4a29cc5c18aa7155622fc1ee9061268a6aec603893f0b8216fc2908aa11f5a2aa48e98a9e91b72cac31c978f117e236c5b9932b16c5236e63e92f516ce17e4c999793319e3c3c4c98a0f0316064c5bd88b9164610e4119902b158e0e6c5bb48bf880e18945f38aab154a0f7cd0645f7800a2bbc01c86390bee07923f9ca9d28aa2c4a2fbcb5b0c725e3c2fb8b2b0fe622fc46d8b6918c2))) (q (q (ReplayFast.packedGroup 6 0x4cc4bd82fd000a03f43b793450ee25534213903105ba0f3431c81e9051e6c94022950d39190116a4f97c11055006e09982fd000a18e4ae681330c4a0bf40028427003615446ee804532a2042c14483f5317a3ef47dd82dd294e01cc35a8fe723ba435cab0991f273e53840a28321063e3d946a48f071e8237dc9258f5a808b0bf40028427008a072c2f885511bba006c0998639190a21dc1278587079a0b8c4df857e8b0f27942138c8510ee072c2f885e90bde377431c825105de45442c3874b2706116c48285d88b0f38048348237028201ba128c5f10c720ee4414825107a60b8c2bfcfe71fe653a41ced7870bb21b22128c25129a2578c22d914284a317c4625914320d21654af9424f8c4a18e42ea947b176638c47a289870b6232d47cd982116c1011600d8625073a01141fa810a84572ddc5b88c0716a1042eda499510143190403dc9891f5a015692f8b5e808b006c1ce9b49038a154409982fd000a0154177954d073a006c0998551038a6d2402a82ef364a0bf4002842722a2065415e863932a209446fd836905c20b747f38773051e1a4cb0684e1003205f455e807b01420cb40228145049d02860be9a05067d01160be857f065a01140a3824e80f70d0c09481bb0bb2161c23e8fe324b634746d9804900f622f43bc91890456042c0508d6e84a3109c177915107aa0a3cb0696652c661f84332823905c226fc832405585fa001421383b91816015412882892c150946a4899e30c4a0bf400284272fa6588cc03810f02c24f740cf852100d21904128898911c63f8202ac42718163eec02a439d8aa2006c17e8005084e321443b839d079a0b7417180690d6a581c928819501be194c0a4960d1b16643c0198c4b06790e7617e80050266006c2a887df0c2a321443b84271bba19541778197032a454470080df1896587c5d08149073a0cfa43bc6390a821764584465585fa00142a88ddd0266006c3ef8c85084e0ee4cf194911816601cb1180172ae20584034825105c2673c5c38fe723ba3124a6881a90b1e16544758b090caa13544f08b848fbf321421386390baa015458482ef032e065486d80df051e0524b068d8b321e00cc625833e8aa304ccbd3401b82660bf40028639215a1754a3d81e91baa1f7c00d405587724a7a00dc129215a51ec31c85d503760af46ee99511e8a335c02a8145028e15446c78d4f08fa028400d807b1196042a3efc129215a0fe421382bd0c36421443e872f1bba1f7c9b98f450d2621dcaf581cb1c6216c47b9888d128d21de7a28dd50a02141427f86551b1e02844ad44bba4ce0b4c3b898ec82670fb417e8005084e074c21f863902660a24a3e958d0562523c961413397ce0fb417e8005084e25640e1811b01fe074c21f86250c7230144f294d327ce2584ca98877131226342e088d5026602d425d89b2826704cc50a44bb9db6176422e861502fa28e425d85170cae433c5fe4a3982fa109c196831904266b6c8a8874a92b30fb417e8005084e074c21f90c112b2499c807934520621a5ca4f95692922678caa6821901e638e4a9e89f492b30fb417e8005084e074c21f8f6f12b228e41448e4d21ea51f4a538fe7273d28e61989b490c4a18e44d9c5571365256617e8005084e0fb421f8959051251f43a294a7329d25667b782fd000a109c0e990c1233e072c2f785e90be230144b08877131226342e088e3116a28e405a8a15187225645474a39b2a621dc9f386392d021c3c6538c4b0e96116c9c198d30b3e176426481612a7a3f849628a0a942b3eb4471986f1472285261cc98911c6261c7cd85ff26aa4fd461c929518b53016a3d8c051765467e31295692922678c079953d252e61bc31f89871f36284494a89fc9edf074c31c90ad0baa51ece4190ad28f618e42ea90c110520fb417e8005084e074c21f861b210a21f4397832d26e6467cca98f731eae38c42d88559291e3d1423e901d0d6612cc7b7519f87da186c43e9085215a074c0e2919f09fe654c66b470587f21c14dba534587a60bbce45533daa0607a25d9d933280e2eca986d4cb2ccd4c26103966131a928a6514929514694bd611886db04f54a7ecf1966718170f4cb654bef884e1e843d182d3294e4e1251cd3f5309228e25c2cc0d170a302c7df8bee980b26247d68c05141e21dc5038995253d4a6ea5390d6a49f046c08c842704fa09ec16782072f453f8653a81a907ce2aba6eec117084e4074d138d9185ba3fa47f386b323d532f62298904990b045c213828907ea62f407494a7323d312e65396369743114c32990a90a3213748e596370e962ff432c867d02fa05d4c08960d2ae124162a085f12286145c0a08ca709a619f43a546a39baa363c7b98e8d31de028402986a3120a08aa5c0c28907ea4e6a584c5412f0e3b6a52cd4d505b9251e35c9a26925b01ac5d04653851e3f82119c1931569001600283ed0c4a2bbc01c863916120eb499e8653128e08cc86081d91cc64f9c1e7892d326618fc72785b70b7e1fb443586e91b222a7a496c98713123e845c0945529024af453e42338c7208cc0f145918cba1964417423384660fb4b738e4f3266261c7d08f9b0b222a6c94a8aac8ca700e4577800516124cf41d683ed0c4a29640948c4b0ca6106417781d927ce24b42b38c8508263f0c5af8ddd0c4a1904290863f07da50a45fb9aa53596) (ReplayFast.packedGroup 6 0x41245dd8c5b00d240c443485b733c6524498683d7199626247d68c9110e62a3a648cfb318d32cd45bd86cf212d30e661c8b8698b70bf40028c37022e109c94f82fd22e6001261cd2bd158d30de17e8005084e18e460cd5c503d12cf61738b3d048a002cb358c05a4320cf25fed7ef29a1131e354977d251247343b98865098e13043224bb3a1564282480cd4f1ee63c244808e8c974331a4bff8ab897235994b334a5f8c72174c52f8b45164e2b4ccf08b4097173e6c94a8b1a970b14b460c4b4d957268ac58a4b3d8dae4a2435782e69613678c8558a6d84320cfa52fc5bf2ffd29662a086ef01224f2c6d24a39959e4a545714a1594be2cda4d9c5b90b7e2cf24bdc2072ab5258608c811b2fb261541d78218928f581c45e83d32cc91f8681f94b28c03450c0e545ed905224bc4a3401b85fa001400d94050c0207340e987e1364a42b44bd89a70bda1704bc48b5119a22dda2f6c6250036180417e8005022e074c3f09b25280a07344b09293215a25ec4d38edb215a6d2417e80050c7216dc2ec863f201617b24d3c427051250c41fa9c77317917b62a690ad189206ac0d480b502c2052426684c31fc61e8ccfe828f0ea202cc3fa85f30bda167a4bdca911f6e29fa065c0cb169125863128829125e251c8569b4912c23dcc2e08c41151a2d445bc8b77334e55224b0c5b7383e18fa4a3c6390baa51ec7b9492fa1da269c5bc47e18c02074c0e682fd000a006cca492f90a8e6c949f38a4513123eb43f08edb0b823104bc38b77172269723f0c2fd000a180408b892f008a6c9400d86250c7216dc3f085d8808b01140a947e18c2a114c4ac855f0fc2167c0b097c310061974949854725f265240e981cd022e501421394cf128e072c2f890a9016a050406f823700de0b8425a87551c72673c5c54947a06225ec52c46018c0232e400d894705fa0014a028625364a42b4da4888d383e19024addc4f07ee186416e82e30ece435c3fa943a928f180431c892f053a55d2225d52b05de0fdcb1c844a925f006c17e8005280a18e4414895b3649180617e800500365014312863903d243043008947111a707c49749478c7242b41ae85d528f603e44a383bd1b1d180617e80050036501431c81e921824be441482fd000a18e4300895baf862564bc386998bb23b6a300c8290c721754a3d86011ee6261c4c48f9b1f5a2d845af92951cd21a624acc53f362a4e1495c9b12928f280c541936915a92356e2c8b5091972a0cacb8b52917b52f4b03488db65a281243bce250b623cea3efca8316a22c5cc638b288db71dace25465580be024a30cc3d3191e47aa2c3c05f2406581c2d098d489773caca11444ba9e2588a1ced7c30cc90c8612992191811093e53a8abb285a2aba100ca531ee612ecd168c3719222714649407d87ce17fc0d4401b85fa001431c801b355201f408b811904020cc42ab8cd7169a07a44c383f72a563e6c1278e7084030bf4002801b355201f408b8639040207a4a8194d313ca55d2100c1c300fb0bf4002801b0c7201f41fb81cd06426c9430c947702f6080431a80fd24ce403c9a299cb0ede1dc4a4f9567105643243f08718840301f4d92947705fa001400d8321039a109c31c882904022794099839d0896036c19885570b0b3d9c71685b11e81112e117808900dd0806d9282fd000a006c03e832110525f0c0bd9477039a0fdc2138c0b0896559c144902504020b741598359067d112e17e8005084e01f400d8321089620a42bfc133089d15462ac8a531ead113e76d9a1f1ddd112e17e801b364a159c31c85d908fa114c2718005084e01f41fb83211816454441497c302f604cc12482bd05fa3b047588deb089e00ac724844b0412252c3328779046249bc73d44bb8c7211f4cab98aa86435114a95407d85fa001400d9aa90c4a109c31c81e900fa403c0e58ddd02a620a419090ad13ca5f0c1ce84bb02160a241fa98bd323e4f4c97844bb8bd2109c6428cbc873b18e41ce43218c721754a3d86c882a70e84b5f407d8c720bf4002801b355207a409482490c4a07140229491364a159c856832101fa499cd5c876f0ee2527c415874b0fc21ec40a99b490aa2138431f85f51db626242c285d911c611f40488c5100fa7064773415390561ec4a4f856733c6071431c81e90252109c271861510ee432438c815327ba043c28885970bb211f403e4321b64a0c8425d45518c4a170462097bb045512ee17e8005003601148568427181618947dd810a86436c9417e8005003618e4d5481e910ee0c843668eda8643185402288292f86109c2ec809108a637742698197194e19120cbc6db0dce199203ecdb91a3a01f47584045845a49f40cb83a1032a0a3c98480168037006c02281c305fa001408d81170c726c94a3b89e501b609461989b22849f109c25d80fc808b006c0e782fd000a109c31c81cd008a403c0e5824f29b60a741dc88293492581cada82510662155c5338f671c5a29b4783425185fa001485681330bde0fdc31c944d04a214842ac963b0b6e7082127c427201e04cc0e585e907ee18e42ea947b1c623d142d88f73105226fc177937705c2454411c836b046e700ca7894f2826740746c882e0808b18e417e80050036073caba81cd07ee109ca6d829d0772302cd2495ef22a20b7494d82e280370bf400286390266573400d900f24ce)) (q (ReplayFast.packedGroup 6 0x109c5148321201a30145338c0f140130564ac90a70fb60bccaf14c058c7214fc2e986a536e21b446389809296e47ac3ed94d09453189431c99cf158218fc4c38f9b14523b6cc618a66975718e486a97e5202216e41ef8bab16352fb6af49a4c92c3540c1fb994912c22fb439b879c8d4b18e43524a5f8bd64b72352c5d3136660b2100c20124ce0bf400286a5022e403c213801b299a03f4a3a955533c60734855953520922eec64281d303de1facd4a93452c160f34b33833f070e481c6029a2f14bd1a9600d820124ce0bf40028427299a03f4a3a81ef0fd618d431c86a5075e6aa4104953510d607a40bb81710ba66934a6b976a8d4b080417e800501fa11ac1fb950317da006c93382fd000a109ca6680fd28ea07bc3528abc97db109c08c811b05a65e8a352d267201e525481884c888d7006c17e8005084e18e473181e884030bf4002801b04020bbc235972703860112235c01b0c720bf40028427040225dc23581d332220e8c7de904917da1a9460a85d30dea1fac0c34c158a8230542668eda982b045c0a48edb01c6035c429960d387d2fb600d904905fa00141008fbd12ee18e4213846b03a62af41d18bec980b15049038a6d09a52fb631c8ea51dc21a9476d825d04b2174c68e8e490a8229b60a0990e92ef0bbc21383f735ca4544b0b446b87463062191c8590679080617e800508d6006c10083af075a412425786a50646217c76d4323803641241008387075a0ebc23581cd05fa001425786a512ee540c21383232b9e20bc26482cf064912be144970a86470804235832305fa0014b2481cd2a06006c1d783ad070e412435284af30aa25dc41791b900c2402442b8eda92ef1894ce789770c7d12be00d820105fa001423581cd0646540c1fb83af084e18e418c920704324cb48a8865d0cb2164443085d3095e450c0e581332ad26042257c4af0ee60b84928900892ef264c45c862508722fb2191c01b075a412442e832f29860c8a235c201003611ac42f82fd000a18e41d681e9190a412419146bd822e109cd1382dd0d520a443b946a3acd60cfa235c46b05fa001431c801b04020eb40f48c85075e1a8c4308591239a045c94582e107a60f34869800b2cd629b2351c2fd000a18e400d8201075a07a46428117075e412421385b70ba6150435e900d0d460504ab1956109860a4432c874b0a311a8e0a484d3016a481c351882f9dc26f6468e46a397761a8a35ec5410b6e321408b8427344e0b7414886bd0282130c28c8fe70e951af608b8c851776052426480b50d472e1c60a8625189206ac80598f48aff00d4bd844c99a3a5d54770446b85fa001431c801b04020eb40f48c8520922174191c6a51db5080617e80050c7215fcd54820105123214a428fca840315fc00d90490c7211ac1fb81cd2a06080419186ef0db21b942e9846710ca20bc17991cb2ef60cea191c57f05fa00142359503040262bca6996492fb208bc00d863910d6589c2e942018036412417e80050afe6aa423581cd0d4a189430e83f7084e1fac3ed84c90dde1b6442688590cca52cc26e82f1064657ac0dc80db045e0802264c01b0fb61fac82482fd000a15fcd54846b039a1a94a8183f7084e132408c811b0386532cbc683d52966493c16982cf242a1a8c76d46a58c72435480885b908161d8a351c84f096e1af2264c01b0fb60bf400284c910d220bca9c961c89930bf400284270036412462587db0fd6187431c85d30d4609d413e82310992130cd2c46a38c720bf400285d3084e006c82487db0fd607341fb903f29664bd426492c288d715fc235863900361bbc2dac5d313663b6a235c57f05fa001431c9aa903d2045c00d90491776109c3518c0510d6218c2db85d3100602446d292f504f602d406b882f045e005c3d8846b0396465431181610c7e262447181a70d4a3bd4548446b8c7207a42a085b70316071428884d308d618944bb85b4980b1a8c82487eb0fb6312c602823123d620bc43485d3012208bc6d2827d01ae0cccbd14c0584f609d40a3814101225fda59ec0df0ca51a8e0459c628aff0bf400284270d460fdc2bf828901e2537ca61457f8d46540c30e81cd05fa00141fb801b2092109c398857f0b0e218c5d984c705c5161e2c894d107a60bcca9c82e28aff0bf400287310036109c2c3884d10b215fa482c2e105ba1aa48f5473187ee046408d94f11c95161e17e800500361fac10c84270e62161c55e88cf9d4a233c770473184962af2351c2fd000a18e43518c852c2a07a2351c01b20920bf40028427186e045c3518731039617a448284c7167a2ece1e983cd17f9241617e8005186e045c213801b0d461cc40e586230bd241245dd863910d6218c2db85d30b2218fc4c48c39201a1ae44828245240e59ac19e47318e62678c8558c0492030f4c1e696648e63218c2c899e317651a8e17e8005186e045c00d81d320922eec4188427057a18e43dc8c5b109a216435190d52fca5f9c5b046a3977606ec35181cb0c461cc2351c6a300d24132351c1290d4605044804c5b80361f6c3f5863918b616dc5608869105e1ae4125927104a5316e17e8005186e045c2138c5b0396188c00d87b903a641245dd87318c7e26244c98fad117232443528a7d17261cc4b444c3985fa001461c82dc99273fcca8b4c3987a60f34a198c3898b730dc00d87b903a6) (ReplayFast.packedGroup 6 0xfe41ea9ac1268a072c35287728b2702a4312813705fa00142bf928b022e109c16e86b50036164c928900f03961dcc08586a58bd2329cc11459385fa001409b857f039a02a494586a532a218943aa859336921904310c989131a238c7d688b518a21884e0c878a8c432b545a98fbf1505164e9458117084e0fe4a2d83d52c0e0bc49a2800b039a06047f390a08aff0bf40028291026e045c054801b084e18e42c983af0afe5354104874d02ee0f4cc1198150bd21c140e5457f875e045c02287eb0fb647ac11886d90afe112cd138091239a174c434459385fa00141478291015213841e683d3026e045c00d86390d4a1c941d188850c6a07348078b0933c642ac32e8e75265a4fe43108592910b006c09b872501521a9431282fd000a042c0e683a3022e109c44286591fce689c1229251001659ac0e58e750bd24cb4c11488585220f341e98117084e1d34c11872d8bd22c240e5472581521a9417e8005022e109c0bb83cd07a6578cc0a96691722311a352c01b0fce05da2bfc81b24cd05de312810a826f0bf40028427026e15fc0bb8289346a1cb4a0441778152006c17e80050afe331431281372e6a50144468177369219044c38f9b142a28e4d1986a396aa6bd45bd4553a39a218a225c2310db209ea09bc13705fa001400d857f280a02a4213888d08960e8caaf8552889715fc442813705fa00142139bb3089656d209bc0a900360bf4002857f198a501431c8137074622342a995a703d1154e17e8005198a1dfc418897702ee6d2451484bc82ef0bf40028cc518f504de054801b05fa00142bf8cc5280a109c31c8725111a22140bb81370aa616d44bb86a50dd21a8a4bbcc11155e2b24d198ab68d4b3224c0786a48aa72ecc4bb413785fa00140bb801b0c72154c09b86e912ed05de08d811907ea569cc05905733f6553209bc2fd000a006c66284272f4e0fdc98b873102ee529c9769635284604da514c6250c82264c45c89871f362854a019a33164925de1e983cd051202b4af1879a910b02a400d82fd000a331431294050efe20c43dc87e7369219044c389891f363eb444284bd1f7a569c50a998f2fca31a454748858c4a6d2432089891f5a612c5bd9a33166912f64fb8ae115a212f45714725815222343928ece8897240422547258152006c17e80050afe109c290896112ee112c17187550f264fe4da4852100360bf400294050c72154c374886b10c616dc401888516c1112e054801b05fa00146628625280a109c31c83d3079a0a2414781e9262e112cda48641130e26244c98f9b121e22e451c8a1507b610e421b95e70d9e1c9464a4a01b8b62aea4bbc01b05fa0014662852112c2501421386391202582443782e31f7a1d54d63953d369227fcc068a1092c3189400d82fd000a3314a0284270f721fac3f387db3692508c32082e3130e26244c9828905223e6c7d688b92c2e28e450a998f07b62dec3678cbe8d47174c35148b19eae38b42d48f4090df109c00599e32c0e072c1e983cd0bd207a40bb9729067d1a8e4d98f568c0371b41de8d768b6b41048b0457f8152081e1989b9c8403407412940a980360bf400286390402081c08b80a90dd60ebce2783210ba621ac287c7eb0fb647aca11928a86672d14a8c8a8086430ebc3758547012209ec9c48a592b7502a610381cd0402151c17e8005022e652400d84270b6a02a419083a30d46558c1e983cd0afe0264b358a6d067d0c8619080992cd65f24ada432181c600d40198d8b067a635439b87db329d02a62da801b0402412410381cd1776151c17e8005022e65246629405084e18e4374808d010e02a41c383a30d46558c45e83d3079a0c8419982e10f3a407438797cf099e0cfc2878501302e17d4311860121aa5f94971840b2021180631f89871f362c6494a8b6086670bf400286a306420f341e986e90c721dac4a482d11e560864724833f2156385476d8ac10b526862190c8572dfa2562054c2fd000a006c10082070b6a021c37481cd0a8e045cca4842706420ccc94595630ece45d405488628b6b081c10082fd000a006c31c86010b691f862458f428d471fac3ed885b28461e82300c547022e052407181cd3292109c37483210c020e8c3f084d909ae481c289900d0f3a0b744a483d3079a1a8a3f0c3a30dd2215c4ac90a72dfa462c28985ef17da134a300c11706421ba42a38149039a6524213833305ba4074269851337c50cce1e983cd29aa2e44af192070c010c863ed8958840f006c100904905fa0014213863906421bac1d7820708d6540c2e987e1012a046c36d822f04ea0824199886a8fc3540c1d78427288e09f413d8231045e2584199c7db06661f82103c2fd000a0804190801b075e1bac82486390a7e081c044808f08d625843dc87eb0fb6508c3ce870f18fa18945af85fd116221ba4b0d8af35c65f62103c3af0dd6109cb61944725ea09f41178207198e0fdc927964929965f643ed94b28643006c19083a305fa00141009949198a18e44bb809b0dd214fc4ac90a7362a1f6c17997cf2ac207a41fb8961067e06bcde29ba5145925de31c85b508d6540c17e800507ee006c19083a30402652482494050dd214fc8539b1517de4cb44178a2886430bf400282013292006c23583f7182a026c31c82fd000a006c100994908d60fdc60a85d32a061cc44bb9049280a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e9c0bd94e31ce90cd617e80050036011431c87ed021633140bb83a3075e21bc8dc9a3d0022109cb0583d310be07a40bd8e75115a481c3cd8ca305a20c862648ab882ef042c17e8005003601143f6817706820cd408b832100220cec4f284f506f70214117806e8677045ce2786eb2e6a1fb42138c0b04520b74034819f0ac205d42a3833d04c205240e2971084531fb41e6861906765a8c9ee8228866b0bf4002801b008a1fb40bb83410c0205dc00d82fd000a042c6628045084e18e40f483f72bea256c1e994a68453266413d417782160bf400280450c2a006c66294050fda109c31c8177022e112c442837b039617bc2359b3f313e0cd422994d505c6558c3aa942305e65a8ca5383d70452189455e982d0b7e2d345938fdb168d08a64738229169911ae17e8005021618e400d804502ee045c21387ed089622141bd89e5117a1b6c0e585470b9e00442358737265a4e1460b833d29aa444c2c69563194620bc55c446b8be2450cc1e953a86f70bf400280450c72006c0858177084e1fb408b844b110a501431281cd215a582c1e68bb3300e161c43388bd2ae216dc0348253339e18fc60d8b87196e26220bbccc502ee0a7614e81e88667157c9c241778c2a1fb421381e902f6540cd248731067a582c9038552826f17fc2fd8a82821704dc17e8005003611ac02281cd0c4a045c213810b201e65440bb83a3075e582c1e69399369203f432087550c4105de09b82fd000a109c00d80450fda11ac0e681170216403c9a2817707f21c141ea410b826e0bf4002801b08d6011431281170fda109c08583f92cb2185c6538ca50e9a40dc344928b344e53541d79a7724a2592c9c1432bacfe262209bc01b026e131c71d82fd000a006c022846b022e131c807813707461fb4cc1887b2ae2109c1d7960b01fa0b443b7892d0a4a0cac8b384c908b615ac55c432b808a11ac17e8005022e131c807801b125a04dccc18525084e0e8c1d787ed10f655c4b05837b01fa0b440e697c328ea116c2ce832b0d221c3c25386bd029202d419946bd8a421af2253d7ff094e37d46f18d728d7b38e45c38625215e3032292c4530a82133a263c01b026e0ebc1d182fd000a01142358117084e04cc26385250d7a217c35790710dea072c2f79b3e8a4b0bf4002801b008a11ac09b83a3084e045c09984c70fda15d41d7852510f6218445e91cd0b22689c10c805f105e2ae42df8eda8a4b0bf4002801b008a11ac09b83a3084e045c09984c70fda15d41bd83af0a4a68bc63981cb05c205040a38fe71925149617e80050036011423581370746109c08b8133098e1fb42ba83af0a4a14844a3882f170a2ae24a3c61506320cac45692071952167a292c46b385204dc00d885705fa0014022846b0746109c08b8133098e073480482fd000a109c022801b0fda0e8c2ba83af1816582c4a38e75105e416c8a38524928f0cac456990a8aeb185422e817d33c6154eb25859e898f173c2298541099e134490d86bc835319044c38f9b145228e209bc2fd000a006c022846b039a074c08b87ed084e112c8568885026e403c9a281a901fa5334a3a8c8f2a6a15d482d41a985fa0014b0583cd29aa2eccc0389470676578c903957100d2058412999cf170e189462481a911c6262431f86410b6e1484c5195c0826f109c3f68117089622148568615098e04dc1e982f118160b740e5822f0be2005c06f80b2826f109c3f681170896221409b817528820cf419d83cd05ba0b8c8398552826f045c09b857509e904de213915106760ce418f828f002e021409b4885822e0bbc949963909eb2cf400b44c7898e4a2c1e983cd09e9131e26385528897185422e817d2c662404225859f0abe653a235c37b08d60cc4da4862501411fae02294772cbe1894da4801b0fda0bf400284272bea5fccb0497d9268a4ddcbd085848c03479ca69446b803618e4022846b289215645298ece89eb53445fe85912991112e22e817d2c12595a1bdd0ad008904dea5d844b0ee502a607c8600808b0bf40028427003601141bd813725161dac27a80a90c4a269c0e6807b0fcf2ea431f99332fca2d2c5438cd115b11a8e32089871f365ee42c2c6a315c5143eb0395630d4a610ccc544f587f2529c9ba93f886f704dc0e680a905fa001409b8045134e0dec00d83af022e713c28794d504120a4421383d3079a16143a8833b02c24924375828f0c4a18e4be9966b08f613d40a4854d1676174c4d997fe89eb6d2431c8091028e174c4d9863f09ea262447188ca8b0b55048228c4724890dee09b81cd01520bf4002801b026e01144d3858536921894662940506f60e1c1d18bab0c7e261c4c98f9b117210e450a47db85221d44dc6918b28466db48f546a58c82261c4c48f9b11c628e4514824e86f702a409b804505fa0014148801b134e161435283cd07a6501408b842717662404b3395e30e5a0dec168879a8e5b6d24312801b05fa0014213858710ce16dc392c07b0c7d1a9617e8005134e045c00d87eb0fb6143c4b0875128461b44b074585879a0f4c08b84272a821f9cd6393f9248a1cd4396404585fa001409b80a9008a109c14483f5294e045cc5e991f1f7a6ae4a9c82dd0d6a654480e87732a2a6b040a285848b2716c47b3457fb28a0522022c2fd000a04dc08b857f251602a400d8593008a05dc21382dd0d6a) (q (ReplayFast.packedGroup 6 0x282c19d8b632746512458f8b41032614bc6b6433bb266261c7d084f321450c7e022821304c20a7418d81d9003613cc2fe8629063e654c4e28d6d159d0cd67278177335d0c7e3148193216a683c567431b83b218a418d8987176e5f942df944916890c6e7d0945509e62c8a0bbc41702ed0a7600d8aa284c3006c31c822903c9094621082ef317508a617e8005198a0112109c0452a820bf4002801b008a477c1fc8c1283d31c4c4434045803601145f39b490c4a05f44c489931f5a22e40cf821303d21bf45e6972115c2111456a4213803618e40f281e997ce0114da4801b02fa26247d6819f130e3e84a2a81c905fa6a3c00241c9962e2b3c98a8b22833f709c550417d8c4a30ba03cc07902eb10242078b12821704dc312863f130e26247d08f9b11c60354497835728aa506c5cc40d5954229cca168a94808b0114bc386390d32011617e800501aa18e400d9b25236a0794d479aa90166114c2a0819d13ca3f8c02285b703f21364379867f0cfa531a022cedb01aa0bf40029b25215a18e400d91b503ca106c1f6843f01666a3c0ce89e51fc60724071813b016a15042299aa902fa042c31284d3203a0b742648b87008a05d40d387b902c239d20bec0d5364a006c17e80050c7246d40f29a8f08360fb421f819d13ca42b40598fe30392037c09d80b50a82114c099806f09a648bc33f867d29d21c640b093e70c4a069c31f819f131205f47d68b7c834f17fc9b381a68393150422990a90a32052426e91cb0e9619f408a86592aed04462a09c7881af02cc7f1854102920454d78801681670a3c08884df01ae02ca0e2c541215106a608a8c16833f18fc4c389891f42238c0d39455172d01163128b87339e18fc4c389891f423eb40228fb328aa2ffa0becbeb179e4dc45f44177881e2c92087c6450ee503ee2a080e3011a1464c8084d281ab6c9431c801b03c605ec17e800501f603542db81772f0d035631c801b03c6540cd9281e721820bf4002817b01f60674d5490ad01aa043c2a8817788a658ec2ce85ef0abe1fd4558410f88360fb421f90c135521764229810b021e19549149ba502eb4ce44a3410fa1826aa4264882f0432527c087410baafe1a5c919867d2286225207ddb25215a042c31280fa821718e400d81e721826c940f195031052067417e800508360fb421f90c1355242b400d80d5021e042c76d410fa1826aa480690088217042c17e800505c2573c26492192466654cc13410ba3ba3f9c10c9ba50caa20ba07dd2972f12478c2e09a0f16ed035631299cf0c7e261c4c48fa11f5a0114a2a8ab480f73a54686825d1d6d01165e48bcb178d006e00d807b05fa001402280fb084e0fd414494a70216045cd5c89a7317a0b74c8f86b501c20354087903728f9043e144842705ba1fb408792c1045e532a087cfbd084e0fd414494a72a720b7435a87ed2c0e582c81b8013349a3e542f785e9063e21942e797d48217331431c81e92b4e094207dc2fd000a006c03d8cc5008a18e4a268c8503d101ee00d807b075e0e8c022810b215a05dcda482fd000a3314a0287ed1062109c0d48117039a189428786a5051e148408789e5039617bc3ed817501f622f40a4808718762d220bac17d042639d2087c28f039a045c1d783a3215a1fb421399e3038a03ec08781490ac205d4d1787db0b9e70e203dc045003605dc17e8005198a1fb403d81172fe651dcbd3407b808a006c08590ad02ee6d2417e8005280a1fb4213829d039a18940cf82ef32224a4cb1c81c9387e67c40e5847b100617c41148017051e3c0c05987552846638c0a0807b0d461b74c09863f187616fc59c4229ac662404d5b41c9833e0bbc17e80052c72006c08580452526644414e87ed084e072400b828f1e060b743b383792d490726b19890105ba0b8c1bc81c8833f05dc0858045003642b414e81cd05fa001466294050fda109c18d83410dd6067c0e585ef0bd208a483385970b2211942a680912d86407426b42298c4a6d243f685b70b9e18fcbea8987131205847cd88e3147228544658f8b1876427c547419f85fa0014085831b389e006c37580450fda0d040bb90ad053a07343129b49280a109ca488c0b045203ec16e82e300d21d543b3819f02ea0cf4a9a82610cca0524b51852110061a8a18dc1770216011400d90ad053a07343129b4905fa001466294050fda109c28783cd17661cb214ec04500360bf40028cc50c720a7400d82fd000a042c66281770c4a01148569b49280a18e444681e90b0a19043f58c3483531894da4877f111a12f40d48a0083935f0ca11417782160bf400280450c2a006c3f6842702ee0e8c1d781c9022e151c2ba8947066a27940e588bd0bde1b6c19d859b367e0c6c4a691eb2d4621543d082d1073b6e9455e433b90ae217c3d197c327090cd621387ed075e0e8c08b85750a8e251cb058e7520b64f7436d8149038a0cd419985030b010cce30a989f31460ccc28a433590be162428287a28393006c0bb83af008a185417e8005021633143f68639066a4cf4a6995cf13ca15840ba887b347a07242cf885f08b6141c9f187a2866b006c0bb83af0746011430a82fd000a042c66287ed084e18e4437833513ca072c45e81e929b617bc36d9477281a167c42b885f08b6142ccfe839c866b006c17e8005198a01143f6817707460ebc213960b066a) (ReplayFast.packedGroup 6 0xfd4144841b2c2a6aa425781e301d24eb2004c04500360bf400286390192002403c85b70d9a33149a385ef281a079203cc079019242b4da481a68217701459440d58b822aa2004c0c900f2042c856819f274600245aa8adb16f5002602280790192042c856819f274603542df85b70036080c1d182ef05fa00142109b490c4a159c20b927f1f8623844ea86410426265443a8c6d0dd23204401912928364aa40c885a5031e27b449b84e700122a0a109cb5315c250b454740d5803601e4064810b215a067c9d1820336920bf40028cc50ace035418f420395422aac54a8cd114e5067e06490ad00f2006c0cf948106ae07245718b2511da4c520e4d57b1631067e0cf8aad2b162a6a085c0790036189406482fd000a042cbc481c9040617045548b5116f22ddc668931535ea14a454689d504a24a5a101c10b003617046f48aa8839342b4064410b80f2006c31280c90ace0bf400286390392042cda4863f130e26247cd88e31f5a067c18d820303ce084c1288b55262a2b8a128cf9b1f421084b79963f05a2705a109cb7730c22dea101c8d530c20c7a085c1c90192332408541c980f2006c31280c9215a6d2431f898713123e847d6819f28aa0722064c04500f20bf40029b3b01926c943868c7d034f18943924153962e29f4a168ace819301e40229b3b00360bf400280c9198a054c5568b3720222da4204932b054a2dec0c99ac71649054e17e80050192331403c801b0c4a6cec31c80d50b6e4354130815307ee5504bf2828708420bbc1d19ab322a249fcb0b898713aa4bb486d8bfd0c8271d4c1c88670a4260c494e8c6c82a7006c02280793676032406a826105fa0014312828708420bbc1d19ac724fe261c3f340d585fa001466280790036189431f898713123e6c7d680d52a82067c20b82a52836062c4019c3f11ba0724dbb948081ab01e400d86250c7e262447189871f360bf400280d52af6105c152941b0316200ce1f8a7d06ae50b451c40c980f2006c312804536761dfc17e8005057a51ec06481a7042618fc4c389931f4222e41288aad15c610249ab82a528aa0f6c07f818b164a4e340a9820284a3011403c82fd000a0af400d877f28f603240d3821302166cec205825105325f7c83e93ff272243c4152429986ae17ec49793fe84a32aa45ec8336834f43042f6410b80f2006c3128045026e042c31f898911c6035486082130812235419b88a716a901e602281a705fa001403c84290eda53349f4881b270a518c8b386dd0f3501e603c804505fa00140d38cc509c6006c31c829d0fda4c6c14c825117ee16fc29f8b4684a301140d38079053a1fb431c801b05fa0014662931b0532189482493e70b6e0d041cf825108420bbc1d1991124fe261c32085210666116c19d88192d45094646e85bf04a10e7e2df8a9e86831fb429f845306b60ccc53999112af629f214cc5b720920bf4002801b155652042df83a332220a645a2433ba8460bbc1d19911287a4e1419cd1eb24710a7603c9011003609840d390492fca0bf40028cc50c7243542dc8e4f08420bbc1d196512ff10a66374853f10ce2064a0b84bb0f390a1e2dc8e4e84c316e4552425195a62c5414c8a8080f3069c31c801b05fa001466293b9008a0bf400281a7198a006c31c807905fa001400d81a7198a18948248cd909c60944143826116d24cac59b42618c7e26247d689871f420bf4002841727fe596c401818b387e2374e3a998f0ce2029631f89871f42105c83e93ff2776596c37f869b101a16bc4af91f1014a24ca128c1a72092336417e800500363314312863f130e2aac5bd825104c10a1e55698c1153909865558ae1166a2dec59183db050e503a0d3cb5d0b82069a114c0b30bee039ca7881150221069e31c9b2500364ee402282fd000a08a43b6829d0c5218e4d9290ad0c2a006c1f69237211a4accad282610bde17c41c393e90e6e200c19c86bf0f2e1aac73290a9225e114c05a859f02c205ec0d393e7151a4b8431f433984c24acc3b690ad222a1e840f1850d28ed08a631c9b25003608a49dc431fa7ce2dec59b8a9108125042114c29d04526c9218dc2fd000a0bbc1cf831b0bfa4f9c5bd96c12c550c6e1cf82ef05fa00141f686290c7e261c4c4974b1f5a2dec571984b257a1ee487d8a90845342b466a822916c109863b683ed246e423495995a50be24fa43cd9483293e3992064ccd904c2189431f831b1312105c7d6907d27fe1a6c064854b07d261ec43987150ce26bb218dcb7916f62b8ce1a8b6884c3288455442298c5218fc4c38f9b1f42596ca0d818b10065ff4e0f421380362a7445f8417166d05c600d81e480f310a43b681e7299a151ca174045803601141098079045208240b88b4f154e2cc456e9c1b19a24cac4ea8a8b16c63e849d190a282e3006c1098079045208243129b4902e2098437e840907be61f467342618c7226546038ad513ba2ca2104c62536922dcc5558ae1166a2d4c1ed84090a4e426a0b8caa1155665dc54a407984c2084c00d8639053a18a418d931b0dfa10243b1932b0c72006c130831b26360a7431482130dfa10243b185f90bee05c4a8183f7008a5f9403c801b05fa001421082ef07464544b0b90db06720a3c00b8237260a3b2cc73818b2302200ca1b81ef04a644a41048c2686370a741308213008a076418d85fd063e))) (q (ReplayFast.packedGroup 6 0x2cacdb4860916bd140e4c48993117228842818b37152225845bd4503b6fa2a14595850316bd28864c988b913126df45748a7915f6140c57c4a0193ba04dc54283e31656251c5ae499993ba04dc4cc8b3715222de41ee894693bb2ba457d902115ed06b65968a7f035a2b424edca8f25622a324ccc137133127462e08a8c938f0ed4daa892f2cb9269e9428b3682a30a24b57815093331b3420a86250c76261c7cd88f9110d25de1fe953f0e7a68c482f97632b761e8c89f96750da2526a4b0c4071299256ed439454929b0f8c4c496e91325251e2038618925b0f8c2ff8618923b18a42048a3e92030f6497e48ed8e7e54cc43d80e9243d23762fe83d91711111640a844480f316e403c46578c2a195a0ffd24d03fd2336210934291970fecde5437b87624ca207bd87701ed045608a837a917f0cc400348bd8a8e3152453c7372571227e97c8c58911b18ac98548858b6e412a43dd139220d21be446800690cb654400340e181c22e023fadb3b000d1fce1f995a88fd7197c81c435db0e60d723f3db49000d1f7e32c9b18800b0bf400247db82ba4b623e8c62f34211e5e7ee9bae8ecf102ca88476387a65d923a4c2d937811cc62109b208e5b5cdc0c1406d849201b2392db4303091c8e3019b6486ef0f4c1bb47038e06224207bc5cd13a103461a19306819f00a407b400381a2000c06747198a524d8cace47058a4e1c1235ec5210c822624107c8e31f5a319410740c5993a1af406240a78eaa029a382c6290b82395a37ec30d0616330a36dd7991da51af62b089d4865718a4195863e8d4b1c7c29392568d4718a42fd944a8897059c225469983da39020fac5290c86263445a898912ca243c061871f387613dc9b0935f03ea56fc0248c4c8d2f105c9c885ab255119ee3149a0f117668422f0c3e103da17822f3c6270bcd186631286188ce318942fd942930be2fa2310c3952ce518662e099dc8c030f6cdf4911b0ac224f22fbc3ff259a1cbc9d945ed9db264ca2f3c40b26f117861c597028b8f4cc43aa9a448b3f151c3b693e9102e50ba287c5290a1d157e4f388ef1312157c31f459b8c520f74d6184090bfe313c21b816502c624f449f829d308d16262ff9a328b0f0bacaf294548b0b27542b0987a8aeb0b8c11c91ea8ae716fc05240c58c5217fc31f8f0f00fb261c7d0965b1312238c2ff807d309203140a6829d9f420a722b4c8e10ac33e847cd855fb4d6596a263c3dd05d6131a101c3890405154e7238ffe821b460c1e6810c8aa302d4cf64525ad2a03f228ad5232045143ed2086408a0f5f143128baf25622eb2281d2db197d13d629999c289e71adc8b044e79c563d542d48f3e898f0e2488744bd801230cccbd44bba34e4882257c6591e5511aeb4588e31312171c2f09a6088cb4a547c8996e889716e44ed4447a4ba47ca222d56f25290fe63dc94c6814b61ec39180a487af51547d19be8840f17041034341880a2f4a19dc3db22350cce177941883ef105c19b410d8eda3c44c3840519f36506c028834d031a203c141810d119a247c44f90550bce111c0fb85690cf50c6e48e895c853b596c45193ba853314cc66e428780b64f3a128c6430c7e14cc5dc42298af24f8a103c40f0326422c2ee82a48407064c91641a9a01a091435784d6830f18a4dc041718bfa17fc5e140798bf264cc2ae8572808b6eac762401b9c2a3b6c2d58eee8013002417e80051f7a01e400483f505fa0014144801b0c72011414c8187255e4b4cda4862502e25e3c931870f03522374a4083df10ea27544ef8fa11f3624ec7c4863f0b56506c80841a9953a098412841878532011400482fd000a01e41fa82890036061c0649b4932a21894320898713123e840d480e50e922bcc7e5865f0ede60220d4cfad3692080c1438f8928aa0a742e441878532011400482fd000a01e41fa82890036061c103862501ca1d247e582b70cbe1c0438794b7080606a41ab88dd29020f7c9718c0717e106a65508aa715566fec54e41878c7201140d4800905fa001403c8289003603a47e58171289a1874114970b2e9e174c0c341718c7201140b841a98532002417e800500f20a2418d84290192654431281a901ca1d247e5865f0ede52da18dc0450c72002400d89c70bd9081e09b831b06ae2374103831f832655ec6b6852716e90c6e09b8aa1154e2ab454e8a9b0a4e102c5f24299808a0a620d4c04500120bf40028289003604dc32089871312264c7d088e311721fcc3ef81a928aa2c8453e98cd0fa264bc55a429980120bf400280790512006c31c8fce808b002417e800500f20fd41448cc508365854022943125a620a42f697c32db60c94ce4994e808b002403c82fd000a076414c93e70036011406499510c4a19044c389891f423eb4629945514fa0a7658f8b1734a62c8a022c00900f20bf400281d905324f9c66283f5003618e4022819d1052314c0be892f2902262471b89e30b910a66b0a841b07ea0a247e2428795422a9c2228aaa84a32ab4d128a9a840f29f49d28b1e84071fcc53f8b3513c623ba03cc01b0c7201e40f341a99552703454d407980120fd417e80050512006c20d9615294e0c94158807928626ac203cc207003618e40f3800905fa01e4002419f9552202c54d40c9885254141fa99cb07ea0a2407480b317020adcdc281a9002d01e600d8639008b) (q (ReplayFast.packedGroup 6 0x7244bcb8987159a03fc7d096af16d5045629181510012039400f811504120f6c566452382a2007c00480e50c520f64104852304062c5c58e8ad52e42251449d993316960f5c09b934d16a22194c3a4523803e0394004815107b20824314820310ca17ec00f80e5001205441ec8209081218a4bcb864101fe261c4c98fa111723e249c6818b070e0e542918b1f36aa72445978ace8a472c74b5f99d0841310243149b1d0e1a6d5408680ff2f29054600f862902a2082429187e700122bbc5818b0b161e0f7c50045238412054400f8629145a18a41ec87e714b108265a48009160a007c31483d9040605440728b190fce0f64204861916ba448440e87eb0eca2d7c2f688dd16ae63f461d41518012007c10481510a462c0c5858acd0bf67242291cb4907b217ec1ebc86517110546104800901ca007c0dd852302a22bbc56683d715f9054600f81bb01ca148c31483d902a2080c58b45238c723fe40f24151803e18a41ec82030412102407285fb0c3205447fc8b1882a305449d38ae7159e64fc53e420980122c145a483d9022a007c20486290bf618648f0861f26b60584104934d10ca2d5c8c29316841317ec5b88a0115ed045600f81bb37f103965b08b2b01ca002400f86290a461f9c08a8b0306ae0f648108b510b0a24f44c3938d0c7e0e542df8836822b148c0048115041215ae5859aab161d082608a85230fce039400f81bb07b21d0c2f382093556706c2b589d48e8755eca408677b5562c7a2f3c3d9003e18a4b82903b127a261c9c694290aa70e5456141158a461f9c0728009003e154c587957b07be2bf408a858538862b322a9c5230aa603922c2c5612e960e1c2f34553857a007ccb88b5e822b148c3f380e5003e0454a8e926329021c3c2c297328a472d2407280090aa6148c582456baaf615842f3833b38a9148e00f83d910ca148a2a9c0e500120454e20856b159a0f6c2a9456b87b2154e2fd801f2646105c2fd833716ba4d345ab4523aaf617ec3148641130e15842f383872e962c62072cb61003e0024314874316562d240048b050ad61f9c00f8aef0c0219dc00483d91712446c29085230b6e158449e89d5271a24041c380e512c22b4c55786e90122154a072c5b70ad61f9c08a80e507f614845ae8b5f187621d443986e90e1e1ee43cb88668ad72d8400f80090c5215ac3a1c9a70e862bb458194a5169d1d0e5778c6116b515ae5958b49022a007c2fd8aef0c0256e42b5896107b24d349918ad88ad315a4351456b80122bbc3008acc82a32f7c57b4115a3c2007e55181d3003d032e51f8b54803f2a8c0e6801e813b2cb42f68b34803f18e40f281370012007c04e8427022e032c57f8a7b16162c0c1ee852729f618945668c07317a2c3c3aa8151301a403c58840cb822e109c0658b29166229fc3129acf28524d3c59a898715a25abc8748f9b1816403c50a40cb822a1d0c0658117201e062c4328625026e1904c3a898916a2238c52940cb8ad618941ec813711a250a4065898891a304dc62888e3127e2624cb7817d1103555458f4743822a15ac08b8b490c4a2204a148b750e862b72440c9871312264c7cd88e3117250b457189611472102cb0d98c9155d15ae31283d9026e2a0c53b8a8b0a4e61d484d9a33151a10142b58a90822b045c213813705120b7410f88d1022a403c312886503160544320937f1312264c45c888116a64b6c21c488196b66b3c5919c1331a22b1a08ad8bd0eaa220408a4a3f96ea6b3c5bd4881b17a109c08b828905ba1ad43aa813700120ff4b578151138e072c43290370bd2603484888810f726de2468d8bd0eaa045c213813715062a2c3129acf0a4e2a3cc068151201e2a4204ec01f278e02744688b2915a22ba4598931914fd23461ec8a3f013a04dc31288d114b3101c432909a94a75554933880312fa054a468caed15ea4d3c565409d813a23445954a3f826e2a0c53c8a8b0c4a28062939aba91a30f6409b862510ca19044c488e311a25a2c5008a29145b2bb457a9acf15f128063128865140228a61ec9aba94032bc430b92d091a36aec53c409d91a202744d3cb2915d23184598409d87b20272468c9a715f51d8e5418a7915223184545409d826e18944328b5b35762bec295980c803f007c04e814580122c1204ed405013a23440a28a850ec62d22468c09d1656045c468496195c6408456f48d1950a1d8c5aa902108ca102c5ae8b171c0e5cd45a588d115751d8e5b08ad7204211942058b5d163253f4b9a8abc813b0024c5e9c890eaa02745958115950a2d84b7c8b5e813b109c08b828905ba40748b596af21d2054480b803b0ec6027408a9ab705f2717a00fc01f278d05165948ad114fe334459a401f803e2bbc54283e3028a2a1409b893f0197238c06581aa828b6fac595401f803e25840a24999966a6654599497795f2665457b4961b6fa04dc4b0852114522bba4b0caef0c4a04dc3209b7d165618264c988b912c2251ccb78a8d0ad7555453e41458c12007e00f81450a4225dc50041458c4a1cf41fe801f026e002431c89990c82298c4bb89891fe26f8c0a3813f028a238c2f485d335460adc1e881cb24ee15ac540954530b928a65108b5d332a251c59a4a218cde420a4b0c98911c65a2c4c988b9080e65bc4808435129a5b7c1c38b67158e2c8c5bb86eb224518263128a851692) (ReplayFast.packedGroup 6 0xb0405d831f021102962fe862501490c7e5af8b610bda2a8c5ab84650bfa0f6400f8547063e65c4a0f911b0c02474c2df8ad2863f007c07380090a8e1cfca999139243a530c1fd972f216608149f986eb0b2a0f4c14691fb0ece1e5ccf290d70b7e5a3c58a430581760792160c0bb0196079600f863924820792084c63903ca02ee05d94050211093e59099951645042600f80bb039a093c70b9b7d1656007c70b93e70a8e1894160810916f617b45b488a530ae18fa084c01f1c2e045c3128465063e31f43128117003e385c232831f0b7e16dc205810900120c1428184591675140e70b8b232e6a21ec19ad747158d0c7e20590970c7e41f41ca894d0eaa2b1c9a58b22860b189400f8ae1129a18fccd485b708b22b4a160c01f1c2e4f9c00485470c4a2a44205846514fa5cd4303843526f20c7c49f424f965607dc5b04109822e109c2a398bd051203a4a9988ed38261dac2bf82dc8177007c2a380bb1c86073400f80bb113e6df44bb8999003e227c9f38609128e64cc5228b648177093c0e680090c4a007c160810927ce02ec53f8b350bda2cb4281863f335216dc22c8b26817700240e6824f0582042400f85470c4a0f64577833501762dec2f69261114a2da205dc40707b21dfc312801f09c604a456b9be924c2162449e893f060a16fc7cd80ba866b101c9f3862514ee6fa449f9099063f3eb41744109803e151c31c873b0c3661dc084818310f21e8cadd85d3136649e442d8df929f23c22160c009003e151c89c93ef0dd64f9cdbe91fb0eaa0b045748b37082a41f42df97e921662c9a160d3e7003e151c31282c1080e0c7c5488b7b0bda25345b488a50c7d0c7e9f3801f0a8e41f4cc285bf13ce3eb417496f92fca42cc5a242e9803e3b5c54742c195f629e4b7c8af8849f07344ee824f166629fc59b8c41100e17fcc2c424f880e07dc548892d16f107de8108b5c817714e4c108889017625ac2d1875d123e24d2084c73b214d03964b08ad0803f2d24084800901a6039400f862903ee2c3c5858c0703b225d20fbc10901a6007c3148b5f359e2d6a08ad99516e104260048b051692015407281d90012034c00f8629037618e4065831116be2a144ad8b1881972d74cca8b5e80ab002406987e701ca007c31480550212106c0658b0316222c2c18f8417066e50a457e8b0d130e0e9cb4e40cb80aa034c00f862901960394084805503b20394069801f025204545a98b4f150603141668ad4822b18a408a81f7359e2a2c6688adc83ef2a3c570934f16e5045620d862905125bcc4c3942916e60b34545410980aa00240848b0316222c2c6308aee82130154069801f0c52032c0728055003e034c0848629145a04540ec8762822b007cabd80d30fce039409483e3022a2d4c5a7875b2666231c89289e70322210c34b4115882618a46308b73163e552420c83a71f423e6c17481c105824cc2084c0090fce093c0be8115130e3e6c19a83d71621015600480d30fce039400f810903ee2c4420b957b066e2bf45869751074e5d2c02a41f781ca0764072810901a6007c5b0841b03ee148c02a87e70ac2069a02ac9d500a9148eabd97510fe252020fbc0090fce18a40fb824f07ae0a2420b83372de62ddcaa48a8c8213002406987e701ca007c0848b11082e0cdc58681d90a45042607281d901a6039400f86290212148c5aa8a9116f655246688fa115c65154ba88b248a47039400480d30fce007c314852306ae2d4c20c97512dce0e9c4ba8ad5079615cc93f8b3913aa70c2291c0e501a6007c314852308325d44b7383a7079649fc47089d504264c54aa48a768a47072400f410980121f9c3148977049e104c1eb833716ee2a344ba95491f423e6c2b093bb2662506cc3d832b0212041c3af875d101a1c84b5a43d796f666545bc424f8fce2c0c5aa8b5313562d42069c0e507e6034c9cc81d9003e093c069974101c9034e0698209003d034e5a480d301ca0fcc4028b5d16b617042938abd0c721b1c7678edb39023b8219ace7d18c22dc208ac5fb15f62bdc3828af481a7039406981d9003e045410498fb049f00245ab8b051632454c542420996ba081c58c411581ca034cba089b53649034e072801f022a0764e11813707e606ec0fb96e72e7a0d5c19a80d3032617242dc86a3159d07de09b81f704122de45468adf0ad271620fbcb5503ee2d42104c5c130be261c7cd986115221a8c57141158012039400f82092e8204540ec8b0d15de2c4409b8413066d0826072801f03760d5c2fd81512e7a2e0c19a4151837606740bb892f105238dc0c98b25066e2c8208ac00901ca0fcc00f9741100a076408a80092e8a0544562974715bd054609b985f130e26247cd88e330c2093cba38ae2822b0fcc20c843f100a5d048d2873d20be6f0c3be40e596560024072801f0c52054408a87e707ae2c0c58783df180e2c2c3b6820915fa081c0c98b0d1ada622c61d420981ca05441eb8009022a2c3c581801f0c520f7c6038b0b0eda1f9c2049311041217049c89c0b01fe4d2c4c843d7822a1f9c00f83d907ae0f6408a87e702a2007c20480e50c521864101852316a24c4458b452381ca05443b683d9022a1f9c00f84090c521864101820916462c84a2f988b159e30ecd7a420981ca05449888b5c822b054400f8409001218a42918b030bf6045458585272852)))) (q (q (ReplayFast.packedGroup 6 0x420c4289a9a81eb18040e984c70c02420c36e94050072555407e875524ce200c17284e531220fbc39c866f070e660c42880f503d62a12272c03909ca2bba263c6390c1261cc069813710de189430081bb0c6a499c07e9405278e676440185d528f63d5c31d879313164014c4188b3070e1ee442384c68c1318243004619951e66545464609a80a032c01c46078f8a53fc56b4601814a473a1bbc3771fbd0c5e29087b90c3e0f8431c8921062e058486898190aca18da18bccc3062e0bac58d45e794ea2a0c0618d688bb302fc6b445cf8dd214fcd1e84530b9e178c267806101b642a4da696988ba7447494081b88b7b238ccf645a3949a29ba1c5d76913d50b2640182fd15ea2b0c58f822184420e2c495890b123209fc16480ff13d5167eb4093530b9e628a223c0fd24ce18d4a3f870913d65c5c223419b80ba066a2c4c6252aa514e6cfc88ca881b4c5c96686850fde1cbc63187fd0baa416417b906b18be02b46c290fd1b8e523c86843758a6614a45ed41eb8bfe0dd45738af905d64c4c0f58af081eb0acc15a8691051600f428580f483d70f8c17e81eb2cfa62a429c43758bfe0fbc58c8abd081a0bac1f1859f07150b96a029555192e420c36e8635214a03f43b292670d620ec4b9595e104f60dd41729ad30b11139656b8b1909ca2af22cfc92711c622bcac399ec89cb13941c5458990d221ac34691668b0b048c0db959515cd160e312886f036e160c5658aed152e2b9c061840f1225160e18885828aff15fc54b435586aa2c6a188cb1906222af22c1caab154222dc54a457fa61e2a4a1c5c38b257515ce3708bb48ad3059c5ab453992466172293c2eb07163ff2291cb710b7a2d8a28ac5b93345140e1e5984486230e2c18844c7951a668c5b2444b94ea16f455f43fda70a0b921e3d45516310efe9e38a9503da2a4a188c41321cd0b965f0879e835b18e486a8c8b0c4a2ca457f8b2d0eea06b42ae88e111ca238c4ae897313120b9431e43058aba160a108da9524cd03eeaf883ff21ba4d34d8d9103259a1cbc98b868522ce1f5c9f7821d0c3e1094890926b22ae64049cf891520c60e04d9b80fb075269dc5d041178ed21e82084c145039a295408485ed16ae042418083050bda665400f80a506222a1408b900f016617f417e8b5d0a4a08444008b192882101459d894d335108462928117201e03f440e91352c1a47b455e9475072a678421c8ad7127e0844492431195162d8c5b8831115ba0efc58f9c0f098d0efe2928615022e403c05991352c1a2b0c22e98d1127e238c7d6959718ca5c32188c525022e403c0c580b3085603a481282890ee20b7410f937f163e2074b0691ed08ba51d4d9e969b36c10c16084830508962a12182c10906222d5ccca83e50bfa189400f8aef16ba28a483085210a5a0c1449f4311814a2d6a180c1cd06022952182cfad23a62cea180c109150a0c04d558b60860317b40528625003e2dd45b1840b129a661ccd485b708b22d02084c1cd02122d7c089c635014a007c30d8113135e5b5ca3f80fd0cc61cbc26e937b0aca056c807813b027e146a089c6cd003e69ec595801f0c722a142ff94071312264c47188b933da6174b45996f016a058418082c1022e403c0598b65164232c4089960d032a117432b85150a821762180c5ff07b22d744a38aee85830e5c21c414f81d21d1c1fe8fdc821307340e9814f16be0bf400f861b05822cdc54883010b6e16fc8088109168d0c060528625280e264c45c996f164a4984c688afb1b0e2b22160c01f0c360bf416085b70b7e16e418097e9164e04263f281088603102c00f8a8516762d5c3f282e9a4865102160cb2b08160f6405282c1150a17fca03909720fa262449d875511c64a2cc2e827f06020f1a160c6250582501c4c3921115dd0b065459ac314f1053e0a78b3716f22a442e0839703cb606ca03414f83ee2caa084d4bf08a6510407192690b2d02ee00f9873113e0792052c01f0a8e18e400480bb03b261cc9f382e914f62c3c4ba814f014a2c442cf81d306224f1c57e819d2c85029600f854701760764c3993e705d2002453d8b0f12ea053c31284e302120efc0e98acd153215cc0528b010b6e16e422c8b06829f0024312801f0c720b045864109803e02ec0ec800930e60ba4587897514f64f9c2a3862509c64f1c57784172af60cdc57e8b0d08325d441d396e7159a0f2c0a7857324fe16e408442e98176007cc3981d90a8e0ba418281d30eda167c9f4879f0e561cdca39824f063e17b4cca8526863f2aac1038b76860b02ec174801f03b261cc9f380090a8e18e418285ed332a149c28181d30622067418f964316310c7e2f683e5003e29cc5528a97152a2a6c140840d05d624c44c389d50a46501a174c305063e2d8400f80090a8e02ec0ec98730bda6654293850307ca4f9c2718ad7014a158447089d510ea0ba47dc870f2b7621ec724431f863e2a8a293c01f0c722a345b28ba514890c7e0e980ba860b007c05d987316bd0b06d5e985f174a2c1a05dc0bb0289042658089d523a62c1a05dcb2b003e002416083050a06167c05d85470c4a0f6408480e7063e17b4293820316322d5c890931f103a1fac3b295172cee47b49c245278bfa189400f8a97154a2a542039be9127e42647d68523a3a60e7a281c5470e7e56ec89c431f92222d7a182cb2b060a) (q (ReplayFast.packedGroup 6 0x2ec31c80810c6a031cc9a95f133b20cc42ab862501ea5c6405440f58c7223ea063c0810c6a0bf406980bb083e031c0e79555326e1e5485280fd0c4a654c9f394750c8207bc4c488e301ea0fbc1448ccd13d66e14a579b87016a1324cf68a7481eb034c06380810c4a02ecca981cf27ce19044c48fad11c603f431a90a528ea281431c8167034e2d7c4ca85ed10e621d4d078ad90f721c3c53b845b27ea02d42cf40c78102073c10486250102034c1f78a050176031cbe28331035603d44c488e302e22ddc1f28c0713c6141a0b8d99502fa1862063c62501a60fbc05d80c702e20a64320898916ee278c54640c781a60a24a9483ef339618d417e80bb083e18e4cca8b730a664aac4c488e327ce1864063985d33da18540b080b5370a04343d787db25bd08265028081039e2a145af860716b90206069841f239e084c04082890a724b92040c213239e4c5c966868501a66c0c1f882fd0176107c31c99530412155c3a68081194a4544c38837706e64584bb388b1105a59ea104c0d3042602ecca991cf262e1ee4d8183f105fa08ac14895a9070e0824554819f0b82272c9554291a59a1cbc98b868501a66c0c1f880bb083e18e465787ef20b251ec3fe85d5081a0bdc7ab80ff18be1434aae8805049f36148dc422b81a6084c05d9953239e4b3438793170f726c0c1f889f313ee283410392ab13fa2624487892137ca4c744fa4213817618e410988bf3645084e8e783f105fa034c05d841f0426530c07882890c4a410c80082b132a61cb438793df199a50ac086824f12720c7a109d1cf0c3a0fc417e80d30176084cb68862532a6174c0d3822b138a2b5a115c0d307e25b44110c33515c1084e05d821316be281429982210c522a8a110c5fd138a1904cc48ade84272dcc5538b710bfa18a499b89df127640aa08ac11516e505f6cdc8b5282cf5f1405d88bf0c4a19044c488e305fa084ce3681a712ea301a07ad7c50356262407a817d02cd06ae312985f14ae19020bec8e313c666e46694167978266545df410d85120fbcdc1900081eb29accca8a6881a7034c0028b0481a705f407a81670c6a6764d3d95f11752034cc588755021a02ecb8c8a8315162a1c53b86250b721a920bec0f502ce18d4cec9a7b2be22ea406998b10eaa043405d88bf15062a2c5468a8728f618942ae87c900f213a4b644167821a0bf405d86390356059c110833102f9088607a973d07e602ecd019085239e206c0919953036e61fc6ed8dcd2e821acc2869b731b8a16c46cf41ab83b22a120b3c0bb0c72059c45f817d8aae048c0db8dcc82cf03d41f980bb0c72186c84291cf1862048cca981b71b9a143486888df0d9a3752086c2fd01ea0fcc05d841f021a059caaa81d32e32111a0b3c0f5021a5cf48e8801f0c3630c43dc851516ad043607a810d34f6034c31a99d901760bf40d1818307c617fc31c947b0baa05f46fc898902ce4f3447193eb1695043605d91d116b62a8c07a801f0c3630c43dc8515003e0fcc84287410e5e4fbc17e8ad716ba2d5c1049a9f100a416435497451fea2af207ac29103a60a440e7810d052200e417e863507de02ec20f82c901ea06acaaa8795214a18d495041ab8a664f9c31280390c72276c1f186411312238c7d6985d03565a2c0b080b516be4ac4857887304566b745b240f5852200e417e8635021a0fbc20f89f9141e25d407a9555199a1e5407e89fd13ea200c3aa822085930434148803905fa18d41f780bb083e2dcc4ba999516e25554666879501fa1d54164429195de043414881d90c4a001405d8b5f0bfa0c441df89c10a662a6432092b10bda6b3c1f2898915522a94550901f1f5a03c438788730f7218e409181b72d02167c27e8dcc877f076450243118bfa2c2c50583e506210a4657786391b5e0a42188c12916162a9c2f688bb32525e4c5b18521117e14bc47785b7230e2d02148c1a716be0014086841f05223334ba8956b077e3334002831116090efe549948b15350a460658a7b15323e9458641a781762d6a086c10d039e043405d81a705222bd453c8acb287e074c4fc4291821a074c56b810d0072069c1488a8506ab50fc5024291801225d405d8add15160a440e98a0a85230a0405d94ff26d61f144708b71251e22020d3c10d01762dcc5708a8f034e074c50741a78c4a688a086c1eb00122a8c5778b5f15ae0a040d383e905ca043458241a780122c1405d8a8515462bbc5af83eb03d62b5c14081a7021a43ac1d38b5b0e3a44dc78641a795de07acc3f912110062a141f18aa316be0f1c08688ef078a0a0496d975b159d043620985871631031e5478b7708d62d9a05dc41f0176073c0ec83f1021a5b3c063945f2ea255ac0ce8123036e367c5c1857e818f02ec08683f1083e5b3ca8d87df0012073c31c83bf27d21db49a393112b52031c401881710ae21542f785e9052219943cd873727061f9c0d382610b722b041aa8b06877f002458280bb03b200240e781b7024604341f8841f2d9e546c50284c7033a55ac2c18d9f1b4e18742e98da3077e16140c989d303da2ad2263c0bb021a0b961f896e6821b02ec1f881d90012073c20f81eb2b72087498b8ff905ca4fa43b687f3180204348d083b70d560b7cb20827685cb02ec0e781d904b507ae00480cb160903d65079995141902ee31c84c701ea02ec80281e324ce) (ReplayFast.packedGroup 6 0x5842b4873f34422cea103c001007202041808a0484070f9420a898713123e6c7d68889110e21cc43a875f0eba20343e58726819b32b4d218b9e804700040e780030406189c000803905fa083c59583d903ea008c49f8fad040e2d5c1118b5f0bfa21cc43a9b2b019a1ee438785210a5e2d74d738b3a8447000401c934d03ed081e97d8206841f000c10181290c4e000401c8b2b10de2d242fd8a2884172ca446d8b32840700040e68a0480ab020402a886d0c4a17f46678a230e322ef2089c1132d150016002808100aa2a445aa8a110c4a143a002c0810bfe17ec5d8400195462bbc12d820300060014052801f160a138c094800116b5080e12d8203000602941058b5f082617fc19b8629000a07d45ae973d1655082e00291fd160a2d5cade968a8407080c542420981022a42101c00304b6080c00f8207a4822d7a101c00503d618a40facb5b294a2c120f5c1d916550646314855e820f0f94314898713123e6c2b08fad1112221cc3d8873102220348c8402f81020f5a011c3d92dc1000e0408b60800317f42f683e5082618a4979875b118e628478789e713d227b47cd91252efe14b42d585a90b4a3eb40c8818f0d2e1c5c3888787126e21cc08384db12661f0401188c5119222ac4a7895f0006112435382bf044622bc0008309060e00ba040c081028903ee56689fb09f22c0a05dc67125562f72054c5fb160502060548109010202ea064c209144902a604080a8818f2624229820e8103031c05280c7039a03ec2fe886d018e007c073808107b2032417e862503d6081c10581f515461024101822b30fa2d0458f85bf226a154ce05422b8c4a031c04080c9159e2b4c89a85bf155e0e54e05420b8852187407383fb26b65084c4a82891fba05e496382dd0e924bda103c0fb03d602041ec8b5b040e2a8c577840915ae0a5c14d42079546031c00f861d26b605cc0b094210192039c31280810812539c1e381bf28ce109440e818b01fe48d4105838707020dfc103823d07a66ef2105c4090c4a007c1e09c0b0f7216dc2df94bf167507ae11580fb819203ec9a68b5e81f7031c04083d9021207ac07d8aab19b25f9488d40fb818e0424312801f0c3a039c04083ff10fa43443dc816101f60a442fc820a85230f6455282031635082ec99855d0b7215da07dc2fd018e007c07390d1363603241ff8e5d0cbe187443f89af084a03ec89092470b6e26cc4a491570e4907ae063801f27de2d7a063c0c9018e07ac04095f121062d7c2f685fd0c4a1b74108829105fa2d5c16085cf0e6e116c3f4974904165804109cca3167507ae16480c70522020450282130bfa0324af883d90c72189414c8add133a2d3c17f8af50a4a654c84e8641080a262458f8fad103a03f48f6887528ea1c3c22d81ea85ff2b744ce8b4f0c4a17f48308407097a24fc84e85bf1f5a148487b42998592031c1488081140a084c2fe83d9019214ccd679a0f31ae6aec56a840515960a6456742c98522281410986250bda2b64d078b628533149431c881d01fa47b43aa947508b607ac387867d0f165b244de85b7117266fc4334291818e0324af880810c4a0a44a108299280a420caaa82110dba1ce464b8b5f0bfa0b042e7845b0fd25804651820506410b06a0283d910de19044c988b92dc22bba14cc625018e0324af8808107b2084c2fe829932a619044c489931f5a22e443a96e10e1e518457742998bfa18941ec88bf0c82264c45c996f2dc228b414c8b1f2dc663445614299b2de6b3c58b84392dc60e5455d4291842608ae2f68b568427031caf88b5e841314a45eb4207884a67c20fac54105fd07ae292859f035e4b5ca2085f30ab25f5a0f2d0430e59067e5949acf166903260648b5c82e318943ea8ba314a2143c659411391c62e32064c0c902e2067c0e68112838b2e54cdc8c8c83572ca42e081f4834f29dc2358ad8833f02ec0b895f1019105f64a2893b331a2d5a0b8c081072e17040b8817d03ca29ca0bec08102e217043128397081270245424171818e0204064801f07fe43740b88aa301920f64dac891d128a03fc49d92ab07fe007c86e80e7014a2d6c2968b3b038a137c088902882e318940b08b570bf212eccc641678f72696c27b413f8f72212a07aca19149d034e204834081932d745af933713c222e4160808181022caa063c08127d902ee04097a68153477c040c0d30102007c05480c90176031c58240bb81d202ec14483ef056e1ccc1589b850192107c6669167112a6e7cb3e85e90be2002c28b813f2c0d031e040801f01524fbc06540bb883e04343b89c7a8153051404081d9150a17fc05480bb0102007c30d8c310f72034c8028387135e074c5b789871312262c7d088e3116667b405a80f5018e6c9207ac34328aa067c55485c1108d031e040801f0c3630c43dc99350be2034c8028387135e1fbc0e28b212f0e54bc58a40bb8102007c06989af03b2074c05d8a8b154e2dc429182070fde2c7a054c14503d6020400f81d9034e02a4290852d16be2cec54285ed13862d5a054c1eb0102007c06981a703b24f9c0e98aa30c4a0024320898713123e844718fad28aa02a41f285ed10ea1c7453b8acf15b24b6c7dc9135074e5d2472940a98102007c06981eb03a62a8c0ec93e70c4a19044c38fa128aa00245708a8f1646162489a8b67158e5d24ba34081828a))) (q (q (ReplayFast.packedGroup 6 0xc0008039328202a4004840b017624f47cd9295163102a601c92410002014409480393282000c03c840b001202ecca980a8817757e40be84368153000401c80a907fe02ec848872f2e461f94a1b91ed0cca08e49ac80510252000c03c840b085e189c31c893d128a3e6c49d88890c861d542db99d302e6079ca6982e081770144094995300f2000401c99410006002405d8acd33762c1a05dc0790006468cd0e40a980122c1403c81f7000500e603c8003001201440008039015202ec0619521269a1fd40728465102a2c0c2948c1c81cb2c5c4cb8ace81872c342328b208177000c03c8051015200e41ff861f0012000405d9521269a1fd40619a33343a2b32061c12910dd02ee205800900022d442fd8529346641fc56f875502d102a62058009204202a419b403980a204a403c8003001222fc01c80bb0bf62c0c2328b168177102c313800927fa205458f99bd15f900e60288129117e000c03c80090072030ce009a1c807302ec0288129117e01e4001800108822f44e008627001219044c988b9160a102c01c98c91585030e07d8b0a817701e421780e480f301e4920807907fe000c313800900a204a4000808116560d743f99317259a073c1c3870f0e6a1ca405d934d074e6c7c3eb87f50a4219044c389891f364a5451c831715f902ee04080bb01860d5c2fd8150817700043f9835d00121cc413f9b250fba4ecca119c4905c203fc0a292a90176201c586414595420354bc88a9481774eec95488ef100e152c4878b5107c250d203ccb5b349602ec03c83ff001200040a280e52da22c140008009328208740b3cad72e8e2af20a2c009160a0004072841b3282000c5518b1915ae0d4c5ae40bb81760512080c1cf153102ee03c8b2b039e0024000861f01765cf499a83a734065b343978661103e08e4a1e82f50702108430f80810c7236142b295650c6e434205dc0510a6600240009941043a000c08080bb0a66059c0f68e6102f22aa406a8ff524621a6205dc00300a204a400096c1074a08b41398aa9366e4aac83d80ba82f314cccea8b5c8177189c00096c125320e94116827304ea035402e80bb099a02520b3cac533aa2a4a080ca9533aa2b7a05dd299074a08b41398ec31b0a30a4265827480f3000c00480510252000445f80bb15fe2c2c58185fb28e2261c4c68f9b116a4a5457e81cf15326754a0096c1314e4cc4586821d159a20443ab973d074e1c7cb028078817702ec0288003020205e40e78081142a059c594417980a204a445f83ff0c3e000c004800102f2106cb9e93350fea4c5c936973d00020ffc30f800331d25004d3b82611db505e654e957b16250406d258179017501e600186270fea19044c4897112ca261c7d0805102520ffc30f8001082e4b9cbcb98a70ac2596c11b8103020220340c785af2bfe47c44678abf00f22aea0bcd74101cb553c02840bb80a204a445f800301ca02ec5b88b3133aa04fe0e78aa681cb014409488bf0006002404089c7039e030cabd99d51641030e5508aa901aa5f8c54d40bb80a204a445f80bb0186073c028800901022ccc0728b430ace06aa061c00108822f440e78b330186273c95540c3956e2ccc620813f262d02ee0288129117e000c0bc80c301762a845548a95131217ec19b83e1121e71fa061c001082e67541058b5115be5b042fd871f01862b140c8890f2fa105e6000842100060a240bc8a9d15422aa416585fb2da632ea0bcc001082e67541059bbf16a10326205800105120fec0948421031a032483f87552e023fb40bc9625046e08e40069057370a48320c6c3753439059e83d947080f3110c275816700f105e621092a31fd901465028051039a2a8a028c0010012000c02881d9057a2d7ccb88b04822b6aac5af4051940a07345518a050002007c08a8e1716b6281400f80010166039c86880512052011c0bc800303b2102c0b08627001207d41ed95f9127a24fc7d08f9b1242596c97f88890316200c34d87550eae636c5828b1907120bac1a6818d101e0c4c14181f283eb281400f8001029e2b5a028d1a30002281400f81151c2e2d6c00181d90816281400f80e721a20584000814f022a189c2718009057a2b5c1ed95f90676607449e893f11723e847cd890f1242596c9dd92ff111203fc34d87570f061e140fa8b5700a22c620fac627081622243c1961b157a188458241eb968a6aac5a041d983d6281204ec009013a2bfa0c3c417003e16dc2df8561297e20f4569417d87b22b3208ac08102fa28140ec8009022a2c3c5888b0d18fe2bfa08ac1d9030e029408a81f516666aac5bb41f5b32a408459a418783b202045bd8b79166e665c0e68aac82fb05141ff80010102281400f80b303b243740e68187000605f40bc90290bee2cac5ae83d9000208ec1cb96451fb505f60018081039a061c0ec8b2b16ba102c0be96de82d31cf4e0882892e0259d2000c00115dd00e6313840b3379008e31f86430bfe05a2000c0030c4e000401c802303ea083c54285ff348662945a48b5b30e62d7cb768b570196088c1018ad684471f4c9b4936535e653fc38785b70a420fe459d4203b14a2d6c5a4987316be189c14a982b040664ec59d420f83ea6a140004207951e5a2c5b341f58046000c20a8627000200e417e820716562a140fa85ff34863e3c5759829189e2d2456b85b70a5e) (ReplayFast.packedGroup 6 0x261c7cd8039018500be00280550072029c06685ff07c600bc1d380bb0c4e18fc4c488e31f5a67b4c2e80b502c20274060987b1f660ef438787b901964da40648ad481973eb47d987b911c617fccf68039077a61740b080b514060326b2b910b2d2102762ff86270c7e262447199ed016a0e9c0008421007218e45079a4326d22d4c570809d051204343a28661103e08e4ca79b97070102ee00280a7019a032405d80c180020fbcd669406805f0f8c2ff8001018200bc313987b0c7e1c3c4c488e31f5a67b47fb80b5141a40049b48ade818317fc00084210192189c31f898713123e6c47199ed141e2ddc05a80bf01822b845a9810d130608e4d6440c981022dea011c039151d001602a80050c4e0364053973d004617fc31f898713123e6c47199ed016a291c9b49a4337c2000480092950e8e2c5a011d73d0c2e0374011842f0c4e00e40658a7d151a04dc948987313da69f495b4023ae7a03743138039234a032401140dd807261bc50f40d9800a029c0668a053486189c9b48ad7000200e431c80a91691033601c8a84800b015405080cd014e5cf406c80390102501c4978005164a2de44c58fd7071a53b2066c0a1014e033406cc5ff00720204508800515c661cc670958e819b00e400086390152001205dc0810c4a28449b48ae281531d1c04ec0bb03c5015601c80551776000404e86270c7e26244c988e3117202a41f199ed30ba5a2c05a8207279a61ec96d94430e1e62d456c90010ee902a601c8055013a02a454340bb88420a241f7900107aa03bc06e82f529a66eec00b40a980722eec313863f1312238cc92820680ab015404e80a90175032e313863f1312248401c800114fa29fc53b937107e62a34b68887d14ea1ee42f040bb8176119406581131635032e232803914f902ee05d8113280e2e2c4c340bb8c4e00e405d80c9930e3e6c061d29514f902ee01c9933173e286cc3982508153027431380550152044c503936927de2b62054c039014e4f5402a93ef30e600e404e89f12e8200e454386270c7e262c4598989121e261c7cd8039256e2a340b68a770a660cdc4c187c9108e21141f083c30f021bf414f4079810201e2053c0392f4d028601c8208813b00e40408a9100f3044c5b4405580722ea403c86250c7e262447180550072081c2f68a87140e690c5a54055807202045e285ed00a901e601c8ba900a2189c31f8993117201e420583d9086d01e602880391752189c31f89871f3626244719295000201e4050809d06ba054a050c03917520144313863f1312238c03c89871f3618e405081ad07e65b9c40285d511aa112cba28e6703da069a050c001084200e4144844106ba405ca90916b02e200ec053898280f300e45d480510c4e18fc4c38f9b252a01e453e89fd34862c5a04ec1c501e901e602880792e8218e42ea88bf27a101e601c8ba90c4e18fc4c488e301ea03340898b9c80a3001401cc009160a01e43bf8003007201440728001057a2c641c4881280a3000403c8039013a0144ce6861d01ca000c0048b2b08360fc40508b5d2d9e174c0b340a1a54a2c62028c0510a5202041ab9c371651027607285fd0006189c32089871f3603942fe803900f21dfc0018001057a020494a8a15039e2a6c20b81068073014400180a1013a03942fe9a1d0a5e14a403c877f007217b405480cb16ae173c59d40a98bfa102c3138001057a2b54afc97e73366308c49e87cb0f821c544088f9b20aa1d84444409d81ca00e40289995015214a429780bb013a0fc4b7380ca813b01e401c809d1666173c59340bb96520b945a840a981ca66542fe80a10006014405483f12dce2b7c0e7867b155102a605080e5332a17f400186270c8226247d680a900f21dfc01c800900a204a400082bd15a2027459987d10b9e2a745939735156e5d2404d81ed00ee33fa054c0030c4e014408583f12dce2b7ce288b508143000421080790072000c313805102520a24ce680d90fce21bc320898713125bcc7d680c915564cdc54e9751155101e601c800300020af403c80a90142030c1c480bb10262dca061c677164502a6028812901f6654c01c8b7301862b7402880030c4e02a460140fb8186000c313805101ca683c56b40e580722d7a061c0790072000c004805101ca14cc0618b0f15fa17f42088be481cb01e40018b31163e55ec09f40c380a200e400186270002020429980c301e203942fe83e5203e1904387898720023e6c50a40e58072020459a94813859030e31387e70c82261c7cd929516466b3c58b40bb800600e408a40a1801215aa03cc0510252654c03c800300726cac5af407980a204a4ca980510006189c01c8079180602845b98add015317f433d813e814301440018627007201e456b9a0f16bd01e603c8009000202a40508afe81530fec14494c301e20ac4dc2803f0f8e086a050c079298603c402881290002108401c80030c4e18e404e8b351662079ca10817307ca14cca69901f2c921c3cb0695792d0101e601c80030c4e002402881290fce22fc32089891f5a0284d0e8078814302a401c800300a21f9c3138129117e0282054c051025222fc01c87e70006002400080a915fe500408040a980020a2401c87e70006189c0288129117e19044c3842101525bcc0e78aa715566b3c55040a9833e2cc203ccb0f1616575c581403980f2)) (q (ReplayFast.packedGroup 6 0x1d04d1f41f98de607e437c423b8d3a012210ac745042908ae383851a8447083c2448d4a843b62cccff421588aa445a024c04923d207da107c2030416127c2438d3c8417128c25087e0841351cc1be42039a865edc252848f1e7907de24580f8814b151405241f5896e40b20f9c33f05de0ee20f6c3b934160eea0f5cb57150a2a8c8868b0483cf1eec88c8afe83c7130437c41d99b0a0e0a0e9c1d326a23464c1f4115a4920cfc343811483a74d440e9849708fe34f20e9cd2f09163c5a0e7cf7f1ef21e1c7b140c58c16102cc5a95c9127e1ee47d680c4839b18c41e88289051a6d5c93241c588e646a435998b6818b031443541ad8c6206ae00381718c1e05c20b6c16d2595069e2058432833f1844c8d41918c5a336a0c6c30f217d061e773976d1dc105f627d917f323905e62e8853d34c505ce2048fa682e31514327416d92f222320b4c3a10665059e3d9914482cb26dc9da41638f12260a0b0c6592c21054e2098105123654020a8ce851c1216c4748410fa06e043a0a7c065023d052e1dc8ea4828b1cdc003413f8d021a1c3d141378a32001a08ac04108d1044e30589aa821b03a428c91ff311d042e074873f0a8e1462084c4c5219503ee24b80fa820f099432a41018ade4712000c0010a6903ee0008c3c81f3000429b40f5800214ea072c001167d03760008a0881b30464b0640d589ae134c2e59248819b4404e2340cb85125c747ee40c9a846031e8f582e2818b239cb4b9542800f000400340bb81760302061c00135d2001a060c42924c902ee4b3934081531a0c13140a787924822052c60f305d028639d96dd228669b4a8b409da06a221404e814b092e3c9a04ec4a3300902066848e97026235c203ec12f1b5101e689584f080ab4ebc4eb405180a230843e28bf480a31f0c3e48bfa80732064ceb402f8a1a6f42011c00116b1007e50e85a2801318b4c9e40058eb6337a000c0090001000e9c286650dba1e72000cb0500060294066802f0006007c01180050b6e00e422c85bf00a204a40008b4102120e7c0f580c5164e0b3456940518102614201cc0cd00a200be0118b5e8007008c0028003005e033401c8b5e80a35bb45ab4039adda189c2db85bf16ae2cec30a85ff08a61af41ad402f8006189c0178023000a16dc01c85bf00a2015403c9a43167201f4374809d10de71b204ec001013a2ca41f7975113c6560458b409d90de31aa03eda4300aa1f9c3138039000222fc5a79c6d0c8213d44c489a1033d01e60118003000a16dc01785bf00a201543138a0330663344aa49acf13ee3e6c50592950dd227f4ba8886f18d627fa02acb533486283a028c627007227c45478a83150271442949471359e29dc4c38a8b1f361ba494a8c6b14fa5d4453f402f80460014066802f00a217042ff85b7007251ecbc38b770c2a031c5224051a52e1704d218b5080470004011841b07e6014400f814f0c360154b9e98852e8210fc43e9745070e1ee401c8079013a5d1c55f973f156901e653a974714ed01560288005019a17fc000801f029e04a415e85c1021200bcbc48aa900fa2dba028c023000a0144b9e807900a902765678aaf0a4e2b6203cc6250b7201e45039a4316964fbcc3985b915b22d8cd118a0680ab008c028973d000a00e4524405180460004002803900a20154c39835d2f12189494b886f26ca274202ac0550bfe000c04085c1125e4a5c8f18b210a66627202ac03913a1014601183f3000a16dc01c800100aa61cc1ae80f900a2201494b947b2f1208542f385d934862aea02ac0030c4e008c0028039000218e42e0929723c62a34d219a2316a202a456f402f810217045bc40238006001400080cd014e007c0a78b2b005e01543f2840b003e042401182e9073d008e2ff85610046061a02acb2b019a000c0538005014a04a408491e30b360352017cb2b019a000c00080a7003e0014a3d8e17025216e40848b630b360982011c8e10aa100160008005004601540018627019a17fc1f1863f130e027405086270bfe00bc31f409d819a17fc00186270c7e261c1f1805500460014000809d0143028420882eb20fa24c43aa827f25162a8a050c1d31535027606685ff0006189c31f89871f36008c00292950002007c0a786270bfe18fc4c988b9162671345674055800a04a402a80cd0c52000415e85ff07c60cac31f816502c6261c4c4829d0b79015601180050c5204a400082bd010202842ff83e3065618fc0b28163131205dc4719391054a228ccf64023800a04a400082bd0006189c06685ff0c7e261c4c488e333da61740b28163053a008ce0e8001057a04a42ff89871312238ccf6985d02ca058c14e802f81020c0454e999d1555008e00082bd000a04a40018627019a17fc31f89871312238ccf6985d02ca058c14e89931172007c0a780232e8202041808a9d389a2a52011c00500020af409480030c4e03342ff863f130e262447199ed30ba05940b1829d383a000415e80050252000c31380cd0bfe18fc4c3898911c667b4c2e816502c60a744c988b901020c044048a9c800b001401780030c4e008c2ff863f130e26247cd88e300aa02740608081252a28e49b589fc813b189c2ff863f130e3e6c94a8b2280ab189c2ff863f1312261c7cd808100aa4b6c84b8a1480ab2cd45918389212d008e002802f0006008c2fe86270c7e) (ReplayFast.packedGroup 6 0x48c2a883511bb115460508b5a8a9f131c502454d800e11ac9f796cd042e2af4582800727de5d1c56b454b956e2b44ba38afe83d72af40f58b2a8a8f38542d48ec08a831854d4143418682146229fd4c3000d139e27388770b56169c71045398a7214fc2d585b11b7d14fe6cc8d968a776dbc42a9161040514e66e18dd30b52367229bd54d03c114d609f98348a6703c40f0453181e2001a297cd37090234fa296cd550a53126469b45278a4e14a46e484871b8114a624f848d1b79149e6e38dbf0912373a292cd4f1aaa123469f40c9884251aca2980ff03160322291c871033d14562a487653165103613d827d2066103214ec7a10f460c7c8e497b303a5063614e818d100e32821f2d86b07c9119e2338d0f091e3aca233c487094234321f2cd1d091e3b0213ac69f04ea1bfc48189090f7a48121c4c32f36350d360a08c78862f01848ba43078a7e001a07cc96901f10bf6005846683830c1c49e418d90160a720bbcf7d1ece1e147c240a3800e105c0bb82fd014606f40ef8b2b2dd64cc40e09139052a40ec470893d13aa0634acb42958a562d6a0e0c177082e06f40ef8b2b2dd64cc43aa8a8901465c142958b5b05fe2d720bbc1db150a05dc0e48b0507d6105c317831703823f6c444838737de279a0e0c00701d203843aa852b174e2d6a070c2ef07ea0a24070921f084222b4158417783be2caa051c88302ee2c641f2862f052a06f430581df165665bca878389333224f49da8fdb32f21f043e58fa1069a1bfc34d80a30381143e55f8ac515922a4c563928d14e914367ea956285930b2404e4507832617245918ae72e362b3a27cd3f514e913de17890d886670ccc09044f590d621a426d87a089e352a42e88fb135d61c0426d988889db174497544eb898e12bc3c744e9a3520e02272c53d2151136e3d58fcc814f0f44b5880a689b34bbc44b44d7806e118c3068c9a89a735e438d8d6689973ab475b84811da111f6755848d1d4d03e623e80f881eb11f407a444d88fa1132237c47d08dd126e24d8b3a893b127459d449989322cea03bc077167501d603a8b3a898f14c459d4497892e2cea24ac495167512862508b3a897b170c59d44bb8b762cea248c4911675123e2478b3a891b123459d448b89162cea244c4891675121e2438b3a890b121459d448389062cea240c481167511fe23f8b3a88db11b459d44a5894a2cea251c4a31675127e24f8b3a895f1b1459d438387063a6a024c48b0091082621282088477122c11d44a78a7e12ba002c00519c907de09781f681f7008407d416d881605b210ed33f043909d6029827481531abc05444938522700a084c6810211067e0cf802287330e64011446b92a2008a232c3eb09d9112e214874883cf1eec0f38ab688932b2c5728bf315d1111e816986b01391116340902e82ff004c0bf4443873e5a1a220c03f2506489215bc3f701e2073415b44339b625dcc6c944158186008a209c49316751046216838d030110368ff81d287f33a5c74e87871d350fc695f906087d321fcd0d887887c70a546ff43e18d9216a42d38e1287b3383436485ab1d7d0f5e14483ef08360f521e1c70b0be90f06a5683b4877f183c01143bd88a6001a03ece9700fa34221d2c6a90c22679c32385cb0de21e4443c9a990af64dea045cbe314b902160458085002d0e7e007801301310e56633875b19c507e60fc809c87271aec35781d2871b0054009812687070e0c74b438b9a2e093473c43838f0a3a7a1bec68721990dd6ab495cf03950d76319802286af505401140f3a922678c0794353946a28bc5198a2b122e28c21a0d20b05690bb6bd5834105da2cca1a0c39b07262c4a19fc1d700450cee903984c8407135c10143378306057a101c20316750326cf880c8866b04fc23343338bea02bc0e541d389a6074c59d4331894e2cea195d9cd000d0c862bc945083231cfc2a1988682e710dc49e860b1fa224fc4718fa1032205ca18fc73f33010c5e1d099a08627150c89e431183a2008a187c3111ef60c3c7c34311862220cc41f8f7286233df441a8f6a861f20e47b84309b32239ea183cf9b30c10c06271800685ff153cc7942f58b9a1672172c5eb3119028601182e5000e028439d87990da21b7405096dd2a4e1f5c1e694388143028401140f79fde5222050c2eb01420ba43d140a185ea184437482e901ee193c050800685eb0bd43c8885923590bd617487a305d71cec00342e980460b962a1800685a3072c0f042cba35a008a132d3ef000d033e2b780ce813b027426c8b3a81cb4074165907104ca135c0728369043e062c1c38b15088a2d1a072d07104ca135c16580e51ca2183c003426586d20994ab8819d057e59e2165d07106d211f41018265345d0b26049809b00c2133a160c547000d0afe0ea802285771534e30420b87de5ab48ed867d04150a9630583dd086e517449f87b911c633047c0429f80ce2522058c0b107a9088e1c583d4841f3a542d48e0a84175684c4d41338b6a04ca101c203041e082c1118d3a853b33a440a8c9e85373e0c146cee90f063b32028c051051a309214cc65d31bd0a5e16e8d8305c10a463088022851b21b40288c1f0f9a2fe2141c1df0045096612c8ee084ff0b4415d42758d3e46720e7c1cf14821e0c3c28f7484c7485490942618ea6060c9e68a3d1be5096e375809a84a3))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c445410596c2001c017842901820a24a3081e131d20fbc80082b307ae6944baf8085876e41bc1bd402f96c2001c01780230c1e6ba43188085268202ec06081ef020a1d14a30810d02d61734b4a968d08b61fa40f082f507620eb4220416b800e183c042810501761d14a309ae90c6204340b581c503c219346668cc52002026c0c1850b099505ae0608e5103c2215cc74410d8a8a65ac0864105820a076c08281dd010a030405d81ef000e6ba40e29967135e6414102816b141508165ad84c7033a04647168e331c4619342468e3082d727fc85a89f3141e3e5c4fb4105800e04142a281e1000e021406080bb03de6ba40e2816b0b9a116c23e416b800e6ba40b584bb16ad05ae2178007020a151404280c1100602ec0f789af320a081406983ad02d508163268105810a030440180bb03de001cd7481c532ce26bc31899050c1e3944cb585b710ae213c08280bd085e077c0699aa907da026c0e9920709ee0cea069c11b01a625fc5528aab060a2a62069c40f0326034a08dca7d16362c8c1828afc81a7514c96788ef140e2b6454394c116cd02f605e8b13153a4f0c59640bd817a034a082cb1f154e4f0c5b140d396462aac06993bf16cd02f605e8175020a23fc5674105a11217247cb40bd952a2a6c53984050605021604280bd1546641400381df02ea183c2a28e510b6e18c4cb58b19020a2b5c5778b2b16ae0f1c0c992cf1f420d2495a4105b20a001c0ef81750c1e151472885b70c6265ac56b8aef16ae0f1c0c9828111e64b3c48c8803058e1d54c5b40a589463432042c0bd0c62001c0ed854532d6077cc82819d35d24fbc45e80e9021a1c3c399874522ce62dc93283cf07920f4420182b123fe02942f984df038a45648ab86b503a602140828a9d15362aac5398a93071e235a042cfcb066e0212082cabd0bca2bba05ec007017a4fbc0db810503ba2d7c5518b2b0c5a3ea2082d905020a04665c18aa2820b06dc05e990516322bbc55194a111e623c448c892903c233341628abc817b64140ce8007017a26140ee84fb01ca2b5c09181b721d62a8c0828d9b16b61c745af41058a0e42d2079cd971b2a121467640e5b23a206c31890a507f902f6c8280bd159e2b2c4fb8a9515a218b408295c3159a11ac7d48ae0817b641405e8a9715d22b9c0ba81932b86514c5728fa108d624f413e8af8817b641405e8b2b07b6002455140bd833a42d470a402f96c203cc2158007017a0afc144940500466414d7480fd017603048e499370cba1d140f7802f01fe47e408d8119040a03941319600840b0fd47e397a281cb03ccdd3800703a26ba4c8293ef01ca1a34b3e81d303ae1934da240e5800e1d1415982b507de02d41d9824b158627d45638a75098e3e32017c0bd018202ec0f7800701e61d14d74990505120afc215900f33c658041f8820505ba2db415a91a110ae00bc07243f1817a641480780f3051210acb0542a59a7e3d047a3864d094a3d1205ec023000e03cc9f786350856183cc829ae901fa07440ea92650eaa200c40b881b03ae6cf405e900f0316678cb00845f039a51fc8bc937b0b066bfc290864d0afe1fb4152947d10d50a9635f87cf16b62d7c5958b1907e210141528a788aff2c1458c897d1655117e2bf8006817b001c07980bd0a86288205ec0fd000e6ba48e481d5320a46c407f842b24ca206c0798817367a075c401875503a2183c9f78635106251fc8bc937b0b0614843268b5f165628145ad8a8516322bbc1ef860b1f1a0fc43028faf017a1afc3348525094a20ec7a2427d87be4184db5843681e72b5c215800700466ba407e926501e60a7c8c9900e81e703cc01180070c1e18d413e845f09fa17d45af842b24ca205cd7496d72d9a5aca22fc023000e09f421592651036205c07e9ae908be0944bbe859e88bf008c079842b24ca117c42691ad16bd117e011800704fa6ba42cf427d8856008c932881b102e001c0ea9ae90c1e39449ca884f04fa166c12891ac84fb008c003860f0c6a65ac079842b24ca205c07e9ae904fa459cb59937a84fb001cb668b5e81e7008c00381d50856499407e9ae9320a183c31a886d0b1202ec8e481ef0b46161472881d132d6075ccc1884f0b36117c34796010b4a403c85580f3334a09f40f3962c8b4b47e471c827d1579161601185a301fa001cd748589239202ec0ea85a50a16117c34796010c9a161468e45a5804610ac9328589017607bc07e800735d247242cf45a3885649942c480bb03de03f40039ae923921dbc436857f03aa183c34396370b36167e326847c8b3710ac932881701fa641472881d103ae074ccc19601013664ac007897b201e0bec20096bc8b13641464b81d1000e21b42bf842b24ca206c40b81d501fa6ba430786350eee45e48e490eb26f6160c32685892a4611f48b880f3322e4424807458981fa001cd7491c90856499440b81d52d661174b008d1d0b0f3b042478eda8b0b1b6c2478d748b07183ccb596b30c8915fe21592651036205c1fec54307f9088e20082228af70d4476445778ba250522b7c351024636d22b0c28112c5132e26585610ad734442428eaa8ac3123c2408d0a89973ad46f28ea70bbe343223ec4cb08fa120c24c8eb48abf2cac5828aa311522c622abc3c922e5154e17082311cba0f2481e45518a9a02841f981d7130a077cb688125036e) (q (ReplayFast.packedGroup 6 0x123c78942cd859a126c2428f3a859b34e42408d4081cb1b9cc3582710d021b9c07242c78ad63ad215bc6e1056e2d6a162c4971ab50ade162867d000e148434085190dce0ada162c6e70a9d0ade0a08eb1092e3472159c7a1053e074a152c397271a456c49e85db28d107ce0f983ba85473c946a4849d1eb50a8615182a1092e125469142a39de6348424e8f008543347c2518ef6852b349c77c84971e0d0a1671384971c390a0642f832284fb3d8c6ae8f79091661ac7a54263a5f2224ca9396dd0e766a2c71e425fa352472493b8fc08417082c23f848b1a6d082e69f84971e31081624a849d1a8907c6532812a83cb356c7a484851e6906960d28f29094a3cba0d2c49d09363da2058c0b10be9063e1d0833c82cf3c14692848b1df9058e26c889482bb0f745c7415389463d5a08cc6e1288d040e1839b9281e7650400340ef950a3f4458240e59d623b042428d1c81a71494152848f09223daa064cf251a9212147a040af8a7a172c22985e3099e0274030808f01b6005c85480af0ca502e601181d7154600a60148007004602e40ef81d732ce06dc27d875501ca61cc06980c916ed034e01181df140a001c01180290172666c072860f03be6474318854303ba03bc06985d701e6145495991330e6e116c8df998106425a7a079c0290172008c00381df01de075ccb38123036e61cc0ee819d0a0e364a069c0070c1e077cccd85b7323a200c27d87690eca659c20f863130e6075c0ee842f114e396c28a86652192034ca5a83ed294d03be00381d703be659c09181b73336039420f86311106150c0ee873f31220c7c079912d114e0c5467585152ad602d41db83c734a223bc9ed88e309f1032600399670c62220c50781530e7e03cc4538e5b0a2a2d9c2d98b2281732d8400380290046075c2a181dd150a02e456b80ef000e61cc5af860b07d62a8c20b971b26aa2bbc47088eb1f423e6c4f0965b30c204645ae83a72b961b4436e80c88173001cc398b5f03ae2a8c0ee8a850a862e6c3aa836316325d448608b5d02262c12014c02303ae00a405c8ad681df077c50240b983ba077c0774029804607745428b5b00522d844c281df06aa2d7a014c02303ba2a145ad802916be3efc30589df11d24d541418a0480532d6c011816701721d5c3ac81d71546105c0ee8a8507ce1544641933b05062d743dc870f140a4b2c05f89e72af656640f288e3121e2c644508103031e4d540d282a1054605742ee8029078a2af43d488ab03e102e60ee8a8507ce075c55180070c1e4cc44f388e3121e3eb47df8b5f0aa2320c99d828307e62d743dc870f140a201c05f935502c602e40d282a1054617747cf86c30d8200a41e282850f526bdc71b90931c69054e5558af902a62b820b3c18b0046075c0b38551130a2d840f2cb5d15463e74c3041678046077c0eb81dd16b62a145028b5f01de50fc56b415daab25b0457741338c62183c0ea80fd24ce5c4c2fa87b10d625c5c8ac85650c9a0c82082d08b162503be0428631000e183c0f0841f09f664741f786b101de041497585cb2e2617d409987b1367904ce29e86310c1e17d489d93270f6211540ae949c820b03bc04281e109f66474358888322b203ca077c1e131d20214441802f05120fbcc8e99cb06ce059a042c0070c1e081412f853d010a114c2e5864f05ca625cb1d85f109ca65b4077916d131e0f5a042c085000e097c29e820516c24fbc30794c307f607740f2864f0be263c4082810d851210847de9a46820b2d7c595871318450216003825f0a7a079410281e131d20f5c0828fe9010a0ec46629751021a0becb929630810b078420d8289026663a408283ef010a6aa4dc39bb083cb001c12f82050c1e191c2e885cb03ca0784c74841b07de0a2400383d7010a55f4b6d958d0a0a0ac2042c1e131d204147f480070416021417d420b83c263a420d83ef000e4fbc40296f7370e082c264850e83cb097c2e585d1040a0a2400394c307f6098c2108fbd03c9098e414892f033a046471b425f840a2d8400393ef15462d7c317825f04c607747d48b2a84c7001c9f78b61040a03fc5af825f07f603c40ee8b2b2ff2281449e8fa11f360a24a9e82b1012e58fa12fc1e1059a2a12102cb61052a049409181ef836e3762086c41b07de1f8cc8f410588360a241f790f531365894bb38fdd05620c9412f40f396c2001c01780f3034204140f0810d32ce6244b728123036e0dac18f809b2f4a4f6c55e410d800e00bc5b0863101e6043408281e107de62cc21291c9039a10fc8608805056649ecb3e809b03a504360038b61005e03cc08281e107de06842128543039a0d9c21f410583422084411842527de18c4a6183fb01e204142a1864d039a682c15c90430ff200fc0c29bad09fa1602082c60f0c9e42042eb40f396c2001c318860f020a03cc0f094c301e2048c0db810d0c9e14642c69b62821b001c5b0802f0a860adcdaa9b0c81e72d8420f83ef087e2d8408280070c6200bc07983ab013667fc0f7810d024606dc9ed8a6713e90436c8e8631021907be5b084fb323a1ac41f7841f000e150cdea81cd064903ce5b08105000e00bc079854302f903ce01783b716c264741f784fb083e18c4003860f0c9e45bc0f794e1056a048c0db888b23520c7c896937d0f62144408c80f283df2d84c8e80070c6200bc086c41f2f4a) (ReplayFast.packedGroup 6 0x6a0c0c24085810a008a053c023000e67340798011014e01d41fd8631339651843ed874527c602bc0fc40f3804601d40ee81d10abe00ba008c0230c9a14fc01181db00ea077400883b536aa029c07981d1021a172c0aa916d010105563a9819d147a42d470c410d804601d40ee8011076a6d5405383fb0512184c08680f128ca191c9f88501052904361449b8905290046053853f04d6008c144810d0ba217341fd861301e2519428b82b10e5a1ccc2f98011007e05540e989cd083d09ae01182890a7e04342e681db363607440ee85d1014e03cc1fd80c90046411c23c829d23ca45b47ee410d804617442e683fb021a01040789b5e814f008c053826b03b6026c2e597430a7d09ae01180a700ea077413585d12e7109ae0119b39014e076c1449201012a0b8416e80610a7e008c21483cf00266ce403a81dd030a63942e6857d0b1e6d541da88290f6e0b1c00294231375029e01181db00ea0fec14481d104d6143429880a6857301844a4426b87f609ac298905684d7008c2029b3903ba076c03a828903a209ac1378331240240b415c4331804609bc1358405367207740ed807506620fec14481d10112252421d82b985ba10a415c886913b254e221dc28905b641bc1ea9b2724aa10ea202c0233672076c1fd81d105c20a1c202988088776d543a7440580460a1c02d811f0a3e480480384e5000d0ae6daa82b88663008c0e8819c86470c8c01142b9833a20a43a741ff8c9a008a03ac0750a7d043601185cd0ba207fa075c4d5066101d60118075320a0a2421083fb20d6076c0e880eb080a0212075c02303ba076c0e8916c815f008c30984ff1ad501d6011828908420fec83581db03a201d400397013672704cce680f1104e51d47ee93d9206e1aa408680af0f5a106c3269197019101d6011828908420fec83581db03a210ec006800b01d600fc01980410572001c3a2811f05ce476cc8081d30a7a01d221dc00707f603c420fc28925923f7220dc02304061484069440fb616008a202cfed28461ce47ee43fd827a094a1f9c7851dd50fc637c80050de10fbe34f805901f10fb602f89a287d7122c68940df84965a8412940038582000c06f8a5f00710f9e40c9706822f1b5408b43e187be102c21a8fdb127e176ca8343d9813a0f169038e38878734442458eb4876f3b3c68e84a309163b8419cd86b1d81000e36e86d1284e508c19c80028763356c7b0848b1e910eae11f9b152ac10e66736824d1a150e5e0a09080823b342408e8da8872b0c1c7f24391894a3ada1bbc9bf06ed0e3e22999e9043f027433e81f8832f065c10f40f981f211ba1bdc43b27e90d9e252849f1a1d0d566898ec509423b421a4c39519b90d0e1a1834911a612747b54349894a126c79943438a5a353a19dc4a1090e104c694420b8df200147f540c98416032219bc3ad0ba26dc427843238c9a074a190c53d0c1e131426680870c9e45d42f89018861b59ac8be41e586061be400284291fd60794448430bb3fa13d2182c1c12de10c0eac180050df10bee215839883bb077401142f5b2ce008a0c4da8b03110b1e7858ef909063bfa15bc3e52fb908d69c28235223d09d6315840b1f264bfa113ca8701722a3c53f89171519075e0eb82c6844b1cfc003421f83a609e4c08924883fb46c4b0099e3201d07ee07a90950899079635491790de102c605883c2828f35c474b812d1b5104d61f083d881cb13f402085812fd9007e00f8ea281bb0f341e48277064a09ea029c60f236d00662d88e0a800b0adc767800500a6037432680190dce19648e0868101073ac476084811db5014e0a3801980461934373801920661a04026c1d700a5006607286e10dce1b9432c9a06800b1a0437086e7000a00640948559009a40cc03ac1d7026901366838e810936013200cc6e10dce04a42ac80050d02196413491c1003201363268e8c80333a042408e84800b196437381fb22561b943708019137604a42ac867d0cfe46b42aa84e301ca1a0c340866704920134776807503ca349c6ae8d371a0234fc37f802d247623dc47e87790b8a4144002926e80eb392402d8ec11d623a941868481005a07f476d88fd2e5a41442b88dea809b01c403a81e5009a3cdc2428f4c809b0134333821f1df2396478c923b11ee1de4041914d1e720d0c37d421f809a12147a58eff1cbe1a7c37f923b11ee23f43bc889d20a2089c002c4510f7e00120fdc6e50dce1b8400c8249137619f433f86830d02199c724821f05c236e47738eb11dda5cec775802d04ea319a0a1cd85216d0066373986b0dc21b9c00c86810286075e297848f09363c620a1c1290ab204d632680539e5a234c2428f44803304d437086e702521564326821f03ae321c33f80e50d061a04372865b0cb2470417a81fb003245e4a3f98b3112e2f8c5ea981f072e0e44b9d8c5c80331b9c34080e50c9a1b940fd82f500a6087c341867d0cfe199c12482bd0852155c16e94d500320784daa814300ba5afa0fdce931d2a120474c4143a73a050cc4040199c925234b008143273a00640fd88f70ef249bc1129a371d2907ee0fd81fd1bbe0c2cb1642f59b6236ac2408dac826b1b843738129043e321c07282b70d061afc07f90e1112e1d541398071026a23644de878d16b5075e07286830dc21b9c27d91792b5209cc2ab81d70f590b361668f1b1a56))) (q (ReplayFast.packedGroup 6 0x2ce01180b303b6077c0ea80cd01ce099459580bd16c2029c0d583dd1546555c05189b108421b3a0d5c02304ca29cc0518a8e817b008c05e81ac81cf008c003854500f202cc05e80cd01ce0504c87839c81cf06c455e40cd8046001c05e80790a8a024404e92eb0c622d8401181d500f2001c2a281870a26039a05ec02303aa077c0ed80b300f2001c2a285b70ba2172c06681870356024413b827b03a20e84a55832d125e067c05e41d180462d840ea80070a8a4f94073c14901fe039c55141ab8046001c2a2807903be17440668187014e02cc0a58421157a0376dd284c9006a4b1c17788ac819b008c2e881df00f2033406e8b33265e2ada06ec0230c8e001c2a280790ba2077c066814b31660684358882103aa076c059818701ba318cd9e8689374a29d45498ac721122aba066c0230c8e17440ef80b300f2001c2a2877f0122061c13d82770d1203741e080cc81bb008cc5987010a91033613d8277076a03741968de12ba6587cb1e88908167008c06680b30172172c2e88079000e15143bf81d50356076c0e88b61014e08b42108239206e07ac1148fbd154608acd8b80e68457124c3a5422980fe0eec1c141eb800e1d0428781e5a65e2d720e8c023016601e406681ab0c8e1dfcc5981a10d6a1c048ac947306d608b43448ea5157a096472441ab8046001c03c8545030d033601180b3203a02e42e585d10b6e01e4003854502ee076c0ea814b01226f3c0c38023000e151480e807903a602e40a5860f0efe144c280814933ee01940e88247019a06aa0e8c0230d7208c4c5b80a68357008c05c800704a2091cd9e80bd268224ba0a5c2ed029505de32380228167008c03c80070a8a07540e8808d0122021c0f281df03d608fc12280b30d72005cc3881ab0bde06740bb892f10d221841d9832f063a057a0f4c62b03d107ae01181e503a2021c04881eb014e47bc31897b483d7008c003854500f207940e781d1027a077c0ed809103aa108411c9025194e07ac80e84ce83d7001c3bf845308aa1d2c24981ea83cb008c03c80070a8a1ad4a44802303a2001c2a2845503ca050410341e58046001c2a2860f0efe07920d5c1ab0045081e01186b50c1e4e7c115866483cb008c7288fe883a3008c03c80070a8a407410141b184920f620b5cf9f153a2aa4539813b87ba035e40382748187081c58740c1a1862dda03cc02301861d5403c80c1057e001c2a2877f25d618c45b08aa3015e12ac76091250b523b6a061c023000e01e409d80c302d6050415f934115462d8406b854509c604a476080e71d9e347411d8eea82d7008c2a28da506420522088c2e101d240946d2811108420912073d3bb1f46039a09dc023000e035c09e813b0a8a032a06bc0c30d5a035a073c02303be076c5429aa11655035e8b0901d05c101e6011877f00f21aa43aa80c301ae220c15f80070a8a183c9448fe71fd21dcc81b91eb0e0e146c09d8aa324fa0d8c58c40798046030c03c81df03b61dfc06b80c1057e2a8c5428b2b0c5e0f74ae8893d1f423e6cb2d92ff0316200c09a40d780462d840178631021d01e635680788183008c06182bf000e151406080d703b6077c9a08b611d9e001c3bf8aa3150a2cac1ee95d11dd624f449f87831f423e6c7d68ee7277658fc9da80ff0d5e2d7c1f885532751035e01184b5099a030400380c30a8a138c094934116c23bac7608ecf1a3a1d6402780f881973bac7608d811d9e255c68e40c180461dfc00380c3057e151427181290d52032c1f88981099a172c05780b908521dbc07381490a320b4c16c867d23b60304a3a854909b66464124819d07aa035c13682ad2ba6067cdaa8ea11cd63a5c6848e930cea4e4a06bc2730362465406b40e78046030c3bf80070a8a1aa415f80cb130202bc3b786310c1e039c282867d21920302073c023000e03a407380c30efe151435482bf01962604057876f07e2183c060816b235a679c26d416b8046200c05c85cb099a16dc05e94730dce1a0c55e95b11c9234741b582571d49032e01186a9000e183c2e885cd02d602bc3b990372fda1c1cbfa40c38046032c06186a9000e15143bf80a701e6220c01789808197008c3bf80c30d52001c2a2860f03b6029c8ab87771caa1c1c28d80b501d2032a061c02301861dfc05388830c6200bc0f240c38046001c307877f03b6077c0ea80a7018618c40e885b70b9662dc44b98b310061aac41587b107920f44a4f86f30e0602f407482b11f9609b408d9a371d49074601181df000e029c06185451caa076c5428b2b16ba2bbc5af840708b21c8c5ab40cb95ae2a140658aee836b1a7407c410f88520c0a086c22925d103ce011860f0d52455c3228776819715845af40af8046183c354810e814f008c5b081db03be0754551862f150a2bbc7e48b2a80eb01d40538d47092a354a053c49d092e3d6203acf311a6a128c791403f83b6008a008c53f004600440ed81dd03a20fec144916d056200fc20f40118656008c0e880110046076c04240118046004411683fb33961f6c03a98812682008c31881b480eb008c03a83fb339610a4318979f002208bc116828920864c94cad80cb20ed01d601183fb339618c4008822d0896530c99290768023008c0ed83fb0512074430980750022001cce680f12986021431884293396518405390430fb64f849f19b39015e) (q (ReplayFast.packedGroup 6 0x1032059c29133cd00ae8de87a0803b07c403c802b016607440ed82c102520a0c01f818306061e8c1dd807f098212d407a8def1de63bec00e8673009e0c048b1844c81eb060c3bf812901f637b4778804f060200743bf812901ea25bc46293bc80571dfc05981d103b60b040948283007e060c18187a3077601fc2608cf31a42347c2778673005607ea059c1db016600fc0c140b383e207441608129000e01e405c832b060612d41dd807f016637c2162c455045507c62618087012245d46db80068167356c7a4800703e223044b684e3034a02cc07a8ec683e3013c00e93bd034b06941d881ff034a356c7a4848f1ed9039607380e5088906960d28d5b058a126c0f842c5858a3d820f8c1ff1ed906960d2986b1db906960d28d3103e246a47c141f183e2353493b85ab19f907c68198d0505fa077c2c58d59320633c493b91a9239233f47c1834f1aad06960d284a3094a1afc2098f5320663fec8198e8b24ee46a4d3499031c5e3e0c2858dd100ae07c46c64413894607fc8198e8705fa077c2c58f5f320649dc8d491c91b9638a47c18f5d069f0b0c1a7883315ee097c59042fd88ea11cc32c82fc834b128c35f81a503fe3c7a025c4c300950e5e0ff84c3006e04249748396880f05dc0ff914b065a2164bf691ff1b0a0cf418893cc872f1e8c03c429d858208fe2098ec4814b02947a34171800e12341608467028205c4a8b8687037a188c01b8c45007e0a0c15f902d053a01e43d0823f0e7e67f4250830b08f20e5c04c97cf00be124a1cbc75516c21c3c595840b1112279c7d683970316066c8928407276a2aaa23cc92f105211e21cbd6bf18860e5a250c29d058205c423380790f421d540a095170e7e06f45b08623007e0a0c1c38b2b02ba3f6a24fca9d06c62c4a249c29d0739110e0ce89e50769101e5b08a73151a449411390210316279453d4397ad7e31dc1c0429788420a5a17fc3bb369e0ee214ec46705fe1aa424690ff080e0b041df829d206e04247f48396880f0efc1608791035a0504a8b42ff85fe101c25e8b5c880f119c2468037092604f41708ed515dd0bfe03c848d08ce00dc249813d2e7612342338109058243fca178407007e0bfc22197c3100600dc249813d05c2028414183bf053a2d845748c2315f1101e2468467021243fc160849f0bde463c203807909421f64a13879e8943119c24690ff027a042424f85ef231e101c25081bd216245ec16084cb16c210c423c44cb88ce123401b84932e7512862468467006e124c09e82e0880f127c246846721fe12843c88141080d1286354848d08ce43fc24f81bd0be20efc160903712a9127e233848d02e243fa233c48d0582127c0a4916908ce080c8e484a088cf0b04c3583c388ce0f0c7ab449fb206127a250c79d00f1127e16084671a9e0b04761849f0946019c160904706a9127e7a2848b05823d5a249c05f2319123624982c102820b34c35848c89270b042438006891b0b04223833a890b1aa41f84391891e0e42160c2c100f1120e42c86dd139111be70f847f1c5911867548ead09123a9a220ccf919ee125467d42059aa2081469944139d66120c75440a381463ab4768849b1a250e3e83a84610096118c32c93d704050cee237838e850f06dc29c4031859a121c01890c706760efc0d6823b06ba1e44143848505c211047a28413097a022c6de4487877e120628b85f1035911062408440890b0b3478c83bf035a17c41e080310282025402e8eab090e16a470d433b86ae1bac2f8922b07810b36166833b021f0b340878d2d08fe34ea23ccf731ece121c7a7410f859a122c24b8f14817706f405d810e88df11e424f846e88f311e424384131e2d11e678e84811e7911be1c7848d09323c4a22fce77049a345222cd095247911461df8fd888971a1480a44419d6a3b0c23f8eaa871f0e3c78d8f1509123c9a1c7c38f1e76120c7a8438f88fe12547a14023871e008a19bc33700450c86190802280a7014c011417182e2008a026c04d004510fe27680228877145401141918322008a214c5770045107e2788022880f26b4011440589ae008a069c0d300450f667968022826704cc01143a5874a008a1e0d01300450ece89d8022868715240114331a5d6008a18fc31f00450c4e189802285ff0bfc01142e585ca008a196d96b004507160e2802282f305e40114215842a008a0e6c1cd00450caecc0802282fb05f40114315b4c6008a05dc0bb0045035606a802286070c5401142dd9f62008a16cdae900450b1ec5b80228563699c01142adaf3e008a14ece5100450a5672d8022851349940114273b2fa008a136d4a9004509aeccd802284cb63fc0114259b23a008a123d915004508fe70180228477621c0114231987e008a117d881004506860d08022845b43cc011422ba22e008a0f5c4fb0045079680c802283bf173401141db8b96008a0eac60d004507462e88022837b18c401141b18a7a008a0d6c64f004506ae325802281cf192401140cd8c26008a03cc07916b5028e0518eab093a344205ec3430045028e252852880f302cc0518883005e01e4053c4af16b901e603c8ee08147008c0de8023057e2d84053828315462cac051908915ad029e01181df057e2a8c03c8b61014e02f40d180cd16be15340f28abc819b2cac20b815d15ae713449e8f9b0b8e07a205ec26516bd) (ReplayFast.packedGroup 6 0xc4188d651afe033c6bc41138c1618b4403841702264a34c3092a913ce27b447188f508ca06fa093c4090e4605ca08dc1d520e9030e00783c280eb0c1c3d1879f0dbe6f4a029cf4f1ece122c6b0403980060c52007c0b9000e00e40018171006e003c1ab82e506ba00bc04d920103c21bac1898527036e713c19a87a3027e1e84cfe940d0a26014c3aa82af070e127ca438a373501014e00186eb061500e6001817134c9003e0018171001e00ae2a78b5a801f00dc0018171216e22c4001c1ff0006217442b885f03a220c4007877f0072014c819802b00ea030c0b38127050a046c251849d1cfe09540a8411b82363522093c12700a5059e336866b040a128c79041518d2a1b2c4d280568187000c42f80391e66003c0e881ff0006217c029802b0186000c42f80f583fe3d6a015c0610055014e001885f00720744029403983fe000c0ef81d110be003c01c83eb0149012e1ae81ca80730df43d1400f83fe000c42f81d103be003c01c80f525d207d415181d1001e00e40ef80f525d207d4001885f02a2125c025415182a200e40fa800310be35520a8c1d1001e00e40ef80f525d207d4001885f0237125402540f583a2002c23a4039807207fc0e8800310be029201cc00f03fe000c42f81d103be00e2007c1ff0006217c0e881df001e07d407a8f5b1a92127417e8f2481eb030c17e804a8187125c24a8d54809734dc2518f32801f07fc001885f030e000c0e881ff10be02940ef8177021a003c1cb804b006e197404a8a0b2402004c2069bc4807369d4086400f814a4334086400383fe02e4595800f005e074407a986b10a6000c0ef85b7081600e443683df0192026c0b3826f04d21bac1db838102a207a44f788b901860c441868281086a0d1c08d40c396b642d42638ece8073003c017888303a203d4c358859000e000c01c8b5b015e032404d826932ea030c18893170f5a0b8457c40c381ea003c017840b03a2000cc3580c902ce214c04d8269070207a44f788b913ce238c137800703be0c341409c4d018605b69f78ad6807302845af400f83a203d4c3580070006077c01f807901421bac45e816d01920e7c93993c50502003c5708b0f17e62b1a007c16d005e03d40e8800703be01e445e800330d60324939803f0dd60e7c9e28281057e076420586dd0da2220c42988590172050409e83c10a3217cc26e870f001e00e4241921b03ce3f7cb9d88d714f105b605c8b2a82cf03d4003800303a2017485b992b013648546c2842304d2001436c83c107ce69c201cc3810072693a07ac00303a2059c0e9927703a2000c0b381d3206609ec001816703a20a140e9903301ea0c441228a93032613a455a40f58006059c0e8828503a202e40018167054203d42a681e1048a05b4563424583a2000c0b381d32066094a0b6c02f03be27d455b8abf14ea102c1ef86031f1e5bb413a97e7155e2acc1a587b923ea2ad207ac1d10006059c0e99033000e02e40ef80f504a600bc03c854d156e2afc563803f117a1e8c3d08b930c060afc38787552efe2a4a0b3c1f503a2000c086412783a249da029c1ff021900f6cf1819d062242aa001c007007a000c0ff83eb03a2077c19a8037014900f600181df007a433434381ff005e2d6c4418fe7039d00f600181ff07d60744052400383fe07440ef91ff10b2452c1408003057e00f45ad8b05140a131cc4c403d8172000c18881d103be5fb401e914b23fe0a04084885310b206ac0ff83eb0b6e0284375802f02ce049c029416783ce046c40a816680a71b44211805333e2509a093c003057e07440ef97ed007a452c08481ff038633ac2038dea80a7146c52f84dd3525003e3549154800707440ef97ed007a002c007800d229647fc140810910b207fc05c80530be60d3c26e8003024e1bac4e683cb045e01e40f04127856a33ac0a489f713fe27ec5f989f48007401c093856d00f2000cadd81e72d260f8c6048aae80a707fc0e881df2fda00f40d5851b005e04240b6800b001a452c8ff828110a605dc05c8053029201e409386eb0da2509c2fa87b5048a0e0460481e7156a2a4c8778ab2848b091416a837e80a707fc0e881df2fda00f40d5851b021205b4005914b23fe0a04340885302ee02e40f08053210e08bca6185f507920f34281977d2d66472c375908f03ce06dc6d4440d8aca14421f5c1df03a20bf21dbc46f1c4505b66c281d103be5fb40b64349883a067213cc1ab0be908fe04583491bb105b60ef91ff03fe08fc13c8d85033a0de43bd8862823f28c45158a3502da28ba029c0532ece118a029d76721ca047c9748052876327f45b08a0f22ca27fa1a7c5012f6508fe1a79277235e0292086c10d047d0d3e93b810d24ee08fa142c441050a12742518e1a865746ac5b040fb83fe03ea180c1bd02c503ee07d81db01360eda052c32b014a0c041f5432b9eb63d042488d488603122405241fbaa3e078207dc00701f6076c18081f1065604f40ef81db0df207ec00382c10a321e4433e86f70d5e0b8423b432b85820c040ed80c8860307ec16081db320640b40a441fb83f60b040ed986b00f20a768e487a083f7050416081db019203ec00341f185820a74086c46108fe125475b40fb821a03ec03c410d82ee116c160857903be076c0ea86f90dee1aa43cf85010be903ee22e81db02ee043419540f58582)))) (q (q (ReplayFast.packedGroup 6 0x740de829505ea009418380a1007a03f4933842b052608443c8844b00aa10ec45386870d12074c00a818f067a0db40e582bf2365005607e8765062200cc9e29817002a04b202ac091037a0a5400e8025007a0a4c933880301fa1e443b48211062202e438782f5060e527c41580e30f620efc15f85f527c61144a3781d3291a048402a9bc52f05015605a8adf141a2a345998af7017e0152048c1bd003a009401e926701fa1da43b280a108561cfc1fa930102c61ec4145812c807b028405580c10122033c07683870dda0c1c00e81170a4667f40de85b701720a5417a80250356001c39b8b5d007a14049f190c90ab603dc144403d870e074c01e901d28de0aac13b85f5064a156c07bc40301ee2a9454d8aab34be2a7207bc10516be5e6c8458b1a81db0244376801d037a0a5417a830720364fec0e994930575033e0de843b07420462060c0ab0dda02e400e870f037a0a5417a8025000e1cdc39f873b0876048c55181b7078e23bc7d08fad127a033c0768841133642ec06040ed95be2c8457b834516ed033e0ba80cf15be504c59940cf82ea03dc06794131335033e0678ae081c706f421d93a1272e43e441582c6815702e400e8025000e06f439b843b029502369f18468807b0acc0a4401d807a0a0c01e801d057e0c1c055808d0292038c00340ab837a053436f843b033a0534376803d01560c8400340ab829a1b7c01e8307003a06f421d86ed004a0bb41dc82f5250e052400380e904323024705807584662a4a00ec1bd029a1b7c21d86ed004a0ee401e803f0da60a5417a80750512499c1e783c907a21044216801d22c202aa00ec6ed003a3e64b114075807a0bd403a82bf085901d60a686d3007a01d427983070f3e1b7c331991909b606f401f86ed052a0bd4055801d2f7a0afc20840ab837a0a54183826b027a6d7201ec2f5029a06f436f843b0dda4a1c14a8025060e02ac18880fd24ce10ac3b284db32320b2c19f83b905da00f40e59717270e573c0c097bd2d4e30240288ea0807b55a4cf1803d033201f4bde8260815706f40a686df08761bb401280ab01720bb2055c1bd029a1b7c21d819d0dda009405580b90772382a055c14d02ce02e40aa813703160bd40a681bd0dbe10ec37692870da60c1c00383bf04d60ecc32284cd096a45b40f080ab0cca01bc08180ec82cf0bd40914137829a0c1c09b8155898202820a6c3070f4504b60de84e104f1041e0919b5502aa6e446dd41038cba158c17c83432f9903de4058b18816b2d7c06780f7016a2a1c6be8a7e81ef2c4c85e8b1a816b02d45038d7d13fd033e56890bd15b102d6b278b2a816306ac05840a184d6001a012c415004a02d406783a90141033e0679be28143040c01283a3070e02d4df1870f01ee0284003802f227221ec2a599c704422c3a081c387016a09b43aa9be30e1e00fc01280f7014200bc54783e114fd02d601280b501ef0e9c1ca80cf85ba1a1420f40b5816a0c1c196835d03c2173c00340b5804a1ba40508003060e033c06681ad0be2001c25398f1016a38fc1d480f704ca1ffc33082f7372610840808203020e525a080d01d08f601ac1c240f7b3fa50da05ac00307460c2a012c30700061ba405080b50b220094df182bf04da0c2c3878755070e03dc0968b6081ef00941368755057e0a0c24f8b60804b009407b80cf03ba27fa07bc0a1016a16444018025060e000c37480cf019a0c4408081ad07be188c07b81a7005d03de0018387061502d605a82bf0622033a05ac2650f7202d40128b6101ee040c00186e910d20e1c0509be304da1c3c3aa812d87c22c8c1b18aaa81ef0284096828337c600fc59a826d0e1e1d546d080f7172904b609689fe827f41b40d6412d8dd2028418381dd0f420e543aa870f025a36845258363144d04b65098363142d02d601280b5007e284405a8025007e0c44081c9fd2af627ca080ca71149655ec51340b5816a1ba418f800681ef0d8c5bf40b5800e033c07b80b5085217c40f283070dd2024490383ab073903de05a86e900060c1c10180cf02920a7c13640cf800e10a404fc0b902e5009607b810302ce16440c9842906ba17c43748003060e059c94e845708a60efc09482bd072a09b41858959063e144c4cf87a503a25dc409682d305b614ec01282490a19009613686e900060c1c94e812920de13cc8fc853b20c63eac04f80031062392409f8de7004a033c75a8e0f1f6a39ca067c101019e3842080c5a9029a040475e41d18dd2000c183929d02520ebc09695cf0a7504b667584ad1162134c096843283271ba40018307020603dc0b3929d0b2204a417280a103260cdc1ca826d362a508c87c94b90f6611a4aa6940d03c1064e08180f702ce16443748003060e4a7409480a1072a09b4cfe9b150ea2508ca5c80110f6608b41eb81ad02e70d740f041678dd2000c183826502ce05cca5c8193307667f4b3b419380060c1c1ca851304da064c14f8134832733ac256813482e70c1cd8a41678dd2000c1839ade81ef040c09486e900060c1c0cc99e3033a0d741ab832d02ce0994c1d80f7389e0b220b3c59103a24a72081c6e900060c1c0b381730326040c10141d1b3c60674116835d0359064e132868b060e000c2568037045a06b41ae819d026905ce3748003060e133c081c1030d6609b2081c6e90205059e8a0826c827f) (q (ReplayFast.packedGroup 6 0x92403680c3006a407406784b71c71033e0f285f10661030e35684ab03ca08ac26e9b4123b101b602180bd036201b425584b5090d03061dc815b02ae413c0f9406d80da02f2021c249062e010a058d01d1c7101b60d880150f421acc4ac9b92808700d480e95b080770efc33294250de500d61248035240e00ec15380e90a2602f4061806d008659f418c99f508ae115480e80b10182458406a94c30492033c01282d90a6e049206ac31f20060eb4726817d024902c60d886b30161033e0fd83b881170efc3329b3d12a500ee1248035017a030c03684a9015a06c401d9517066100ee1249207008667d4b3e958d05521cfc7eb94c300f200ec20c81fa8077530c0d88249087a0ee40f082d9038e33ac1d84035849202f4061806d0362033c32c847118ea00ec9e481e50be6137c045809d006a024c9388fe32d420afc178815f2b1a0d940ce408b84921964238803b18ea1aec35b86b30362000c25b808b27164c840d887a10157067c0b0408b84924f240f284df0be606c4a7b808b07760ee4106958d06ca26a400b408b85060964c4d81211b660cfc6758a6114b6022c51d88071eed00ee63a81b104560ecca28803b0156137c10d82190006005c18c9a5102be0d941a483b8819f092405e81b10186522425b901d0991030e0d883bf0d5a12ac341866509ba19149e483c080db02f40d88249019e030c06f80d500da12b4085807881bf481c536809c81ab030c05e81b1049203a41a08215367a640435d83fd05c1030e12480c30401033e05e84b70401030e0309202818319941938218817b092405e8c6f30d640cc26440bdb0d640ccdd240b581f6175a058c79d039e2d6a04fc09f06a902b603091c2815745d404e40a189a20b3204fc36702a63442048cecf07e63b8203ac5471db5015635683f080a31974b264031817201445b08031012220c400a85d7000e06f402a82bf0062024441882e901f615cc21d809f36aa01d407493f30512200c5518b192eba2c1204fc00700aa00c407d89b900eb001c02a8031012220c403a803f057e2cac0ae8aa3150a049c5af40559656001c02a8015037a00c4048883105d2027c21d82b10bae116c07d80050219027e02a82f5002a00c42db809110620ba4da88b19087224f44a08fa111660284405945510922a8c35f809e81432c6402a8015235249dc8198308813f07f4052405596c2014602a805101222a1419f813b1655015602a8051015501d6174873b0f3e0e943d1405580a2024454282bf154601541418b2b022640845af90ad1609015615f8b57154601445428007006216dc048928d0aba2d7cd3092f91609014601f800724822d7c04881dd06222a8c20b8b2b140a636457799cd15ae0704afc403180a2001c05c835706ba00c402a845708a60054048883100ea5f6c97c830300fe5d4a02ac031002a0ba40488055013e00fc003823b0e7601d204fc09f00a3001c17480cd035a17c40ee8031002a0b94048924132da014204fc031000e0ba41ab81910be20794c1b936d2b121bb426782b90f4101561ae8357000d00c60b882e9013e61ac02a8031000d015604f82e900aa0d740d683570235015604f80b9014205c4174809120da06b40de8055140902860b882e9062a0d740f0924107fe111429a822e813f0ba414e82e9012212f47ab8f4509123daa048cb5d0122068c0508025000605c417480ad071e027c1ab40ad96ba009400181710122068c174809f065902ae05c81e08143009400182e9088e0094001817105d20282048cb5d004a000c0b882e90122111c050c33b04b60b32048c2e916ba000c5428091019a06b43118311011a00940b880a130d640748e49903235269a43cc886910c2144c1c38595045e0f241e682e71656281455197a915dd0286012800305d2030a048c2e9000600945ab84bb0122003c17e83c281230094001817105d2111c19d825b021d02360ee8a8480a30144595407595462d7c5b08113150901565958aa316be2d84abd830531b20f7c58c8b0515de2434d598abc80a32d5c5af891716c100f617481710aa900ce0ff801d817a61ac0eb4015802a02e40128033076a00740de8145087500ce02886ed002a00740198225223d00ce02886ed060e045c3d0803d0066005405c801d037a0a5417a8025203a0154af091f727ca0354131810680ab01443768015003a06849818821046a001a028c015004a02e403f8ea4807b00cc00a80b9003a06f414a8025060e00f436f86d30dda1e4421d83bb00fe0b1c44b821d07920154003873f26420c84604805080ab0a440c4403d837a0a5400a80330172007417a8025014200f40d083b536aa03b4cff80df05d601460ce875300a201d470c403d860e1e843b499fd003a06f401f801501720bd44478007077e1cdc39f873b270a432420087b32bbd00ce15f801d01fa1e4421592670622005405c81bd052a0c1c019907935fe0dcc01e88a70e6a1a1c39c84010162133a01ec1bd052a499c0199aff20f20bd48cc8025002a02e4bb0801d01fa1e443b2842b060e10eca4899e3011a4a740e9812d06ea1cfc88f4033803a03f43c887690eca10ac9338015017206f414a82f5060e072c9c380330cca1ec4046929d056606aca468332806703f43c8842b24ce0c4417a81bd0e6a1a1c39c8401015a0f54111836106e2447c8d982b2802b) (ReplayFast.packedGroup 6 0xd402491db24664f240654049b67a1a4c15482492792003401a84e3008a3a0c75b8d7b046247fcb3e8ec52b1a04c40da80491dbe36cc35882db024a09640f64059801a1afc264403f849203ec0068d15279200fc8ff84c1099100fe01a800d1a1a0924022803f05d20094064404583a606c4109403f9a06016400184e304921be401f81b11a2e343cb7d81b4805b1dfc29080a103a600fc12480030df2392400583990cf248f4016894b2172117c8ec8693008a343468190df07dd011612693c11cdd00fe001824923b6431468a8e770d0656ba009c1b1001a092400083bb077210841778fbb006a074c0098519296256c2009c24900020eec1dc8421001a0bbc7dd81b1006a074c33e91db23b201cc8bb83850026070c021401384920afc6c292192b61002e1c58e488003017c00081b1001a00d4005803f002608e411b8047008a2d6a023c249008d00fe0d8800d006a138c124803f0d6a08dc0238249007e3814dd880a90982392467782571d2e3a54749845903ed011e0e99253119d011612480a923b2391472482572cc63a5a009c42104a6302446682df0d061aac8f5400b80be00040d8800d006a138c12480710016094cbf88c090d061bcc32f86ab008a0bbc83282090846004c094812f0ade2d6a009c1b100e2017c01a84e300b6004a022cc0904a6092403f96a90102004e74a804f0121002e0388001001a00d420781b109c6092402295a1271e616c009800b008e01ec03f807d01233a5474b81b51d3d01ee17796472fde0fdc0c0404580e2017c000800d006a06c427181d3119e021c03d804f16b60e0c3fd825d008a04c40da8ede810f0924903967d054e03a407881fa80e3003401a840f0362092401f9179048e268c8628207002610340e9405f801a347202dcb5d07362caa01fc24904a64964604403b8362003401a824903a6233c1298455240e03a4103400184920bb401d81b1001a00d427182491a123a5474b804f00023a7c34e80f9010201f45ad83830f065a4c74e93c9181100060d880351d2a003468484e304926ec400084c1015e3a4c333949f00421134751894b0d4242e49e040019a12013c74b88cf04a63a6c6c483f9000100ee12482ed0362003401a8d091d2a3a5c01d8e9f22f24b5486282528077013c271869d01f204bc58c8b5d01a22bba006c0350492003401d835d007e46cc19f805b0396403c211805f00060bb41dc882900333a5400c8ea280bf092401d803f06ba0cc404d405b849200fc04d803b06ba0cc40188249007e026c26680cf007600348d991b908ae471c1e084dd28fe04940489bc5141500fe15f803b80760924006803f00b6033c3d083ed063e229c9389ba480b7033c06380248077092401f800d019e00d401d805b099e114c5ad80792cf2066c2b283bf026a0244123971480b700ec124800d019e000c07d80792cf215940bb8b5b077e09240489179024a4dec1a1817d029500fe01f8003016900ee124803b007e000c37c403b8492031c06783bf099a120401d84cd001a092406380cf01e6050402d93c9066206f40388d6300be07740d7917723aa0cf45ad8b6132ea1122038c1410109017e12491c7006a04d202dc249099a031c067823a807713340068249018e033c07980710cb219fc33e86830dc60b14a63917500ba021c1a6803b104a07ac0f081b303e60cf40db807f023900ee1248139001a00d41434025804a1b4c36f803a807f05c404d40278702441475d8376801b0924061800d0172009c02d84c3007d016e02f800d0492009c02d80b902e211540129423077204f4039405f801a0924013805b11da481c01b80c30496017c4ac809880e70b842108574807f00fc09e8037049205c404c800301f645248a3805f23fe155c0f9824a80b701e4013c00d006e092401a809b0caa024cae784c308aa0b8402e942328ea04d414b9538801b02e406f80350492033c06184e3001a1464ac480471d9e3b840c380011d81003606f824901860034013805b24066e92013c249019e035401a80c3099e003400180270772108406e4027801a0b842ab80df0492030c12597cf27921a2439f991f28ea109c042400d81aa00d412480cf0186133c06f80fb00060efc02f9589078217c40068027077601fc03980e3079a0b8cca783590e823a840a38a3c81c709241df80d5006a033c06184cf01be017c0398003077656241e085f12bfe07840e580e32ad240c413f836e80e70f2421395ff03c1009e02f85a12406009c19e98d50d0a653c61597ac804f1954a8183b908420da4168400d8492033c06f805f2b120f0432a800d0b42480c06a80350186133c07d8003029e381416782d501c603b48dd807306523bb47588ee11d9e360477780910d2a20cc01340ed867a1a148a7919b0fee1ae4a9482ed25f20e0c0c68ea281c70924001822912b22d6a06fc0d512b201e206ac249013600d40f880c3819e031c06140cf858206c404d40c7898a042404d80fb02e1030e06780af01860b8490d86af0842031a061c139078217c40619226819f19f428c922b0cfa450c061c4cd066102bea119475015d02f60de82d92b0902c693a8134815b3924bfd820f04ae34342d48cf480db34342d38d1a80870b8421082df07a60a3c7e999b4806b02f40678249008601b40618035049202b405840c181821592067c0bd0086))) (q (q (ReplayFast.packedGroup 6 0xd400180d2809f49dc007404d966a1c74568404796be1c7456b4035802a011c01a9b99009a15540008abc809b000c021801e808f010c0234049802a0782023c00305d2007a01ac3a9006a0d740018043000e01241f280468093000cc358586808f0efc1ec81ac808b003c91f804c80870054a844017811e022400b403f8362002a01ec1251fd210844824035833a003a019c0750043003c25984ad09724a7400d400f8042004c0078ee11d6212640ff8eda8027003c010810d000e0efc00a80130042003c0309215078217c48de81ad00061e845ad802b014e3d6a010c01322f6003c04180b90006004c00a809b04e209a4019838136a23a92007c00f002b00c403c400f802a004cd32809b001e09c47608ee109123b3a007c035002600f400a92171c2a392400780032222175c2b380211bee67cc7b24021806200aa007c035002600dc9009a650136005470a82e5080a0efc0d681bd06ba003c23c80212d7e06da01ac0310026699400a80350006465a01ec015002647fc616803d34ca16340188034807b00c4009809b04de699404b80151c2a00d4888802b22623c1a01ac02b11610086bb98dd4802b004cd3281ff00e9004e00a81ff0042004c35f84730149004e01086bf014a005470a86930d661aec35b82c7002612742518f251ec63a247b3803504aa3d9402b8b610cd61e9c419890302a21d5c82a40138d7e029435b86bb0d6619846a48d5d1a0e358424a87851a6e00d46af866b1066054400990531c7100d6001858b0bad00860108d55002a000c70a803500620fc201ac6ad0d5634fc2d880528043005470a80211eb661ac7a085930067000c016c03104150086010848b067100860528015000640cc7479903235247240e28dd716c23df413e82c30e26097c2184015802a007e1e1986b013d005670a80150146007c6a78f6b09223d140108f73007a142c8198d8f1d1a095402b8907118604acc818dd48043353c24891a91e89007e00a801f23520e44292401f802a38542d58d61094a3df200acedb30d6151a006c06b2205002e124800100a21984005801500424074903967d003e49741208243007e00340438065029228ec775401f80020bcc1fa86630cc21974124802d008e3ef4a0599cb00ca0bb441482d700fa044400f402dadee0ee2010d01d03a50056124800100a220ba006c1bd1131002e000824900a21322000c249006a003400580b9006200b40d8840f0142080c3408457007604a40199bb10de656840009b6f002a0ee402292070042010c09181b727b500861dc835d0846008417f404587725bfc01f84232a3e56dc17f403f8252048c2998cea806700340058035005a06c410180b9007604a405086810dae00cc022803f02e60cc2022c0a10492481cad84033849200d40058031005a00340d8820301421a0401d80450dae04a422b8033206253d403481a9241e5fec0368e4904ae020403e80d921c900ce1248035001600c4016800d0362080c0508681008a6d040198049064e04940508249015a02c47de967c8093092490380ac808b45dc8388134807f03c4045403b806201e45024033801600b40de8330805b002c0b88a0500620924019800d0df21afc01680b9006a138c03b8b5b005e1534263862b1a7e11b45958a8516be0f740b2837b0e2e1c4430582752ba202dc40685ad063624f2019c035001a002c20d402d801a002c01a841b005a0924188800b0062003401a83bf0df21f3c01d80330d5e04d40eb819d1b0a142c27e93a30a3a0ada019c6f50d0200ca01dc03104920034016800b006a00ec37a868103ad00ee0eb86af04620ada016c00d001600d41e1401584920eecb538c088017003401a800b064607fc05c803f049200b400a81e10076530c903403f8006092400980310002115463a803b801a002c417402d8026002c0168455001a09243d0831f0f464e7c1e2402d80261154006800b006a6f34001824900020ee41dd82ef084600b4417920718ea694445683250116297cdda823d099100b61ae824901f6008652184512c190056009800b049203ec0108283002a000c1df817712b21e8418f87a337261ad401d92a7240e1cec280979d018217d2010c2bf0016003441781770026000c141800104920eec1dc800b01f6003490380e901c205241c6856508a24edc26440138016003401a80a4801700c412480030df206c40f180b900020ee4010800d007e004c8ee8b5b00160dac1c991d90535002e0d8800d006a138cc13800b0e1e00b2009c24900061be40d881e3017200041dc8021001a109405e867d008a609c00980f316b6002e724845f0f06002a022c36b034100fe12480030df202e400083b910060684001802591f22d82010c003004a02a401f8020804b092407d800d006a0ba401291ff019100fe38786830006092401f81e30df21bcc05490c516b608ac0d886ab2d5252c414682a7017208ac0749465036200341248001002607b41dc835106562d84a8f8ec91a2e04bc0b5403f8d06000c174889b004b0ba4260802480432d6c01f8003001a00d427182490efe016402480451d7239dc0d28edd009e06c40f18683218a3b1c28c8eaf1dc6194401081b51dca19d486f40498006003412482530df202e4000404584921a24001800d006a012410b92072716011405591d88093092407d8003001a) (ReplayFast.packedGroup 6 0x2d840ed8ad701722a1402a8b2b08160f7421b893f02de2d5a005c0b90006006c00580191afa29f402b8ace8033006c543805715b1004e00f831101722a1459583dd003e000c9338032800b00140038009877e0142002c013001a00240168031000a51e45514005801a0014018801b00ca15ea002c00d00060064002802d003601940108b61100e3d9a00fc0091545004e00d85b70023000c03284af01ea3daa004c013011a006c0038b2b0006009c0088009037610241ef97cb0e4624fc4a18fad116a2d5c001886d003e0094034401f801a21b40d8845303b6007c033817b0a820174115401f83b6114c0d8801f0b3a51443dc870f217500460098a85000600240dd81dd1656001c20483df0e462d5ca268011160a013c152400996be00240b68006801300a45af8013150a000c1ff8b2b07b6035c0048b61055a2bba013c1bb0091004e0d181bb0085003641880028017006c53f8b3515a2013402d40038006002c19f8b2a80072d740058311000e00bc00d8a8508160f74ae8893d127e3e6c7d6800316be015c7d98ad70f72003458291f503d10036471959725b615a401380350019000e017801b07ba57444a188b5127e238c003800308d600e40318b05007a1484009968b0d7e2d5c3c7870f2d8d00fe1fa842b00c20c02005c00b16b900ee25f80408017001c0218003008e00f4001842f001601ac001801300de011428480e5259a0694a618024802700d4001803f2326004a00ac0590075002e00a800b027d01be00a814280db002c22840318062121201cc00b007101ae005843e80d313ac01d4067802a45b2032c4c70075018e005817880c300c40e64009801200ea02fd53d00750176018902680b74eac01d4057a87e00ea02ac0bf0075014e00585f480a3002c0d6404780860774595404381720122020c01534e500fe029841a807b002c198800e806f00c4099403381ae2d82013c1db03620d6a012c0470035008e14883e880430bd405d401f83b658ea00dc03116b5006601886f88027000c434400d80060312005c0b90062002c00981c90019002e02d8b5d0036008c00f8019001a004c20b800b00b6188ca0d8b2b13da27bc47a88b9037e63340c5905d0041008e00a835d036d006e00f801a804306f4013401f8026201c02d8b5c80330054005805b06ba048c62b801f004640740109223269201fc00c4023802a007c005835d18ae0e04010c0ff0026003402d93bb11ea27b420b92952596326200fc80301fe006e00992a90019004e0de8b60801b0d74551400b802a0d740f0800d00b6002c2eb80e7002a0d7402f801280170054011800d00b60d740de817701ce00c4012801b07760ee400583f705de007ca498033006e045401f96fb06a5007e10f8051099e475c09a401b802a06f4018805b004a039c0bb8023001a0d74020997f203a4f6400d83a10ea6007c62b836506be0db4170805d0079007e00a901d004202740029959003e299cdeb401b80b60d740de819d1052006a020c015001a0d74a4980410742067470a80332df642d2020c01500b60034a49803706ba17a41da80430372010487e8185006641bca9e9a3a808706f41e583c907f605848e588250202113a01ec30f047d00de95682730ea5009600a8023262e1a141ff803101ce05dc02d835d037a00f401281f9366e015c0288037059100f698b80e702ee008c006805b0be269e4a4998f121a20cbc1c4915d21fa4dbc23d8134804b4c5c01880e702ee008c006805b037a65fc012917b21624db4035801a804b0054342835d0be217bc04e9489366e022432f936f07420cbc18e819d04e6057cb1080db21c61d32005c01506ba315c0c5800d00b606f402b8a67023e002c003402380b606f49668b6116be2cac1ef802504e9003600a835d03c217c42f7800d02ee039ccb68006801b039c00a800d02ee40b4021835d02860192006c17701ce008c04e800d000e114c007402381ce008a015c2e909620152011c00d0046656409a802332b20284018805b0d0200aa011c05b037a17a42f78023053242c42cb803100570ef47f54023801a016c1ae802308860ee41da8267007a00c402d915f005500f602d85e90bde165ccdb8598805700541ae81e100de001c06d9476804700540068031000e008c273840f0055008e02d85f10bde0154356847b004658ec1d08cab02fd007e0de803d05c10036003835d033a0d941af836d001a01740bb801e80bb1ab4080401f881e039c00f400d800e05dc006845324ee0172006c35d0bd217bc2cc800d01d50176073820280b7039c018801506ba017402d906f00c60182032c0330405016e02e805b00c3000c03a405b80ba06f41ae8aa316c2062cb2d8fa1127a016c03086ef0a9a2cacc7b8b5e80c300541ae800300bf050c00f405b86ba06740de8b610006016c101805703360ea40ac912680bb00540de835d010a0784003805d002a0d74837976700ce4f3c8b0951702c22454868405d802a0d740f0805b203a06f45b08aa3082e188c59582e10eaa4f6444492cd13de685c5af405b802a2d6c0de8b6106ba049429581ee80b32abc5628ac714ea5a0c55f4057802a093a028c015019a0184aff404f802a06da01bd0b1026900d600a8003006a013c0288203067600dc04a805d002501460018035009e0144029c47d31c2003a028c521009e)) (q (ReplayFast.packedGroup 3 0x70c0ff801d0a16017a000c01f001a02e4001800b00262d7c0008311000a00240ed803f03061d4cda98dfd01de1dd2009c01f001a02e40058311000a00240ed8b61044e2cac09d800280174fbc000c00b0172007c00680130032000417d88212e71002e006801f0026006400080fd0d62001400481db0036094401180b3030d000600f800d0006008400c842b000a00240ed801316be002c4108001002a005c025803702d21d4cda98eec802f007c009882110460014004821103b60efcd7f819506da0de4036805309ba005c0cb4015801a0052005cb5f0042001400481db00150086188801e8033007c18880050012) (ReplayFast.packedGroup 1 0xe000c00081b1097a003400081b1001e001401d801b03fe00440158082800b007c00081b1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43134 : (runProg 6 (evenMask 217) (s43134,get4 s43134 0) p43134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h64 h76 h80 h88 h103 h107 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4089 u12 12) u39 39) u76 76) u103 103)
  have u81 := (R (R (R (R Z4090 u12 12) u39 39) u76 76) u103 103)
  have u33 := (R (R (R (R Z4091 u12 12) u39 39) u76 76) u103 103)
  have u97 := (R (R (R (R Z4092 u12 12) u39 39) u76 76) u103 103)
  have u43 := (R (R (R (R (R Z5030 u12 12) u39 39) u76 76) u103 103) u107 107)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s43134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2998,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R (R Z4741 u12 12) u76 76),Z920,Z920⟩,⟨Z1552,Z5363,Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z166 u12 12),(R Z3209 u125 125),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1044 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5618,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z3498,Z302,Z302⟩,⟨Z1310,(R (R Z4981 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1956,(R (R Z6805 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7706,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3739,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,(R (R Z5065 u39 39) u103 103),Z1410,Z1410⟩,⟨Z2171,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2171,Z2171⟩,⟨Z2841,(R (R Z7847 u64 64) u128 128),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3038,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z4766,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5401,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,Z7362,Z2381,Z2381⟩⟩,⟨⟨(R u1 Z195 1),Z3320,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1118 u24 24),(R (R Z4928 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1836,Z5704,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3564,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1342,(R (R Z4999 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,⟨Z2751,Z7745,Z2751,Z2751⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z3783,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1441,Z5144,Z1441,Z1441⟩,⟨Z2188,(R (R Z7083 u24 24) u88 88),Z2188,Z2188⟩,(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3067,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u81 81),Z4835,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1723,(R (R Z5456 u39 39) u103 103),Z1723,Z1723⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7505 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3353,Z262,Z262⟩,⟨Z1164,(R (R Z4947 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1858,Z5757,Z1858,Z1858⟩,⟨Z2633,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u80 Z390 80),Z3616,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1359,(R (R Z5017 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2069,Z6856,Z2069,Z2069⟩,⟨Z2777,(R (R Z7775 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z3843,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),Z5188,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u43 Z2248 43),Z7139,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2953⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3099 u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R (R Z4882 u39 39) u103 103),Z1018,Z1018⟩,⟨(R Z1759 u97 97),(R (R Z5534 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3451,Z285,Z285⟩,⟨(R Z1197 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5834 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2667,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3668,Z459,Z459⟩,⟨Z1390,(R (R (R (R Z5035 u12 12) u39 39) u76 76) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2116 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2810 u39 39),(R (R Z7811 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3879,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z7204,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2982⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3006,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z924,(R (R Z4746 u12 12) u76 76),Z924,Z924⟩,⟨(R u29 Z1556 29),Z5375,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z177,(R (R Z3235 u61 61) u64 64),Z177,Z177⟩,⟨(R u93 Z1070 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z5643,Z1824,Z1824⟩,⟨(R u113 Z2555 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z3506,Z317,Z317⟩,⟨Z1317,(R (R Z4986 u12 12) u76 76),Z1317,Z1317⟩,⟨Z1962,(R (R Z6818 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3759,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,Z5084,Z1414,Z1414⟩,⟨Z2175,Z7009,Z2175,Z2175⟩,(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3048 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u17 17),Z4787,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1594 93),Z5432,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z7372,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R (R Z4934 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1846,Z5713,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3575,Z353,Z353⟩,⟨Z1346,(R (R Z5003 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2045,Z6839,Z2045,Z2045⟩,⟨Z2762,Z7749,Z2762,Z2762⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3799,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1448,Z5158,Z1448,Z1448⟩,⟨(R u43 Z2198 43),(R (R Z7107 u24 24) u88 88),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R Z2916 u61 61)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3077 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z4846,Z989,Z989⟩,⟨(R Z1733 u33 33),Z5462,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u80 Z2470 80),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z266,Z3380,Z266,Z266⟩,⟨(R Z1171 u24 24),(R (R Z4951 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1862,(R (R Z5792 u39 39) u103 103),Z1862,Z1862⟩,⟨Z2649,(R (R Z7663 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R Z402 u88 88),Z3620,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R (R (R (R Z5021 u12 12) u39 39) u76 76) u103 103),Z1369,Z1369⟩,⟨Z2073,(R (R Z6862 u64 64) u128 128),Z2073,Z2073⟩,⟨Z2781,(R (R Z7790 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,⟨(R u93 Z1484 93),Z5204,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u12 12),Z7146,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3103 u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z4898,Z1025,Z1025⟩,⟨(R Z1763 u97 97),(R (R Z5565 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2523 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3456,Z289,Z289⟩,⟨Z1254,(R (R Z4968 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1930,Z5870,Z1930,Z1930⟩,⟨Z2671,(R (R Z7683 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨(R Z480 u12 12),Z3689,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1394,(R (R Z5041 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2139,(R (R Z6947 u24 24) u88 88),Z2139,Z2139⟩,⟨Z2818,Z7818,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z3883,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1509 29),Z5307,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R (R Z7233 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3016 43),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R (R Z4750 u12 12) u76 76),Z928,Z928⟩,⟨(R u29 Z1566 29),Z5383,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R (R Z7340 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z186,(R (R Z3258 u125 125) u128 128),Z186,Z186⟩,⟨(R u93 Z1083 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5668,Z1828,Z1828⟩,⟨Z2574,(R (R Z7632 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨Z329,Z3531,Z329,Z329⟩,⟨Z1327,(R (R Z4990 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1968,(R (R Z6822 u24 24) u88 88),Z1968,Z1968⟩,⟨Z2736,(R (R Z7732 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u43 Z530 43),Z3763,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1420,Z5099,Z1420,Z1420⟩,⟨Z2179,(R (R Z7030 u64 64) u128 128),Z2179,Z2179⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z4796,Z969,Z969⟩,⟨(R (R Z1627 u16 16) u24 24),Z5438,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2411 109),(R (R Z7382 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3331,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),(R (R Z4938 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z5721,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,Z3589,Z366,Z366⟩,⟨Z1350,(R (R Z5008 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2049,Z6843,Z2049,Z2049⟩,⟨Z2769,Z7757,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z709 80),Z3820,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1457,Z5164,Z1457,Z1457⟩,⟨(R u43 Z2209 43),(R (R Z7111 u24 24) u88 88),(R u43 Z2209 43),(R u43 Z2209 43)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3082,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z997,Z4856,Z997,Z997⟩,⟨(R Z1737 u33 33),(R (R Z5484 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2490 49),Z7519,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3392,Z273,Z273⟩,⟨Z1187,(R (R Z4955 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1866,Z5811,Z1866,Z1866⟩,⟨Z2659,(R (R Z7667 u24 24) u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z415 1),Z3637,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R (R Z5026 u12 12) u76 76),Z1381,Z1381⟩,⟨(R Z2077 u103 103),Z6871,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2785,Z7797,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z807 80),Z3866,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1490 93),Z5255,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2285,Z7153,Z2285,Z2285⟩,Z2969⟩⟩,⟨⟨⟨Z141,(R (R Z3180 u61 61) u64 64),Z141,Z141⟩,⟨Z1035,Z4903,Z1035,Z1035⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨(R u49 Z2527 49),(R (R Z7570 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3463,Z293,Z293⟩,⟨(R u93 Z1286 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,Z6743,Z1937,Z1937⟩,⟨Z2675,Z7688,Z2675,Z2675⟩⟩,⟨⟨Z491,Z3708,Z491,Z491⟩,⟨Z1401,(R (R Z5051 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2156,(R (R Z6971 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2831,(R (R Z7831 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z896,(R (R Z4733 u12 12) u76 76),Z896,Z896⟩,⟨(R u93 Z1529 93),Z5323,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z7243,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2990⟩⟩⟩,⟨⟨⟨⟨Z35,Z3029,Z35,Z35⟩,⟨(R Z932 u81 81),Z4757,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1580 93),(R (R Z5393 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z7350,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z191 u76 76),(R Z3263 u125 125),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1105,(R (R Z4924 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1832,(R (R Z5684 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2579 49),(R (R Z7636 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,Z3540,Z340,Z340⟩,⟨Z1335,(R (R (R (R Z4994 u12 12) u39 39) u76 76) u103 103),Z1335,Z1335⟩,⟨Z1973,(R (R Z6826 u24 24) u88 88),Z1973,Z1973⟩,⟨Z2747,(R (R Z7740 u64 64) u128 128),Z2747,Z2747⟩⟩,⟨⟨(R Z559 u76 76),Z3769,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1428,Z5137,Z1428,Z1428⟩,⟨Z2184,Z7061,Z2184,Z2184⟩,(R Z2887 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4811,Z980,Z980⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5452,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R (R Z7489 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨Z250,Z3339,Z250,Z250⟩,⟨Z1146,(R (R Z4942 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1854,(R (R Z5730 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3596,Z380,Z380⟩,⟨Z1355,(R (R Z5012 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2053 u39 39),Z6848,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2773,(R (R Z7768 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z722 u77 77),Z3829,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1464 u76 76),Z5174,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2243 43),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3092,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,(R (R Z4876 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1752,Z5499,Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3399,Z281,Z281⟩,⟨Z1193,(R (R Z4959 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1870,(R (R Z5821 u39 39) u103 103),Z1870,Z1870⟩,⟨Z2663,(R (R Z7671 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z446 65),Z3644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R (R (R (R Z5031 u12 12) u39 39) u76 76) u103 103),Z1385,Z1385⟩,⟨(R Z2081 u103 103),Z6875,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2792,Z7806,Z2792,Z2792⟩⟩,⟨⟨(R u80 Z817 80),Z3875,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1501 29),Z5278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7169 u64 64) u128 128),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z2975⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3205 u125 125) u128 128),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1039,(R (R Z4907 u12 12) u76 76),Z1039,Z1039⟩,⟨(R (R Z1815 u97 97) u107 107),Z5610,(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,⟨(R u49 Z2532 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3489,Z297,Z297⟩,⟨(R u93 Z1299 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,Z6771,Z1948,Z1948⟩,⟨Z2679,(R (R Z7696 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z503,Z3722,Z503,Z503⟩,⟨Z1406,(R (R Z5055 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2164,(R (R Z6975 u24 24) u88 88),Z2164,Z2164⟩,⟨(R Z2837 u103 103),(R (R Z7839 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4737 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1533 93),Z5349,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2999,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,(R (R Z4742 u12 12) u76 76),Z921,Z921⟩,⟨Z1553,Z5369,Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z7313,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z167 u12 12),Z3211,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1050 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z7599,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3500,Z305,Z305⟩,⟨Z1311,(R (R Z4982 u12 12) u76 76),Z1311,Z1311⟩,⟨Z1957,(R (R Z6806 u24 24) u88 88),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z7707,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3741,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,Z5071,Z1411,Z1411⟩,⟨Z2172,(R (R Z6991 u64 64) u128 128),Z2172,Z2172⟩,⟨Z2843,(R (R Z7848 u64 64) u128 128),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3043,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z4767,Z943,Z943⟩,⟨(R u93 Z1591 93),Z5408,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,(R (R Z7369 u64 64) u128 128),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z206 1),Z3321,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1119 u24 24),(R (R (R (R Z4929 u12 12) u39 39) u76 76) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z5708,Z1837,Z1837⟩,⟨(R u49 Z2590 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3566,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1343,(R (R Z5000 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2041,Z6833,Z2041,Z2041⟩,⟨Z2752,Z7746,Z2752,Z2752⟩⟩,⟨⟨Z671,Z3787,Z671,Z671⟩,⟨Z1443,Z5145,Z1443,Z1443⟩,⟨(R u43 Z2192 43),(R (R Z7094 u64 64) u128 128),(R u43 Z2192 43),(R u43 Z2192 43)⟩,(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u81 81),Z4836,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1729,Z5457,Z1729,Z1729⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3357,Z263,Z263⟩,⟨Z1167,(R (R Z4948 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1859,(R (R Z5764 u39 39) u103 103),Z1859,Z1859⟩,⟨Z2639,(R (R Z7660 u24 24) u88 88),Z2639,Z2639⟩⟩,⟨⟨Z392,Z3617,Z392,Z392⟩,⟨Z1360,(R (R Z5018 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2070,Z6857,Z2070,Z2070⟩,⟨Z2778,Z7776,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z755 80),Z3845,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1474 29),Z5190,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u43 Z2250 43),Z7143,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3100 u128 128),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z4886,Z1019,Z1019⟩,⟨(R Z1760 u97 97),(R (R Z5543 u39 39) u103 103),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),Z7547,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3452,Z286,Z286⟩,⟨(R Z1198 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1924,(R (R Z5836 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2668,(R (R Z7678 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨Z465,Z3670,Z465,Z465⟩,⟨Z1391,(R (R Z5038 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 Z2128 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2813 u39 39),(R (R Z7814 u64 64) u128 128),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3880,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5289 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),Z7210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z3009 43),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,(R (R Z4747 u12 12) u76 76),Z925,Z925⟩,⟨(R u29 Z1557 29),Z5378,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z179,(R Z3237 u61 61),Z179,Z179⟩,⟨(R u93 Z1076 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z7613,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z321,Z3521,Z321,Z321⟩,⟨Z1321,(R (R Z4987 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1963,(R (R Z6819 u24 24) u88 88),Z1963,Z1963⟩,⟨(R u113 Z2726 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3760,Z512,Z512⟩,⟨Z1415,Z5087,Z1415,Z1415⟩,⟨Z2176,(R (R Z7015 u64 64) u128 128),Z2176,Z2176⟩,(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3049 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z962 u17 17),Z4788,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1595 93),Z5433,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7375,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3327,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,(R (R Z4935 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1847,Z5715,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3577,Z354,Z354⟩,⟨Z1347,(R (R (R (R Z5004 u12 12) u39 39) u76 76) u103 103),Z1347,Z1347⟩,⟨Z2046,Z6840,Z2046,Z2046⟩,⟨Z2763,Z7751,Z2763,Z2763⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3800,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1450,Z5160,Z1450,Z1450⟩,⟨(R u43 Z2199 43),(R (R Z7108 u24 24) u88 88),(R u43 Z2199 43),(R u43 Z2199 43)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3078 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,Z4847,Z991,Z991⟩,⟨(R Z1734 u33 33),Z5469,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u80 Z2474 80),Z7512,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z267,Z3382,Z267,Z267⟩,⟨(R Z1172 u24 24),(R (R Z4952 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,(R (R Z5793 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2650,(R (R Z7664 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨Z1370,(R (R Z5022 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2074,Z6863,Z2074,Z2074⟩,⟨Z2782,(R (R Z7793 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z776 u77 77),Z3860,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1485 93),Z5206,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z7147,Z2279,Z2279⟩,Z2964⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3104 u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z4899,Z1029,Z1029⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3458,Z290,Z290⟩,⟨(R u29 Z1255 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1931,(R (R Z6719 u24 24) u88 88),Z1931,Z1931⟩,⟨Z2672,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z482 u12 12),Z3690,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1395,(R (R Z5047 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2150,Z6948,Z2150,Z2150⟩,⟨Z2820,(R (R Z7822 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z883,Z3884,Z883,Z883⟩,⟨(R u29 Z1510 29),Z5309,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3017,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z4751,Z929,Z929⟩,⟨(R u29 Z1567 29),Z5386,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z3259 u125 125) u128 128),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1091 u81 81),(R (R Z4921 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨Z2575,(R (R Z7633 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z331,Z3533,Z331,Z331⟩,⟨Z1328,(R (R Z4991 u12 12) u76 76),Z1328,Z1328⟩,⟨Z1969,(R (R Z6823 u24 24) u88 88),Z1969,Z1969⟩,⟨Z2742,Z7733,Z2742,Z2742⟩⟩,⟨⟨(R u43 Z531 43),Z3764,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1422,Z5100,Z1422,Z1422⟩,⟨Z2180,(R (R Z7056 u24 24) u88 88),Z2180,Z2180⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z4797,Z970,Z970⟩,⟨(R (R Z1628 u24 24) u64 64),Z5441,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3333,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1143 u88 88),(R (R Z4939 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1851,Z5722,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3591,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1351,(R (R Z5009 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2050,Z6845,Z2050,Z2050⟩,⟨Z2770,(R (R Z7758 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u80 Z711 80),Z3823,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R Z1460 u76 76),(R (R Z5165 u39 39) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u43 Z2212 43),(R (R Z7112 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3086,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z998,(R (R Z4860 u39 39) u103 103),Z998,Z998⟩,⟨Z1749,(R (R Z5485 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2492 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z275,Z3393,Z275,Z275⟩,⟨Z1190,(R (R Z4956 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1867,Z5812,Z1867,Z1867⟩,⟨Z2660,(R (R Z7668 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5027 u12 12) u76 76),Z1382,Z1382⟩,⟨(R Z2078 u103 103),Z6872,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2786,Z7798,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z811 80),Z3868,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1493 93),Z5256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7156,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z2970⟩⟩,⟨⟨⟨Z147,(R (R Z3181 u61 61) u64 64),Z147,Z147⟩,⟨(R Z1036 u88 88),(R (R Z4904 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z1812 u97 97) u103 103) u107 107),Z5603,(R (R (R Z1812 u97 97) u103 103) u107 107),(R (R (R Z1812 u97 97) u103 103) u107 107)⟩,⟨(R u49 Z2528 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3464,Z294,Z294⟩,⟨(R u93 Z1287 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,Z6753,Z1940,Z1940⟩,⟨Z2676,Z7689,Z2676,Z2676⟩⟩,⟨⟨Z492,Z3710,Z492,Z492⟩,⟨Z1402,(R (R Z5052 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2157,(R (R Z6972 u24 24) u88 88),Z2157,Z2157⟩,⟨(R Z2834 u103 103),(R (R Z7832 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z900,(R (R Z4734 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1530 93),Z5342,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z7245,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3030,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u81 81),Z4761,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1581 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z7354,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3317,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1114,(R (R Z4925 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1833,Z5689,Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,Z3542,Z343,Z343⟩,⟨Z1336,(R (R Z4995 u12 12) u76 76),Z1336,Z1336⟩,⟨Z1974,(R (R Z6827 u24 24) u88 88),Z1974,Z1974⟩,⟨Z2748,Z7741,Z2748,Z2748⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z3771,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1431,Z5138,Z1431,Z1431⟩,⟨Z2185,Z7063,Z2185,Z2185⟩,(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3061,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R (R Z4818 u39 39) u103 103),Z981,Z981⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5453,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z255,Z3341,Z255,Z255⟩,⟨(R Z1147 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1855,Z5734,Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3613,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1356,(R (R (R (R Z5013 u12 12) u39 39) u76 76) u103 103),Z1356,Z1356⟩,⟨Z2056,Z6849,Z2056,Z2056⟩,⟨Z2774,Z7769,Z2774,Z2774⟩⟩,⟨⟨Z724,Z3830,Z724,Z724⟩,⟨(R Z1465 u76 76),Z5176,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u43 Z2244 43),(R (R Z7127 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2947⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3093,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,(R (R Z4879 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1755,Z5508,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z7532,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3413,Z282,Z282⟩,⟨Z1194,(R (R Z4961 u12 12) u76 76),Z1194,Z1194⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5822 u39 39) u103 103),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2664,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z447 65),Z3645,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,(R (R (R (R Z5032 u12 12) u39 39) u76 76) u103 103),Z1386,Z1386⟩,⟨Z2083,(R (R Z6877 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2796,(R (R Z7807 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z818 80),Z3876,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1502 29),Z5281,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2976⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3206 u125 125) u128 128),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1040 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z1817 u97 97) u103 103) u107 107),Z5613,(R (R (R Z1817 u97 97) u103 103) u107 107),(R (R (R Z1817 u97 97) u103 103) u107 107)⟩,⟨Z2548,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2548,Z2548⟩⟩,⟨⟨Z298,Z3493,Z298,Z298⟩,⟨(R Z1304 u81 81),(R (R Z4978 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1950,Z6773,Z1950,Z1950⟩,⟨Z2680,Z7697,Z2680,Z2680⟩⟩,⟨⟨Z504,Z3726,Z504,Z504⟩,⟨Z1407,(R (R Z5056 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2165,(R (R Z6976 u24 24) u88 88),Z2165,Z2165⟩,⟨(R Z2838 u103 103),(R (R Z7841 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4738 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1534 93),Z5350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3000,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R (R (R (R Z4743 u12 12) u39 39) u76 76) u103 103),Z922,Z922⟩,⟨(R u29 Z1554 29),Z5371,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z7318,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z173,(R (R Z3232 u61 61) u64 64),Z173,Z173⟩,⟨(R u29 Z1051 29),(R (R (R (R Z4913 u12 12) u39 39) u76 76) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5621,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3501,Z308,Z308⟩,⟨Z1315,(R (R (R (R Z4983 u12 12) u39 39) u76 76) u103 103),Z1315,Z1315⟩,⟨Z1960,Z6813,Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7710,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3756,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,Z5078,Z1412,Z1412⟩,⟨Z2173,Z6994,Z2173,Z2173⟩,⟨Z2846,(R (R Z7851 u64 64) u128 128),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3046 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u17 17),(R (R Z4776 u39 39) u103 103),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1592 93),Z5415,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7370,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3323,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1121 u24 24),(R (R Z4930 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,(R (R Z5709 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3572,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1344,(R (R Z5001 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2042,Z6837,Z2042,Z2042⟩,⟨Z2754,(R (R Z7747 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3793,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1444,Z5146,Z1444,Z1444⟩,⟨(R u43 Z2193 43),(R (R Z7095 u24 24) u88 88),(R u43 Z2193 43),(R u43 Z2193 43)⟩,Z2893⟩⟩,⟨⟨⟨Z87,(R Z3073 u64 64),Z87,Z87⟩,⟨(R Z986 u81 81),Z4837,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1730,Z5459,Z1730,Z1730⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3359,Z264,Z264⟩,⟨(R Z1169 u24 24),(R (R Z4949 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,(R (R Z5767 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2645,(R (R Z7661 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u80 Z394 80),Z3618,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1362,(R (R Z5019 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2071,Z6860,Z2071,Z2071⟩,⟨Z2779,(R (R Z7781 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z757 80),Z3847,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1477 29),Z5192,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,(R (R Z7144 u64 64) u128 128),Z2253,Z2253⟩,Z2959⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3101 u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨(R Z1761 u97 97),(R (R Z5562 u39 39) u103 103),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7550,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z287,Z3454,Z287,Z287⟩,⟨(R Z1199 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1925,(R (R Z5837 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2669,(R (R Z7679 u24 24) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z476,Z3672,Z476,Z476⟩,⟨Z1392,(R (R Z5039 u12 12) u76 76),Z1392,Z1392⟩,⟨(R (R Z2133 u97 97) u107 107),(R (R Z6905 u24 24) u88 88),(R (R Z2133 u97 97) u107 107),(R (R Z2133 u97 97) u107 107)⟩,⟨Z2815,(R (R Z7816 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3881,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2306 45),(R (R Z7229 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z3011 43),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z4748 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5380,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z180,Z3254,Z180,Z180⟩,⟨(R u93 Z1077 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5654,Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3527,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,(R (R Z4988 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1966,(R (R Z6820 u24 24) u88 88),Z1966,Z1966⟩,⟨(R Z2731 u125 125),(R (R Z7726 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z524,Z3761,Z524,Z524⟩,⟨Z1417,Z5091,Z1417,Z1417⟩,⟨Z2177,Z7017,Z2177,Z2177⟩,(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3050 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R (R Z4791 u39 39) u103 103),Z967,Z967⟩,⟨Z1604,Z5434,Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7376 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3328,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,(R (R Z4936 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1848,Z5718,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3581,Z357,Z357⟩,⟨Z1348,(R (R Z5005 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2047,Z6841,Z2047,Z2047⟩,⟨Z2764,(R (R Z7753 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z696 u13 13),Z3813,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1452,Z5162,Z1452,Z1452⟩,⟨(R u43 Z2203 43),(R (R Z7109 u24 24) u88 88),(R u43 Z2203 43),(R u43 Z2203 43)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z4848,Z992,Z992⟩,⟨(R Z1735 u33 33),Z5476,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u80 Z2479 80),Z7513,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z270,Z3384,Z270,Z270⟩,⟨(R Z1173 u24 24),(R (R Z4953 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1864,Z5798,Z1864,Z1864⟩,⟨Z2651,(R (R Z7665 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z408 1),Z3633,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z5024 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2075,Z6864,Z2075,Z2075⟩,⟨Z2783,(R (R Z7795 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z805 80),Z3861,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1486 93),Z5223,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2280,(R (R Z7151 u64 64) u128 128),Z2280,Z2280⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3158,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z4901,Z1030,Z1030⟩,⟨(R u43 Z1773 43),Z5598,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u49 Z2525 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3460,Z291,Z291⟩,⟨(R Z1278 u17 17),(R (R Z4970 u12 12) u76 76),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1934,Z6732,Z1934,Z1934⟩,⟨Z2673,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z483 u12 12),Z3691,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1396,(R (R Z5049 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2151,Z6954,Z2151,Z2151⟩,⟨Z2822,(R (R Z7826 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z894,Z3885,Z894,Z894⟩,⟨(R u93 Z1527 93),Z5316,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z7238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u43 Z3018 43),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z930 u81 81),Z4753,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1568 29),(R (R Z5390 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3260 u125 125) u128 128),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1095,(R (R Z4922 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1830,Z5679,Z1830,Z1830⟩,⟨(R u49 Z2577 49),(R (R Z7634 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z3534,Z332,Z332⟩,⟨Z1329,(R (R Z4992 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1971,(R (R Z6824 u24 24) u88 88),Z1971,Z1971⟩,⟨Z2743,Z7734,Z2743,Z2743⟩⟩,⟨⟨Z550,Z3765,Z550,Z550⟩,⟨Z1424,Z5127,Z1424,Z1424⟩,⟨Z2182,Z7058,Z2182,Z2182⟩,Z2872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z4798,Z971,Z971⟩,⟨(R (R Z1629 u16 16) u64 64),Z5443,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2424 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3335,Z247,Z247⟩,⟨(R Z1144 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,(R (R Z5728 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3594,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R (R Z5010 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2051 u39 39),Z6846,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2771,(R (R Z7762 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u80 Z712 80),Z3826,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R Z1462 u76 76),(R (R Z5168 u39 39) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u43 Z2214 43),(R (R Z7114 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3087,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,(R (R Z4868 u39 39) u103 103),Z999,Z999⟩,⟨Z1750,(R (R Z5487 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u49 Z2496 49),Z7524,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3395,Z276,Z276⟩,⟨Z1191,(R (R Z4957 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1868,(R (R Z5819 u39 39) u103 103),Z1868,Z1868⟩,⟨Z2661,(R (R Z7669 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3641,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z5028 u12 12) u76 76),Z1383,Z1383⟩,⟨(R Z2079 u103 103),(R (R Z6873 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2787,Z7801,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z812 80),Z3873,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5260 u39 39) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7157 u64 64) u128 128),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z2972⟩⟩,⟨⟨⟨Z154,(R (R Z3182 u61 61) u64 64),Z154,Z154⟩,⟨(R Z1037 u88 88),(R (R Z4905 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z1813 u97 97) u103 103) u107 107),Z5604,(R (R (R Z1813 u97 97) u103 103) u107 107),(R (R (R Z1813 u97 97) u103 103) u107 107)⟩,⟨(R u49 Z2530 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3465,Z295,Z295⟩,⟨(R u93 Z1292 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1943,(R (R Z6767 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2677,Z7690,Z2677,Z2677⟩⟩,⟨⟨Z495,Z3715,Z495,Z495⟩,⟨Z1403,(R (R Z5053 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2158,(R (R Z6973 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2835,(R (R Z7836 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z901,(R (R Z4735 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1531 93),Z5345,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7250,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z2992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z934 u81 81),Z4764,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1582 93),Z5399,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z7356,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3318,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1116 u24 24),(R (R Z4926 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z5698,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z347,Z3559,Z347,Z347⟩,⟨Z1337,(R (R Z4997 u12 12) u76 76),Z1337,Z1337⟩,⟨Z1975,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1975,Z1975⟩,⟨Z2749,Z7742,Z2749,Z2749⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z3773,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R Z1437 u12 12),(R (R Z5140 u39 39) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2186,Z7066,Z2186,Z2186⟩,(R Z2889 u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z4827,Z982,Z982⟩,⟨(R u80 Z1638 80),Z5454,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2457 u16 16),(R (R Z7501 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z258,Z3351,Z258,Z258⟩,⟨Z1148,(R (R (R (R Z4944 u12 12) u39 39) u76 76) u103 103),Z1148,Z1148⟩,⟨Z1856,Z5736,Z1856,Z1856⟩,⟨Z2626,(R (R Z7657 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u80 Z384 80),Z3614,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1357,(R (R Z5014 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2067,Z6850,Z2067,Z2067⟩,⟨Z2775,Z7770,Z2775,Z2775⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3832,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5177,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2245 43),Z7137,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2950⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3094,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R (R Z4880 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1756,Z5509,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z7537,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3417,Z283,Z283⟩,⟨(R Z1195 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5832 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2665,(R (R Z7673 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z452 65),Z3663,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R (R (R Z5033 u12 12) u39 39) u76 76) u103 103),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2084 43) 45),(R (R Z6880 u64 64) u128 128),(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2802,Z7808,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z819 80),Z3877,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),Z5282,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),(R (R Z7176 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2978⟩⟩,⟨⟨⟨Z164,(R (R Z3207 u125 125) u128 128),Z164,Z164⟩,⟨(R Z1041 u88 88),(R (R Z4909 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,Z3495,Z299,Z299⟩,⟨Z1307,(R (R Z4979 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1951,Z6774,Z1951,Z1951⟩,⟨Z2681,Z7703,Z2681,Z2681⟩⟩,⟨⟨Z505,Z3733,Z505,Z505⟩,⟨Z1408,Z5058,Z1408,Z1408⟩,⟨Z2166,(R (R Z6978 u24 24) u88 88),Z2166,Z2166⟩,⟨(R Z2839 u103 103),(R (R Z7842 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4739 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1535 93),Z5353,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u43 Z3005 43),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,(R (R Z4744 u12 12) u76 76),Z923,Z923⟩,⟨(R u29 Z1555 29),Z5373,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z174,(R (R Z3234 u61 61) u64 64),Z174,Z174⟩,⟨(R Z1065 u17 17),(R (R Z4914 u12 12) u76 76),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1823,Z5634,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z7607,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z314,Z3505,Z314,Z314⟩,⟨Z1316,(R (R Z4984 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1961,(R (R Z6817 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,Z3758,Z510,Z510⟩,⟨Z1413,(R (R Z5080 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2174,(R (R Z7008 u64 64) u128 128),Z2174,Z2174⟩,⟨Z2852,(R (R Z7852 u64 64) u128 128),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3047,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u17 17),Z4782,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1593 93),Z5417,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z7371,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3325,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R (R Z4933 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1845,Z5710,Z1845,Z1845⟩,⟨Z2600,(R (R Z7643 u24 24) u88 88),Z2600,Z2600⟩⟩,⟨⟨(R Z352 u103 103),Z3574,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,(R (R Z5002 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2044,(R (R Z6838 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2757,Z7748,Z2757,Z2757⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3794,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1446,Z5153,Z1446,Z1446⟩,⟨(R u43 Z2197 43),(R (R Z7106 u64 64) u128 128),(R u43 Z2197 43),(R u43 Z2197 43)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z88,(R Z3075 u64 64),Z88,Z88⟩,⟨(R Z988 u81 81),(R (R Z4841 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1732,Z5460,Z1732,Z1732⟩,⟨(R u80 Z2468 80),(R (R Z7508 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z265,Z3372,Z265,Z265⟩,⟨(R Z1170 u24 24),(R (R Z4950 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1861,Z5770,Z1861,Z1861⟩,⟨Z2646,(R (R Z7662 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u80 Z397 80),Z3619,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1368,(R (R Z5020 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2072,Z6861,Z2072,Z2072⟩,⟨Z2780,(R (R Z7786 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z758 80),Z3848,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5193,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2254,Z7145,Z2254,Z2254⟩,Z2961⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,Z4888,Z1024,Z1024⟩,⟨(R Z1762 u97 97),(R (R Z5563 u39 39) u103 103),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2522,(R (R Z7551 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z288,Z3455,Z288,Z288⟩,⟨Z1200,(R (R Z4967 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1927,Z5852,Z1927,Z1927⟩,⟨Z2670,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z478,Z3679,Z478,Z478⟩,⟨Z1393,(R (R Z5040 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2136,(R (R Z6920 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2817,(R (R Z7817 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3882,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1508 29),Z5296,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7231 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3012,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z4749 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1565 29),Z5381,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z183,Z3255,Z183,Z183⟩,⟨(R u93 Z1082 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3528,Z328,Z328⟩,⟨Z1323,(R (R Z4989 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1967,(R (R Z6821 u24 24) u88 88),Z1967,Z1967⟩,⟨Z2734,(R (R Z7731 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z525 43),Z3762,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1418,(R (R Z5094 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2178,(R (R Z7021 u64 64) u128 128),Z2178,Z2178⟩,(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨⟨Z61,(R Z3051 u107 107),Z61,Z61⟩,⟨Z968,Z4792,Z968,Z968⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z7378,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3329,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R (R Z4937 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3582,Z360,Z360⟩,⟨Z1349,(R (R Z5007 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2048,Z6842,Z2048,Z2048⟩,⟨Z2768,Z7754,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z708 80),Z3818,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1454,Z5163,Z1454,Z1454⟩,⟨(R u43 Z2205 43),(R (R Z7110 u24 24) u88 88),(R u43 Z2205 43),(R u43 Z2205 43)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3081,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z4852,Z993,Z993⟩,⟨(R Z1736 u33 33),Z5477,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2482 u128 128),Z7515,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z271,Z3385,Z271,Z271⟩,⟨Z1186,(R (R Z4954 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1865,Z5801,Z1865,Z1865⟩,⟨Z2652,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z414 1),Z3635,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1380,(R (R Z5025 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2076,(R (R Z6868 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2784,(R (R Z7796 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z806 80),Z3863,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2282,Z7152,Z2282,Z2282⟩,Z2968⟩⟩,⟨⟨⟨Z139,(R (R Z3179 u61 61) u64 64),Z139,Z139⟩,⟨Z1031,Z4902,Z1031,Z1031⟩,⟨(R (R Z1788 u33 33) u39 39),Z5599,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z7569 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3462,Z292,Z292⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4971 u12 12) u39 39) u76 76) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,(R (R Z6736 u24 24) u88 88),Z1936,Z1936⟩,⟨Z2674,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R Z485 u12 12),Z3696,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1400,(R (R Z5050 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2152,(R (R Z6970 u64 64) u128 128),Z2152,Z2152⟩,⟨Z2828,(R (R Z7829 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z895,Z3886,Z895,Z895⟩,⟨(R u93 Z1528 93),Z5317,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z7240,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2989⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3026,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z931 u81 81),Z4756,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1569 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),Z7344,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,(R (R Z3261 u125 125) u128 128),Z190,Z190⟩,⟨Z1101,(R (R Z4923 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1831,(R (R Z5682 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u49 Z2578 49),(R (R Z7635 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z3536,Z334,Z334⟩,⟨Z1330,(R (R Z4993 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1972,(R (R Z6825 u24 24) u88 88),Z1972,Z1972⟩,⟨Z2745,Z7735,Z2745,Z2745⟩⟩,⟨⟨Z555,Z3767,Z555,Z555⟩,⟨Z1426,(R (R Z5130 u39 39) u103 103),Z1426,Z1426⟩,⟨Z2183,Z7059,Z2183,Z2183⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,Z4800,Z979,Z979⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5444,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2433 u103 103) u107 107),(R (R Z7397 u64 64) u128 128),(R (R Z2433 u103 103) u107 107),(R (R Z2433 u103 103) u107 107)⟩⟩,⟨⟨Z249,Z3337,Z249,Z249⟩,⟨(R Z1145 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,(R (R Z5729 u39 39) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3595,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R (R Z5011 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2052 u39 39),(R (R Z6847 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2772,(R (R Z7767 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z714,Z3827,Z714,Z714⟩,⟨(R Z1463 u76 76),(R (R Z5169 u39 39) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2242,(R (R Z7116 u24 24) u88 88),Z2242,Z2242⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,Z4873,Z1003,Z1003⟩,⟨Z1751,Z5490,Z1751,Z1751⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7526,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z277,Z3397,Z277,Z277⟩,⟨Z1192,(R (R (R (R Z4958 u12 12) u39 39) u76 76) u103 103),Z1192,Z1192⟩,⟨Z1869,(R (R Z5820 u39 39) u103 103),Z1869,Z1869⟩,⟨Z2662,(R (R Z7670 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z441 65),Z3642,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,(R (R (R (R Z5029 u12 12) u39 39) u76 76) u103 103),Z1384,Z1384⟩,⟨(R Z2080 u103 103),Z6874,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2789,(R (R Z7802 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u80 Z813 80),Z3874,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1500,(R (R Z5277 u39 39) u103 103),Z1500,Z1500⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7162 u64 64) u128 128),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z2973⟩⟩,⟨⟨⟨Z160,(R Z3183 u61 61),Z160,Z160⟩,⟨(R Z1038 u88 88),(R (R Z4906 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5608,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z7573 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3488,Z296,Z296⟩,⟨(R u93 Z1293 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,Z6769,Z1947,Z1947⟩,⟨Z2678,Z7691,Z2678,Z2678⟩⟩,⟨⟨Z502,Z3719,Z502,Z502⟩,⟨Z1404,(R (R Z5054 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2159,(R (R Z6974 u24 24) u88 88),Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z7838,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z902,(R (R Z4736 u12 12) u76 76),Z902,Z902⟩,⟨(R u93 Z1532 93),Z5348,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R (R Z7271 u64 64) u128 128),Z2329,Z2329⟩,Z2993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3034,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4765,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5400,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),(R (R Z7361 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z194,Z3319,Z194,Z194⟩,⟨(R Z1117 u24 24),(R (R Z4927 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z5702,Z1835,Z1835⟩,⟨(R u49 Z2588 49),(R (R Z7639 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3560,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1341,(R (R Z4998 u12 12) u76 76),Z1341,Z1341⟩,⟨Z1976,Z6829,Z1976,Z1976⟩,⟨Z2750,Z7743,Z2750,Z2750⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z3774,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1440,Z5141,Z1440,Z1440⟩,⟨Z2187,(R (R Z7067 u64 64) u128 128),Z2187,Z2187⟩,(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3066,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u81 81),Z4831,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5455,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7503 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3352,Z261,Z261⟩,⟨Z1160,(R (R Z4945 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1857,Z5743,Z1857,Z1857⟩,⟨Z2628,(R (R Z7658 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z388 80),Z3615,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1358,(R (R Z5016 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2068,(R (R Z6855 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2776,Z7774,Z2776,Z2776⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z3835,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5187,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u43 Z2247 43),Z7138,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3098,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,(R (R Z4881 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1757,Z5531,Z1757,Z1757⟩,⟨(R u113 Z2511 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3418,Z284,Z284⟩,⟨(R Z1196 u88 88),(R (R Z4963 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5833 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,(R (R Z7674 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z455 u77 77),Z3665,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1389,(R (R (R (R Z5034 u12 12) u39 39) u76 76) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2115 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2805,Z7809,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z823 80),Z3878,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1504 29),Z5284,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2979⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z3208 u125 125) u128 128),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1042,(R (R Z4910 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z7589,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3496,Z300,Z300⟩,⟨Z1309,(R (R Z4980 u12 12) u76 76),Z1309,Z1309⟩,⟨Z1953,(R (R Z6794 u24 24) u88 88),Z1953,Z1953⟩,⟨(R u49 Z2682 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3735,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5062,Z1409,Z1409⟩,⟨Z2170,(R (R Z6979 u24 24) u88 88),Z2170,Z2170⟩,⟨Z2840,(R (R Z7845 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z4740 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1536 93),Z5361,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z2997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43134 ok43134)
