import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310421687) (lf 9002803823975835500566) (lf 57349)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 1044942876092203076) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 1148555360443678942) (lf 8560181059691454447664) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 116560312827956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 9150666041026793046100) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3178789) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9371720694350722990108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 828747552983023628) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167116) (lf 7231862344203410636812) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14832345229) (lf 3539279) (lf 14832345229) (lf 14832345229)) (node (lf 2056381) (lf 109963242962996) (lf 2056381) (lf 2056381)) (node (lf 5839167561) (lf 1130512368188047382) (lf 5839167561) (lf 5839167561)) (node (lf 16577896691) (lf 8707610878401625505806) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409392645) (lf 8121147497) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 103915728511141) (lf 117658348077086) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026937276964864197) (lf 9298276001523035996206) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1594336947366314084) (lf 1130537660177088582) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 5167620109) (lf 8389599329) (lf 7674737355146901635140) (lf 5167620109)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789404873) (lf 9002803816279254106120) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117110136283283) (lf 3408175) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 94568603549726) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151123) (lf 1130537656284774412) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735727) (lf 7305793435686459179020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12953313437) (lf 3228003) (lf 12953313437) (lf 12953313437)) (node (lf 8389140541) (lf 116561655005256) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1130500274633703462) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389332) (lf 8781478919489890746382) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1105927) (lf 136905775554745) (lf 8560226089090658467876) (lf 1105927)) (node (lf 1433647) (lf 1966192) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9371864829330008408128) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3449251) (lf 8781713137456840015942) (lf 1171471)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 747682759421771784) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 8707800026287440527368) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044238822162438) (lf 3391803) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 9150404802561591132190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 936833944174329870) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 6124985643284297842702) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 125906229502117) (lf 3375473) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 139652204838996) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 1130504673351368752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641074869) (lf 6493929535256949604372) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11208351879) (lf 2056435) (lf 7674737338654227218470) (lf 11208351879)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416009) (lf 9372081002112122585152) (lf 5436416009) (lf 5436416009)) (node (lf 7986815079) (lf 7231754255613330292744) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3277077) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (node (lf 6375923727) (lf 1071941932593037320) (lf 6375923727) (lf 6375923727)) (node (lf 139104396091627) (lf 7674485122781442850828) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 237595) (lf 3293509) (lf 237595) (lf 237595)) (node (lf 1116998273120780468) (lf 9372062969021915398174) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 1130511268542185492) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 6125057700878335901710) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100067236438150) (lf 3416479) (lf 100067236438150) (lf 100067236438150)) (node (lf 17114341567) (lf 7084333445201925619756) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1107982275759226928) (lf 14832804045) (lf 14832804045)) (node (lf 65428660084791) (lf 6494001593950499291158) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 1106053) (lf 135805189939383) (lf 7305793441184017317910) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 136349911810076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11953940565911115726917) (lf 9372062976718496792620) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 14967038111) (lf 1071964473856475204) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 9408965512754617893054) (lf 8560226095687728234544) (lf 11476770955)) (node (lf 62125695688749) (lf 138550545711156) (lf 62125695688749) (lf 62125695688749)) (node (lf 630859) (lf 9372081013107238862932) (lf 630859) (lf 630859)) (node (lf 1908841) (lf 7305649318299359805448) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 8855301932278463594524) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 891797947766325260) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 8707601870102859120652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10551816850382935736334) (lf 3277145) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056383) (lf 139650057355316) (lf 2056383) (lf 2056383)) (node (lf 6510256201) (lf 1130537656955863062) (lf 6510256201) (lf 6510256201)) (node (lf 16577880243) (lf 7231916388498450808846) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 66528440295481) (lf 7674674287159932289060) (lf 4630683653)) (node (lf 130304812916909) (lf 138549069316126) (lf 130304812916909) (lf 130304812916909)) (node (lf 1026937276964839556) (lf 9298023803242437673012) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925351) (lf 1062963871671484496) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 8389402689) (lf 9002902928456405270596) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 131954281152576) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114947084) (lf 96767426125872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899593) (lf 8781478916191355863048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283269) (lf 3244337) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 136350046027806) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 675618017685717006) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 8560181039900245147660) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12886196380) (lf 3228009) (lf 12886196380) (lf 12886196380)) (node (lf 4094009373) (lf 136352864600136) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1130512369261789222) (lf 1810635) (lf 1810635)) (node (lf 112434676557187076642734132) (lf 8560181040999756775438) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 4764803079) (lf 1121531563521933496) (lf 9076734923155465437220) (lf 4764803079)) (node (lf 61026184060943) (lf 95669054717996) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 9371900858127027437632) (lf 5436416071) (lf 5436416071)) (node (lf 16443580645) (lf 1108015258624950299) (lf 16443580645) (lf 16443580645))) (node (node (lf 253967) (lf 3383707) (lf 9076843033735778336848) (lf 253967)) (node (lf 64324987412517) (lf 138552156323916) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 828747552714588168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8781695088973470040072) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 7527172388865490616350) (lf 66524279136309) (lf 66524279136309)) (node (lf 990909030104334484) (lf 1062934733740933134) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129722695729) (lf 8781316789903305113614) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 125355869642884) (lf 3195253) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362592303) (lf 138552827412566) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 891809493645049904) (lf 8389402717) (lf 8389402717)) (node (lf 134705544077493) (lf 8560027921910960783380) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13356032135) (lf 114852565098911132447113276) (lf 9076689888258703278118) (lf 13356032135)) (node (lf 131403519221903) (lf 109962840309806) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 9150539933640156676168) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 8707493781512778776584) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288457225) (lf 3375389) (lf 3288457225) (lf 3288457225)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920481182422974478) (lf 1107970729612066824) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127639725) (lf 6493920523659648335884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 3260743) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 112161729380396) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 1130531059751780372) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057856689) (lf 7305649321597894688782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1035927981531652230) (lf 3383707) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819226783) (lf 7527082324569524437036) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 936849887965347896) (lf 14832738461) (lf 14832738461)) (node (lf 113038991888536552793096246) (lf 7674593214670058078230) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1204359) (lf 9150697582724241866934) (lf 8781541974282720559126) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 94568603549726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 11953940565911115702276) (lf 9150449847353957941294) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 794705) (lf 936857584546742342) (lf 794705) (lf 794705))) (node (node (lf 13624500363) (lf 8523849793) (lf 9076861030542101807152) (lf 13624500363)) (node (lf 4362477613) (lf 112162400469046) (lf 4362477613) (lf 4362477613)) (node (lf 15772246155) (lf 9150666047623862812768) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642313) (lf 8781388844198808289288) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3260711) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 7822320292945868685340) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1130517865075179532) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 7305658327697637818380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86441664369572064459407374) (lf 3391835) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 136351656640566) (lf 1400987) (lf 1400987)) (node (lf 1549291054145634376) (lf 1130512369127571492) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 68727597867123) (lf 8707655914397899292686) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 11074084997) (lf 8121131113) (lf 8707745998485074772004) (lf 11074084997)) (node (lf 130303739076749) (lf 1474612) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 7584096321) (lf 9003074065242245660740) (lf 112711552835717)) (node (lf 3691421747) (lf 112163608428616) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 1130480481410842632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110461640) (lf 8707745983091911983112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 954862087049461892) (lf 3359031) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933445) (lf 1130494775464869902) (lf 5704933445) (lf 5704933445)) (node (lf 1144045712696983726) (lf 8707800028486463782924) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033958558) (lf 3195245) (lf 15033958558) (lf 15033958558)) (node (lf 12953559213) (lf 131955086458956) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 139104664576213) (lf 8560226076996030562318) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617434119) (lf 136905574121656) (lf 7305703377987562766374) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 109962706092076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1130537662861443182) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 3293449) (lf 9076870070726705397868) (lf 3154370575)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 891797947497889800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 9076861008551869251592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 3473729) (lf 118209782145159) (lf 118209782145159)) (node (lf 1405189058732695606) (lf 9298077834343338311710) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1098999269653250196) (lf 1130537656418992142) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7584161873) (lf 6789077437138304417806) (lf 7584161873) (lf 7584161873))) (node (node (lf 30239724199943) (lf 3252619) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1044931880975925296) (lf 6241820701) (lf 6241820701)) (node (lf 9150688575524852891828) (lf 8707908119275567382548) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1188989884648439812) (lf 1139548161054572732) (lf 9076861025044543668262) (lf 1188989884648439812)) (node (lf 105015105872015) (lf 131953073193006) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 9298276015816687157320) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 7231763262812585050120) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435924489) (lf 3490077) (lf 5435924489) (lf 5435924489)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 698139315498287116) (lf 6510223437) (lf 6510223437)) (node (lf 132507057823917) (lf 6051207673089068548108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10478164980977407000588) (lf 3391821) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 131952938975276) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 1130537656821645332) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587504) (lf 9002749776382260445198) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11611234443) (lf 1277980) (lf 11611234443) (lf 11611234443)) (node (lf 4362543153) (lf 9150449846254446313516) (lf 4362543153) (lf 4362543153)) (node (lf 794719) (lf 1130533261190987832) (lf 794719) (lf 794719)) (node (lf 136905775538359) (lf 9002758787979561713686) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 872488965) (lf 8121147509) (lf 8707908120375079010326) (lf 872488965)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377247941) (lf 9298059828740921819182) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1062958374113345606) (lf 843877) (lf 843877))) (node (node (lf 5167489035) (lf 8523751521) (lf 9002893914660080746552) (lf 5167489035)) (node (lf 11216124835161333678124) (lf 136351656640566) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 42336231399437) (lf 9372063005305799114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004680) (lf 7305703361494888349704) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10182981059645083369476) (lf 3391789) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 9150666010240467468316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1080987069898653896) (lf 1062934733606715404) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735787) (lf 7305703363693911605260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12819095695) (lf 3318163) (lf 12819095695) (lf 12819095695)) (node (lf 1548349) (lf 136352327729216) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 1130517866685792292) (lf 778333) (lf 778333)) (node (lf 68727597867061) (lf 7231952417295469838350) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13221601413) (lf 8121032761) (lf 8707755005684329529380) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1671244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117661167575174) (lf 9371846814931498893376) (lf 117661167575174) (lf 117661167575174)) (node (lf 7047258149) (lf 1130533264412213352) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3219847) (lf 8707800060372300988486) (lf 918828891447050372)) (node (lf 16308936883) (lf 131954818023496) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 1130484879457419272) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 8707754990291166740488) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984211) (lf 3211577) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 7822230222052832739358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433429) (lf 882790748645785614) (lf 7852433429) (lf 7852433429)) (node (lf 62129856946257) (lf 8781713105571002810380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1315106070263595045) (lf 3162479) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12685058205) (lf 117661971955796) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 8781695092272004923406) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10134560903) (lf 1007731) (lf 7305739406784581795878) (lf 10134560903)) (node (lf 97318524510375) (lf 123156845821996) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028805) (lf 9298239982621621616704) (lf 7047028805) (lf 7047028805)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845))) (node (node (lf 86871016292486) (lf 3457297) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025196665124454420) (lf 131955757547606) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449747471) (lf 1044920334828765192) (lf 7449747471) (lf 7449747471)) (node (lf 110016824881924623630630988) (lf 6124958620587021942796) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870385950048390) (lf 3178821) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 9150666011339979096094) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054807) (lf 792718756500865044) (lf 6376054807) (lf 6376054807)) (node (lf 111225344864161882050265136) (lf 8559964868217642598414) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1324114369164140550) (lf 3449251) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8523341855) (lf 139654083887216) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1071953478740197424) (lf 15101305045) (lf 15101305045)) (node (lf 69827109511283) (lf 7231862349700968775702) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 109960357789828) (lf 8523800687) (lf 7305793455477668479024) (lf 109960357789828)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035209) (lf 9298276018015710412876) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023082331226124) (lf 3440927) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9002857885867424759972) (lf 139648446742556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7584096337) (lf 747682759690207244) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590605) (lf 7674521151578461880332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537312397) (lf 3359055) (lf 10537312397) (lf 10537312397)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 792718756635082774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1085497268139327664) (lf 7231871352502177021966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1053937981860438154) (lf 100066027552796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 106115557171377) (lf 8855355984270085161004) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (node (lf 136905775440087) (lf 7674638250666331865110) (lf 136905775440087) (lf 136905775440087)))))) (node (node (node (node (node (lf 155653) (lf 140204310323415) (lf 9076590800270807924758) (lf 155653)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734412161093) (lf 9298239971626505338924) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 1130531062973005892) (lf 17114603743) (lf 17114603743))) (node (node (lf 2885804043) (lf 1148555360443678910) (lf 8707755012281399296048) (lf 2885804043)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747592) (lf 9298239993616737894484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3195173) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1130504670935449612) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 7305649320498383061004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 8120885333) (lf 1130517865746268182) (lf 8120885333) (lf 8120885333)) (node (lf 16443662547) (lf 8781397854696597929998) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483134469) (lf 991351) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 954875284611965060) (lf 9372080992216517935150) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892581) (lf 1130538759688732742) (lf 1892581) (lf 1892581))) (node (node (lf 5167751181) (lf 8389599297) (lf 8560181070686570725444) (lf 5167751181)) (node (lf 105564995961004) (lf 116561118134336) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 7231952413996934955016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626117) (lf 3457327) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 95668115193886) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 1130538755796418572) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 8560172032700990390284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15100797085) (lf 3309923) (lf 15100797085) (lf 15100797085)) (node (lf 4094074925) (lf 117661166649416) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 1130504672680280102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187077582389300) (lf 7305793436785970806798) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1006706695) (lf 136905775456441) (lf 8707800041680603316260) (lf 1006706695)) (node (lf 26941189349415) (lf 2031736) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899528773) (lf 7896161332227578953792) (lf 4899528773) (lf 4899528773)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497675) (lf 3482023) (lf 9003074066341757288518) (lf 2080497675)) (node (lf 31339638579237) (lf 117661435084876) (lf 31339638579237) (lf 31339638579237)) (node (lf 121509793800333) (lf 1130494775062216712) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8781587002582412951560) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777044239291965446) (lf 3473723) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 1130517865209397262) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584210993) (lf 6493920524759159963662) (lf 7584210993) (lf 7584210993))) (node (node (lf 125905692565637) (lf 3457393) (lf 125905692565637) (lf 125905692565637)) (node (lf 9298023808193998979228) (lf 123159664394326) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810525) (lf 882802294390292528) (lf 1810525) (lf 1810525)) (node (lf 139104664461525) (lf 7231862348601457147924) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355835527) (lf 2056427) (lf 8560181054193896308774) (lf 13355835527)) (node (lf 131403519221927) (lf 98967723868206) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 7822338331533634011208) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 7305541231908302716936) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739465) (lf 3162391) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573477) (lf 138553498501216) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449665551) (lf 1130534357481406472) (lf 7449665551) (lf 7449665551)) (node (lf 132507057873101) (lf 8559928838321111941132) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 253979) (lf 3342661) (lf 253979) (lf 253979)) (node (lf 136351858475188) (lf 95669054717996) (lf 136351858475188) (lf 136351858475188)) (node (lf 103367511432038389123694614) (lf 1130512368053829652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074417) (lf 6493992582353198022670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 126456052433063) (lf 3473789) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1130538758212337712) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 6789149499130388987926) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1138821) (lf 9372063017957968363734) (lf 8707745990788493377558) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 138548935098396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953868503918762827780) (lf 9372080991117006307372) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587295) (lf 1130534361507938372) (lf 17114587295) (lf 17114587295))) (node (node (lf 13624254603) (lf 8523849849) (lf 8781587024572645507120) (lf 13624254603)) (node (lf 4362477615) (lf 139650057355316) (lf 4362477615) (lf 4362477615)) (node (lf 876619) (lf 9150666042126304673878) (lf 876619) (lf 876619)) (node (lf 66528037642341) (lf 7674584199774221926408) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 3326245) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 9150449837458353291292) (lf 65424767508503) (lf 65424767508503)) (node (lf 132505178579145) (lf 1130512367516958732) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 9076536751577721241612) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10551960965571011592206) (lf 3293529) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466539) (lf 105565330604086) (lf 1466539) (lf 1466539)) (node (lf 8120967253) (lf 792723704772952100) (lf 8120967253) (lf 8120967253)) (node (lf 16309182643) (lf 7305703364793423233038) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630814725) (lf 8121147449) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 130304007577741) (lf 139648580960286) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630279) (lf 9150539922645040398388) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1130533262801600592) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 8121098337) (lf 8560226106682844512324) (lf 112711552835723)) (node (lf 131954281685166) (lf 136352327729216) (lf 131954281685166) (lf 131954281685166)) (node (lf 100344827939109294114897932) (lf 129752774959212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803273) (lf 7305793433487435923464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 810733704834072708) (lf 3375413) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 8707754992490189996044) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15033680028) (lf 3260777) (lf 15033680028) (lf 15033680028)) (node (lf 8389107757) (lf 138551887888456) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 936839992360697894) (lf 2056413) (lf 2056413)) (node (lf 139104933028083) (lf 8707754993589701623822) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1543626759) (lf 136905708437688) (lf 8781695104366632828964) (lf 1543626759)) (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453641) (lf 8855401031261475225664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1108015261108060268) (lf 15638241477) (lf 15638241477))) (node (node (lf 385039) (lf 3178761) (lf 9076861048134287851600) (lf 385039)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 9076842994153359736840) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985488007) (lf 3375425) (lf 100615985488007) (lf 100615985488007)) (node (lf 66524816023607) (lf 7896107270340352737310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364884) (lf 1130533258372415502) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194641) (lf 6051207674188580175886) (lf 7584194641) (lf 7584194641))) (node (node (lf 125356406513796) (lf 3277173) (lf 125356406513796) (lf 125356406513796)) (node (lf 4362592287) (lf 139652339056726) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 1130512369932877872) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040563618513108) (lf 6494001592850987663380) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 7305658333200028598407) (lf 139104664527037) (lf 8781587019075087368230) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 112161863598126) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 9298113886230101524552) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 9076428662987640897544) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940873) (lf 3391773) (lf 5435940873) (lf 5435940873)) (node (lf 134702859493557) (lf 139654083887216) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322920488879407054862) (lf 1130538755527983112) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307900154029) (lf 7305577262904345001996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269899) (lf 3293511) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 1062934734143586324) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 7674584203072756809742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 1130517868027969592) (lf 16980353181) (lf 16980353181)) (node (lf 113039213253971785714155574) (lf 8560036930209727168534) (lf 113039213253971785714155574) (lf 113039213253971785714155574))))) (node (node (node (node (lf 1204363) (lf 9372063017957162926262) (lf 9076689879462610255894) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 95668115193886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111747322053) (lf 9298023799943902789678) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321425) (lf 1130517868967493702) (lf 15101321425) (lf 15101321425))) (node (node (lf 7453250302387237781643) (lf 8523817073) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 116560447045686) (lf 62126769446957) (lf 62126769446957)) (node (lf 128656552321162) (lf 9298240000213807661152) (lf 128656552321162) (lf 128656552321162)) (node (lf 108807751488355205487820872) (lf 7305658325498614562824) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 9150503880653881835548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131955422757064) (lf 1044920335097200652) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671546511) (lf 3473755) (lf 10671546511) (lf 10671546511)) (node (lf 2056363) (lf 109964048269376) (lf 2056363) (lf 2056363)) (node (lf 1549304248285167688) (lf 936838887815544859) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 68727329415253) (lf 8781442890692871716878) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 13221568645) (lf 66528306077753) (lf 8781532974780047196196) (lf 13221568645)) (node (lf 130304812884109) (lf 1490998) (lf 130304812884109) (lf 130304812884109)) (node (lf 118210990497927) (lf 9150548930943806783542) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1107999867945271376) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3162371) (lf 9076861041537218084932) (lf 112711552966797)) (node (lf 7717969971) (lf 116561655005256) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871749) (lf 698136016694919176) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 9002893888271801679880) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7822230220957683957892) (lf 3408183) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 7895990176750040891422) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704933397) (lf 792718756098211854) (lf 5704933397) (lf 5704933397)) (node (lf 1974385) (lf 9076734909961325903884) (lf 1974385) (lf 1974385))) (node (node (lf 15033958556) (lf 3244397) (lf 15033958556) (lf 15033958556)) (node (lf 12953559197) (lf 136353133035596) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 139104664576181) (lf 8781587005880947834894) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764917767) (lf 2056315) (lf 7674638259462424887334) (lf 4764917767)) (node (lf 91277957880799342247591950) (lf 112161729380396) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436416069) (lf 9298167925027583557696) (lf 5436416069) (lf 5436416069)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 3326217) (lf 9076897092324469669996) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 136353669906516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436432455) (lf 1130512367248523272) (lf 5436432455) (lf 5436432455)) (node (lf 62129722466349) (lf 9003083039456151584776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 3506497) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1405189058732695604) (lf 7896161313535881281566) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 7231799294908138962958) (lf 7584161841) (lf 7584161841))) (node (node (lf 1324087980348203014) (lf 3277175) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1130531061630828592) (lf 8389369933) (lf 8389369933)) (node (lf 9298262528114529304756) (lf 9076861015148939018260) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9195012228) (lf 1139548160517701820) (lf 7674674293757002055728) (lf 9195012228)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 9372062992111659581512) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 7305550239107557474312) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219405) (lf 3522845) (lf 5436219405) (lf 5436219405)) (node (lf 134702859460773) (lf 94568469331996) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965261) (lf 1130484879725854732) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091597) (lf 6124994649384040972300) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478164998020038606868) (lf 3457357) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 105564793733166) (lf 516139) (lf 516139)) (node (lf 1108007568553951430) (lf 1130538756333289492) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8892402629997261095088) (lf 9076536752677232869390) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15772000427) (lf 94568469331996) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 7527172396562072010796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523620447) (lf 1130534360702631992) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672231) (lf 9076545764274534137878) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 1409359877) (lf 66528440393833) (lf 9076861016248450646038) (lf 1409359877)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 117111747289221) (lf 9371846805035894243374) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 1130533262130511942) (lf 942181) (lf 942181))) (node (node (lf 42333143932939) (lf 8523751489) (lf 8707755016679445807160) (lf 42333143932939)) (node (lf 106114751783085) (lf 138550679928886) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 9372081019704308629600) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196226605860044872) (lf 7674638242969750470664) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10182981059645553156100) (lf 3457325) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107957927) (lf 9298275991627431346204) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1130533258238197772) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 7674638245168773726220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579343) (lf 3514795) (lf 14966579343) (lf 14966579343)) (node (lf 4362575925) (lf 138551351017536) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 1062939682415673380) (lf 761931) (lf 761931)) (node (lf 66528305913909) (lf 7305739393590442262542) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11074183301) (lf 991289) (lf 8781541981979301953572) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1736788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 126457260597382) (lf 8855355995265201438784) (lf 126457260597382) (lf 126457260597382)) (node (lf 7852630117) (lf 1130534363923857512) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828892453707914) (lf 3260675) (lf 9076734941847163109446) (lf 918828892453707914)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 698140414741495816) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 8781541966586139164680) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3277113) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7896017198347805163550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1130511268139532302) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 9003074034455920082956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1315106069726666756) (lf 3211631) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 16980091061) (lf 131955623329876) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 139104933028021) (lf 8781713106670514438158) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11208302727) (lf 1007723) (lf 7305793449980110340134) (lf 11208302727)) (node (lf 97318524510351) (lf 131952938975276) (lf 97318524510351) (lf 97318524510351)) (node (lf 4899512329) (lf 9372026958916594040896) (lf 4899512329) (lf 4899512329)) (node (lf 9003074085041038983332) (lf 5534653800828964536328) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3490065) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 136353804124246) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449698375) (lf 1130531058946473992) (lf 7449698375) (lf 7449698375)) (node (lf 110016824881924623630630956) (lf 6493893502061884063756) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870386419851398) (lf 3195205) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136902151184565) (lf 9298239963929923944478) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986667591) (lf 1130500273425743892) (lf 7986667591) (lf 7986667591)) (node (lf 132507192107241) (lf 8707538820807587446798) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10847144912193109417990) (lf 3187075) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575607) (lf 138555109113976) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1130534360165761072) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511255) (lf 7305649325995941199894) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13422895238) (lf 115457101795695841518534718) (lf 7674728336952530599984) (lf 13422895238)) (node (lf 8781442908838841073806) (lf 105565196386356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747652) (lf 9372062994310682837068) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 8559955857719852957704) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023082331226120) (lf 3473695) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 1130494775330652172) (lf 794705) (lf 794705)) (node (lf 139104127590573) (lf 9076473701182937939980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12684861589) (lf 3408207) (lf 12684861589) (lf 12684861589)) (node (lf 1548467) (lf 131953073193006) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 1130500273559961622) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1990771) (lf 7305658328797149446158) (lf 1990771) (lf 1990771))) (node (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 12953559217) (lf 9150503889449974857772) (lf 12953559217) (lf 12953559217)) (node (lf 1040479) (lf 1130512371275055172) (lf 1040479) (lf 1040479)) (node (lf 136905775440055) (lf 8560081966206000955414) (lf 136905775440055) (lf 136905775440055)))))) (node (node (node (node (node (lf 155655) (lf 140204310323383) (lf 7305739397988488773654) (lf 155655)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 55531042086981) (lf 9372026947921477763116) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 1062957274601717828) (lf 15101321375) (lf 15101321375))) (node (node (lf 5033287691) (lf 1148555360443547838) (lf 9002902917461288992816) (lf 5033287691)) (node (lf 35737416622125) (lf 131953475846196) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044949476249731208) (lf 9372026969911710318676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15503777959) (lf 8707538817509052563464) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3227941) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965261) (lf 882790748511567884) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 7674584201973245181964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414155484147122316) (lf 3178841) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 117659824472116) (lf 1564843) (lf 1564843)) (node (lf 6510272585) (lf 1130531059885998102) (lf 6510272585) (lf 6510272585)) (node (lf 16443662515) (lf 9002758783581515202574) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630618117) (lf 8121147449) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026932878649892996) (lf 8855301945472603127860) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925349) (lf 1044949473161969744) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 8389533793) (lf 8707755023276515573828) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 117660629778496) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344237589254090412032012) (lf 85221681618958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 7305739390291907379208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108525670533) (lf 3506479) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 698139315632504846) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 8707745985290935238668) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15101075615) (lf 3178857) (lf 15101075615) (lf 15101075615)) (node (lf 4094074909) (lf 123158724870216) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 112434676557187077582258228) (lf 8560172033800502018062) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 1543577607) (lf 136905641238713) (lf 8781587017975575740452) (lf 1543577607)) (node (lf 26941189316623) (lf 2064508) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 8855392024062220468288) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 1099008061853302892) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239499) (lf 3514795) (lf 9076861042636729712710) (lf 3154239499)) (node (lf 31339638579221) (lf 131955086458956) (lf 31339638579221) (lf 31339638579221)) (node (lf 130305886822541) (lf 792718755695558664) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 9076734907762302648328) (lf 16040943787) (lf 16040943787))) (node (node (lf 84023517546408279781031942) (lf 3506491) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 8855301933377975222302) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1044920335231418382) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 7305577264003856629774) (lf 7584194665) (lf 7584194665))) (node (node (lf 98967590576260) (lf 3482023) (lf 98967590576260) (lf 98967590576260)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130511270421233712) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461493) (lf 7305649324896429572116) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208417415) (lf 2072701) (lf 8707755006783841157158) (lf 11208417415)) (node (lf 105015240155279) (lf 100067235512366) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047028745) (lf 9371864833728054919240) (lf 7047028745) (lf 7047028745)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288457229) (lf 3277079) (lf 3288457229) (lf 3288457229)) (node (lf 134702322573461) (lf 139653010145376) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 1098963530357309448) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 132507057873069) (lf 8707502790911056789516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1286299) (lf 3162439) (lf 1286299) (lf 1286299)) (node (lf 136352328261814) (lf 105564659515436) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116164807) (lf 936833944576983060) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507191877809) (lf 6789140487533087719438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 126455515504774) (lf 3539325) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292319) (lf 7822203208151649861676) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1130511270958104632) (lf 14832803997) (lf 14832803997)) (node (lf 113039213253971786519593046) (lf 7231871356900223533078) (lf 113039213253971786519593046) (lf 113039213253971786519593046))))) (node (node (node (node (lf 1204357) (lf 9372063017957968363702) (lf 7674737329858134196246) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 139648446742556) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953940561512800755716) (lf 7379562416274619760686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1843297) (lf 1130537660042870852) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 8523849841) (lf 9076734929752535203888) (lf 11476787339)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 9372026971011221946454) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227529) (lf 8560027915313891016712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161436819) (lf 3162407) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 132506252353741) (lf 936825693675937804) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 6494001588452941152268) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777399830) (lf 3342681) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466523) (lf 109963377180726) (lf 1466523) (lf 1466523)) (node (lf 8120967241) (lf 882795697320525860) (lf 8120967241) (lf 8120967241)) (node (lf 9224480056519836713138) (lf 7674638246268285353998) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9463472261) (lf 8121131113) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 103915460010125) (lf 1409068) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839069255) (lf 9150666023434607001652) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 1071971070926241872) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 8121098305) (lf 8707800059272789360708) (lf 95118293049477)) (node (lf 131954281685164) (lf 138551351017536) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912724082885) (lf 138004682096667) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063176) (lf 7674728314962298044424) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954848892909928580) (lf 3391797) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 7379472335485979164702) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089988771796639890) (lf 1130493675953225742) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144046262788374702) (lf 9076689873965052117004) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 123158188507292) (lf 3309929) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107741) (lf 139651399532616) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1130517866820010022) (lf 1810587) (lf 1810587)) (node (lf 136905641320661) (lf 8781541969884674048014) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 1121531563521933496) (lf 9076861023945032040484) (lf 2617368583)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028807) (lf 9150548936441364922432) (lf 7047028807) (lf 7047028807)) (node (lf 15638241445) (lf 1108015258960576620) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3211529) (lf 9003074085033454960744) (lf 25840603750411)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 882790748243132424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 8781713103371979554824) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532423) (lf 3408193) (lf 118208171532423) (lf 118208171532423)) (node (lf 66524816023605) (lf 9371846796239801221150) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098995421161226388) (lf 1071941932995690510) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7584194609) (lf 6124994650483552600078) (lf 7584194609) (lf 7584194609))) (node (node (lf 1026919682631049348) (lf 3162487) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523358271) (lf 131956428636256) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 936845489918836784) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618513076) (lf 8560117993903508357140) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1122313) (lf 1139548161054703836) (lf 9076734924254977064998) (lf 1122313)) (node (lf 131403384971431) (lf 116559910174766) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035271) (lf 9150593976835685220424) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 6124958618387998687240) (lf 7986798663) (lf 7986798663))) (node (node (lf 5436219407) (lf 3440925) (lf 5436219407) (lf 5436219407)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 698136016963354636) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104396091621) (lf 7674512144379207122956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1286173) (lf 3342663) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 117659287601196) (lf 499739) (lf 499739)) (node (lf 122609976533143) (lf 1130533258775068692) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506789224625) (lf 8560027918612425900046) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3154485291) (lf 3506559) (lf 3154485291) (lf 3154485291)) (node (lf 17114325151) (lf 7379562415175108132908) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 140204444672243) (lf 8707610882799672016918) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 80273610948740) (lf 9372058511608756486326) (lf 8560226081394077073430) (lf 80273610948740)) (node (lf 97318390292645) (lf 98966650126366) (lf 97318390292645) (lf 97318390292645)) (node (lf 125907840344261) (lf 7896107279136445759534) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1044943975603830854) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 8523817057) (lf 8707746009480191049784) (lf 1155085)) (node (lf 7583703085) (lf 117659958689846) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 9372026976508780085344) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044900) (lf 8707610875103090622472) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10182981046450943836164) (lf 3326247) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131956429430988) (lf 1130531059214909452) (lf 131956429430988) (lf 131956429430988)) (node (lf 8523735087) (lf 8707610877302113878028) (lf 8523735087) (lf 8523735087))) (node (node (lf 12819095703) (lf 3490139) (lf 12819095703) (lf 12819095703)) (node (lf 2056347) (lf 123158187999296) (lf 2056347) (lf 2056347)) (node (lf 1549304248956272712) (lf 936838892849070116) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 68727329415221) (lf 9002803819577788989454) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 10000375941) (lf 8121131065) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1572928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023044231) (lf 9150666024534118629430) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907278172292) (lf 3187075) (lf 9003083072441500418116) (lf 774704907278172292)) (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 1130481580922486792) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621465800) (lf 7674737322161552801800) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 954862087519248516) (lf 3424567) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505322647) (lf 8855220868584682405918) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852433477) (lf 1130500273023090702) (lf 7852433477) (lf 7852433477)) (node (lf 62129856946281) (lf 8707908114877520871436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351717) (lf 3260781) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 138552156323916) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 134706483601589) (lf 9076734911060837531662) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4765048839) (lf 1024123) (lf 8560081975002093977638) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 116559775957036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1130538762775740532) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3375377) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 138552693194836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747527) (lf 936833943771676680) (lf 7449747527) (lf 7449747527)) (node (lf 59930162339885) (lf 5534662810227242549260) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 963857191810515078) (lf 3522881) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 9150539910550412492830) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839151175) (lf 738675560972320788) (lf 5839151175) (lf 5839151175)) (node (lf 62129454063665) (lf 7305586271203111387150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1324114369164197927) (lf 3309943) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4228243487) (lf 136355548954736) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1062946279485440048) (lf 6241755165) (lf 6241755165)) (node (lf 9298276040562678857908) (lf 6125057705276382412822) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 109960357789828) (lf 9335178535360133824700) (lf 8560118009296671146032) (lf 109960357789828)) (node (lf 131404458745999) (lf 138550143057966) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455598217) (lf 9150593979034708475980) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 7674485120582419595272) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219401) (lf 3359007) (lf 5436219401) (lf 5436219401)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 698140415009931276) (lf 663629) (lf 663629)) (node (lf 139104396091565) (lf 6493929530858903093260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10478164998020038606860) (lf 3490125) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 109962840309806) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 747682760361295894) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1085498367919390896) (lf 6494001589552452780046) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11745452171) (lf 95667980976156) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 7822320301741961707564) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1130537659237564472) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672215) (lf 7231916392896497319958) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 2483101701) (lf 8121147509) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 125907840311429) (lf 9371864819434403758126) (lf 125907840311429) (lf 125907840311429)) (node (lf 876647) (lf 1071965573368102982) (lf 876647) (lf 876647))) (node (node (lf 5167489029) (lf 8523620417) (lf 9076689898154307928120) (lf 5167489029)) (node (lf 132503030849709) (lf 139650191573046) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388872717) (lf 9298276037806919712880) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860028488) (lf 8560081958509419560968) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 99516339626131) (lf 3506477) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669491) (lf 9372062967922403770396) (lf 135802102669491) (lf 135802102669491)) (node (lf 5839167571) (lf 1071941932861472780) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 8560081960708442816524) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014031999119) (lf 3162467) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 139650862661696) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 1071946881670430756) (lf 1007709) (lf 1007709)) (node (lf 68727329169461) (lf 7674674275065304383502) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221666949) (lf 8121032761) (lf 9002902910864219226148) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 1753174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789254) (lf 9150503900445091135552) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7315693637) (lf 1130537662458789992) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 8707908146763358076998) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 1130485978969063432) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 9002902895471056437256) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256632915856606773254) (lf 3309881) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 9150395795362336374814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 891797947900542990) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584211049) (lf 9076861010750892507148) (lf 7584211049) (lf 7584211049))) (node (node (lf 1315106070263537668) (lf 3285391) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12684992669) (lf 136353669906516) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 828759098861748272) (lf 2056395) (lf 2056395)) (node (lf 136905641205973) (lf 9076861011850404134926) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13355786375) (lf 2072827) (lf 8707745999584586399782) (lf 13355786375)) (node (lf 131403519221931) (lf 136350985551916) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259970569) (lf 9298276011418640646208) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988618) (lf 3522833) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973740181) (lf 138552827412566) (lf 101716973740181) (lf 101716973740181)) (node (lf 5033746447) (lf 1062934733338279944) (lf 5033746447) (lf 5033746447)) (node (lf 110016382146554406048989228) (lf 7231763265011608305676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551422750854) (lf 3227973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 9372026940224896368670) (lf 105565532897460) (lf 105565532897460)) (node (lf 5839052823) (lf 1130504671472320532) (lf 5839052823) (lf 5839052823)) (node (lf 132507192107217) (lf 8781325797102559870990) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100617059360903) (lf 3219847) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 139654620758136) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1098975076504469552) (lf 16980386013) (lf 16980386013)) (node (lf 66528440148023) (lf 7674584207470803320854) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13422895236) (lf 140204310388959) (lf 8560172052492199690288) (lf 13422895236)) (node (lf 8781505959783715651726) (lf 109963242962996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936859236700815496) (lf 9372081008709192351820) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911047) (lf 8707529810309797806088) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023082331209736) (lf 3490079) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 925777) (lf 792718755963994124) (lf 925777) (lf 925777)) (node (lf 130307497500845) (lf 6125057699778824273932) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14832345237) (lf 3440975) (lf 14832345237) (lf 14832345237)) (node (lf 1548459) (lf 138550143057966) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 1130504671606538262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 7674593210272011567118) (lf 7986913395) (lf 7986913395))) (node (node (lf 59926672416811) (lf 109961632350236) (lf 59926672416811) (lf 59926672416811)) (node (lf 12953526449) (lf 9298077842039919706156) (lf 12953526449) (lf 12953526449)) (node (lf 778271) (lf 936856485035114564) (lf 778271) (lf 778271)) (node (lf 136905775308983) (lf 8707655918795945803798) (lf 136905775308983) (lf 136905775308983)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 140204310192311) (lf 9076626829067826954262) (lf 1161938600137375748)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734412128261) (lf 9298276000423524368428) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 1148555359906676926) (lf 9076689893756261417008) (lf 9597722763)) (node (lf 3288719405) (lf 136351522422836) (lf 3288719405) (lf 3288719405)) (node (lf 1663051) (lf 9372062998708729348180) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7231862342004387381256) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3260709) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9297978754052024352796) (lf 31339772698647) (lf 31339772698647)) (node (lf 7584096337) (lf 1130511268005314572) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368015970476) (lf 8560027917512914272268) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 3211609) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 8120967255) (lf 1062934734277804054) (lf 8120967255) (lf 8120967255)) (node (lf 16577880275) (lf 9076545759876487626766) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 8121147497) (lf 7305739405685070168100) (lf 2483200005)) (node (lf 103915728511117) (lf 136350046027806) (lf 103915728511117) (lf 103915728511117)) (node (lf 1026937276696404100) (lf 9150449850652492824628) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1990885) (lf 1130531063778312272) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 8389533761) (lf 8781541999571487998020) (lf 95118293049483)) (node (lf 131953275027628) (lf 123158187999296) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827885064449117683724) (lf 137999849668635) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388489) (lf 8707691939896383438856) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 3522863) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 698140415144149006) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 7674737324360576057356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15101075613) (lf 3211625) (lf 15101075613) (lf 15101075613)) (node (lf 8389107765) (lf 131954818023496) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 891803996086911014) (lf 1810643) (lf 1810643)) (node (lf 112434528969722038816768052) (lf 7674737325460087685134) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2617319431) (lf 136905708437736) (lf 9002947946860493013028) (lf 2617319431)) (node (lf 61026184060967) (lf 2080894) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154370575) (lf 3547567) (lf 8707908152260916215888) (lf 3154370575)) (node (lf 29140480991253) (lf 136353133035596) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 1130500272620437512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532435) (lf 3522875) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 9150449838557864919070) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 1130531059349127182) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129722695761) (lf 7674512145478718750734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125356406571173) (lf 3473779) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362592311) (lf 136353804124246) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 891809487940616219) (lf 6510321741) (lf 6510321741)) (node (lf 139104664330421) (lf 7674584206371291693076) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355901063) (lf 8389566573) (lf 8781541983078813581350) (lf 13355901063)) (node (lf 131404458762415) (lf 105564793733166) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614661) (lf 8855392028460266979400) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 8559919828922833928200) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435940877) (lf 3326231) (lf 5435940877) (lf 5435940877)) (node (lf 103916265447589) (lf 136355548954736) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 1130537656016338952) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127639757) (lf 6051198665889813790732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302683) (lf 3211591) (lf 1302683) (lf 1302683)) (node (lf 136352328261812) (lf 109962706092076) (lf 136352328261812) (lf 136352328261812)) (node (lf 118211661586583) (lf 1130517865612050452) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057856721) (lf 7231862345302922264590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 126456052375686) (lf 3359103) (lf 126456052375686) (lf 126456052375686)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1130512370469748792) (lf 16980353229) (lf 16980353229)) (node (lf 113039213253971786519461942) (lf 7305658333195195957270) (lf 113039213253971786519461942) (lf 113039213253971786519461942))))) (node (node (node (node (lf 1138823) (lf 9372063017957968232630) (lf 8707754997987748134934) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 1294366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11953940565910847266820) (lf 8855301942174068244526) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510321745) (lf 1130538759554515012) (lf 6510321745) (lf 6510321745))) (node (node (lf 13624270987) (lf 8523849825) (lf 9076843016143592292400) (lf 13624270987)) (node (lf 7583703087) (lf 109963377180726) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 9372062999808240975958) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 8707601867903835865096) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 3211559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 7527172387765978988572) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 936833944040112140) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523751535) (lf 7231871351402665394188) (lf 8523751535) (lf 8523751535))) (node (node (lf 10551960982613777399822) (lf 3359067) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056371) (lf 131953610063926) (lf 2056371) (lf 2056371)) (node (lf 12691900407449786155080) (lf 891802896575283236) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2007157) (lf 8560081961807954444302) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 991349) (lf 8560172045895129923620) (lf 10000343173)) (node (lf 130304812884133) (lf 1425454) (lf 130304812884133) (lf 130304812884133)) (node (lf 12027736550504451858438) (lf 9298276004821570879540) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 133056612319460) (lf 1130534362313244752) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112710479093893) (lf 8120967233) (lf 8707908145663846449220) (lf 112710479093893)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 698134917183275016) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117024664621465828) (lf 8560172030501967134728) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 954862087519248530) (lf 3424565) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418967) (lf 7084333437505344225310) (lf 135801968418967) (lf 135801968418967)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341934) (lf 8560226075896518934540) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 123158188507292) (lf 3342697) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559221) (lf 116561923440716) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1130531060959739942) (lf 1827027) (lf 1827027)) (node (lf 136905641320629) (lf 9076689875064563744782) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4764852231) (lf 136905708339384) (lf 7231916401692590342182) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 105564659515436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899528713) (lf 8855446067257749012544) (lf 4899528713) (lf 4899528713)) (node (lf 16443613413) (lf 1130538762238869612) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154239499) (lf 3260681) (lf 9076861061328427384936) (lf 3154239499)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 1130511267736879112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 9003074032256896827400) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058262908980) (lf 9150503881753393463326) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 1130534357884059662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722499121) (lf 6493929531958414721038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1368103) (lf 3211639) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 136354475212896) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1130517867491098672) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040563618382004) (lf 8707754996888236507156) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4899020807) (lf 1139548161054703804) (lf 8707908129171172032550) (lf 4899020807)) (node (lf 131403384971407) (lf 117659421818926) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 9150666034429723279432) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 6493893499862860808200) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288440841) (lf 3473693) (lf 3288440841) (lf 3288440841)) (node (lf 134702591025317) (lf 139654620758136) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 1130481581190922252) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 8559955859918876213260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10478020865789331144716) (lf 3375437) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 123156845821996) (lf 1007677) (lf 1007677)) (node (lf 135804653068439) (lf 1130534358286712852) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587536) (lf 8781388847497343172622) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745468587) (lf 86871887822876) (lf 11745468587) (lf 11745468587)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1062950677531951160) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538391) (lf 8781397859094644441110) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 9076734915458884042774) (lf 1089541)) (node (lf 97318390292621) (lf 100066161770526) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713432342661) (lf 8855337970971087274030) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095056) (lf 1130531063107223622) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1946263563) (lf 8523817025) (lf 8781532985775163473976) (lf 1946263563)) (node (lf 7583834161) (lf 131953610063926) (lf 7583834161) (lf 7583834161)) (node (lf 59928551710789) (lf 9298276029010826690656) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040712) (lf 7231916385199915925512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981059645553156114) (lf 3375405) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104703966975552176150) (lf 9371864809538799108124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131956429430984) (lf 1062926485121359884) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834670) (lf 7231916387398939181068) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14966579351) (lf 3539291) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150015983770) (lf 131954281152576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1549304248956256328) (lf 936838890701586468) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 68727597867093) (lf 9076590795872761413646) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11074117765) (lf 991337) (lf 8560181053094384680996) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1638472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 126458200129735) (lf 9298276005921082507318) (lf 126458200129735) (lf 126458200129735)) (node (lf 7047258181) (lf 1062977065811017832) (lf 7047258181) (lf 7047258181))) (node (node (lf 918820095354028164) (lf 3195139) (lf 8560226107782356140102) (lf 918820095354028164)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 698139315229851656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117024664621449416) (lf 8560181037701221892104) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7084360459103108497438) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704818709) (lf 1130504671069667342) (lf 5704818709) (lf 5704818709)) (node (lf 7584211053) (lf 8781695091172493295628) (lf 7584211053) (lf 7584211053))) (node (node (lf 1315079681447600132) (lf 3309933) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 139104933028069) (lf 8707908115977032499214) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9597689991) (lf 1040507) (lf 9076590809066900946982) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 5239505895649074839560) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3408145) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 139652204838996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 1130517864806744072) (lf 5436399631) (lf 5436399631)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851410) (lf 3547567) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 136901614297269) (lf 9150548917749667250206) (lf 136901614297269) (lf 136901614297269)) (node (lf 5839151127) (lf 1130494775867523092) (lf 5839151127) (lf 5839151127)) (node (lf 7583965233) (lf 7674521152677973508110) (lf 7583965233) (lf 7583965233))) (node (node (lf 1324114368627269638) (lf 3342711) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8523341871) (lf 138554572243056) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1130533260654116912) (lf 8389369885) (lf 8389369885)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543)))) (node (node (node (lf 109960357789828) (lf 2089087) (lf 9076626843361478115376) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 139649654702126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595131529) (lf 9150666036628746534988) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8707502788712033533960) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080049508360) (lf 3408159) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 738675560435449868) (lf 663625) (lf 663625)) (node (lf 132507057627309) (lf 7305586270103599759372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85837127663780156267462668) (lf 3539277) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 116559910174766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951382) (lf 1130494776001740822) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1085498367650955440) (lf 6789149494732342476814) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15772016811) (lf 98966515908636) (lf 15772016811) (lf 15772016811)) (node (lf 12953575601) (lf 7822338316140471222316) (lf 12953575601) (lf 12953575601)) (node (lf 778327) (lf 1130538758749208632) (lf 778327) (lf 778327)) (node (lf 140204444672183) (lf 7305703369191469744150) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 4630585349) (lf 66528440393785) (lf 7674593222366639472676) (lf 4630585349)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 125908377182341) (lf 7896161322331974303790) (lf 125908377182341) (lf 125908377182341)) (node (lf 942183) (lf 1130534361642156102) (lf 942183) (lf 942183))) (node (node (lf 3020136461) (lf 8389599345) (lf 9076861034940148318264) (lf 3020136461)) (node (lf 132504104607919) (lf 109964048269376) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928820162573) (lf 9372063014101892137072) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803303) (lf 8707655911099364409352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117108525670547) (lf 3359023) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 9372080982320913285148) (lf 105015777091751) (lf 105015777091751)) (node (lf 7718215763) (lf 1130534357749841932) (lf 7718215763) (lf 7718215763)) (node (lf 132507192058031) (lf 8707655913298387664908) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8191210140077751713934) (lf 3195235) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 112163608428616) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 792724804284579878) (lf 778315) (lf 778315)) (node (lf 64328208916533) (lf 8560117990604973473806) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13221798021) (lf 136905775554793) (lf 9076689887159191650340) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1835104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 126458200121478) (lf 9298077853035035983936) (lf 126458200121478) (lf 126458200121478)) (node (lf 7315693605) (lf 1130538761970434152) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707908) (lf 3350935) (lf 8781695123058330501190) (lf 918828892453707908)) (node (lf 1089971177462849682) (lf 139651399532616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130306155323533) (lf 738675560167014408) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777031044682629126) (lf 3359035) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076626847213796245654) (lf 9297969747952281223198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 1130512367651176462) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 6051198666989325418510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99517413499013) (lf 3342703) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 138552693194836) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 828759096714264624) (lf 1663131) (lf 1663131)) (node (lf 136905641205941) (lf 6124994653782087483412) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10134610055) (lf 2089211) (lf 8781532975879558823974) (lf 10134610055)) (node (lf 105015240155303) (lf 138550008840236) (lf 105015240155303) (lf 105015240155303)) (node (lf 7047094345) (lf 9372062987713613070400) (lf 7047094345) (lf 7047094345)) (node (lf 7449944167) (lf 6493884492663606050824) (lf 7449944167) (lf 7449944167))) (node (node (lf 95668115988614) (lf 3195157) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025331) (lf 139652339056726) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449862215) (lf 1130533257969762312) (lf 7449862215) (lf 7449862215)) (node (lf 110016824868412175078228012) (lf 7305550241306580729868) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269787) (lf 3260741) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 9298275992726942973982) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986667543) (lf 882790749048438804) (lf 7986667543) (lf 7986667543)) (node (lf 132507192107185) (lf 9076473702282449567758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 127005875364007) (lf 3391869) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 139654889193596) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1130537658700693552) (lf 15101304989) (lf 15101304989)) (node (lf 69826975260727) (lf 8560027923010472411158) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1138699) (lf 140204310388927) (lf 7674737344151785357360) (lf 1138699)) (node (lf 8781505959783715618958) (lf 112162266251316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560226109437932765320) (lf 9150548947436481200212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3522847) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 9297933718055750565916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 1130500272888872972) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 6493992581253686394892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12684861581) (lf 3457359) (lf 12684861581) (lf 12684861581)) (node (lf 1548443) (lf 139649654702126) (lf 1548443) (lf 1548443)) (node (lf 6510272597) (lf 1130511268676403222) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395719213236274) (lf 8560036925811680657422) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 59926403964965) (lf 112160655638556) (lf 59926403964965) (lf 59926403964965)) (node (lf 869299194305118384) (lf 9371864818334892130348) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523603999) (lf 1130517868833275972) (lf 8523603999) (lf 8523603999)) (node (lf 140204310421719) (lf 8781442895090918227990) (lf 140204310421719) (lf 140204310421719)))))))
set_option maxRecDepth 524288 in
private def p39389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b42b885670b82123c06c917086e31a1413c426d84da05b41b8809500de03c40778983014206ac2008043008228e48ae9165146d45d644c888f180545ce6e9916b1bc545868898d32956f079c33c868509012966009815c863330244508c0a862f0f741ff426d93060dc418b830301de03c404a80450092010c020915d04da125424c89f102ca0ecc0d383dd063207bc8828a5903de0f7428a875d04fa09e406c801303ce054c3428ff694b3373c7fc9157072d0c665088a5902c606242fa8d7a84db260c8ae8371062e03bc078806f012a09b418c89fd14a22ac41d981a7220a458455b426da2ba0f741818045008e0124021804104d935ee2738a05a26223ea4c1c371062e0c0c07780f100de025402280470092010c020809f0146260c8ba831913fa2ac40b283b30bd206148b4914c863301040218049008a0c0c4c183191f1a3fe4460c0d90026054a18cc041008610040248047008a0c0c4c19177034e0ecc0b283dd140a058c0c488f9118224d46bd80d90632004c0a98fe09af70114024804300823d3c7c5815b08da45ca18cc303008a011c024804101b209ac00981531fee35ec2368318940b281450e88990a1628928bbc9ff035645968a2850922c945d602080430092011c022830313060f74136d17502ca0ecc8bb917910be3d3c7c58f7502b6455c3038571072e09b4444517990be0f7402280470092010406c801302a63fdc7f0868504e610fc3038886a2ef0ecc0b280410086012402380450606260c1ee9129157e2b2c0b181890bd223e40c288c122d224d47fc8ff71fc235ec7a7846d04d60c667fd839722d60c628bac3dd13fe06ac4fe8a0d0c06142442f88871f1a09cc8295171a2e23e3a18cc2af063145ce7c7857122e345ac7cb516f90be221a4c1c29f130627c452081a7113228fa4c1c3dd141e27c452381630312069c42f88f911f628fc46088c30bea260c4bf84e709da16843869119110e1f5c30385631479458637b88991571286e35e872686e3286c8ae81a501de03c40378095229e02841b88a5115622adc1d891050dee1bfc55c88a515790dc68ae8045008e0124021804122c23d3c7c68f8b1eea11b43428f8f22d60dc47cb516b904e198488b5161808a011c02481931ff23fdc7f0846d04e63fec7ff88372281286e04f914e862f03bc078806f008a011c024804300820c5c50d9160a2cf09847a9515390be07a433f8683111140267f29147201145367fb8fe122931a1421d4b218d06079a50dd15307a20f3c8a48a1322a645241e883cf07a60f141818b2122ce05b40508a2b0356286c50e885f229a180c8b88509110a056c2b8907ea2cf2c841818a232252217c50881ab14360ec40f78165072e45ac8abc10902a545261e7809522ae0284517915d22de459c5588a51076207bc11d84bb2291459e8b8819322cd45c67fc84671fed45be7c481931fe9455e0d283d122ae28128b6c7890c5d45ae7fc8ff708ce3fd28b4c10302a5459e7c684671f1545967c6848f01b1458e50c81a313f50c5e18b9161878e28d28a8c125023e005218bc40107a20f3c07780f100de010c0208317229b454404a81a51446284450980a107620a6c882914d143a123c25780d91f19454604f8a22862f010c0248047008a03c48a9809522a205b405083170355456e2f08548862f0f3c51783d322b6182c8ae8317147d457e2f08550862f217c1e285f1110e0c5c390834507fe0ed41d88a5f114a296a8aec29b1459456e5728a6115960ec414d91050dee1bfc8accaeb114a2bc28a8c3d1140a45448abc5f107a60f4489483cf078a068430589f313ea0ec414d8317068a0ffa8a9c09f22a54556340843ea2a7453c8a8c3d1141d453e0d089f0a29b069450e91451435288e0d281a713dd281650281a114452c8614d8b20a2971a1421f51499f1a064c7fc51478d0a07a28a2c5db0a1213228a1c5230a9d44a68948a2aa283197c88b497993d225e289fc9bd11c126ce4e889b2a27b1e043e5511da23a237a89dc3bb2273217443951378002165c88f840aa26b27744ad51338d0a079a898c8c312fd24664f08918919323244bc84eca25f23044c143718ae210fa18bc85f078a0dc444288870fae1c3418b84ed126a27644be512d945644ae557912983422832893c96113322422892c3b12209448e000840b2243164c88fc95b223b27744c3511b925e2764476511990be220a88bc0010c6e103434c911592b627744d3511382ce05ac06c51118d7a1c0a35bc1ef04f11ad635a86230d6d443e315862d0e4d443631186250e4d442e33d880c9387230c4e1510986860e2c14048c78b36237427588c71301441e32486b6a20b07bc11d5103921a276c4ac510190ba0efc37f8874a1ff002c06c50ef878e43ba87ec0c121f7230c46c80f891d7253446dc9e111d5231646288da925b278449650f98cfa43de033843aa1eb0ad4879c1ef076e0e5a878c1610bae05ca877c2b1062943b632a8426a1d72404397c9db12191cb639686290e5d037606e800f01bd25564638954924f231c49350e9916a26743104923938a248a48fc9e9123d439e0818014a1cb148c2a549df93c2277a871c94b11eb27a447a50e193da23f64cd88fc93cf27a44f350df8c4226944ed899ca1bb058404f817521b703e486cc8eb13c2235a86bc48d098d435627c84f118ed) (ReplayFast.packedGroup 6 0x97c7a18ff1029e283c52381630bfa062c47d88c312fe13b4273870f093229042858a389fe301040f34f4390be2222481c261156d060e07780430082060c69a8d33120646f47c44903808603bc0c1868500de010421d843f0ae23d0c7cb41838d0a03bc021804103262adc8bb9161087610fc135827108ce15b42b389031b8a170430a88c10656060c0d54fab9356260e4de893a92070104342843f0ae210ec2339199032645dc07780f100de025402280490086283c0b185fd031623ec461897f09ce126451c9145035645cc4c1426d8ed608943824093860603bc0788045008e0124021804104da024c4818f551fee3f9c13081e092070c0c0228047008601044818ff91fd245c48a3490386060114023804300823fc47f28d751fc23d346bb8467087212e421d86230cfa1a047f78ff3236e3fb448180df01b6066c005808f1f55459e29184269207011c022804123323fac0378241104e240a7f8c0450086010434291471fe2459c7fa4093860603bc07880470092010c020919b01263e9c83f906104c23d02049d19b012647028e1c03f002947060238049008647047bd4fab884e3e8e29185c09e8b0b8c179839681270c0c02081e1233609b407780950092010c8e08fa31f16010c024826304be0c0c020809302b6065c69f830303ce28f43418faf11121f8c523409380de0904021804904c63eb412f8d3f1a7a0c0c02091c701263e6c1fe8365146e079c40b84730d063ea47d788891206291c7d5870f0ed62902049c0430092098c7d682591a7a01bc02091c30b6e042c04980151e8a3ea42398a36a387010402480431a7a34fc8e191c78c2618248ab81b107f6461a7a2c06f0092010c01f803d1ed23d148e2c2cb2355470e5908572a3830c0c8dfc041118146ae000865f107a18e48d551bd88ce10ec21c86230c5215b42b384b90b8212b4249800b084912e630a84b90a21466e136830301e201bc02380430082466c8de88c11ef946f64608f7908ce28da8ddc469232d46e632884c1085146de25d876b0a25413e8278d9f1eea3684233819301b245dc21d84390016188c2b68567084a109c2f085c0a36b23047c6511d955e22645544005800a000488e51b393ba237a8d8c9db137146be6a78d4d0b8146ae34c81bd234746a44d34ff188ce10ea4cec659007e1092481c6670c661cd435d8699134a22d44ce89b90c421f7c38b426d860601140238049008209b448191ab008e01048a3804501e23fa48cc8feb01de3f848918fe307fa3fc47f787650555460e4cc8960a247011402380431e9a01040788fe901b6023c009800b01ba066c8cc8feb1aee03bc7f08d7500de20f489b8fbf234e3fbc33e8765087e1cac2a986bd1fda128c8b591231fe614bc2b2812d02fa170289bc047008a01040788fe923323fac41e806f0a6e45fc8c185531fde3e3e33e843e920709b418180470092010c0208f41120607847bd490380820c0c1368f4101e2011c021914712063df27a0c19302a6004c06b4903860609b402088c10086011c0778f8f228e468c1fe91ad1efe44dc7a09169020605642b88f87104e240a8d6c76d0555468e0208043008e03bc7c79147234645a4081819302b23ddc2b88f871056240c8cc8f7e920701bc0238043000218dc330916b0d32128c05189a71f0222e43b5890312b606ec2078f610a5e00ec112812d03420aa28d5c1e11fcd45fe29b8005000245fa88ec119223a164a8d4c9dd1205468e020914700de011c02180410002466455b8f411eee3dfc29b8637107a460c2078f8312b619f48d0c8b9087e261c8bdc5530b253e3e8a38f75156f064c06e418383060e5a136c30304da3e3c20080f100de01140238049008601b402091a122e245ec8cc91a3156e3d328d1c045008e09a41308fef1fd63fc60378045008e468c7df91a71fc63fc48c78fd505da0d727f8c81710620d841788ff0a34f01bc0228047107a460c8a0918f0a6a128c7ea8ff11fda00ec329822505ea07328d1c65f0c6e01bc0228047000a000429b9183081e3f8c4ad895f117222f44d388e10d32046440b82c106c1468618180f1008e01240218041118246847d391331ef946861818041118246848d151a5868e28c28d1c0470092010c7bd840100de01b40208ab7956e28da8d0c04123320c0c460826d1f1e01bc023804323363dfc31b91371e82040c0ac85530ae23e1c330916b104e467e24a84a30d323e044d5876b117a14544c4919d8c1a16528cdc3032329466623691978cee10ea89bc53700de00140008637081e257c45e88e1022a05b405081b30c1a20dc89b5195808244ca8c9c89b14c13e3e20080ef008a011c024806d00823e3c7f08ab72299464608283969f1f03bc078806f008e0124021804111823e2c7ba8685087610fc2b88f971f1a3d0e000846d1f1e18dc330916b104e028c34c89a71172240c4ad81bb081e3d8c29785370a6a3d0c7ca810300760bd409848c1832623028c7c65f0c6e00048a08699014626bc8c6c1bb121722fc485518b82d6024a8c4c2250559461e12f8259072d460e00086370cbe20f48c151858c6e460e34c9181a22a103a8bfc5932246261c4ee80a111be04528bec593223e103a8bdcf5504c23f9a8bcc9bd131145de04780d898570b3c61551719eae09847f45165887e12024c1c5e902ca1254020846d087e)) (q (ReplayFast.packedGroup 6 0x20f44139076917b0fac7a148b58c9610822a0c64d0d6112e63a0865f0d35078631c81ba82fb0c940f3406f81de01140238049008601040be806f1eaa3fdc7f3826103c23e0c80841e182fa011403780490082011c7f380ef1fee010c7aa82610e1a07940f08683202621e4523827187ce4462037c17d01de03c40228047008601040378ff91fd245c4049c68503c901be0be809301de01bc0228047008601041388fe11e9a46647f584b91fde19f41348765118610fc21d872b08ce1af47f28fed094645ac7f987f5100e20dc3a28c34897312e4023827102fa01140209199106e3faa25cc04704e205f4022804100863d348cc8feb1aee03bc7f08d75116a037c06d81990336002c04789b90a820ff445e8fe508ce12e421d84390b82188c8b349b9808205f4022804704e222d48cc8feb01de3f84049806f009226e41fe88bd171a119c80449b9916a024c0378a8f008e05f413880451fc6119c8918fe4916b011c138817d008a01040218f4d23323fac32f80ef1fc201bc12082651efa15041fe88bd1fca119c8db843b1fda1a0435d87350c663fcc34e89a5116a26e47a8c8790e2d22f6022804701de3f840379141231e128c7ea8fed0ed646222a0c047008a01048cc8feb01de3f841a08fe30d0210ec2338fe5234e44dc7df42718a8201043428043008a05f413888bd03c9230e3b2872c917b09841318f5c8a8309c4342817d01de011402180411e9e3ffc13981e484e31a1402081e504e205f40228043008209842a08817226622247ac883d1ea20c9c4108f5e91131db423686b48a8309c4130817d00de01140218a3708da119c7ac8f530cbe445c8c780a309463d2c51682251eb509c6342817d01de01140238049008245348cc843f08ce3fec2a98ff502fa0114077806f106e197c88b8f79231e45fc25185351fae3f047fe900100760bd432781ca82fb03bc07880470092010c020817d04e23e9c83f90610326230a138c17d01de011c024804304e241447bd854120ce09a455b454182fa011c02482711112150441d90590652208c834454182fa011c024804304e23dec0c98041117a037a29ec53d0a82170245ec8890e1a05f40238049008609c47bd81931b5203bc82883e3117a416419483fd20d206c430988871f9522f60778047009205f413890511112024c03788bc9f0318340d748bd87c61c34023804900863dec0c9804101b2004c0aa85531f0e22f44d5897f20c61db45218a410ffa1c3c7c04f87927626241a883ef233a06c2444c17d008e01240218271237e3dea138c17d01de0124021804104e23e2c4448fad1f0b098c7c1c67f03c92226444817d0092010c1388f7d064a0cdc7cd882b1f5d22263868041111207940f08683066228bc38a8f81a232291a444c70d009205f402182711a7e34f40778f8b04be3df419283370656461c1fd91730eda2904156870f077a291c0d9860311113df60498a3284e301040c988c304e1371e33c81e484e301040be80ef01e201bc0228049008637246e58dc704e125fe32f873d0d35230e13080de84e3064c55b88c104d609c41958397146e283c2fe818b11f6230c4bf84e7091228e428481b1139b0ecc0d54903926e24ec45a88bd139a26ac0c1c7e90c361a620bec0ef01e2011c0218041030605f48298f7d1efe15c4481882320d93dfe0c98f7782aa3d1e00980d8920736b46d5856d0ae2159c7a38677032636b46d58ab7118245dc1f182690b8241ac136829f12053d1e2b385710ada064c8bb85c104da0ff48b9426d8362177c0d4417d830603bc0238043008205f47ba826d1f023d1c7bf8817104e20f44188f871eee3e143408781065220427c0c8170ae23e1c413881d1efe3e143b6846d220d3de6000918484db060c021804702fa01048278f471efe34bc69880ef1eea01bc8de843f1ef2188c314865d0cfa445c7c184950946463c7c0826d1ec1413e0be80470086060c2b88f870aa634bc69880ef1eea01bc0209199237a3dfc7bc86610c6e467c8b5417d830603bc023804103262adc8cc911301b245dc00981550ada15c42b3904f0b8218540d881ab0bd241cc82a9057104e05f2839d15d014628e2827c85f1b4236ec1348db71f9721e4523417d8082064c06c801302aa154c55b818301de01bc02380430c2a06c40d5817d0bd2145414f8fcb22fe413a7d9c2bd072d3e763e0884c9e8f11b433b843c9a870ad419d418380821a140c181e48933064c84580d685e700f40984183893203c40c1804304c2350c8ca832b0662350412c839700de28dc1318fb3066e3ed41928f9d0d0a01044158a4305e61aac48142f380863e740368fb1090a21341798f6b235647141608f4702063e6601e854502610bce32a803f04420bcc0e64939a35224e224cc1830d0a03bc07880411f3241ec24c843b08d241ca845c01302a941ce1929073211220f419b91729f4b22f44c485929f3303c402180ef03063e3455b840101e2010c07781831f1a1a14037806d008209cc1388499064a0cdc839908d146e3e64242882b0d56290a7ccd08b1207290421f856d0e1e3d0c5234499830603bc0788043008246d20c1c4990306240c0378043232a0c9419b8a3708da119c7cc8fa5107a45ce4278a4289331a140208499087d3fc60818158893315c42b681830d0a010421d81e501e20114024804304c6) (q (ReplayFast.packedGroup 6 0x466c7ee5279848e409293bc047119a23444ee899912b6244c0ec866f2092465c234902d24eb007c207921b0a6e499c82382f11f8d49b6181830724da49ce2b88fdca0c714d429c902d20c63f1a938c8db11ed49be0fb8396a4db19dc21e881108d21e048169269208d2746816846908751fae4e8895a8fcf1fac30f87e6a4d719dc3fe883f087a411c234902d24d3007c90d5267803e103c90d852f208e192440952658cde0c440ec5263a38e098482284e31ed5498633881d8a4bf19e40be525da03e496e33c81e6a4a719d433888cd11a6234492989dd129226643b1899f12da244c82292550d7649663bd8620a4af09140eb52558ce2076421783030aa62042929c671119a234c46889dd129226644cf896d122610bc0eb855304822044316877b0e561884928c6bb2089493e2ae924d8af228f2925c3f106a149260bc80351ff54916336855b085d471e1318dc6a0c301048e38e8b00ba016402d90351fba41849229247888201f2922c55d085e25ac4cc89ad247b20dc34c522d92d626644d688370d25471e23291c6a40f481c48a51c7a38e410c020923d00d2019c031901f1fba3dac33280e901c6409478292451f8e006c9168070a48b0024008800f1b3236540bc80b7096a130c921902907fa06cc0d4812d0c0a46f2921c665060e20f48f19075244549064ed923f919601c291ec06d245f1a242418a36a38f410c8e3902d1d16117400f8041245e01a480f80710cca48b64698949135e48b291dc227042e0e5a917d0350cc6471c821902d1d16117400f804123ea48ba91cd13512cd48de1788130a46b0ff41b251c7a05a017481a80571ed6016c80f9061208601048e352339332244a918c5b1098d471e8e3922f888a48b63a28696a45708ac05c8495098a40b4914c01f0819489e004800f0c66489a912c22b2449489e8218637045640b4912c4c50171488e3198698a44319ec40a921f8c5a1cc28fcc329209114fe00d8fc70206007c8169203002e36646ca8179025a14fc2a18413016e022c2e0856f23f1487612381d6a437190490cc535081d41ae81280e920d5485e0c388cf00e20324901906ba29a3daa2bdc46b20d515e62bc85af0af545260349148a42b148c2bb52138f02195431752118a6e103a8ffd1ff0281483e0228141000601c2906c035241705e48b552098622478a903c949135e1a52902c3fd0351480e00e80191e094806217813f23ff476c4b451fd8aba2ad28fdc66d0ac210ba8fcc197235547de8e4804923eb26b48f9c07123e3266446843418d02017421e433f867e0e0c1a051ef8c92211435951ed8096020400351eb8612076483a869aa3d300340048152a3cf00240aa51e583ae422e8458070a3c7199402881d8a3c31e044208810a3bf040418381d90282477648891db937a23928ecc06308750c063fa87f702ad0bf6180837b05f944ce0349132a3af18843f2899f13ba273a8eac4730c961ab25e8cbd1115222745ef4bd197a222445e951d38b5616941f3888482b700b4039800f0171055e0ad801102ad47463fb8270964700dc0e247d58192032c59147cf820604aa385c7d50c4e1f3a383c70b0c4a1c1a8e7c38106f2221a8e6c5090bb613424f1c9e31237271448d51cb89fa13d456251c98cc61a628e3c9a513b6471648680cb03ad47060f68254a37f19640e651bd8a7e17028dbc087016946d6191831d072d46ae0818154a34f25244d7519f85ca04aa830c6630cca41828cec023040e06ea8cdc1030261465635e8708a31f021c06b5189810e02e28c2c789057d204e3c087d0901f203c3158812a2ff1a0c0f444ab87ba12aa8bbc0db03e2021c11e51738bb2176c214493593b224d23edc7dd0fb62a728b8c237047e07c405b516d901a202c19b8574a2d7021c05b516782d6059405b45258a4a1e328aec967139327744e4514d810e0362547c2dd025526e64dc8a8ea28307c400a513786120762891d16d072d445e02a842e9f9b0d847e65107920e272e4de89caa11f0ad41cb508d8cfe18ba845c72f119527464ee88cc92532744494507b8d2e41de0eb90758e5e2692839c96513b6232a7a3c0111e8d41b60f78276a0d700cc21350698c5e2184833c7870b81418e01e8426a0b319cc357505793b622ca82ac9db12c9414e2d685bf099122fe45f8962a0a30c245c6504f80b201d2809c2770e551e0e4308782a02318dc22a840ca0131cac0f783968f071e0c2e05001859618e401381bc9fff18dc22c86989ffb0d3c48689db126d1f1e3e388709ff7040c0964ff38912171c25240bf8c160fb444340bb8176002c05f4fef8a0603e27f6c5e1082613227f5c85f0c0e201c4424fe982c60f54068818e9fcb1aac28587789fc70f8442f87ed11093f863e187b10c5d3f5e42f83e10c06221433d83b50bba21cc7eac6bd1f7d3f2e3018c94895707bc14d827c894f129c2cd84aa992b217c1f0888695c72b8c648888b19292b8e446889f19312a9e5708ae3114e2a9a7e0c5e710e53efe42e887110e61e04327862e9f5b0a7c3b8412f825e003409a4f9b80623e1e32b8f7d85de072a03ec07d001201ea7bdc03d08453de62bb85751ebb1a0421d4f5b8026004430480d89eb3233445cc007117222da7a9c6c3092535d60338d749e9b217c3f688850b5e1e326bbc00122f935d62b89154951f41d4415908e9373) (ReplayFast.packedGroup 6 0xcb44e88843046527468919035204a4b1c9698fdd008a274403852d381de3c14968c0e922bf22fc7b55123865a05fc119d2d1209105fe814902501de3c140748f6b010e20fc82383f10466448c1ee83ff02fe0ebc1d880bb016a00e401a902d1f8e14d4167915f1705448e8c7819907fe28bc1d88287145908ce33a8d991b2a2e4c35586a9172e0a3c14a874d0e862dcc5b29043208a07bc11986bd04ea448a36ec6bb0db921ce82483fd1b320aac15187690ec64114138887910e52b964118c8e90e70d9c5778aaf076e228c4578af110e62b92966c76320894aa60bc80b68ef71ccc3b190450cd6093435d877b03b61c5c181887710193d060808140865b0cb4022804300de3f747b588bf1e090cb6196904925a6407c9548f052406038c7b592e31fba422c33781d71e820762954d2d3203e4b3481a832d20924b1c9548f6b01d2409484592e6a5d30ba41cb52e78cde075c0ec8241049a0c2482290290ec64a8a972c17903514aa69669035065a4124969901f25524b1c971c66f06224b8684581d8a5a74b3481a92d3258f19dc96352d3a5ba4b4c78252df8326036296ec0ef01c6409496dd2bd1ed54b4e966903525a63dac074902500e24a748168dc70cee23344ee895b243610342079047092a14dc3248fc70d5e05e414e80baa5a701c495e9025259a40d44e8c8cd13ba256c4e852bd84c2371a4e8c677257a2742966c049065a4124969901f23f63f749668017003e006c901902d1f8e05e4922855b1ff62594297854513b6411c4c2881d0b254b66468899912264962966c32d20920124969901f23f63f7433692cd1e0a038c7b581931eee25ac4cc891324c2075c7a0c30304823d027bbc42f0aa63dda8fdc31123f6498496bd23312d54b36196904900924b3403852d58cda4b52966c66d11a6232c4a489db12da47149668f6aa5ab4b344b58999122649840eb8303062209047a08fdca5a70cb482492d124c7498c6e352d1809236646ca902501d203bc7b58f05010e4b344b289db11964b3c00b801f003640b47e3920b002a130c25a81070b82066c83552cf809201c2966d1fb25533f7445fc19322990cb633a832d0c8e4aa445f9024a587256c4ee92bf919a01c293dc647007211a48cdc4c5084922fe45f9035065a49b40778f0501d23dac6cc8d9525724afc81648bf865a49b445f919aa4db03bc782801f003640b47e39253898a482a8cdd2c3203d22fe024832d0cea49ec038432da0860cb480f9253206a49b48cd88bea4db19d46cc8d95002e007c901902d0c9611a421e84250aca15ac26184b50b81466e023926d233640a2936c04700e2233446889dd1332256c489893d107649b4933c0470cea07641a7866b058241149338763205a4a463259290917f494c81a8675117e4b1e00f89d0a58315942e048bfa4a640d419688bea337466c03848bfa04a407c023929d00e240b446988bf2579494e196901f008e410c961902524a64b0c8128047258e40a41fe92c106c94b1e02392c6a587011c07480ef1ed63c1496292c320513d6e7ad85c0a58b03bc78280e91ed64b143388047259749f4964c24123c94b1e03892c58006485c9428fdca42f19c402383070aba050490088e5137a485a942c01b1f8e480c0bc801f205a005c29f8ffb1576151441a9046a4a72344929899906064a12961d2c10ce2011c93e824103ae24544a4896d085e15744608fdca58319c4181832924c23f7448a855d129225b4217525983ae090406d432d8cea36646ca9259206a07940f3929d065a0cdc8168fdd003e011403888cd13ba256c933921b081e4af4823852f204a19243c087cb0776461a95fd2bd12b627744668071008a35d47ee52bd803e03bc782840d081e125429b920b1f8d4ae63258469257149668218675009207940f38303066e3f7492c8071000615740a088e5137a25a4931842f204a19a4074904504e63daa92cc241009219d446688d313ba25244cf896d137e498c81280e91ed609cc82286bb0e7619a438b842f10ee154c92c880aa41700d4074920b1ed54ae60438039084a109c00a84c3096a149c95c52bb93ba256c90d52b98b82066c06c52b7a53a1abc81687690c7a410a95ac08d03f148d61819234a5674a7481652b189661702957c7ed0c5d4ab60249244a5571e141cb4333865a0ccc1cb52a98ed21aba953c75b250d4a964a489d6a5470ff415552a193ba267c310529f933227528ddd1bb20594a7633b84692537192c35952998a8a0bc43e852938c9640b293ec08701b521ce2ee8872a4a300d40bc8089042e02d23bdc6270ef61abc310876324a1486642190490cee05f47ee81e70abe0c7c51e8feb24fa291a8bdc67722f611a4816801f243145ee21e917b20c714bc831526b8cee49ac0f35279a4f24a4a441d0490c8e36640f386af063e1d6c441904510f2208c5ee5297808e44de3379136a52b1af438252938cee191c357529188d21ab2947c32703cd4a36160928b87e20d4a944c01f081d49e63ad876924f24112943c6bd0e554a164899260a5071d6c339872aa503154c93fc30302b149f643b8879208a1d6c50d527b91a625244b681e7248a412432383371fba15742178669208a1d6c82c52778606079a8cdc8cd13ba256c93b919708d240b400f840f081a486c29b92750a5e128c8238fc720923c141788311006a)))) (q (q (ReplayFast.packedGroup 6 0x1ec039925d08ee00bc8168fc70aba050294dc42f12ca276c4c2883b0b2530ae8168fc70a6e40a482382fd0a9a30aa949c67903ce0c0c19b90490cda156c942c82b13154976181830724b9050641d8140a4f719dc238843aa4f344dc3be926b8fd24a9448a5263802e00cc90d902c8aa340b481488171f8e14dc9319049107e411c17e82cf150215362a685a70aa1498e338855b0612262e29b80290b26261c4c589dd1332256c4ea840f0c361fa292dc02f00e9274602a89d0a2bf457c0a0c1010a6e05042c988e712922632926c7fd0af147e62a9855b23f2056204dc0df1d1640d47ee80530aba4934338842f12ce27744ad88b711be01cc00b802f005a3f1c78281010a6e001c08a809b0815493681a8fdd0aba410480f867903ce0c9c9265233a5ae10ba90bd23303b546ee312872aa2bf3f1c873c02f00e5418e8c78f6a94b300b4039499f805a01d2441c47725350cb601485370202103c0a0823392b205fe4ed88e281bf410406f8677046618c40bf8883108a411c31d8641208640b4234927b1e0a03bc1969024910705fc06f8233258e1864441901f008e01c446889991226075c93c90430c7a46ea441c67722664a74193902d0c7a220c821417f81be4b1c1198619205205fc782806f01c64b747b5901f23ca01c412088d11332244c4cf81d91fba0c0c939819314b2035a0bfd02902fe037c963867704661864831901f008e01c44688999122644dc0ec904924e620fc21e904708d21904816506382fe037c96382330c3618648738fdd22be418c038515fa2be412440b86770c3618646cc8d9511a623444a4899913ae24f445f8f6b01d240946e381e704be0c0c195923b0fd20d442a983ef087a1aac156515f866e44ca873c817258e011403888d31292275c8af90e72091466e2af87e8a2bf23344ee895b24d505fe06f92c7046605fc782806f25ba01c480f88d11332244c4cf91371fba466c82450638086457a0bfc23301be05fc7ee906325a240928cdd2c70cee18642b8843d08d240b432090470f0220441818337203e011c970417f8466037c963861b0c32011403888cd11a627744a4895b11be275c831902502fe412441590e78abe0c2c3f450638cee18c495b499f8c321e7e18381d882ff03a47b580df258e19dc11986311b32365495c902d0c7a190482190470f0218bc0bf8fc70a6e04042058115023212540b682c101761ba43e6417f81d23dac01a817924161bac8db40df81be205c81a8049046618c430d861902fe210c4229049208e49142ad896b12ca26644ed89d5130a1f942ca8593113a22643cf90630d562aa41ad8a8482ff40a406f8817206a0124119861b0c3205fc82492450ab6267c4b58f6b133203a448989d5204a4b9c3f4901f0606496a0bfd02901be40d4873817ea24700e48cd506b92d64a7c3f44f5186520d924dfc3fd06ca0c0c1b38d991b2a4124439824107c6076c87a8915055a25243998763137e3d4482240dfa06a36646ca906b01be40a4891801b24063f1c900c3fd24a205e40d4836706ca0f948bdc2e905ba0e5a891c0490466186403888cd11a6234446589dd129226644ed88b712da244c2179263203e47140ec81d71ed6090496c807f000e04e489140df81be000c931901f242e3f7494290491056290a06fc2330c32037c931901e93a3491496b913681bf012403891e511a2232c120899913b6244c8e281d91ed60c1c4e880dea0d740d402482330c621864036902501d203bc7b58f05010e45ec8149201203e19e40be906b0d6548060778f0501d23dac04380490c62186496c8071003e006c936902d1f8e410c31d92d5208e41243c09298a2f708cc81a902501d23dac0778f05010e0124318861b0c3201b44cf90490cea4b1480f81e70d660cdc835c47d1fba00e42ae906b002a061c07f9200933f0124922855b105625ac4b2899913b6275446587e900e20c0c185801b1fba3f1c0c991688fcf00d400a432d8ed21ac2119c32d102e08cc94987e72052210c4229049208e1df44cf917b20694b2e01a81791ff606a40d985d9032e185a8bdd2c700e2233446989dd1292256c4c6917a933f49142ad866d12ce25ac4ee8999133e244c4ea87e510ee21e48228673238e1d8c80f81d70c42090435c8728a527011c02192db203d1f9e9659035258e0cb403888d11332244c9499049226e407c96e8f05065a4b2c81a92c700e24a4c82488d1133224f4469894913ae19dc11988171b3236540f38dc7238e0c0c1f1904506a20fbc3f38fdd065648ec15686ab146d1f9e40b855f10f21f9a949c8d31292263446689dd12b64b1c40b883f208e45ee8bd921b25254b2e119832d0092439c82492cb203e0c249759260a597498c11950e78092498c80f867121ce3c1490180e323ca3dac12092caa1cf19c402490e71ed647144ed88cb00e2000c00f9217205a3f74325853f25c5439e3388049010e4b6403880170006006c90b8fc721ce3f72939c309060e49cc82452eb922a25244b692aca5c7011c6cc883f208e01c400b801f205a109426284c3208621b4969c86715794b2e338804700e2234c4a4896d085e1574891cab71fb927460c98fdc84670cb481280e901de3dac78289d1108641241199035258e448c80f80470cde4b2a90cc879048e2dfa891c677204a48640f2904304e61d343ba8a408467) (q (ReplayFast.packedGroup 6 0x11c634800900ce3f741838565209219bc2af845b103e477c81690471f8e192c2a284268acb31a40048c8f1d16410446f867700f611046cc8d9508b640b43258427084a17847bb85650ad61fbc2e0848d0c5d3dde46f904100f611044df4f51888210ea647ce8b063b0c7403d90410c96116c816431d91be410433b831c903f011c337881f24f131a646f807b0882465c8204c33a082237c33b807b08822c96034843a93771d8c35849b187de06a246fc8df1d16491c03d48dfa06a113c03d4883859e207c417487f93ba26c2417c3091ffa44da411c2050c7a128c36e477b8326055230ec00b25bd0c8e0198074863b01ec22086b2828727a449f837681bf23944de88ce80f7410403d804101be01a40338063203e3f747b58143063a205c42188452092411c188866f0abe1df43f489d313ae26f44a4891111ce065a18ec14300c63dac02e8e8b00ce3f74034901f0cee01040749025253a40b430e8433063a4124188855f06461abc3b19045104621e46198271191d0c8e6cc8d950c620cb40718fc724023c1218ec31d0ed2410c31e927512c2256c4ee8999121e26ec4d1877a863b36646ca86af0c4e2044071831d06463c1491d86df87fa0ab230ecd990d6647bc3239047208620bc433853518e231a42f1886c828701a480f80631ed6017474580671fba0104004800f20520c1c07490250286220c30e86190cde412441f904711be21fc0e9890f121a27744ed89b112b6232c038801f240648ac8168179016a410c3258469084a07ec43384950dbd21fe033805d00d2407c74590290082018c7b581431fba220c3379049060e03a4812866b208a1d8c6ca82410e5a1fdc43e887f033e034459249bf8cee10da46fd04720523f1c17e82cf1461220e183867703b2243448889db137a232c4728071241e007c2a9902d08d210da0a1d01f20523f7418380e9204a050c30c866f0cd641248228763110640b400f8071119a23444ee899912b6244c49e883b24cd220e33b929082870c1c0ec890d13b6232c038801f2565037e03d8041208240d406f814300b2016c02b8fdd203e3dac33888df11061574217896b1332244c1fe83650606076c120824d259a0aaa46fc671102e210c4229049208e1574922877d062241aa441c05b203e015c7b59025048a010402c8fdd0ce20024007855d085e259c4b589dd1332256c46f891303b60c0c188836320920b0433a8883205a085c7e382f1208e486c29a8641004a102478284952551085e0808537005204620a1d04100f6037c81a8d991b2a3a2c10b901f0ce2050c40b8843108a412482392ad0ab61df44b589651332276c4ea89850fd21f94181831110f23f7482289bf204a1d8c3368fc707fa0d7416e82e90556099c12e83968cdb14e42c94143a08201ec0a1805f1ed6085c80f8e8b01be010433649bf80be03a47b54873a116495a336d0350ce236646ca80e9204a0ff41b383651ea20c8443990f5137e0ab43b18769208a1aec8214143842e01ac7ee9035203e19c406f8041001200442ae842f12d625944b4899913b626f448988cb11ca3ddc81283fd06ca0c0c0ed866d02853dde81a86711d1628dc03881d708fa006c90182871f8e482c5168413016604b2618c42f24822592336c241030e037210bce8b01be40d40328fdd0aba085c40b8843108a41242bc9047255a19b43be91fd12d62594355899913b62b644ea89850fca22642ca421780c23dac06f80e9204a0ff41b281dd064e21ca06fd03501be016c80f8671205201647ee830700ae3dac020855d085e25ac4b48999137a244c4728197832e076a06fd029206a01040048e8b01be407c338809b1fba017c7b58217102e038c8e28f0513b6232c49b807100363f1c0bc92cb0f9e0fbc1608352842f01048148e8b203e026c7ee805f1ed600240078c31003e006c901902d1f8e49240bc8545016e411c20988351575026e2ae809a81bf40a4745804100120044007806500c23f747b580e901c64094782821701be05e47bb847c842f40d42ae90291f8e040410b9049255a0c2c8ff42179ed6085c81a51f982f23dde0968413016d30c633891e500e20904122824d11a623448129045129226643b1867312da244c217913724c2154c82483030e5618b44084c2b8c8e221e35e875b0e09085e6cc8d95042e138c82242178cf21d8c13182ab054e078c1fd821706651546316872a866b19040a0c53b081d037e81a8fdd0aba0104004800f0cf201847b580e901c640947828179016e02d4113822b01be05048248579255a0c2c4b48c31137a07744728c15032f031c0a14141a086366441f8fc125a6411a06fd0431b321acc41d86491f82411c4338c70813719c4919830724c101ee82080df1d1649ec06f8e8b208240d40a0807b00e611dc0068017005e00b48168fc71e0a14dc04d925f23f2407c02a86711eee10bc812896712d627744cc895b13aa498c205840f208e128c30d8631108a410c3b486af20b219d4822904910f2208c3f2409b81be3a2c820814100f611dc04d902c828340d46cc902902823f7403d807308ee0034017902d1f8e14dc949901f00aa19c47bb8551253640942a9855b107605640aa904918560cd433a86490f021abc40581970ec6221a7bbc67100aa002c006802d1e0a03947b5819301ae054c7bb82410606485c4b5414180a6) (ReplayFast.packedGroup 6 0x40b2839c8e700f63a2c7ee853f0aa626944d689db1332238c48688d1244e499c90740dfa052239c745807b107a14fc2a98fc724f6234c4a4898d135e275c2ca80df0ae2412433086990d36186c7ccc8990fc9037e29f85531d1640a403d8fc724f623444cc891311ce3f74913926701bd239e745807b107a14fc2a98689206a120c3318049085e4a4c4b58965205a26644ed89ad11961a6491180710c62410c89192028a7f3a2c03d853f127a490c47390490cc241cc081922f00ce47fc7f8901f0606011c0ec8915129226bc7cc522f80f6239c8248689206a120c2ad8ba2a0e7239c82492430a7e3a2c7e39073206a47fc80f804724863a2c47390491f8e41cc81a806700f624f493d88d3129226bc21f867d245d492e03d822b098a492c382507380924914839927a91cf490c29f84b5204a3a2c6cc8d950652239c7e381031fe2055c007800900be06547b5906102f22a3c91d80b491cf14fc9218329127a3a2c03d88e7206a1a0403391e102fa411c80f86350cca011c34c88df24f5239e00d807b009247dc93d863511ce411c8de901ea48724f4745807b1fba011494d901f248641242af8311236d490e03d8fdd24ea1a0429f929b203e12d4812893d0cca3a2c0229293205a490c93d8fc700e2480c93689a513b624348f1830f00320d146c983fd02f227c451a839f02de23ae47583f2a4eb01ec3449274a48701ec33288d311a225244cc89af12261a6490486352092490c823529b8a7e01ec344929b24eb40d424191fca48701ec8de901f0cca234c4688949133225b448991e3060647843409299206946f6341832723c114fe745807b205220f490b924300ce46f480f8665008e49d482486810a7e323a93ace8b008e01ec332883d096a409489b830923d6245448687331292276c4d788cb126e488c038835124ea410a29fc07b252640b493689ad1332234429f5293803e47d47ff528f821614b2921ce8b205201ec41e84b5204a3f7402291bd203e199418392272486245448690431292276c4d788cb126e1a6c03883510e6649d690183ef04560ab20c1c55f030546f626192168a87150c8de526d80f61a6491186352086411c909924b8d7a48be4bf9044a42f48bc03d48e780f6198c46988d1129226644d7891324461a6c0eb90430e66090490b418390520c2c47386610305490639e8696a4571a1421e52278cca1e7a831c745208515962b28187018e418a90bc713208a482e33d9286a2ff4924830c0e31e09207e032833722fd159625a90251d1601ec00792272456418225ace8b0aca207c25a51b78cca076448a8949030726bc4eb8182903f01ec2a9881f206a240c80f921708ca0a0c3448d991b2a4904038927b01d2005c00f920324da3f1c7b5902d010e05e4905904300c646dc3a48a371482104c00a877301b604bc082827521e5490603d866508ca234c4a489af1eb620dc34d490380f6119489991ff0606240c7ee88e79292234c473920e927b20dc03d490393ae26bc03d8303064e41243308827030512d674585650aa6207c81a807b08ca40a441e84b51fba15c48248661120644cc80f80470ea647aa481c07b0aa6207c81a9029096a3f742b890490cc220f423283031206492a25ac553103e40d403d8465008a12d480f866524e6490c0ec9043121a49b492044b5808a154c40f903500f61194899830301be3f1c49e8071096a007c816493d860601ec41e88d1133224f492540df808a49ec06f8f40903f01ec23286630092207a929c635106247222b2c07b1d1611949499253242e15947ee806723fe407c3329275122a24344a489db135e232c93d8fc702063fc41949049104e3e667ff8699205a18d482382f11f31159690b807b08ca4a6c80f866524ea2454486894913b626bc2b2527580f6199493a928f087d4a6e89983272092157c51e527b803601c2929d29300f63a2c2328689205220f494d8485253a494c7ee806724f6019c03d8d75209219848a5901f23d61d0494f453f8a7e01c2929d2530986407a929c07b08ca490c82180ef24a63c1294ec07b1d1640a441e929308ca3f1c94e806724f6019c00d807b00e2234c4a489af09724a7e7c79044a53b3a2c7e3801b00f64a4c2328fdd008a28f4038855f11a241244cc8681122649d421f529b9d164a4403d52998aba10ba949ce8b00f61a24241929188ca28da947c6850cfa407c90e9044a4f7011c8a5901ea4f3019c21c527580f601a4031901f23de3daa933d01f24c70c0c899525d864e44ca90bc047008a407c7ee91ff864a44ca8f7c66524ad469e031843ea1ef18dc32f87410d2d422e3a9869aa0831e0432a92989eef1a0c947481f903e10ba7adc75300f531a635f85c0843f087c1cb44c380d2452a25ac03d1b32365407480ef1ed63c1403080872416005426184b5020e3d6a46fd1a711a5207e03d84510cc625ac4b2899913b626b42b2c8cb00e249b4821831d8c661d2434b407b91be01ec22090410cee3ddc63480510aca410418e8843209219bc1888845208e1df440b855f0fd2274c4de891103b10c7682088df0cee01ec220831d103e3a2a835c56b25813ff633b8f509eef43dc7ee4c8f80ce15c421e4c69a082237c33b807b08822c9480f4c338bc2152a2b2c8df208219dc03d84410aca207e02e843a8acb30cc80f902911be01ec22090411d16))) (q (ReplayFast.packedGroup 6 0x1ec22090f512b2276c459800700fe238c4b0899912260174332856503b604f4120818701ad159602882f3096a0cb4235902d00f6110487a895f137a238410b82c112c226644d686370cca0c0c87f8565204943fe1fe835c9ebb1cd4349434180a23d048ee91e283d311640f4432d896a0144179805d065a0c447ae9048865b014403cc2f3068212d402e807b24b601e47e38033205a18dc22c832ca0af01f425a4fab8aa610e24d7c4b51fba407c028807b122a110422c902d006626ba1a0c341096926be80f84b500a20bcc4c6c05d00e924ee45c89a6922b3f7417984b500f640a441e893b203e199418391e3122a25244c689af1ffe1a64816863108d615ec29785930683154c2af834120913c1639e807a927712d4179805d127640b4019846b00f124ee49d82f30d0a12d402e81e504c23dac7ee84b500e612d403d8017005e00b47e38f05020207a48f6905712b10d461f8875306a23eac34e493b85e61a1425a805d08760bcc03d84b508d640b431b9029204a20f41f887530d3a26ac4de893b24c60d4287ac02903d141de0bc812b20e7004c05a506380ba410e33e843a9f3301cc019847a930b1944891496587c643d2478c8f106ee266c4a2493782063e62486c19301ad0bce03d883705e5163e02d8f768867252448a42f3948601ec81a844d096a10cc01786631b323654179858f1fba1574217896b12ca26644ed89ad130a164c2ca852f0c1a24348128073002204c417882dd06b6411c31a86930e660ab415590f307d206c2486d08b00f5163e25a8f7f08650bce831807b206a1134331902905e63f742ae9233244d0bce814903500f6113483189d1209212d4219866300b2040c48689db126e26144d28fff24a6488c34d902d208e410c2a282f30582163c1a9855311621652486c90d12ca0764940842ea0c7407c25a805b21ce10ca7ccc33702b13dfe017906091cb0c6c1cb47e5804a028c206443380f620dc7bf807b206a11343f2901f08663f1c3318689157611ec8318fdd0aba10bc4b58969133226f47cc88e5204a48d47a05063896a00cc830c05900e5410625c824720ed3e664d689130d360a3c0eb4f7f8fca407c2198fc7206a3e647bf8fdc9f3301ec22686630aba10bc4b2896913b626f44c288e50b263d0429c8311208e21048244f7f80f640d422684331f8e12d434480591efe412442090470a723d6c23d854d15653dfe03d844d096a156c922896513b626142c98537205a3d6e01980729d17015c03a4b2180ae01cc4ebc00b01b52756123874120f5240e3a986968fcb10cc7e3807b206a198c25a805b1eee4124226855b104e49144b58969133226f44d689d511ca1f9418183251e823f723f2c4b500b63ddc824807b03ce19fc822873d10f21a4c30d87e48adf0564006807289330fbc1a94433a06a40a47e3807b0cc6240c80f84331fba15748ef4433896a01ec3318fc7089a40a441e8903203e24f4816803313a241246cc8d950932276c4c289a50d32494c9118631208e410c2c785530ade15a42c9852f0865163e25a858f1ed6138c822867b0d7a484a24cc4b500b201ec331890d12ca075c21782410aa612648e28f6a920701ec814844d1f8e198c25a805b1206412434189d71fba15742178969137a239493b8f4093af3f1c8148903209212d402d88b693131e049098723102924f60148fff222a07a2481c07b107a11342ad924512ca276c4c285930a6e40b425a8033096a239e02d807291a341d434c48b7866e2c822c7c0591efd15b687f80728acb3d6c34b453f864e0ba634181e282f7079c0f2831b230d04d6174817b026912d6745807b08ca037e74588e7203e011c03d88e7203e199490b80df0a7e154c25a90251d1624f445b8fc70aca3f742b385710ada019c82491b7060645a4468902d20c626ac4de898907fa064c7b59061249205e429781b30c1a163a468c07b0c6e007c7ff89a713ba256c0c9840f1ed614bc8bf4565916e3f1c74580df11ce407c49e807b0cca12d48129293205a159434c869b244618c431a87332086411c925920300e223444cc89132412412442090408acb22dc7e3807b1d1614fc473901f127a1994949902d007a154c4d389a5135a27744ed899912b6238c48688d103ae01c412080032406159409f48b79d1614fc90b88e7203e24f403d86650aa649ec4698949131a26bc4eb85950d321a6c30d88b71fba15c47cc9048916f12d48128e8b0a7e485c473901f127a01ec3329293205a49ec4698949135e1a64318869b0e66154c911904324963c1446889991226075c12088cb13b6238c46689dd116e006c0808007027e47b403f81871ed6018c06b48e7a42e037c29f855312063a2a0f4c6372421060e00f807081bf14fc25a90251d1640a447380df0082011c0228043203e3f747b5868504c207a40a7806f231e3c1206fd02911ce3a2c03d883d0a7e154c06f81830ace15c42b690490cc24a4c8169063135626b44de8999131223442c980710a5e49249015063807a01ec6cc8d950d32488c31886352086411c2a28433885246e49584183a052239c03d883d0a7e3a2c7ee81832092418c2198069203e49cc5d487fd1719418e29f807b205220f44738e8b1fba060c8248681096a4094839922f0c32197c332869d208a407c399826303d2201c39486bd20c548be03d929324da) (q (ReplayFast.packedGroup 6 0x45e4817c4fb0b293f26922855b1f91408649d80792042407626b901ca04301f449d847b00f243bc810902f009a00cc03e844100f201cc007801100b2135c81d8fdb01ce13ec0648f032246489408090391fbe26944d5817f22f204fc09e8597207e0c0c29c867b23c240f28b1c5dd10d9448e78191f91f8943fe31a8692a04324ec03c9021205f135c81b4197860e065a810c07d127611ec019844100f201cc02c84d7204e458c7ed4fdf8c661d1c3494fc992d245e42ca493b80f2017449d90211ec124ee03e846b00ba110403c893b1eda3d9c332863714b23b5c7829135134e1a4c39f8f8f1edd3f0e4d391351e0a296476b493b80fa11ac220807900ba2964026912312763f0c7ef8f070102009424e8fd921ce3f227ecc1010a6e22cc4ac840a9f8701743328fff00fe269c89a8f0521ce3b9a49dca59009a3c0404090e7205e3f647e190ff0202008449d512380ba296402691232302412a8c7c57f1479460633286371ffe01fc11f89a7060644d47f89180a247017452c9122a3033c14773517f8bb215227eecfc70eaa3f728b6c179025d458e02592270e5e269441e90fea2bf125405c502189b210fc33e9020a28f135c781504b89b210fc33e904aa247039c780511f8c6a20cc34c4f05804a3c12884c8390d39440691981d88ea31d4434b50ff8ea21a7287ac63b10ce1ea2877c6650ce240da876c67510861aca86ec2b7021d422e29b8fd6a0ef16bc30b5075a47210ba82bc05b1f0940fe2ae855f207d1a7634e86190d35412691388b9121d40ee26c84d72075411e2a290eca08b017421c49e190522782820c60b033d40d63018616a05b123c8c5502987c64422812c49d0819407e3ad86b09fe703b40738efe9fd744547bf4fdda0ea3dfa7ebcf7f0c6e00a48c04ab58b0e2ad27e3c04d23dd3f0633281d69eff18dc34b4f6ba5ae24fa782c49d202136664288781109d365e31a88330d39365632884249b270c0c40a4d7789ae13547b74c8f8866075a547c05524a927a6341916c931319ec4c449e18cca47aa4eec04723c9276e22891f693b30ea486e49d5806a41da4e9c66513a9271e3329040938b199484549bd808e20ba4d7c44f23f9026e02a809a9183017c46049a380ae01ca49bc065126d268622692529107011c44148238e76208a4cdc05523f526660828a8e932f04148cf47c790ba1f1a4cacfd71f95264e2788ff29323288c8b1417382c205ca0c4c1630311063e0b1818e90d32154434417582c205d20bbc16102ed05be0b0816e82e305840b84975868e43ba0c8c163032106360b1818c8317058c0c5487b90ae21ea4abc45921e923fe4ab88fe91e7255c47948dd92ae23724a2c99b128925264cd897491a72524469496b933225aa4b9c9c512e523664e288d8925f2764497494393c2250a45dc9e1117525c64f0897092c327a44b0493193d224c24c7c9bd13a522ce4ed88b28eff271c3bf4621934618824c5c9a10c41168e4cb85a2930f264c2d14961931e168a4a2c9950b45250e4c885a286ef25141bb494192860dda45dc94106ed001e45d8006916722cc003495b8cfa10da4a3c05914b124fe02a9260927b113c956452590c21492495c63f2339245630191ce91c721747e048e18bfa3fa20bec06502f9234633c8540821f05a4087478d90c21e32440c85f1101221642f8884830b05940c246c790c61b1a438c85d10e121be42e886e90db2174436419f82ce067a43ac85d10e922de03288b68c3b1a04647456f80ca497a2b2c061257915661f38fea817f217c05f44b580d2451a1a8c5e722010cb602780551ec10bce25e842480f70e2c1c2833a80f301ec81a82f3096a01e402c804f1ed6187403941358a4615ca08ac2c10f9d01ee03d905680ff116449e407b896a045425a813500fe407c342807b08d640b4220807900b23f1c29b90f52342256a187c781102904d603c807b107a209c41890292092411c2b886810652478203fc13500fd09ae297923680ff01e46ba904900f6199403f84b508d640b431b844100b23f1c87a898b12c2154c4cc843f135a19f43498f05208908fe33288d103b101fe03f8fc7026b12d408acf7f00f101fe18180791aea412422084b508d640b403d882700b214dc87a895b13ba261c2c985530add01e625a807f00b63f7408a8053206a1a1421d807b00f240a425a807f1fba04540258f6b00a640d43428239204a1104235902d107a18dc09a83508473016c13081e4826b3f7408a8053206a498c03f411580f212d403f805b05e624543428f50819b08e41be823e80f301ec7ee807900963dac03f84b500b6014c81a868503ca36646ca913306360c7c13583970606163c824855f104e10ec220846b019a40b47e386371aee00bc2978134819b01ec4138661096a1104235898b205901e603f84b500b60bcc89983030b1e41247ee855f00f6209c03c844108d6457c816407f896a3f7480f89af00fe3f1c017805105e6021602e80728107486c88f859680ff014417984b5065a11ac8168441068a01ec3328d971b26040429b90f5005225844ac895b12be26644ed89dd137a244c45988e3130e23840038217022a01fc7b5808501060c3c0ed80cd02790c3e1d2830d061e0ddc4a3893f12ae27a44cb892b05aa20c42c985970ab2155c2e585a280ff014417984b5065a11ac81681010052) (ReplayFast.packedGroup 6 0xb9c11651ed93ae01d28f5c0310391479641c90ce8047008c10081baa3c700a416581bc8f3f01443cf51df8cae072a8eec05b1fb5473e2d28576a38b188c21d51b9876e44128dbc64d039146868d49057934e1a5a025c02b0c8a48441658963121606f2010c0212122012c86291a1209a415c00b8033005e00b48598fd31e7a110c29b820120e946860189056a33f00c4830404b80960164010909120ae005c0198031005e00b4859904d1fa63cf429b8201233e08048d09197219d468622c9074a33f110483a5057a0c2012a7f5c93906a508b611681c48097012c862805d20ae3faa025d19f009601f27f9d0cb2166076e32582f28097406c2ae8fbd0096008484884411fe6433c331842f12da10cc0ed925720e1076e220901b0aba3ef40258ff3219e198c2178967226a016c0ed90cb08ea42cc4ab90e71fa53fce7de84791fe5467e82b8f3d005a268a82bd05700f946760188074a0eb19140dd9127081d415e82b8fbd00ae406c2208021212203cc865846f209211e487390c52166433c7e980530aba0094331907503d1460633c864d03ce07940e589650391415e01080e5212111c632c81ca84730e1411d4021804241c482b90d104723ef423884e3218943fe3b686b0a09300cc23a80769f4b19640e4447188e211bc03e4471804241c482b90d104723ef41fac4d92195008611c8fbd0042433c03e847908e243fa10ac2230391065e7b8855d01033e944b440218cca491c11c8fbd009a065c7e99181209a00c410a909f107a01fc85986590392088c79e80810042418480d81012091085611c8fbd032e3f4c9239181209a00c43328689009a393c7258f9b21a620c431a807f047e42cc18186590392072c110821505b60e5c1fa884706c94606332804d004e18e48af900103c2427c0fd923d134a1cbc0eb824107fa0a8a8afc6652352269c91e50ffa18a3fce26b90ca952b078482641db89ae3ef20cbc02f032e418480d4197805e08e40cb90c500ba01d42378ff2832f00bc47390710ce22a5403e84411ee225b4219896922f20ff42ae82391f7a012c0cb81d90c1a01f4220830306ca205c2ca4197805e239c8388671152a01f42208f7112d626b44b6843307fa08e47de81b10366065c0bc87331e7a076c181836506ba205c35582f1219e43fc86941db8096076c12690d10eca039c8654a95826e10ac2bc855d20e2427c19f83071529065e09b802f11ce41c4338855d04723ef40258e4f1c96439c03e801108823dc44b4896d23b610cc0cb909f07fa0aac0d982ad04820fa40f783bd02f2076c0cf8281047a0e5c181860b221e0bb415f514780ae3f6a11cc057228e3f4c11c90cf0aca41c47ad90b3005214dc4d1800b00624134322807d00ae1104238840f209643127adc03308ee01da11cc05704723d6c8594239a28e3f4c11c9155906e01fa8a3c05721cd08e632e8665047241c2825cf9912b140ee0098130a06f11bc03a50278e7a4342810c1bb081a07ec8af501da12209a493e4ff3a1963ef4039802d01ce3cf27f5ca591e793f763328fdc9fb700c40394933919a232c8d4872f037a06ec0eb81d907460b1c0f683cf117624cc18a44d1808e49ea265c4cb0b5213427e2c72f1f3224fc009927e9f8700a481d4f998ce2015439792589f071bdc3b94f6984e63e0a6bbcfeb1e0934b64d3913509ea4042061c0c300b634b46bb914b1ed13dce29782c1025d35de69680c300b601e4039802d1dae03cc7b18f851aed3dc602992989edb1eac31747e98efa486c3f4898f12bd34b6061805b00fa01e4696847114b2039c8a34f6787b60ffa7b2c91b12813d860fb862e9e97445434e410f821e0052696c0c300b601f46968f989e7f1f043df84289b2315142144d2d8186016c8a540898d8a02240fc432da22a1a4a061c32d01863d8c03c80f31dae251c7a58f6100fa34b47b4855d147934b67b1844108e201742358f6d1ece19943aa8fc31efd0cb603c84d7065924ee3e08546865b030c03c832d01da408a196c05d14b23fca10bc6730c8e1d6c35740c380fa24ec0618f611b223da4196821684d706a41368184842f01f46c88f690ce234b46958817088201e441d8f6507fa0d9c1608f7108ee3d9c8c08f4b0aba10bc4b391352366085c79f802f240201cc76b801104d53dc641b8f6c9b2311c402e8f6d104e45547b940c380fa01e47b88471203a3dc449d807909ae01f423b8471102e110403c902b1076409c1fe8d911b1e039c7819021128e48047ed80c31f893dc603c84d71ee108ae115876e9ee324ec03c8837206e01748254ae18936404209ec307027924ee03e844100f224ec238847715c23d847b48f67065a19c48c08f4b0aba10bc4b49179233909ae012849d2436102c1358f70a33b11042ca8adb0a0e1aac56c51818ce201644a390611dae003400b802f093a056479f83030a6e102c4ac872f03b609046bb86730ec61cac94382ab054e1b141fd823ca2471d8c82c503b8a6e102a7ecc6490cea20fc3574ae180fa24ec2388ae08187040429b8029009a3f6420580c312b2257c0bf913f027a085c18182c106b92b8603c903b019213ec27e84f50ec628945628ae10c0a43be2ed8616a07f0f9c1cb503d8c1a06aa810c4950936056c1159038927724ec03e844100f211ec01990211ec23da4877832d20c23d2c2ae842f12d2))))) (q (q (q (ReplayFast.packedGroup 6 0xff40d9413f84360084768813f1f7a010c038813f1f7a409c86290d1044e433c32f91f102f626b484887411efe1a5c859863124b20fd209fc0370436409c8628227219e0084768808700c6005407f914d030e452c03888cb0e5e05fc9218553028e04fc80d514b80423b440228047203641c40a3914aa487018c06d843f04821a14921417b80423b440218037044e433c86888cb23e21cbc4d6817b20e21c2e1268fc08437409c86280211da2007c859801d209a196492c90cb0002089c86790d109b23ef4043806301b6090410d89a50e5e03d47e0909104c241c210dc0211da2006c7e9801f216600748269027218a196492c90cb21a213647de808700c6470c08280db229a0fa411390cf0e7e005c32f8e4f1c961a5c34d8635102e434c2a282f50e1607341df821b072d496623382f2a42f0bb4095502780423b4402490d1044e433c32f9217002e00e48598637204e47d434b5027844e409c86752439f8241c290bd0d1242e490a0bdd0d1044e433c32f8e4f1c96088c0e4817b0c62195c84f86991066434a921c4e31f7948ce31b9242a42f021c0108ed121a2485c00f801b21663f4c95484bd09aa432a90bc08700423b4402490d1044e433c32f92332166485c86584bd25523f4c93d88cb20aa45dc7b890712036018496f5233a1a2089c867865f0c6e48cc92ad135134e4902919c227219e18dc0108ed100920254868865f1c92393403888cb20aa10bc26d84df09aa490a810c05f25bd0b763229210844f00847688227212203d486580ef1e7a492c859801f246608b486282dd204200dc01a904d1fa6191490880211da2007c16e8049258540860108ed1044e424407a90cb01de3cf492590b3003e48cc11690c505ba01248108070a4a7191420681bb092a07ec8c4502180423b44113909101ea432c0778f3d249642cc00f9233045a431416e8049010e43447278e4b119a232c89a91a90e5e48748388061230241343229020a497192c23982f2a08f00f482342f380720bca921c40f081a48ee2e692398a3a48de2548973130d4876335921ca467089c904d0912403008476880e91f7947de32690ff85da072a2b2c2cd0ac9409603391968fcb1914206422d8cee4802113c0211da2089c79e822d04b5159632181bc845b0084768923300423b441138f3d00324824868822d2166192c7f9865d0cee19e4862907109c647dc7de422d80423b441138f3d003248249618565209a19140108ed1044e3cf400c9209045a23348d487e49113191481247e58fca06ea2b2c0211da2089c79e801921a222242b2865d0cee19e4862907109c63ef4904802123ee3b422b2c64d21fe432c3b686b121fe432c44480211da2089c79e80192412434423690c50cd2038c7de856520e247de91f91778e5e41540eb8f7104822adc80d50ff80423b4411380f11e793fce3b684730d61222632690fe88af1234363425b81e2432a116c0211da200640388441088e038c86291f71f79089e0108ed1044e005c00e822d2099089e12d876d241243440108ed1111241c43358227119601c422082dd218a19dc8ec86b11f7a1934126904d08ae075a113d0d10cd63fcc84f825b0eda4824397879f03ae406c120824d054e3ef4111822700be45da444cff3213e096c3b6920921a2008476886790aca3ef491b8071119e260c27190c508da222489988d10d62205c181904d0c920d3c16690d2a46f19e422082dd0d6a234435890c5102e413431886492266434c18182cd037a24e649c834ea41300847688047008641c42b28fbc9fe7096c91a8ff3002e00e401b8035216641347e9853720ea07ec36f4ff384b61db491a90d100423b447f98fd30036290451b847308da42cc8628537009219a451d80710a9a232c42286490e5e1abc33c8713241148d60108ed1246743fc22d922ea44f14dc83a4ff384b6393c7258ff2a3f72904522888d148d3fce3b683fd02f246b415681a913320fa491d445780423b4400e891323e201c422081db88b642cc01c81da85bb00847688ff3088e00e4859426580be243212dd0cb00423b4412d826500423b4491290d10cd600847688047213e021c16e8457242e431403184692166007c03889dd1196090439780d70f3e064c80d445788ae064c02f914ca3ef018c8cb4457839e427c80d833f06bf0c1c5c642dd80421184768425b87fa432c0108ed104b60996913907084b7008476890cb08ae096c111904d003a07ec86880470cd601c40108ed1008e007446688cb23521cbc0dd81b703b2190c160830321a621141af425ba3f647dc83890d10cd6008476880471c9e392c0758fbd05460904132825b03ae0e5c48991f124f63f4c16e89d488af0084768845721fe48be32590b2a3f70084768922f23f6413400e923323ee41c2919d0d100423b44023866b25920a8a917c0211da2005c01c8037006a42cc8268fd30c8a48bc838804700e2233489a9210a45f008476892278aca48960758fbca42f1354868520983ae41c2901c76d0559480623691d88283050486950ff88820084768844f08c24314865867721fd47f60329180a3f7088417381c49fe7008476884410896111c7f951f98c1a06ca8fbc5651f7a008476886df23df03ac86546df8eda1b7a116c223236d05ee116822303922c8c311862505b605ec8c3800f03c607e418f8396845b) (q (ReplayFast.packedGroup 6 0x2347a281ca932f088406780211da21a2c08190d3106618d44ed801f003242cc79e808723851d4689889868b2f19c402383fb80e2232c1fbd0551ee10fd609f80cf03b641c480d909f067e0c1c5194221819e017c03183f483b701847b441cd8cca20f47ff413d881e3dcc0de40cf819e3ef409f80211da2393c72580e301d203ac79e9091219600d40bc92510eca265c30a8613027a0fec1fb83fd0ea244e4442909f109620ec5738aed111a2bba09ecfbd00423b440718f3d019e03a4848925102f200d47278e4b0352061c09e909f133207343e7819525d107367de80211da2033c0718f3d02f206a407590cb132e184c09f80e921221d940ed81cd2166007c021819f04ce01c415491ad119a07ec11190cf23522a5209ecfbd00423b444cb860d019e038c79e8179006a076c0e690b3003e08848388043107601c446588cf02fe45e42cb852f025a492407f813d2035265e0108ed11f7a03a484880e31e7a033c9288179006a076c0e690b3003e010c7278e4b00e2233489a921b21a606cc3a8c3fb07ee265c1cb41db80423b440e6845b216507360ed8f3d1f7a008476881cd219e492c8f741cd83b63cf4067822120e200847688fbd08ca073407480eb2122432c0bc84bd017607ec111904d003a457c0f041cd83b63cf4067803d0c6218e431a904d21a60bd42a281cd085202cc09745518c5615420edcfbd0042038c76841b78ec21ac2067c0211da23ef48f781b71fa6008476880cf213e006c7de804301c63cf43a8807103b611948674e4d8cae071a592c659007e07223a8c8cd23520084768801b0ea241341659001037a433c322924b21651d4646691b300423b4400d80370ea242cc32c84bd237e02ec21482c102da14bc08d4751919a46a489a80211da2006c0e986310c9a2c9422e90ce83a700dc0e441b783a63f4c067909f1f7a1d448659201212207ec1f780211da2006c0718f3d0446413416581b7120e24244c191f106a6076c8f241b7859606da724c6730d61074e7e980211da2006c7de804303a6433c724846500e13926110907103a6433c3a890cb240242447e98e4900423b44067909f1f7a010c46688cb23521cbc8008fc1209a0904154822301c63cf20e9c751219648048488fd31c92008476880cf213e006c7de81db11961cbc155824103a5076e0108ed1008601c4071844103b63cf20e9c22120e200847688fbd0086075c0e98671060e431480d846d2049392609f876524111d4601092251da1033e0108ed11fa6006c1109071019e433c332846509a223348f89135135a07a48598e490ea2432a724c0211da23f4c06790cf24024244110907108ca13447de804311961cbc7e08241027e1d9495147518ea218c431c8635209a3eac86946df8cb247d2067c0211da2006c7de8043019e01c40749235212104063b090ca819f00847688fbd21a248d409f876311961cbc4669135044241c40108ed10dbe4134339834500363ef40218e491c9a4424862867109ae075c8658241019e1cac45c862502023fcc4998645216544260108ed10036452c318864b2211452e09f867320b21ac4422846921a6486c85946df9f7a480484880211da2038c0758f3d2196088c36f5109a42242ca110c0211da23ef411090d181d24242847c03b23ed3d461cb87858f0a0afa592c14123c641320a0c6310cb2195c0a090b2956f00e4211497f8ea61a7234dc6390045164e32c803f085112d60458f5287f31b140fc4221827e088486791c700d201941fad0c5249e406a113c0211da21104223922f0d61088609f867f1f7a00847688221044e11042288b252189089e0108ed10086038c79e8227209a0074038422780423b441118037039219640c190b2844304fc131867f1f7a393c7258227209a07940f1800900d2431426b90cb0eca230c39583e70c4a1b140e481cb0442423a113c13f0cfe18e4113909f07ea43140348f51044e427c8f889ad07f21ccc88443f9827e098c33f8639044e427c1fa90c5096a01a409f843f0ab21cb21fad1f1135a00847688451107a4722152c62d0c4a1f42113c8cd23520084768801d03c207ec31c91f1135a04fc131867f1c9e392c0f281e300d20c7c18d90c508a2198c34b87330e560a9436283f9072d086e31c865f0e824684011413f827e3cf40108ed100de0fd40108ed1027e3cf411390cf21a2038c0778fbd2122086c4d2883712fd086e10d901b21a2089c867865f0e5e230455b830304c20764838421b87ea0084768813f1e7a00640228071027e3cf410d90cb004203c4768421ba3e226b446590550e5e452c82680211da201141fa90d1044e433c32f8f71218a086c2c986970d363dfc3188635107a42cc869909f1f5700fc7be45939f5642cc23385929f57233489a83f500423b4409f8f3d0032089c86786372422486c7e990d30d1700ec17a91de8b27089c86790d123e226b4467917907ea197c32c803f084e164c34c883d1062427c7be90d28b2714bc1fa8227219e1a2c7d58592a3eb00fc213514b80423b441fa813f1e7a434411390cf0cbe18e49209027808a00648fa43f5844e433c01084651da1086e11390cf21a201a403190710e163ef209fc227219e0084768846500423b441fa8227219e04fc82686390436434432f80211da201c48f889ad24810fd602080450086406c45f8fbc82f7) (ReplayFast.packedGroup 6 0x366a6dad2b3049209146da52b38b7e16d42d685bb1a5e091c8d752b182d6059c07052ada55a127c24d8d04a55b343c2518dfca5531cac952d11304ed4a8e8d081e0a53f05a40b58014a53b080c67b529b806232bc94cc16b02ce03a406c8cec8f8f178c1dd87c68103156c0409244a52b049c1ae41c785de071a949c0a502e91b8e37186ef0c5d265e27885c7014a05d44cb9262a50319443278546a4ff18243fe814f0aed49de1e085eb244a44e43d59260929f24d44a7527590c649ce36185c0a4db051c0a68014a4cf17cc42b81610b96250a931c5c70951498637686e10c5d497e3d987c50c5d494e31586230fa149462e59240a49f19548238427248702bc0c242138b6e16c42bb420d84260dac10652418752027c0ba523fa1563afc22390b6a46b1d7494a522f8bca1ee4912c3c110e112d625a85c0a0e317ac83851f7873a0a148fb520987d648063fa827f8c0e221213dc27f070a09ea8fbc1ed041d47d639091e4a3df180c8f2c3eb22dd471e38a8254a2fb25cc47d51778bba44e28afc79d05ad452e1da9138a213169c2bb41918bfe0f643f18190a203181c64a50e18ca607224ccc255133213aa869c7870a5943463c481b6832304ec43d90e10321433e8628254a1971fdc44250c591fa2492859c91f04a9427e0f68289041d424636b85d310d141c61e09138a09b1c848e844a9891212a2825c7bb10e140be3018f42a03b1bc4372862ea03717741df860307ce44e4442916f0dd23da27d5c3bf1f55400621585729fdf16c42664fe78ca2109a7e9c3bf0bba21c27dec93511f13eae2ee8e8083c719fc0f14f7380c209f27b4c67b1f7d3d1611a865303953cf629185749da312242754e9380c20052740c6f5227139fe50284ea9c9f1a0421b4d7b8bfa04ec2168d7b0321365629185469863167c2544945928a27b2164c2c904212a564cb817693af44347244999924e26024cbc97311dd250624985c0927325cc254490f807a36520e2c03b038924361ac86b48fd719340e345978146031c143818f1fde164646c88fa89f313e42c8805500a639fa2c8c4f91d26014474044f9808a011c0248fe68897011c22786711861008e322802287f714dc014917c87eb15941668938845b192432590b0844f19c40eb41b7820a0afa09fc3f9072d042e48491f1020301bc03840cf84aa248c4a04021827e033c113814102020084768810b209a00740ed9071008e0fd4865822d08ce433c859819d1fa606dc12082691f82424448780ef226a46a479e803524a506de09f80cf03b641c411383f5219608b48678665036e018c33e843f01ba1cb430483ed11090fd60678063027e008476880f101ea407479e432187da182c4424227a18a04fc067810100423b44085904d003a076c8388047247e04fc06781db20e219c408080211da2011c8bb42218c0622120dbc10b209a18e408080211da2007409f80cf03b641c402387330eca1a5c84889a7134a46a439781bb050e3f02080c0cf027e00847688441028243142288101219d05060319042820304fc33980211da2112c0808226821704fc0108ed10442042c2209043218a114422590cf219619cc32681b6821705047e9868b21a60084768813f019e076c83880470216431411090430642433c31a86650cfa10fc2a988310d32269c4d5913522f249a48598467205e432a190c0211da211a4859825b803e4b0c90d41418442042c862813f0cfa033c21f855300423b440ed9071008e006c0a090b304b6433c11690cb00e214dc46791790c22164212dc0211da204fc06781db20e2011c0cec01b24f61fac0f441418442042c862813f0cfa033c21f85532086008476881db20e2011c01f865908d2119c0e590cf219649ec46791f122f226b40a090d305de427c41e869d09f216520a0c8310cd9042e110813f019e076c8388e4f1c960504867864d132e3f4c1fa810b07f6406c12d82db05de0b9c8698597039245041cb819d0642054a2cbc0211da2006c067800b007e165c859425b87ea008476889971fa6006c0a090cf0c9a088409f80cf03b641c40e5800b007e00dc859825b21a6165e825833484b73cf409f867300423b4442286af0ec2096a1fdc0211da2265c7e9801b027e033c0ed859720e1042e1fa80211da2265c7e9801b0282433c326813f0ce6033c0ed90710ce208840238e4f1c9600340e582db05de0b9c08583fb2035042e009810b0f1a18bc362839704ea067407043f580423b444cb8fd3003604fc06781db20e219c411083f513ba09044cc80131219266609f80cf03b641c433880211da2011c4cb8fd3003601c44659055085e154c397893f06060fd4110815d832605724cbc141219e04fc11080cf03b641c401d91f707ea040c33880211da2011c06781930ef645a42a98303220105060108ed1027e033c0ed9071008e265c0a08fd300761a2c17690d3039618d432c90b3003e01c44ed88cd226a103c3cd8a308283265c09f80cf03b641c433880211da2011c00d8071119a232c39781d70482050417790d30c6a20b44ed414180423b4400d91350282088406789d70395265e09f80cf03b641c4338822100423b440238e4f1c96427c1fa89971fa6006c03889dd119a232c8f88241226a1cbc82a89ad028224fc21783030aa6447c8698a95002626640ce815c952b243406749998016))) (q (ReplayFast.packedGroup 6 0x43ae87581d686e3042c35e875d25b2191c96d8370a5bf113c22d8df8a5bb007400c8cf6a5b719cc2da83870d5e079c8658726a5b3086c23492d79a2603bc66c52a98eba4a1a231c6730e4d0dc63398391070e4aa210dc10b072205a41bf816b04360dc4231897f238608d491a497f8882410c2328cd1088a3332231c46912fe086c1b8844108d2118c2288e1102824b560748d40a5834b0422e84631bf94b0666a8455199925fe9608cae86e3086c220846906e211440778d0901c225fa1b8c21b088211a465780e5196603842268cd081c30e441c3816b02ce03841b891d8a46b194491a52d1a22634aa964c62d0e114ab607a80ef1a1d4a66889846912ff03a40778cec91bf01544e9421b88d205a40b592ad11be32bc66691c3197e1a6c10d91a919c2269c41b816b02d2470c65f86390d3a47243aa8cd125a2335246fc469106e4a64682897f0032237a94cc46902160e440b4837f02d6470c11a92c925311f3e01e87cea5a3119c82152c9a5a21a6c8d492c8a5a305ac0b491c30ca204048f889ad0d3a12e43aa8d9d00f248d625d92348203006408052ad88d220dc95652cd809210ba965c16902ca00ec096413385ea04ca956d2ad2593269c4bf52ad82d205ac89a91a912ae1d4c34e89ad23e24ab46578cb7004632fc01d8014a55b007c0809298a47b1af4846446988d20dfc0b2838702ce0ffc0d4446988d237440b48167247a054c18183250652367c6f0929f25923f0c413823f2586011c4d38cc5226a4ab291ed23d253d4af63288b02a47b11a46e88cfd257a367c91e92c988ca116466280331b8548f63328fc319fa48f400b89a7135a44d48f892ad0202331295ed2bd1b921a142da85bb258f3ddc962c577087d4b0e33088270d314af66bc8dd102ca16d42dd842b0cc611342ae8f710aea259c89a92ad198a26bc5018481082e4ade0508ac2a55b00cc0178dc312ae3562829c49d14713f0e31b86391b8600fc6c54c6581422bca581c4bb084911a60b4816b08d2005257cc7b910e1234e43c8c64911318a4384446988d2042c32385bf07220dfc2d688d30eb61af43398889198a00c411a8705099211e4358488991a619cc08586470d7a18bc2348dc3002e33f422d888923323724080804908b62334465913520aa49a49228ddd0f023782444cdc319fa16b42dd8dcd20a6127444492bd1ab1234e2348dc3002e33f45818cc508b62be46e6849d111235644698fc29113116c00b803b1b162224469c96311a6040257cc4691b862c0c662845b1bb2005c085864719fa0e441bf81650b6a0e1c3b392ad007608d46c586450202233489a91a924d2103420781bb037a377424a80a50a5e0b04382862d0fa245bc41f8de110f22be2956c4691b862c0c662845b002e33f42d685bb1ab2152429b8101119a44d47e1816501422bda581c4691b86042c3238cfd07220dfc2d685bb006200bc11a8d590a9214dc956876708f22c0c5f2c6790d612c0e6ec839102ca0e1c6cf8279256234cc1268be5013e2c0a956c4691b8600bc6ac85370b7616b42a48cfd1b9a414c94ec49d175d221e3b386b088d3042c67e839106fe00fc11a8033198a005c234929d0cf219dc33a8d9f1b9237842ad844a88d3191c20b847308d237346e484d5110e376294ec033198a00f42d685bb253a1d9c25d91d5116a1c1c124c7b90a95042e94f82491baa33f4956810b1b854a760788dcc821700cc662810b0882113c232929c821700cc662803f1b16005c085892aa55b092467e8dd50b7e16b420084a3099e4adc95652bd8a9214dc560529da53a374295bc165013e27fa956c5ad0b7e1004267824919fa37541bf839104764ada94ed1971b91369e57d80a117e509261248d1901ca319e8898d488c7f038c6a44249a53e0dfc1c8823b0b7e16b41248da718ce4af401984cf25864a7448292ad08f211bc700863f1bf14b0e2d680330b7e133c6338205256e00cc48292ad208637e431f8e010ec2144a31fc63f0e92198c22691a112554af694f82491b4e0dfc1c8823b25794b060798cd4a57b319c88992b981ca32ca956c0f31bf94a7610292b698cf005c2df85ad195e00cc018802f099e341494e8cf719e24ae46898c67255a294a633ccf11a0a16b42dd84790ec2466468485490e9a110c29b8c66a5730784484918303d1369e077929897c734f45f18da6a5670fc45f7529b91422fea704c16b02ce2f8e13980e0936f26dc8c1840c920b241401f8033197d241666680311b1909261c883870492444c13e4249920a09240b5816701ca2f8c06b8cb297c703bc482c37f072208ec94f929b1c124a7448249b1808a3d02482c37f072208ec0b5816725662d8a124c37f072208ec94f929b1c124a745f18cf70c7e1cec00b816502ce06ec4828929256233b412489b105312f8e2d685bf253e00cc267837f072208ec94d8e09253a05ac0b38be3125624144d9882301ca035c69c4be3806605ac0b38d8d09462f8c12480d71a55382694e85bf0b5a347495c8ce10066133c95b8e08a57303bc68e52b78946294a94dd29f00624a6c68e80ef19c14a6e2d685bf02d605a48e184cf253e00c41bf839104764a6c0b58167040a4adc2518be3257203846da52b997c616d41c381e50d063d0c38a8bfea56f03bc66648df91be0402959c24901c233b294ed2b3253a3462959c201040a) (q (ReplayFast.packedGroup 6 0x116c66e41e9821601742218e188217042c71b8d091c0a11640f48d192226352458880e319b92c4668e8d091c0a16b42df81e9099e34641c8837f02ca16ec01780310a9235ac11e85371622318c0528bf49a3b444c6a481e91a32038c03a8cdc9a1305ac0b48015006633740f48ced9a32444c31f41e9821638dc06b8e291a0a38146768e192086390494f8017005a00d466e8d6b08ba07a432f80d71c523414702863724a933b60858e3701ae38a46828e050c6e05940b58ced1a12349c24a8d1d016a07ec1118d9b1abf00ac6aac7e5231a258a68ecd0901ae38a46828d1d1c09349e68480d71c523414702816502d602dc68ec02d006a33746b580490339341601c8d049a13035c7148451088a3374702802d1a0b12f48b34ced9baa33b44cf8cdc9a030e441bf816502d602dc05d8037046d33b60748c668217035c71491991c3205ac0b38d0102161db46768e050c963fcc3398e4109c603646a44ced81ae38a42df85ad080233b2680c0d71c52340466e91991c3216b42dd924b1c0a111c8898d4909c6390433987610d62192472285470a6a2e82680c5bf0b5a267c085876d1eb633b6267851281af035c6a48d091a0a33b468c80391a02017494f4d0f82d205ac03480149a0b13bc2d685bf098e33b468c816502d6340401680b69a03337406b80eb1a91035e6808d9b19da346427785bf0b5a05ac0b38d0f1baa34140fd8d2700c6347406b8e05098e09041348261005619148b38e411b6200b43358cdd008e43ac0dd4d279a1e37540b38d2704d20372693ce1909aa390268ecced1a3200e40b4816b00c60052687cd0119da3464277839106fe0a0c11b8d058b7e05942d6816b017602d401c84c69a0333b468c84ef0b7e05a42d6816b006e34046828e191a1e135c6a44d0f99da346401b816502d6343c6ea82230169343e02b80f519b934160318d4900ba33746768d1909de341411180e91ba9342626b8e189a0b00dc2df81650b5a05ac05e8fa5098d34068e184c722cd33b667680f119b933b60738ced1a9133e62b786790b6a16ec03492c699ef3df40e582ed0a9533d62ff818e99e318cc34b4ced80ae444a664cdcd1c5a48746d54caf8b6a0e1c8b74b6b9b9a13546e44b6389b2135c70e409380d2024a599c3f312362542581c16502ce06a257bc16502ce06aa579c6470d3719cc80f44698cfe4aa2219c6470d610dc61b88469086603940748cae886711a40118009086632bc676806300c2017c6848cf919ea1a6c680844f01351a6e34d844b8aba112a34dc16902ca006c96e921719e110ce23483710046010407980ef19aa32cc031806100be33446608cbb0ce21574579896d08661a6a579ccc10ce20e441c38167085e1104226844301ba336466682791407192c4d7c7611c911a6e0b381d704820372234c3710046016402e80570d3611a468480e51a791a6e67a80e51a4d11a62ae802300b216d42dd805d0aea28f21b8c023072216d41c385bb02ce33f41b88d3301c6331402c805b00ba35e413b8dc90aea157423480cb166511a60638a6e86e3015c031805f198a03c46e68d791b9205942da85bb02ce06ac2ba855d135e280c28492b68047042c01183710d3611a2482caf308b22412579cdf9089a3802482c4431c291a6e328803308ea2c0a234c37f0722008c6828031046a2d8c2348905005e005c0b28af719e2357c100869b08b22bcc48480a123061f9257bc5bb0b5a00bc2a48031145a332429b8a3a920b00bc018806d02ca16b42dd890519ee35542a4853716d6027c57b4d0580e6008a5b1cb631a2611a488980e51a892d8e1b8802308d2042c1c8837f0b6a0e1c323876708f21ac433986790cea4a7c13c8f4300624ac411a8db516f62dfc5b1870f1a3a08046ce4cc999923412625c6bd25050dc61b884692226312c0768cec9897312c1b84ce589ae34e2124c391070e0922664c2011b190dc6687846901ca444c6a0402388d2008c1b892ad19a90dc61b88caf189703cc2344c1fa22646ba3f4c7ab0f191d0e22d84611bf919a6323838d0b761af410b862f108a210c3c6437188d2008c956421b8f5621c2011c21b08d24b5c1b8846902160e441bf86470ece008c11a9299195e307c8ea8cd119c219a40b5816923863334012839106fe0e1c35780e519664ac413c81e706061fa467488b710861ff465d83ff199215743a183f118951fa635788170d6211042ad87e919ca2db43458cc9250a32da60fcce102d605a48e18391070e19e433b8675253e330413c803b048e32dc6748cd1199a16d42d685bb0ae6152429b855b183d475623686b0849309e495840238216092494c802296db211435742498ece191c2d685bb097611cc48784210e0a1c1c314824923a9008e1b88caf02161d9c323846900461c0c3148391070e2db48898b7784fa07925b6c391070e09e495892b88047333467087670c8e0e441c385ad0b76008c5b68cc104f2091c95981c7211e339465b854f0a762dda959c6470ece2db4660824719920dfc1c383ff0e860fc46074b6d86fe0e3433c86af0fd64a7c0f387bb00760d5c17d402399c21d9c96c8767197e008c1008b6d19920dfc1c383ff0e864aca5b6c5b50b763ddc0be8ce9197615dc2af8b6ca5b332fc1008ce107220e1c6608279048e1d0c5f34023997e197433c86771982334412380550046) (ReplayFast.packedGroup 6 0x59c8a644db89b6002407a80eb22c1136e26d837109be035c0b2816b01ea02d44b69127151d137e8b3837089b70dc406b80f5121507860e68d8c82bf0dc426d815f03c2005c00f80f51696035a0f0c06d01ae05940b581e101ea02dc09e80b516da07ec118896309be037a5b6c4950d722b925b1c2310169078606b800903c22d8c24a8b6d226a1ae407a8ae483c300dc00481fb16da46a40f080e925a12db695f816b02ce0124023804317c52d8e0b280ba82bf057c6e44a8f892a12fc2628dcd2022370a4b6c0d703f608c40f08d8a921705940b58a8e82bf012406b816502d62a3c06b816502d6057c05b813d016a12542628dcd03f608c46e190111b16258c26fc90b03c1057e3318ca9012a057c0b28039006e3f0c6e18d8b09be02ec0fd81e11202242482a9183085e103424485f709ea48ca26fc0391b86198c06b84bf1b9a34b427e8f7e89b70dc406b896d1b92376402484df002e136a26fcdd9027a2daa26dc6631952025406b815f02ca00e401b8dc31b1613546e684bf017607ec0f08901121241548c1842f09be136c919496d81ae16fc2da85ad0b7603a407a8b6316da46bc716896d02792db633180d702ca1d045b68ae522ce02ec00b8039006e07ec6c6863925452db63318049012a057c0b3801f21ee18dc4d389a5226a4154206842f092a137c26d9167246600248a68ca496c7035c0b28e1d1c2212fc09e8d050176005c01b8df903f6363c87b91a303c12d2e8b38ae5897e13146fe4a8f802e007c00e8dc31b16131411880bc92db002488949339f7e16d41c3888490e7125435cc6370819199e23392bc8c7f374422e8dc28adf19ac90e81d7049a34ca29fc4670a7d158635e867d0eba1caa29fc4bb1339073601b81cc88970e441c3853f1ee63dda1c6c3870b6a1ae48b78dd90ade35e433c8647071a16ec6f08cf90896199c43c8dc91bba1e342b0877d0c86206431f46b98cf219a231fd1d70d7218ba225cde10ade35e433c86470b6a16ec5b688450eb637642bb855f089515162ad844b90f22b921afc03f021507a6643870f190107363298231039104f625f9166826737345b18d32822b19ec395410b844a438206bc10b01ae38a409e8cdd08de386423c8e370cc6045470281331b361914220816902ce07344ac913520aa269c7b892c32392361c725883d00b237bc1948152839b042c09e8cdd022a38140998d9b0c8a00ac220816902ca103c908852f1ad600bc096413d827a386402481151c0a04cc6cd802b02161104038810b00da04f408a84811c3238140998d9b0c8a00ac220837f0b5a2334465913520aa49a4207893d1c8a14bc72586490f0220fc1af413d822a38140998d9b0056042c22081cd00e207a46b581331b36042c08a8e050c8a00ac2208165119a44d48d4813c83d3035c714810b08da38dc08a8e05088206740e6c0410086319a099c13300623374004803719d904ce0e6868b021611040998e3701ae38a42368e1908f2337402481cd1ad60454702853703d216ec2d685490c9a0dfc0e582ef1bde0204725878106bf44e43e54081905602020f4c817107e020401041cd81ae38a408581331c6e11e466e846d1c320454702864d08820dfc0b2838d02d63914934895920aa24f47258675039a072c17d88430d5e1db428580b706e1073608a85bb0b5a151c9654133822a16b42dd81cd0a8e4b2c06b8e29021604cc66e81151c0a11bc70c86630c6e11040b4816b1ad600a4908895920aa3dc46c380590029073608580d71c5204cc66e846f1c32198c08a8e051f3637bc41e81cd00fe35aa0e6c16902ca0bd40954133822a381431b810b088205a40b2816b003e0054020819d1ad601c44669135081e49a429781331c89045606b8e2906be035c714810b08ea337408a8d9b02d605a48e1801908ce386402484731c6e198c2208071119641547b88d8700be18fa08ac0d71c52042c23a8cdd003207346b5803d01ae38a4085847519ba00640e68d6b08e638dc31c84671c3211040b281e91c8a26844d390272352361c08a81bc83d307346b5816902ca151409641cd81ae38a4085847519ba11cc71b863908ce38640248663088232ac0af927b13b6232c418883d104e41547228def1c964b347b88553126646f46d8410b821607340f48d4900c6015c70c844f19b907a643981e886bf341468c41cd82162a3c1af8cdd039a381408580d71c5236c44b68d4900c6017c6828e191b0e346400c844a92db0d7c66e8873839a381406b8e291a0a038c68c435f82ce042c02085b50b76015c02d805d00b235246d88e191b0e15d4338855d1ee22d2c4b680c7191d07a603e8cdc839b042c0e68dd503d2018402d8d4901d233720f4c1cd03d2042c1af8cdd003e2fd46ea8db119ba21cc70c4bf5839a37541af8cdd0216018c0748d4890e70104338844b1b0e017c4398d4886bf36c40e68dd503d2042c1c885b5070e16ec02b805d00b2352413b8e191b0e15d4122855d182907360f4810b0b6a16ec0e68cdd00ba016470c835f1b0d07360e68db103d2042c547c0651b0e01a470c85b50b760d7e2ae85751745073600f81e9021601045888def06be01c46c388cd119647c403391350e5e41544d68e1924d244dc0e68e451c9638dc33a8781107e2a3a588c16702ca48121afc13703d2073c1c3838d1bde0ce41af41e983d2)))) (q (q (ReplayFast.packedGroup 6 0x9dc13e815f19b204f46688d0f17c6005c01a8037199a25fc65b8cbf017614dc0fd9074827b012c011815f19b2035c6628371089a198c09e803908d9057e06b807907220e1c099827d017a012c0118371097e05a40b581cd249646646158cbf199a33440fd802b088641d429b87e7196d04ce05e81331b8e04cc025802300f232cc662837101ae33640af8ce10e82197c2718cd11a1e2f8c01a8ccd196e1164845415f826611a406b4133817a012c01180791966331406b8cc1048a01340998cd1044e244c4b5815f19b21134271924519c233a43ae920a82bf012c01180d7017a01e46598cc1009a04cc668876709c633843399286826733041b88cc517c615846668ce101be067466c40df8c6e11644e940c38c8e19dc44340bd86e2035c004813c80f30dc406b81cf001204f40258023039e018c668805f197615742da85bb0aea16b466a86170c222f0a011c0c30046059c8a680c30046137c06b80df017a11048b384c5049205ac0b280b503f6125409e815f086601e2061c0bd0882137c06b85b50b76017402b80590aea0dc416e916701be131426d80c2817b0dc426f80d702ca16d42dd816b027a02d406f898503f602f494f804100ba016c02b80590aea030c26d89050ce6112c09944db82d6059405a81fb22ce125421984da817b035c26f89850ade02f403a44338c8a357a05ec4df22ce035c0b58165016a1bac0fd80df017a04f4020805d00b6015c4828433089609222b7c0d709be02f48b3816b02ca02d437e86b089bf0024016802289b737e46728dfc8493362c6e1802b049111b6666863701ae12fc0b2813d017600dc0fd8cbf01c246a44d38902889711b406b816502d602d4118844a88db16fc2da85ad0b7638b470e84d7235d112e03c815f01c22404397921d199203b4697415f9bfa03b469c407980f203b469540e1805619140dd40bd82ca05ac05a86f7016d012e1b880bd0882035c4c2874301ae012c09e40bd809602f45b68370817b02f4070815f01ea3842219c391070e404a0afc04b02d605a400a80e100c6112a05ec37101ae012c05e801d003e10cc0af8d8c8867035c02580df82ca05ac5b140bd8096035c1b8813d017a0dc407080df0896059c1c6c0612299037e1c8838702ce09e406e844a817b0dc407080d7017a191c35e875b071a1c0438184bf0462037c06b84bf0ce61d6c35e872b048210cc139844b81ea4b52219c0d7097e125402480f51b562b9411391030fc9037e03680f501bd0e3606b8371009605940b580b70dfe02d2070c0bd01ae0e340708af31bb1092606b816502d602dc05a849503f608c46c586451aa9038612480e116d50e3612480e100da11f41b880d70096057a16ec13d06e1092606b8249097e0dc2124c04b09bd038602580d701c2118422d8dcd0cce370a070c0e100c634cc12480e319f9092607083870096343c1c8806304ee367c02380bd0cee035c485807111961cbc2b792a71bb1038694f804b8012008c01c804b1b86116c02580e11b92002401180bd01ae06746e680eb12c634ca070c009004600d40258d59006e362c01c8dc3002e035c05e8647009210cc6de80e10896376412484e31a6503867bb838c8097002405e8391070e012c33c80e105ba2dda219c46d23e6242216ec009039f258c01140e1817a012c33c80090046035c32386bd0eb60b72025c04b0012008c06b80bd0c8e112c004824901d234ba025c04b0012008c01c80bd01ae073c02392df01c210cc1248db509b6232c397921d03ae19c470e44db802e01c2219c7670012008c32386bd0865038600480230072012c06b80bd0c8e01b4070847d0d35112e35e875b086719cc16ec4330d7a0dfc2d689330e4d03860e78009049203a469e8d4109aa3532025c009004602f406b804b033a00d401c80e105ba03d46b242dd80721d0c0238037002e49ec466913501ea0b7403c44338e0202c438140e181ea37f2025c0bd0012466421980e1017a19dc0048023006e00d401c80d70b6a0e1c2d685bb0a9203d46fe8d65009614dc334844b22de38b47198879178111b632291e2809737f46b28079009637a2219c0bd01ae067407a8daa833b19dc3b3846d086503860048ffd017b01b406b8371017a11044c2863f033a114422e92c11bf22db4004897f01c22fd20f0c037002902f605e819d86e237440b3819d001203a48a68d44833b035c07a813d1c49057e2629166817b0dc403680d702ca05ac0af84db033a005c00f801d15ca078405e8be30462037a0cec4db02be0dc40ce8a8f183e25b45478d0f1c1200e460a4c1f86e2057c26d819d151e318c6878039183d318e1b8815f09b6067454780d702d205ac60f91c317c601e47168dcd1b5618e45a54c1fa22630566e18bf581d234e25f1c65124b12a3e06b8ae50012459a0cec4db02be0dc406b819d0012018c09e8be2833b2a3c26d815f033a25b64b68bf522264b525fac0d70ac30e441c3856092db035c1c883871b9a15869528560833b2a3c31b84db06e225b46cf8dcd008e2db401a819d1ab12db609e80d692db444c0748d2f12da2d2e02389d2951f136c0af8371151e343c01b803500d238245a58b6d17c74b546e64b6d81ae059425f80bb03f62db4021819c96db489c6954b4b9ab203a46924a8f80d20e441c3911304fa024a4b6c5bf0b6a16b42dd8c1e92c7) (q (ReplayFast.packedGroup 6 0x43927becf7d1ab146ee47e8376a36f0be43298daa93db27b443d4f639f22081c7b150cf8e1a433a8d7c1ed018e1c544a451a387fe0f7c0d551999bba083a6e4cdc911dd4636304819ea3071fdc19e51778d5621428b3c3d70196471a7acc609029e067a2f6c71312910ba61ea88f5123e063c12a85ed05d101c67ac8070a2c33774104430591ee23ec45d892306093e364798f8ca2a70f841ff5137909e1f2a893c5b90b561522889c8e907ae23d46ac510389ea032c07c50fb80ae016c13b4f6986423da405f42f5876e0bd476dc2310309087e42e83b70bd62f8c83882f105be087c0c242db876e0b6c76d50f387ba0a6c1ff50f18f762f8c0d550eb876e1f1437d886e82e302840b850e3875a1a6a859c3ad21e1424629487ef0f5e0ae283ac60723c9410635e8d1ca04f111475a501f856a0ce2699c0591a65404e05380ad00293e364f288689db708741cb4ea19d42219c74f4e6f9cde3b6c0788f8ca02339bc72f80e71d353ff61cb85bd23153fce8f4906098a3222c6284ff1856a1fdc19d42e98e1a45ba0f1c1e305d244627f7c27d04ee19fc02d81e69b230fac6c84fdd8fee0c827e1c3e921e532de3788cb69eb71ff40a7833c9a0b17946824e93856a37f44b288611d2538b60888f5a9a1f343c7164fc1a20e1e9a7d2c8071e853df638890ce9eef07bc1dd86f5053a21d417782369ee70eec7124f5d8dea24227adc09502dd324644b889b19213a4e15a896507c6218c6644c97912e325a6c8c7250e463642725c7bb17c5392627e8d271c8b03246f74e4192e233b271bc6f520e1370e938869a9a130fb430581e31b863422719c0a121b538b664b88ad192538a627e80f89c4b1bcc4714e1d8dee08da08dc39f0d35045e1e58d268007046c00181169c33169c2db84ce9c2b0a740f783eb0e4219a46b586830d6d38462d28fee9c130e0c17b4e0590c607cc1cb4dfd876e07043df82f8849f058c47a891f049e050a6acc5ff1ab1363e0598d8e9bf3095c18383f29bdf43ec47d4de989ee10b427342b782d20adc8794db181aa36c2627cc4f113e3142091c123248533a606383d519d137868fb8ddd923623ba6ecc50b0dee1dba6eac50b1f0537460df916a8adf05640cf44b5817e1c642b74181830202cc25a41e580ca07926c6cd8d11ed37363e582fa9b9325cc6764cf18ba61b5c6784dc78d7a08da6e1c81f22a601842b04dbd8c4646ea6dac4151a5d36c6069801485730ae43c64dab85f20bec01d81c89b3f0ae43d78f4c9b3b0adc00a4d9b8f7e21226c8d0f3057218ba4a4c8e107aa433a48ed0b311d10c3614381ed0756174c36b80a3197e24744a48cec849f093c18681889b1f17a40c24d8d91b633426c5c7210eed33e64028cf89b0f34bc0048033087e120a6bdc0bf035d35ae13c8d6b04f935e67b083969aef00dc8db4d6b80c2079a6b2c6ab0eed357e15c83969ab3031c0c74d558c4e188c4084d1d876e34726a6c39703e618ba6a4d0610685350687183f29a7b00e42144d3980260562699c0570ac134be242847b00ba10fa695c413098d349e06485fd031d34961908115017d347611b8d1985b60e5a687c8a3114e3242684c60b07da3d0a682c127030933f6392862e99f320043174cf1814633b627a84a8997f1b5c65f4ce98bf2063a672c3bd016608ea670c72308ad33760f986c69933228c64c4215806e085266ac13b0bf20632668c5d7248133263178cc103be0cea662c0cd047a07bc1554cc18fe21fec3174cbf8146083a65dc255123e252a65bc3b7053a07040f7823699671c6c38f862e99570f446bd459787aa165a26fc44509bd0cb6232832c9953199467849978752265a652c04700e1323e22792ce990f11546bb4c6788aa3f724cfc655133d25fe2f2897e8493197c124413d8c6a04f2631c4f124c5134623284d08ef7017c3bd470b808e1c2a615c02924212ad62c68ab490b3013492b477f90b21dfa60fc3a916d924261dd890892070eb4481443380ba10ca3f2c02b0fc9089e02a8226838f195c0e3422d8c8e08b260ac45b24d10cd6014833488d30eac84842e585ca11a216ec65505b92fd61da917697c717ac9124bc380d248aa5bbc03f237d2db62ea929291d717544759292930b26744c2823496d704940c24b638fe21fec3714af38c060f9c4424ae58bb6143430b4a8f873a0a441f9499f884217a492749878ba2490234dc5d50d3525fe093896d8f82152a4b1c721017d24ce0c7859101f5242e14a89d892131eec437490584f209f40438e929207175c0ba4887890e18fa42dc3e1153d1f9e28280f88e871bfc47147178c1a06c234dc0a102e919a61f58721223118fe2fe888511020f143868e7f031d16fe3f992ae8adf0fb430580bf110a1c74957456187da4102260c3c7050a07b41f98377060b0c1412744b3896613042e044df803e18dc331807113b62334465913520aa103c2c192cc833306641f580dc89b71aec38b436f90b2216c874436d86de0db44c3446d803a18e44ed4469820a1e12225c0471f810cb631b926910620cb2219c46f133d0b7601e8d90849318cc7ae41cf80b23fc20cec6bd02bf19f4393413d8cc2206c34c4133801210ea05ec73d1efd01e639387f51c9d012e25d87008047012c01180bd19aa331403c80ed196502f603c804b00460dc406b839102ca0e1c25f80bd0266) (ReplayFast.packedGroup 6 0x1b3c520534580fa144c7605343a20e186a9a0c83f0c8e4cf452252318bb648c430b533f8bc2365299ec3b510dd4cee2ef8184a67317648724c69a5021c044318c68a4e342cc938818ca66f1bcc5b652b196da0c8437392b0a66b0ed4712533387d64462998c6a308f54cbe3738456a5fb034473f4ed9874a05ca736ced901de39b276dc16505b616ac76d4ff186ae3fc20b8c5d502e1324644e8c9089bf012426f4c8f803a323a670c3bf25f924960fb8ce087230e4401186c906fe08ea260c92509813f1602f8fc491d70ea4475532d9476162451b532b8caa10a2994c0650d0d4c9e73780e901ca03b4732532581ea03cc72b5323801e002405a53218d0a18ba69ec4c51a794c7e45b85729db70edc1768edaa63b16dc2d4854a93c3011c4f040b98026003405c4dd1876e08dc6e8823aa63717ac43a4d058b92171c5da43b98772341298cc5cb13b14c5e1cf8174a62b194c38453138c92193417c53118c96109a5abcaa30afe2a925aacad50afe2b725a9cb550b0e162c5a94b5596aa15fc5ab52c98c4e4b224edc83313b547ae32991ea9113188c444530d8b92172c2e38b149a9b0edc6a652c78ca2108269ec6511a7934661f38801258d313602e919c959b31342c3858b15990b9e1738d18a07f217c15a903ea03f28cc521834b1469163651b858d1485313656d857f15a5310e9868c4d0b16310a030c05f00c2407a987d2ed16e60a1c5b249e38dae278a986c5870afe311a980caa30b162aaa55acab515b6161455d4dcd99323732976c28b0522292269cc00f1a7148ae9388cd483130f540b181889ecb1eb49154b6d8bc63d924f5c0a50da62db23cdc1672602067a189c64f0e090b5e2f18fe110e1092e3cd82d6831323d449881430312092c18942518e2217fc0b182b107a6215c14492e303da27ac47b892110f64bb4128530b85624b8a18dc397063609da984c5eb1f7d4c1e32391108f9b195c3e64f9f907620dc7cf53058cae1f4a981c55d1f154c0619783969f6f1cf439b8fb6827f004c15d813e9a670f0469952f981b64612197c32f25f1253e1e3894e8adb015c2b64f5980163d6297fc00b0012036297ec6fb25f71edc43752f98212461296fc2b1062b0f4418a4ddd8bf6032c96f42098c9e1f4a0bbc1611bba08240bb4d8f877a363a5b5c5e5077a02b45b5515780ca455a6acc3d71ab14bde50284eaa5eb0ed495bc3db256d4bce15882d6a5e30ed457c4975826e25d2977c03b04694bb6188818ca5d31fbc97452eb8fde1fe480e52e98ff21b8a121c24306254b9e3409068a5c707b41d188baa5c31bdc67252df8e2a13aa96ec3a710d140ee005903a9b87370c693421b877e086a96dc3471a814b661df8396a5af4364881494f868e253a96ac6530e010b5e1d282d7249d4b469388ce8a59f023c2494f699ed244e206dc0130022036a8afc7f524293da63748f68a2370e94927911b22bd4b2e3c5852b057d4b1e15e833a85ab0ac416a430f909e0c3c42847e7851e1f9a7bec28f1ef94b0646d924e8e870efc3a152bf8f2a4a8295ec23b03e61cc295cc3df06c60ffa95bc35907fd2be62f18af889d7122427a84ea85af044c16b52b38de621b2953c347254d4ac62df925b8bce496a957c3b510e1496e37c8fa58f6e21b27b6c3e71f49238e2f388e310e21b9c37c8f6c9efb0f547be509f8cee18ba7b2c7b910d93d6600480da858b0f947ac420985960b147b282089bbb0e8c92d4b6da13e37745b652ad8e1a1dc2954c26905514a9e1e38a8e811b09bc046525b91d223bc0a1891b06eb0dd416182089dd7496c77552a583da0ba212bc2350ca6095a951c1dd04ed4a6611b9293806e4a1632681ca84b31eb4292407b84b201ea941cdef1a4d095e01881ca84a7095c1b98252a4df1b242655269a40a16dc7f6494f929e25d28afc11322bd498e3de87ad19f9495e32487d2929f253c1f952558f7a2142927c3a50ba2044c0b94cd587a23352921c6230f993ef601f847085a723b449782d2862b04ec2fc83151f7a063218bc29f062d0b5e88d82d6a46700340088072a4571ef43174f8d8bae0eb47c689028f5308ec11b82f7806e477a01ac037006a0bda3d2d271183d186e3d4861b0f49082e1ce820a99fb1c8c67e5227877646dc43a51e39ff6478a912c2fb00760be20e9c17903a5487600780090171456e04f8fa299eb17fc1ec818c88370f6467a4129883604a48ad521799ce219c66f521183ea02a4816520b8c5a18a440852058826456a8f9c3b91a0a049c0e9438d84fa0e3413c51e385ee32640e447038ca61c0a664c2b50f7e1ebc66451d590c649ba808c5e10826151a7d1c0c909fa37bc6af4f1b875e0c5a6afc3d11a4d343e4308d5e98ab09f413b867f03cd314e1dd904a989f343c6278c5287f317847d1408d811a0fe2628cc5118a939be8088e6f01c603ac78d4d338bd647548384c9b8bce238c3738f688f231e448744c979a6601d2091c5e90772048a62acc9b192e314a628cc5118a9475e8738a5903093d6e1f28f5aa37b1f042f291bc83a732640e982f6a3ab02fc35e8f68a2fb45f467650cb87ce432a64cc2f70cae0bea62acc9918a9471e1eb80cb0e2a17ec27a8489133131464488c5093c70eac10789e310d146ee8dd8d588bdb07b42f651c3818e17b28dfc2f9072e06d40f5820a9efb031c7be51bd824e))) (q (ReplayFast.packedGroup 6 0x1d7439980e10376138401984250caa13743188f3b1e563c544168663240e3f1a270c44d08b23c8226ec63320c6113478886651f8e1cbc4d288370d2906ee2268ede81c3143405d850f09de1ccc0dd863906de199402686971dca269c10191a901c10dbe31c8f151e22080c33191a101c106ee286850f0e6606ec78a8ee51e1201344ce86371e4906ee399863306de3c4476f804d809a06ea1b7c6330a1e1ccc331836f1dae00c434b89a520aa413c7b88ed486df198c319850f0e66013c0dd82559dfa00c4916904f1ee23bca0ddc245170906e628790630a1a02ec0ec848b0eba1ccc12a85950b421b6433181b91dae3c240278633106e1a4c4d281bb20aa3c047b88033209e3bc20ddc9a7134a44d482a842f0aa63dc49228c2b1de23c2c49b8ee68373198c05d84ef0c721a5c4d389a5226a46a482a836f01c2080c68b8ee5009e10bc26e84e1037200ac207923b0fc906e602d83231e4903865f98afb037206ec07084890baa0e940138a9509491b662ca8f2b1e06080c5b345a180b6113422c90491e41165602d919c89171d9472f82b38a1e01f212ac05b04e647b20ecc50d01761d843ae87650a1e1ccc42c89131e3a3c3478f84650e1a183465489ab22f2076478c867d086e154c2ca41d98cca011c65489a50e5e076482a89a70c662e1427783010bee0f3c43f8633019636440f682551332248c2d0848909161b64950886705661f843bf491390b214343ae850f17da113c48980bb09be27145b34c0d91e6438a4e2c287138a3c547878203133a3bf24e2c2270e5e269441b89c49227143c286875d0ec202ec5f6844f0092216479a8f1316ce0a1c10182271e0e244c4ce91f103063c8a5f6c50d01761d842878bed181a19f48218437001e00243008f5308ca3454689845b1e46108c2128543191f195499c4c0d88ca3ca25f6c8590a1a02ec3b0875d0a1e1ccc0748bed1e5605047724bed81d201b43068bed028219f421b8e6d1dc6154c65489ab22f2165641b859497db03a47888f291dbe011c3198b8504820a1c14580dd034a2fb242cc50d01761d94287914910b23c6407481db1dbd2166287850d0eca1d743b080bb0e6621643318451181a3c7c3198697135a47c426f8c8f1e2e267477f4c0d8a1e14343b2875d0ec202ec399885908a2198c277870d01d23a1c3198697134a41549668d910522080c1438c0d1dae137c4ce8edc981b143c13980dd034a3032743c1db1dc936462fb8697134a2fcc57d836f09121754275816112f6236c4b8894302e2129428e8fd690b33c740ed80e91dc51c6e28680bb0ec21d743b2850f0e66181472f8e671cd218cc0d28615106e4c3c120881f0e36397240fc6650d2a26943978859044e395c0a08e628e3720dc6588167229219fc7318663089a488c4d290551ee2396c0c98e57009e10bc92285531cd6207c19b89630e36205469c849320cd11161ad831685c318dc22291c8836f0b840db4ba58cca1a625c5c2ed16452e16332907a83130f2c1cd82b107e606244a549ed8bfe0f5c470871511fa27b24dbc6f70ee917b606885ec920f217c6c848238d6a2e943d1c6750d611e7e1dd85dd209519c61f088848c3f007c31e840e85ef0bbc17b456b8ad6393a2b2c3030e5e24fa1fac22316490d4e1118d76860319c488b42cd894600944db882280f31aa403e801d974a4d1c180864b0c8e1a9432686a90c4a18c4421883f0cea205c5c58feb003a0d4c22183f50aca0b3475480791d491596744873700f23a421facebd0e6e01e476942cd805614d416693430ac90d4e33a883f108618c431286a90c9a1a943258301268e2e943238b8b102e3fac00e8ea31d0e3acc3a6874b059a3a5c75683f5120e260c4e5861b0b020d4c30f889b0fea2e244848bde8c3f2e144848bc887eb06e40fd9202803b113c22d83f50c3e007439b909300f2425a30fd0a90e6e01e485a43f5a0561cdc03c9032803b205c00e82cd037a0fd4480890706061cbc4e587a30c3e1e7c39b874d214e41e4155824104c6416c02381d68f3f187489990310f3e011c0eb874d04820aac7fa50318e6e01e482f4feb9fd6113c22d90a5212a40c4858861d003a402c1fa8303060e44cc82e4feb9d4e3b3c7478eb10a6a0b34015861b220e06f25c5c81726923fac7538eb1111a229c2218b9d1d721fdc30e8b8b22663a141838e949fd7116c84c90312162229c00e93451fd54d269a4844f08b622344538867173a42a43fa8436a69322344538867173a3acc3fa84431c9e3af25d2c3010d522e4c9a493470c8e1aa441f8bab10da17744588ba4a6934d1c18086a9114e2a7a9a3c6a514814d169a282cd10ce40c284cd099268b219c84a4ea99d4e1cdc7544ea59d46110c752534182221532744ce8708863a228adc5b70b52151a5c6c5d920ee151a57acac514b6029450344ff8bc2151a041c53501050c0632386a50d521894421883f0cea4d0427f9345148222341808b67175a0a543fb8b8d034a069c593915b15e90c06520933d23f628b43fb87f50da228cc7278a3d034a10b450783010276403a9a2d345267a47ea9a2c3b107c23f2c1ff829b0e5513fe9a084ff267f229451f44ff8d4a2f3441f86470c964d0435286a909fe4cfc5d34feb9fd606f299fc5890b0a2eec99f8bc489ff28dc51c934514821b3c27f851321594d1622d8453268a) (q (ReplayFast.packedGroup 6 0x1d9c26e886310be305c231864d10c62184671862f085616cc42f85b90d4619d467585730a89305e663864d09160e4c1c4885d10be26bc4688ce3198609e41238c1b182e223460c44e192be138466f495f88f201f2270c64d085616cc2d585b9199e18f42708d3519ce257c35786750a8e15cc67589cb8a6a20742ad8c7e92bf193443188611912339c667848b0efa257c65c908f1395397e351862e93971f5c425495f902e339c19a853b12be272c90b87a09a6b333c326848b10c221743458cb9224e1f2c40b883f19d6156c1fd44e1999e18f4326848b10c621843b68761198e338c1668cb125261384644cceb187319d431744e1999e122c2d5885d10be16e443c84e1211e0bbc2a78cb919ce485c29d8c8889c3331c1c0838910be332c1ff882507e230e43558c5e8917110427092471a6a26742454e5d90c621743b387009cb7193472bc86110c618ba6cbcd770b7a16ac26e8353099d34d6220924709c234d436f848a9aef16f42d584c9039a131a69ad24709c2122c6bb8d35211e1a2c92384e108820c7433a8d97097a34dc42586b49b2f396c66984611c2535de69a864d0882365c35a86b30ce634dc0e68d770446395c92587749cb7113c2248cd69caf491c270848a9a6f16f42d58d37164a13243b384ce9b2f491c2708d911f7a122a6c8c5ab0b7225b269bc3930b7a0e042d586f7099a1db411d4d359a6a491c2708cdb089e385a69ac4e1248e11942268cd28d1f262c4ce44e188821a3c62684e0936b091c5bd415d9a2e05724c5c5bd0b560d7c1fa84cc8d1f119468b8d351c0616cc2d588630b7a0e5432c92e71c7e1c0c6d784410dbe26747de868f131638f2347c2c105de1a3a4c5c2c10b721e3c61982ed0d1f16846f6468d902e20a440d8de50efe383229fc3091721138669a8d170882336c6678b251f7a267436f84e10c6618d4346868f19be339c37b87c117a9138669a8ccf0cb21c0c661831d0cfa338c2d985ab10c616f41ca92e719d619747de82c1088200fc68b8cdb08be335c29f84e119be26d44d986bb1306262c3be8ce71f0e332c4148309069d138618e867d19c6267424a8b2503f6196468b8cdb07260e0429f82f30476337c27086dc9a6b116468b845b19b611046264d178c9a1b62271c86310be19f42718d138eca1c9a637d2491ac52fce0228182917f348445f8d5097db37046ef88330d3a4aec4d34ba590c6217c39987350e4e376a558cabd15621b5c5284afb803e2b82381c86310c24c82118c86310ba1c0c3808231092a32c401286b889731b34950404b90c62174911869d0e662a5457d84b91c5e012c7214afb90c621746eb804b1b9d2a563aa873f1bb5271622e88630b7a0e542d985ab138a36ec97386530cae36cc6dc8749182a20c47a549c588ba18dc00f886110ba198441392c300fe269c6ab913505da22e490d852f260a36e23bfc86110ba1dfa49bc8311ffd244e4188e0c917318dc22e928890b3388440d8e22818b1994023844b1b8a007c31b840f1bbe03144188698818b18dc00f89a7226a1ae49448335092a14bc6ad803b05da04c407f88b9018a026469a920d19fd103e31b886110ba0bbc32b87d30f9a14bc40b840f103f44545d247e5919647c482a89ad06021a742a98817101d1dfe17787cc89c7218c1c9838910be19f40a082770e61057632c8dd302ba345492c80f51c4d05760778dd280bf138c6a3805f0206057238dc86110be202c406855306061c6a3bdcf470ef51dae42e885f18e231cc4468c6e8e373dac18046d990c6218484f4695892a18e601b8223231113763b584dc885f218c2de83950b6616ac70792e71bf5075e228804710be2694397905503ae10bc1208553118637cc2718fc51a6d18c6251840c8b4320944de44dd90c6217426e415f90c6217c0af44e190c62174399873519be13761128702830711740c1448b8916333c2278dfa8917110c22d8cd286df209c41e8df68647218c42f8322866f36b402a8e12864719f4398431d90c6218432c862e856718ec29a849b08110916431885f048a368c6f2866521ee3dfc6f9873302bd091643185bd10c20e542d985ab048a4b9c317865d0cfa0acc7058e0f105212e2159c63721ee1a644148e5284e7390c87b8e06848b194c32b82450cca36cc6dc87491b2d091618e911f1c8d076633186651b5106ee0dd8d3f1a62237c6a741bb8e5e3f1c6db84e31b5106e631b86351c19038636f85090b25013e28687610176076402782b31ccd013e0ec850d01761d7428787330916038402781b91cae05040dd41b99cd218cc0dc81bb889a398a0dcd1491cba091441b881e809f076428680bb0eba038473486330916143c399804f1cc605048a48e57009a3972027c1d90a1a02ec3ae80e11cd218cc24587330cc606e472b804d009e39740dd88370d26269482a842f1ee249142a98e5b1cd60cdc0ab41bb81c2076438d41b983b2143405d875d01c239a431987330376095472e82730371095602a8b8483770764070824103731c6c06e40e18a1a02ec0ec848b0eba143c39990630372038402b8323037609547958f151e4a198c31b869706de269212ac633017606ec02b832304aa199434b89a7134a44d41b78f2118563baa1b7c0571f32002c03a425589de3c441b7866304a906ee02b832309c103860dc850f20c6143405d81d90916) (ReplayFast.packedGroup 6 0x18ba0dcc12d0222014c215848b10c6218489381b90cae27a429b830b174106e60968111224e014c215848b03721a2423d8537174106e60968111224e014c6bb842b0916414c26f853b174211ec202886310c221740e686531a2a18bc3508700825b16ac2dc81b90d16151c09647918cc61d1c7bf464189e22f3a26fce47039a3482203c85d09460fde4338bb4825b06e401d80531aee10ac245812d080e335c26f8d1107ee11fc5cf84a31c56042c0778dce87ef1a2c718803b0916218c430885d0c9a423c1fb8e2b094618c434c43f782160fda318cbb5175e18bc3cb86a31765137e34580531c6219046bb848b10c60e4c430838910ba073471584df1b9e18c432688670c5e19e43398dad04f238bc1238b7c8d332174969463188562174713847f0cc61d245d08bab173e1a5c3c986cd21bd137e0298d770856122c42e82150446193423f8ab0880f04b420381b882b7088c0ad440780761e840298d77080e38ac3458e310856122c42e8deb0a6a20d45d08bbf175e2ef423d86cf0d562eea205c0250c61101e01d8653021613841fbc3810b660e242d5885d10be0ffc30b871a825b06e40298d7710c621741fb849b093a04b43268405039a1c043ad84d51a3d1016326886310c218bc33983fb89aa390a096c49d09361a2c24583fb025a2e84202840700fa102c6818d211a2a20cc69682e088171a2c0e68df11c72391c4ed8cde825b00ec029842b08fe102c919812c8817127401d807300ae05e426b8cee87f71a2c029842b0916217427082ed0ca6391c45c881908fd0fde0298d7710ba2ed442f8bb709162e7c215886310c211ec326862f0d46222c5d941b980a635dc215848b1ace0fdc5cf912703722ebc23e85351f3635c21fbc49b093a0d3e6b681cd19e506e66ae80530856122c1c0885d071e449c0dc86570c9a32646b8847b117106e6215886310c216cc2dc81b90ae635cc2ad882b17462f1c185d3310c5d06e66b3886310c213546b7809b8cf618ba029c48b07f6198c0dc868b13d2205c02984df1ffe01fc4d28cb920aa00c43318b8e80a706e432b886110ba1a2c89387d305de0fec331848b10c635846f2834f1afe014c2ae8f71013625a46d2862f23b61a0c7a0830b1c1d0d3e0dc86570d16122c2058d61233e10ac2408ccf009249ec4659055044e24f470741b987f6198c205842b091621842d5885d10be16e42a381b907ee244c7068699134a26ac82a89831ee235fc3c885391ac2467c2408ccf117224f496682c105da383c2a98de5044e0d3c3118d928f2316e42d5854709161e445d043f78b7216ac2a383fb0cc6102c215848b09be0fdc5678ba1090200c440c8b81134220c44d2807f20aa2e3e7b890611aa52e0633191551ae12b3e29a853719ce20646b843f787f6137c331848b159e14d46fa8ce7107a467c7ff8d8907ee2692567c3fb0b7216ac2a3840b0856122c5d08481233e10ac2d985b90aea2ee42ae8d7d107a21445de43fb881610ac24585b30b5616e470183fb0a8e38f429a8ba10902467c2ba8d850aba2ee21fdc40b1c0610ac245868b13d2449c6b485371742120401883fa93d3195c60c49cb85de449c3e946198a6a219c63543fb902e380c6b4853720c236142ae81970c320fea002c55b000a02024b5cbdd17b6223c4468bcf0a1e2f5238dcbd10e35259e5db8bb311162ed2113c72f10c6218442f8bad0c5e1a0c33d8da51c161c5411348d195ae2b544478ace901b218442f8683064e203245ccbab17421e745c0481980621e861769233026112e631b877d10361a4c4d39135139222e420487a10972337a3c8d19f09011c6e38d8b9c87e30ffc1f88b928e772eb42878bd28e372e54388c88f1735188619d9050861336bc3eb8389071e37b419d8309171d138601d90fe88c7208440c8e3c8817138431084630e2216cc21585b90fae15cc245855b127a259c4b4913522f21c6c205881d182a19b46f2908f1ac1102e23186210b6610ac27085b90fae15cc388864d1832156c38d893d12ce44d42458e0d1bea102c84785371ae11c6e4158bc68817007c30f840b1396125472e462189c2193443188611cbe1884231864d09161c6c39d87911bc600840e680ef1a451e46431886118711c6e21588610b66217c2dc8e0f0cea27a438d8da48e771934310886310c230e436484e10b7216ac3268c190a8e118c6f18e550a6a395c339863b0e76305a31dc6a117751886231864d0b5621742dc84dd0eda234482c86af0cba19d460b8c190a8e272c35d8c1b0c7618847078e550a6a30546408c830f22256231dc63d0c763832310c6bb0b6610ac2dc86750ae6197442f855b127a322c646896b0fb218824e5c5b90b56151c2d9842b0ae6391c70389cb0041306e326846309ba1db482c86af0cea1cdc60b4c1990c2217434591270f95305e2458e0b1c86394c00f863d127a259c89a921b1856257e728868b1add234627087118c9a218c4308e5e8a3335b43458e4689c3138428c876d1b2e144a28cc64d135e122c1c9838910be14644688279175a2e9c3888b748a331934245886310c2217442f882289c319344d7848b10c6218442e885f09c21464411cbad175618bc445869f175114666ed848b07260e24468827916ea0a3c5d344e18c9a26bc231804909161db46cb86b51046146440b8e530c1a3f22231c95f09c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26944d589ad226a260c8f881bb19a6187c29782730a5e122c17b8e21066a358c176916c84e700dc2458de717e636041398e21066a31ba139c86110ba195c3e591df102e4a320ddc0051bf6005c319848b037609cc4ab868b1ac509ce6fd8e21066a439c6b141bb80ae016c0dd41c3800a37ec24585ab0b723e6c71083351ac6151c40c4017800a005c70d81cd1a1613746e581c319a600c40728231934634fa0e1c1cd1a1613740778dca802f345c00b8e39039a137468a8dd301de04f60128cda802f218c43085ab10ba217c2dc80170cfa18bc39386530cae381c723807f0a1e02f62a3853511a101fe8a484e2802f005c26e8e071c86197c0128cdf003e381c24580bd1c8e1a2c4f48d6d102e01fa05ed21b222a24da012c46f1899005e0e1813d004a375c05e9115002d00960128e43039a47ac68f80ef19c5009624590f7134e26b489a91f1002e08c400f802519be10cc68d4231802e122c11881c90cae486c7234231891600c401b8cdf0202346a00bc48b21c2101400b88728387001424583930712381c7058dc50ca61c0c2178da504f21a3412389c716ea011c2378cce827b122c43185bd072a16cc2d581c3017a09cc87b81cd0ca6347c38192e7004a36dc1228e53081e04f472840bd8916376c32f80bc8387345c24588630b7a0e542d985ab10be070c6ed8dd7039a194c67f870325ce00946d08de3104221e45ee8847081e213a0e1c9a7226a122c0e18e43039a347c01289572436257a0e1c9a7226a18dc245865f0e82070c5d3846f0532194c0858231092a48a214cccdf12ae0cb428c41c38e82197c43183930b7a21841ca83810b6616ac0e1868125ce407432b823b1c8e10cc1968cde83871d044d4892903f60e4c1c4885d10be070c13c83f71b76091c5bf8b7d11220a620e1c39310c20e042d983890b72024c342913300d21c0c80e81c3087e08ec48281490aed0fde1c9838904f2345c245885f07ee04b443c8bad17ba11bc42789c519850fde42f921883ab00142458863072616f443083950b660e242d5885d10be35dc7098dff1a2e389c1fb84071c56194c3808053203a1c0c9738dcf0cba19f46d682791c6a38bc12390f716fe2dd44d284310e5e2de43f181d4880f0fdc0fd8dff000a384c68b8e270c6e122c43185bd072a16cc2d586c9080e38c441884091c5e1aec39a865f0492269c4d2887f226a1b6c2058d1104461dcc874877d0f2a38d45c381c125cd10260028e131a2e389c2038e3110620fdc6ff86370916218c42f867d08121ccc3a487291b9e088c1318d111b5a207c205440987ee218443180051c2619f431781c11a2e389c2038e31106237fc245869d134e26b489a91f1066a359c20486650cc236b471a8069116e360c5f990e719ad10267188dff226a389c31b85ab10ba16e42a3853508122efc5c186cd257d101e0028e131a2e389c6ff88630b7a21841ca85b30b56217432b868b25ce18bc6b3865d139638d46f5882900fd0fde6ff80051c26345c71386371aee122c42e83f71a22101471584a3081644d44d384071c62195c3818bb516d236b43688ca8880f101c6ff440590c6217498a43f7806e072432b8e31039a38ac42e886714890c2e431885d0eb61c02170c86307260e2442f87270e5a19fc13b4227902e118c412877f1bd904b640b8daf105a20e46dc877f1b45042e431885d25a9014e431885d0ca60894384400580a635dc0028dff025a35840858d0709ae483469d410b800a04b46b0868b1c1a00ec0298dff1aee21741138dc50216381c24f83f6844f001402980f31bfd04b602980051bfe35dc431885d025a381c0e686530e12341c11281b981e63712096c11100a600146ff8d770916218c430885d10be1b240968e030cc618cc3a38697134a0b845d58b9f174e1b5c24f8b671a0e088c3b9830b044e423470781b91b490c2e24585ab10ba16e432b81c10a9e22e470642e1825a014c215847a83734154397893f06021f843f190e917be1b345db412d800a014c3268dff10c62184317867309aa382a014c6730c5d00160298d770916218c430885d10be04b401481b90c7a0b84326800509362e7c5da8bb7081a18bc4ac865d0d4619cc33a86a117662ec439c86cb1ca61f64874400585c219340dc812d0222014c6bb848b0616449c430885d0f961f4c40b883f108a0b0471a8deb0a6e0012185c11110c621842d5885d0b72153c71886990a7618c45df86cf0c7618ba170c1b9025a00a408880531aee122c2d5885d0b720b8432b854f0616198c2028e310a762efc5d786cf1fad101657091150f210c2e7138e3d093614ec5d742e1837218f4096802900a635dc245886310c2217442f840505c2389c24d8bb5176e10345d886cb0c5e256439c865d0e5e38ec874908d0cf636bc71f87df127d0b8620281b900a635dc170849b0e8e2ec2170c663037218f4096802900a635dc245886310c2217442f8797042a0c2c68887350946102c7178bb5176e256489a86cb0c5e269c874867b05c21f6471a4797880a06e4029842b0916373c3a4847b174d1e4e1ff871a880b1ccc0dc86c9025a00a40298d770856122c3bc82150616389c24d847b173d0c2e31e86630d2e269c89a8ae1081634420dcc12d00a635dc245886310ba06e471586530e021ccc1858e270cc6422a185c86310c2217442f88230d42) (ReplayFast.packedGroup 6 0x19cc33a8e1f1c461aec3be90e880ff00141c4838f1bce01fc72d86750cf21a8c7118da9067620ac29f407f8c9a122c43188610c5e379c1c4838f0cea19e471186211b51011602280251a2e380c0ea8017003e18f468b848b00fe36bc0238ca504b6233471e91350cae1a2c2058c2b042a3bba03fcd170916024c38182610cae351c71e804304b5011668b802500fe38ec701801f03aa005c31e848b07260e246e982cd1a2a00dc05e80930d0a44cc034870304fa241421f83030cae453407f8553029238f40c38d85008a05141198c14817b374c71d8daf0cd6091c4ee407f804a345c70181d5002e218c43085ab10ba16e433e862f0cae38f42a3853510ce2efa012c1d5002e0014245886307020e2442e885f0c66031405e8dfb1c16057c012867d03061ccc667807f0e62143c120871b021e0ffc0e38da4817b03140ea8101002e1d14002848b0b5616e40e180bd1c3e379c41e869d134e44d44ab8d630d1638842a3853517762e841c0838910ba217c3b2817e817b218c430885f004a338c33e862f00fe1c9c32b80bc8387218c42f827303860094671867d00fe1c9c05ec50f19ce16ac42e885f0b7202f20e1c273002e18cc002848b19a638840e19135134e20c4349866103b2163c7114101818a1a240ea8017000a122c036810103a6088c1398e210b5621742dc84810a8e1862111c0051c3e01b4344848b07020e246f38481174e1d941f88dca83a71d1400b4101818a075400b8633020209cc0e98e510e8a088c6db86650659088e89983271ca6198419641d390c6217c33e87310e4e060c1208733038e122c08789c51b41043e0238b84820303140ea80170202060c3a2848b10c6218408786570d1618bc6b7865d2115060e431885f0cfa344a087cdf31ca2305441e8f4a820303140ea80170916218c43081010cba18bc32b81830e92074c89a81bb021e1a720e9c48b134e1a740ddc831107a37d20c1c01f174a2fb2080c689002e18cc2458101226a269c34b92230e922e9434089b88203005c319848b02021d2434b810f935a47c4087417f8a1e1e4a087c48b002e18cc205801f182a255c5f98ca501d2060c14c8041117e3622080c86310c2376c33e8c150c5e195c6ef40c583aa005c319848b0e6a197c080810f02fe03146e28cc7003e074c34b9135135a47c41968957194a0a646ef40c583aa0404062817f021e197c00b87350376074c89a8223002e18cc002848b049a1a5c4d289ad0e5e47c41768e0d0cae1c0c21792971b490bb6319848b0816122c00f86b9092a255c652818300860a6469086391aa10a6632b868b07ed09366f28df512ae1a2c6ae422383aa005c08080c50e6a197c08781bb03a644d41118c151bc9088e3c7868910ba20cc433885117b5074e32f87350c66122c82b41bb802e18cc2458ccb20ae333c00b86330d92122c89a89c9081632c411182151646195c1608ce7107a14d490b861a818b05fc087865f002e1cd4319848b0376269c4d291350e5e031413981c703a6333c673840b066a32c41268cb883a709cc89a80170c66122c0e9870b1b4a36e4205833519f6355c126c2231715074e00b870d226a0a6413986330916093417681d308950bb66d28d310816018c93e8cfa853318cc245839307120904140844b1b4a102c00f8cfb0d2a1ae2126c6331b720934120844a84e7218442e86570d16272a126ce0d1aa2102c031927d1a41074e42e885f10ce1c545ef40c58916331c0e380c51b4106ee00b863309161a4c40b877f002e122c0dd882d1caa32a44068db88377205c3bf868908c505fe087865f002e1cd43198005091637ec6e58cd302fe06ec89a89a719521a4c6d48817101a1dfc42c41bb8916102c685822305ee2c8c71082ed066a358a0bfc01f0cbe1cd4319848b07020e3c7bf89a7226a102c35c8d0b092a088c05d81d31645043e00b8633000a122c0128dfb1b96043c6f3883d0492269c89a89c90816255c6858d6304461a2c5918e21058214d487a410f802e00142458f9b0386388489a8831134e092203bc0310e1a122c1c985b30712165474580771b5234fc1408059049a067c0648b30820307540dd802503aa06ec141865f002e1cd4386863309160e4c1c4810f199e1a5c4d289ab135a1cbc0bf917923e209cc6d280930d0a44cc0348703060610fc32b85531c1a244c3368d610202483c01d8d071afe040c4824273848e112a0e3c5b30b721a14899806923fe0c9c962410f83aa06ec00b87350c661b2424582cd04e6043c65882f719ce071c89a89a721ed071e32f848b0a6a486c25c800119d6274c92e8cc2821f122c31982cd0506197c39a86c9071e16e400f90f7134e44d435c8495038e00dc17b80e9065a35440318087241a22fc08741c789160e4c1c0823b038e348419a8cf305da0712139c27309161a2487b89a7226a075432f80170e6a1c342d585b90c3e3f5c65c868b0a8e0a0c3648771177509ce24590f7134e44d413989570a6a32e43458ce684e7122c87b89a52362269c89a81d50376197c00b87350d7618cc002885310be007c35c8497094203a41398bd909b643a439d8241048e17c4273851f0126329c3a8427390ba075400b873505061a243648381071209cc14c8bd687ef1c0c6ab429991220ffc5cb427385064ab20ddc0170e1a18cc002848b1bf60b3468590f7134e)) (q (ReplayFast.packedGroup 6 0x32c2002c4ef00020c7432c86c9002e001402d802519b61d1c022802919a50116663839307121c0c33e8cc30ee6338c13c89b48053000459286c907260e04002823b0916196418e801700b6009466d87470c660114043842b0052330c02382550cf60904675899b04ca32f2014c017004a000432c886310c242340144045998e336c4318861196a01346618685211a014c6694025804a1b24002805b09de451c0424025804a451c0294025804a0112036c00100da11ac01f84d9046101b6626807680b7000400b831d1a2e19cc023847700f9014e26b84d51a9d001600b84ef00020c74347800508ee345c339804799a600a626a8ce2800b13bc2d985ab0c2e00047de84ef1316164c02380050f822142002c00109de262c014874b000900a6000802909de1a3c01f848311ce13bc00086c9063a014c33d876e80a70004277898b0b26011c01483f51f7a122c2d985ab1f3a185c02d8053093e342c67d8d2313a2340a02dc36f044e38fa029c4fb18e900a600084ef1316164c1fa868f002e3ef432c88630b7a0e542d985ab25ce11ac0238cb119b63e7424f836f1765005e36484ef00020c7432c848b10c616f41ca85b30b5601b400b873300521a3c1fa898b0d42164c24180470e064b9c0788d1519f6348c4f08d028053000418e848b005219cc33c86a107260e2413c885f16ea2eb407a87151bb500a62778778802f01b42778001063a00a400b815d00b603142418052818b19cc33a80c501ea13546e540c58b6616e42b98e1f1ca602f62ad8bc480b71d3c39c8dd30ce6376a00bc06d09de00047de82c1063a1a3c4c58593008e016c39c80bd090619f400b40bd8ce619d433c8e531be616846db405b800213bc4c58593008e1a3c014831d0cb216cc2d5805b0d46185c002405b80da218c2de83950b6616ac241870325ce0c2471f402989de16cc2d586170051014e2458ba6808f000432c803f0b5616e467b403189c2152a014c74709f62f3200bc7470e7238ea002c85d10be001464e8ca1112a324a002cae311424352000c01709de000403680291a2e00142429148800b00140148d170002005c245803100a61d1c319805b1b8a3694023810f13a609041918e0a80b7005c002848b000200a468b803100a61d1c57d9135134e32a46d089c50489014e07a8dd2806300c40148d170002005c2778d7701d603c46a386391a2900c60028001002e13bc6bb848b10c6217c3a3863300a63694654810f134a09043978031093e341c10a86390c4634ec38587311c15014e2458001000a005c3a38afb226a269c65480291a2e04b434e40058002005c2778d7700620014703849d1a3603d46eb863901d6352a002c0310052345c000801709de35dc2458861039a194c029810b080a4074381867d000a127468a8d1f19fe33ec31b8b4a800b00a43298703002e13bc6bb80531a2e0004002848b1c0603fc2178dc51b4a1a3402389c68063000403680291a2e005c2778485002e13bc6bb848b173d00a6000806d002e13bc6bb8005091637ec014847f0062386c0e68d0b093a2e7a018c0051bf600a400b84ef000201b423f8d770916126c5cf4029800200146fd801f002e122c32680311c3618f424d840d12ba26cc02d81fb017a00a470f40bd8e721b7202dc0051bf6005c0188e1b0936000400f848b0c7a10344ac872f0c9a218c43087eb0c5e19d433c80bd1c4636a4710929705de379a000c017000a00043268d1719a600a4022ce1f228e0312014c86310c200a2018c0051a2e37ec326801709de35dc245886310c2217c0e6810b0616342c70f849d0c5e19d435088d31c450006002800119a6385c01881011a1601cc00280451c36016c0ec813c82030514080413d802e1d1c0028c871bf5040600b80051bf6385c0188dcb23ba36a46338230818b136469f40858ef20b82022c0051bf6005c2778d7709160734029810b1a16372c3998f05226a269c0728d3f008a076c87b8e1e808b07646434001802e13bc6bb8045010a000466f8ccf039a042c09e8cb10e66197c643400180ba000407f813d018a04020a2c01709de35dc0ad40c5800203fc09e886110c6390c33e862f0cae391c29a80c5002e13bc6bb929c827b005c2778d7710c621840e68653021618bc399865d0cfa321c68f40ff90c621847038e0b0ca6037e33e862e8003005c2778d770002381c0e680530372341a000c65f002e1cfc245863701fe1a4c4d391351e0a255c00084df0d160d3a000c48b0cbe005c39f863701fe1a4c4d391351e0a01742778d772436000408081cd0ca6014c3818cff01be33ea080ca591a3503fe00b84ef1aee218440b89e91062209c7238e5502161014340901c818b16ac2dc91270d16151a042c045002e13bc6bb8e39039a014c03fcd1501e6374a022c025008a1b2400b84ef1aee122c431886119b6338c66787470cfa126c317865719ce20c403f8fdf134e44d4159407f99b6199466180691f0a1de45d84045802e1ce40128cdb199e197c0228cc700fe321c658407f802e13bc6bb863909b232d2022c017004a333c24d87390e1a1b242778d7705061dcc5d840258062021200bc00503aa009400b8045027a385a022c64d1a2e334c23c89af00ee387a00bc02503aa005c002848b10c621840228dfb1c2e18f4326807f211e09cc6b18e21066a256431780bd8cba) (q (ReplayFast.packedGroup 6 0x40636b899681ff0f9c7f840f197ea06a2075c29b224903863008572818b177481a40bd8c0215d2043d0832046081c78c408587ba41b2040c5dd00ff180430b4077889e119422d90a280db110c2268eae80bf0ebc8a9405b88b23ada02ac6130b81014e22e902680970a748dc40498366011e1d78444808b032420d40318c062b92012c67b0ebe4a1a00cc31f11c9005e35e86c104f9001631186290e09000e2ee92ae800316e42d9886110c6122c0008b250cb23ef418e82c1000a005c00c80251bd6000c29786df0b26262c6e780311c4e0114342908d0d06384c7178dd51c6a15cc3a080bc808b218c2de83950b6616ac6d680450af64b9c66b89bd1c6901166d68e13066e27444e38e350cf638ba018c017000a00040128deb063a122c68b86750cf2384c71a89d11b59000e00b8005004a37ac000831d0916000c7138d170cea19e40184003802e00140128deb00020c7424580031c5e19f433f867b0063384c19b80811c69000e0028017004a37ac00c8001063a19747de82c10cb2122c38680031b9e012c4d589832515000e002801700621a2c6b3801900023ef41608b2503f6122c1fa835f1a2238ac31987350492269c43f91b30dba02840014031802e00140128deb00020c7432e848b1c62447c00280170916000418e8fbd058200647188635006238bc1c08025071e0bec344865d134e26944e490550f4e1df471a86810d06384c6d68337032e08fc46f83011b060c0c6e78553039e120c34740258032001400b80011f7a0b0418e8659164a122c2d585b905de1384718854b1ace164c29c898b1b9e00947138635006238bc3a08f8310ba217c5de835b190a320c4488c44806319f433f867b1c260cdc0298e34804b001400b80011f7a0bbc718865909c2359c29c85ab0b72152c36f8019063a217c33986a10d4607a47174019800a005c000831d1f7a00946f582ef1c6220c440e8018804b20ac41e80199c6a19d4713401780023ef432c886110ba005c34582ef0032205c3e58025133a0bcc0188d3700890096000801700323ef4177847300610066000801908ce006401280011f7a005c177868b063a21841c085b310ba217c1c785b9008e164c6e6850b009a012402a805b178a22345e4405b8afe28fa02acbcb0afe2f4a026c7f90ae501265e08bbb111a2efa023c85d10be1f045e78bdd0053223c5ed4019804a005c0008fbd0916217442f86df0f820062012c0011f7a005c177868b091603843e08047133a00a424580011f7a005c34582ef01c21f04023899d0a1e042c233847308ea0c7441d885f1aba37c46f68ccb1bce0dbc33d86831be6368c39a802509a1011e284850d008a1dac018c83b106e37b200ccc6d18e6223c638401780022c9400b865909c216ac2dc854b01c2164c6c784bd09760e4c1c0817b0475005e000831d0cba3ef41608659164a122c1c98381002e1b7c2c9847508e6119c25e84bb0a1608ec0188e3d1bda336c68a88350032011c6d78ca513ba233c120898309320aaa023ce1710c621842d9885f0b7242343418e3b109a15cc2a28e3e8063000400b86df08e606ec428802990ba217c4b5401780020c7432e8fbd0582122c297801708ea11cc2338029199637b46fa8de7106218d402480531bee19ec3418df31b4626844e389a51b8241540eb8f711af900a6000801708ce11cc2978029006206ec4288a428063000418e867b07023ef41c782fb0cba122c71e8e171c7620d40cb8a431b0a1fec3fc805e8053000400b846708e63ef442e885f1f3a00a42d985b90ae638f470b8e3f106a156c56d402986de25aa00bc48b146d00162458001009a005c18e868109de19ec0238689000a2c94018805506be104c7c1802880ab000418e80170cf61a040238689000a13bc018835f0eee042a018c3fb1c35005e023801706de01340008fbd0d123e74277848b0b6616ac5d484131766185c3204017809a005c00086590b5616e47cd8030809b011c344801709de0004592831d0cb2218c43085b30b7215ec36f8593131601348468683152a37542b98bc500aa135403640559c3e156c729404d89de00042c9898b0cb2005c36f857b008e1a2418e8b2507260e240268a9504f21a1c6ea87d710ba217c5ec8b7b00aa1c543fc913d17aa20c4728405590a6217442f8bbb17b22f5c5bd8bc50b9e17ec38a83d70a3a387c656887b09a62512026c5b30002196400b857b0b720c7433d857309de164c4c580470d120014592848b0712217c1c7804d00b6015434584e103760cec42680770eaa2f545e38b9117ba1bdc3f18020809b000432c80170af60c7433d84ef0b26262c0238689000a19747de82c1164a122c430885d00fe013202dc5b30002196400b857b0b7215cc27785931316011c3448005164a218442e853900b601fe7cd913680ef372c6e08da113a2378a02acd631ab635b402a8d7280b738847238ddf1caa015637b87550179013602a8e471bbe1bdc02640558c6a20c402d8755009a1a4c37b89a51c3636cc010905500aa491202dcdcb1b42378c02a80538efa49148ae87a6809b1d545dd4047802e0014000804708ee38e40e6835f00fd011e03e8016808b364435a4017800a000400b83f506be337c0788d1a80532a545d34025919615943f24017802e001407a8dd7039a03c467f4017800a337c66381cd01e6) (ReplayFast.packedGroup 6 0x188c00484248f43176430b85af0f722db45c6890f0a951e5e2118421001247123cac0cb13311e4e2ef81650c022f8c838864f0dc2112c166871d24c2497c3c1808b092640ec0bf479188424b1c32a886c8eff0fac204468d8bba185a26ec68d0c2d096e2ed84dc80870a5404f85d50da6307c4ec8f3b11de23644b980fd094e010c12d47738196032459a476b82f24bbc09842bb98a20aec45488af113a328a15dcc510576317444a8c608ecb22bc57642bb911e228462f41e183de0dec15d823703c21a1a3aac1ef053a1ea2223c6e70c5d063e355850b090903de244818f11ee23ec4b888d92262129407b844709cd1d461a5834914f51d3e543834715551d2e0648b588e9317743a3913910da0de41dd8655102608823a3c4bb258d1d0637b80ea8e7f07b414391c68e7717544ec462187c20ed42f386208e730d6c978812e8e5f157c2ad90048e533ef43e086de8e3700ec9424405a00a156c80343fb94fa27f40898ab285a310141fd41bd85a206f2385c77d103a466a0decfc103791c1632786bf0c5d014602892648e074aac43846dd8912197236dcd3303611b4691781308d9b180421f46cb8ed241c22dec39b0b791b060528de1183d1aee3008ae489b7176426d46b9876e40fa20fc543083e4a7a0d7c5e5035d1a76899931e8d331ddc35e87788d2f06fc6ce433186620cac1cb46958b6216bc7f68e2d240914962f187b916da1bb43708871108e0dec34f85250c5d1a4e03c92548d1f174c24485a28d1b18140d44687853a4412324c5e30c9119b61e0931a8c931924323886c84b7116c12d466b801a00240ac4667833606aa32fc6730c9a26ea268c89d0e21132e0668fbd09950cd626887b9066917a61ab865e8b6713ec2d9451f8bc2147a10ec00104390c9e2f4832688ab059c7e1406d889e01b2029c45500a517b614485ec8ccb00048fe46638002460203fc5d900fd19863ad930688a3182422844b7876243ca14cc3db05310e062ec8d9482bb0d5c0ae408b896e022a122c381048905de1d48176860b0f3c182424f879e093a260c95309810c6e1f1831a830305940c0413f82d204fa32fc3e319910dd61cd894e86d30da41ba421f82ca087a16dc00105b519762fb8de88c830eac65f463d86ae3a4a173c00105cd18ee1df8f688c73181c22588848c6f22ac44a8bd88c6b2f5444c8bdc8c67181c318c3b507c218862318c9486a30f041a886ff0166363c3458cc48127024c19f461f83de4b822c9c2870b25186e42e92d88c330fac1cb45bd87964b6c66a45b3850e032c98c45978bea165a2d5c3a50d3516562828e330235164e22280c71bdd05ce1cf85d502e5163e88486168af74b446684565850a0fca2a7c8e9183d15162f392b28a7f0a14475453b813e05ba0bfc5eb02fd064638a80d1032114de39887748a3f142c6954519819238a218ac7e30629145e0c381a889c7143c6b241898516062226fc5d90c2d13660b185fd09b11376284861689b7143c30b44d9891248da26bcbe3000606a226ac60722bd134e30191f489a31fcc3f6926116d9132637084c922de16942d8913906fa1b1a264c379070a44e425cc5a90d8d09c667c82708947200c20644a1868e4bca24fc4f31da112767379327264a39d40778ee08937028c0508b0084fb09f491e8276893311d462a4497a26609ca245c06d1d5511de6d8827c88eb003c00480b6821f043c34d44718bee13dc21684ec88df07dc99744679a4e13ec722446386be221222ed17b06c5114629581470aed112e40187ff0c5d11162fa8fe88867027c8cc9250885f180c338440f8a961f3c2a3440d8c0e2202189c5eb20e22f8c1c9831288171774300861716da1ee499c8d951e7a00f433344098c061774442835f22dd08be97e88e0843b08741178396880b1014203c88d11362e6a202cbdf114e2e721fdcb9717b20fde4488bd687eb41842b043f190e216942df888487270efc10d8ce122720dbe374862e86bf19ec7ea9138869f1fdc579433980c610e206fc6bd01bd0cde3558846866b2be45b6837b06f23d3488c832d8e3a4982193c417015e132209ac60102690c8e408903f10150c7e01c8d3d0852195443a408b8d7e022c24941d3875e074a18ec43b0c52124a185c6070fea2202184c033084505ae431885d0c8e1c02030d2e3129900d61f181ef056a259415b816b072200d400a806125450c0e43e880a860300fc59291b908e1007635a8675003a1ac217bca43069a28c2179ca3b231e28fa177c00d23cd0bb61768c41115e31ea176c895113a30f2170cd1919f90b36301888085670f9c8b7429986aa350a139c3dd05361ada132c6ab109d09560b1885707b246ea126c3e1223109161c9824484934bdc693417b875e05ea123d1e1110909160008236847f0ea44f5423380020e4c1c0829b046d08c66f7818e844f1b4c4cb4085853602120eac3af03a9088e2288eac842b25c463141e987de47e20edc3ed2401076647a8cd483af032c27541d586b60ffa02fc35500bd074e70483fe839f1bcc83841cd8eda145a0e3c3bf0dea21ba0e1c3bf1d0106ee14281ed037303444a441978dea452a0c1c3e1240105fe1e0818482f70d547b3415f8bce314a0aec2b507ce460a0adc2b106921f7418a4145856a0d541ed8338827b1aac3bc412d8eca02fa087c4eb12f223a2085c7d70af1)))) (q (q (ReplayFast.packedGroup 6 0x124c045857d001e45a40c24b5b86922e0c88e474b91322aba1a4c4fb0c1a22bc458889d11522e146408c77193e327424485c5069206cc64e90eb193e181c5ad90710e962d64374844b0c7d0d262ac8c35077e181c2448c81185a16ac1a48b190236028425088ef0f1e25cc47c886e8693217c0b28d330bd62f8c3a58b590b82494c1a4863e970b22744588aeb170718345c0c1db03612dfe244863e96fb2df445588a518b92df662b88a118b12dee5bd888f113231625bdcc5b114a31825bccb79112a226462b4b7998b622ac62f4b5b96b6076c7258ca096d335042224b5b993a34cc64f404b9966012a5a5cc570b163112597c0c901962cba331c47b0066120a0dfc60723e9012e14e81ef076e012c11b8dd10ee211d40df8662920f1ddc3ba869f2039054630386e90df6241c22588bc829305440a489da966b1efc352885096031a0433a848293bb1f244ee44d58fea211c35584d4900f17c424484f109cd0d261a48fbe8fa3201c19f44d58a46181c3fa84d5081a43e42b945ab877e169c29488710fa244e201bc03722d5132e5658a8b0b562832058c0b109952bee8c2861893b7276c055801495c707cc11d461990be07bc30c4ae18ffe217c57082bf1c0a112a570c6230c4e189415f900894f33ccc76280e31f691cd675f8ec30e6a3b023f5c3ed0c0e064c0478a790fd6124c7b690d11c090a9637482a50cd92b76145829714e129e636192ce8e9f29e43a740a78ac2029c190474f8e9e2a32567c11522dd29e63a78a99069a29e2372c3ed0dca1bc431c4ab18bd61fe41c949d393a6418254ac2bf0c56079a53ec5a7239d1d4621484808e9f1d443a74a05856a0d0a375c6fd0dd618ba4edc9db002927f6702832e93d701f403549e98c3e0372354c48f22a1088e42382f1109d014e91f805304464282197c6a30d5218ba0a3c5290aed029e1de8165028e05340ca819324da0cbc8a080a71ff927867de91df0a8d277620c84fe93b7450481649d9a292050435b49d3815a2506017817e8027004c295894093a3002c098817e86a3187c1a847d18df61f424e5caef0b162b5a4e4c05d206d271e0f7829d0469271680e8232937b28ac4478a28937726ec5af88ab16b526ee45288a116b126e68ac888f11322ba24dac2310b3222da4d9c019126e32cc13c49ad97c649dc422871f0eed26a64d48ada935733e433449a9912a2b7a4d3c011001204c24d2c5bf0e3a0932172c5eb05c9268e2ea8dc893430324118499f814624fa4cdc3bf15f1266606485fd008a1c3c97b498b821209da3aac3bf0dea1d540e344c98e4213248fa85a50cd21fcc3f6896924c23e924c1c5f109121e52331c66304f525de67085be92e302844b5d2d7023525a62df933292bf032c1d2810e85cb086c1f583c102ca2174725895f17c641c43d587b7000a33f46bc91d105ca0afc05cc0b902fd257e1e08be324b6238c3d5895e843733841c9821b12bf33f43f9933292bb1fb467e48298a4e20a23c3c787251d0dbe37d836e92b3443c15f4957819203da28cc0c90a31254e1d2817489c30a6c0f783b101d608d432984e11f7a15324a7c4752299252696d88e0919b032c27a88cc928b141445b48c7a226438a28cc90b118e1462124c70d019217f4124493f89ea0324465493d91aa235c17488db06d61a6a466c0a1119924de4308fb2836f0fac42f81ef1b1e02cc1de8165036e08f43138d0f0076072a0dbc165077a02cc6c78397036e08f248eccd10196247249accf9064105660ac84269253143c81a491387b2370a487c5d319da30344bb4905814222da0aad07302a92166150885891f31b2467648278762209a472c0c9021d173e2e7879d25b9237e023829f07621bdc0f7874125321de2469c2a122a523461f4819e8c83143c09e4477850e07b432042b787d2059c37b83b703de0a7465b804b1a1e09140588cb3056e11da467c5db0a1240d2466d0db1205232e6f7841a917f0a1c8d748bb8dee02cc70848b988f61a0469748b7818e03e446a88d711ea25c46188fe8831f104c0c7487f95ba22a4552461f853a187a43ec095077121d614583c903da32ec547482b853620aa191cd0f064521ce15081d490b31bdc7f248538bd6065a41ec6c90d8120e63f982cc848723dc47c88bb126a090a24fc5fd0e2603444708a05093d20de2f9883589e220ce24488e101a21c5473f4159801a14b2084c10902b120b61b3833e82b301940ac482b86b63c6a414c11f2409209e15092b68f1b1a043c648258c0e148c2f1885d10da44e43e1837906fe18e4939916e904719542104821876a0b5a40fc6a70ef12076376933c9033178c7f0886c8f1b10fc6ba80630ac10cb6629890907761eec2d385a50dda1b841f885bf07061e3419688808a4b2db429286ed0dc2204e3fc87ef0c5d1afe002928686931afc89c424b85620d24125480d8e3213223f5c5230c1615da3f2c60924da067a189c3c10616238c93b86bd06251f862258639081a0fac33e872a815f0f043f2899f0fc205fa054c0a9015e00523f2c03d208e3f9c33647e19a7a19b23efd07117c61b847f084a38e3a128a08ec52b028e047486e47dd8e3a0c2a318c5e30c611f663058620863f0f042f5831f02fe00f416e84290ca219b23e7c29b02f50d0618883408f97180490a440f8f5632ca205c40b0f72103a3d3c4370872) (q (ReplayFast.packedGroup 6 0x504339821725790506025808b029a03747ac827f04321cb430683b103421c048b58b210c120504372817b05c61d7411d917103e6072c311873085c71cb4443867b05c51b96306804b0762022c0a680dd04fe3d640d0916b0e02050410c872d1642182406d877105c61d7411d914100c615e2171c72d0ef2221c378867d0afa274c23f421983420f7c30481670762156444287ff1006202495c901d0e3245c40e087ea8283037428881410af219ec10c88870dca1de213fc14d009603741ef860902ce3d6406d808b07620a84396827f0ab222140f986bd1c0a2b840d0916b047a0b8c437849092bf09141d88d1d07fd05360a685590e5a012c306895f10a61eca0a6c08b029a27a65218895148d0536025808b029a0dc440483b107c2454c38c863906c643ac46049479656228459448c1948a2284521480987621cb442f83e107fe09fc1b181f320811fae1f086388f5319f44434771a21619ec90f46c395922284563469783e6371a31bc3db126d16364e58029912a00a227fca73114229d20a6c4ff00960a8404583b10c1a1cb428a885f0c0e0f84442827f004a189436191230c6e1dc40d583b102ce067c1cb814d0ae21a5c4a384830b191a5e8c58697047918de83884908c6b18dc31a47718f3606aa27fc04b05420e140f9827f8e5a045413f4497a27221bc2f192528923124445588a117ad12465ea88a517b50cbe0ef832e806f0a6c0f783b1006d0dc6011837108a31b246804219a50e086219fce1909fd0cbe404833e80eb27a40d540598a460cbc02c8074865f00cc017854884332b8c395405980b2017479e408b809618341978219011606aa152c19f0e3e05f2045c3b103de0a6c95b882b07ba059c15286090116124446084510aee2164975803781d600dc11b44918c120f74042869d033d114646084970ae9022e1d881ef10560f740b382a50c120a6c0c18491118215dc2ba87f91ad644340ce808b046e00340e54219865e012c1d8860d0432468c3f58ce10432012c1d8835b08a227f40cb86f5038e169c2d287a90f5621142b981f30c5e19f43b849fd8096060c3b24785953a2a2c9798ad68ecb291c3a8c899148111463f784508d472184375824489733fcc8f4875088a31fe44208784881b11ec206848284330864197903c881b00cc995421980960a840c183b107be103410c87650e5a12e435184510fde3f643c2c36f10dd114635183930b4e49fc0b3884b08a21eec3d5878513f90866025840d0c120a840c1807d0eca338439684b9003a1ac442586770f7615e42b9814f043112e6670884f1b321fe4409836f072607cc25c476580960a843b2421987be059c1d885a7054a08648a5449185360b142484b2f853607bc1d88f4501d52c360268d6a95633f6c11a49d38a4610a24afc2c5035516ee2dd82a4892f050424b4701832606aa00bc3dd03de0ec4075863f002e1c020b4c1692321015e02b91ec865f012c3f592f10e862f8c2f5831f20e22ac43d583930dd2257c19784310902274c2bc495f80961fac4acd2f12659221e3bb86990e611fae02581830f651ef653b888f14e91ece523888f14891d960c189b889230f741d884ab010a1d94887910d23aa42320b8c1f3002a12440b8476587ba07bc62a84ab00222562329c435065e4ca42bc464da1f6296231fc23b0ca608d2299c78324ad10361fe804a85db24dc37542a58b724b2c1cb41c3944a22945144171802a404c8c540a794e229dc509899914d5022e40991851c09012e31f804b0e86103431f804b0e860602025c63f0116029c152864d0dea071c0e190eb0f8e41c43d985ad03ae0bb4299804b02e114ce44a858b189105c65858c4718be30446ee848912f6499c46d853302e1193631f82a5081b2e6415dc8a115590a96053863f011622bc44e8181038e43ac3d98aef03af2034225862f0e3a10320c0c8a90ec9029e045864d0c7e022c30682bb0c0e47d42ac81d7054a1ef405380cb0fd606043868d7a8fd70e9c1d28b0c830317c40c088a1187e043c5864181987a043c58540a78c1a06c41de81650c1a18fc15d860710be02fc44385230bca2dac0c085c1030a1fac05348878c7e183415d85590116181c8fa81d726011ef660988a118210a9661388a11851075e45788a9186e31e46178c21078e0d1c1cd828b054a0fcc5af894b017e25e438685f103ad18fe045864d0c7d1dce38a895e8c7f1c5c31f91f88e231344557463f970618fc388816d22551bee23284591d5918fe045863f0c9b38dc8fc42a587960a9231fc89d11522e0c57844d59eca13521a4c489019218fa152c28b16d106be24480d10c7d022e0458743035e2e0c12ccb7d115e22c44548c9c835f2dec458889d11523282045c60d01160a940d78b7916fa178c31d81b0835f0a9404585230c1a266c5bd860703b648243fa9201061615cc1c18379070a0e1c33e8259069218bc0d7927486931ef442386470c9a0aac11b42a58116148c45788b1113a22a415290d5193e327442f86070bc6209431d86e90df62d6431c844b070e0fac2e08773110d0a96454889d1162022c4cd8b831941022e306834916b6022c0d98b7d21d62de430384fb02ca34cc83886e902a2112c5978b4b115630f45bf8b4681170d245ad8b7916fa18340d985ab077e1564303885f02ca34cc2f59071054a170437d87e10896) (ReplayFast.packedGroup 6 0x29fc4ff82b107461d420a7c05314a6058c5488a7f09e23562049c04b106a05044788a1d029e024a4acc05314a523c63b9883500964bd41ac87fd0c1a061c0d590710ed2213a41ac053028222540258bfb117e2d3c0d085b316251dce0a0888f15911d460b088f1248113c627888f688a346bc5a741418ea20504228877324ee1fe434f90710dda012c97881a1106a214c25cc431097215e241ac1410ee62564025477388a2012c0d0883488a3012c0a0898d1032014c81e860908a21cfc4f9445180a617cc0b08773183e23a447989e712f211423b9c773149520663dd909112120d6c40c92610ed226924dec833142126963fc8848931b223c029898d0b66297a4c6c73f15fd20d62f98877106a26f2278c3d710ae4c2a0a0c89502821cfc52e408f876a217430483df02ce148c3e385e3227221c42e086e10926023c04882c51ea111462f98857091213c42d1851b08a126162f586329283172c2e1930d0c662c5a46bc2b917d1214e3fe835904c920de52e858b14a9024e3fe835901264932412c6cf0da6297a40cc3b50f7624247ae81d506b60e0c8db4809957e162456b47ff957e100c56b46a18d421dda3f5ca7711c228aa39dca0115a208fc52a45ab8a4616aa347c2910e75085e42a868e82fb05f410b42e589920b923e2c6291349199e3098666860719ec181425984b2313a195c32b22ad1d567ae87548f2b014c51e475d85363c6a0c4c347031113061ce84c08e83091468e4433875210ca01ac3b700691c061e093088dcb22bc4588c76857320341dd816d24be169c43786ed24c2112c15c4697a316005226ac3c9079a30720d6c4d50615012e27d804a82db0eec92f88708097012c34b88a914ea1a5c44e804b14ee1a5c458804b02da183437281ad14e11b9634b88af009629ca34bca67009705b434b889d1152012c578804b115222bc36dc60714522b243728aec809722c4457889d0e0228ac44e88b115d62b2c47088f711f6236c46c804b1c6e1b6a025c89d0096283460f8a608e2322bc44e8aee8e031c04388920106f22be43fa86070e821f7419692770eba06bc560475d91c206bc47b89ff258229fa3a0c7f50c0e06bc56247118e02181c5638ae7101a23840d788f710061ffc22588db24c2209483882b715a628249278a868e03183451381ad14491a5e0b6869689ab1f7438c84d48d2f2a8450c869709a22ab455788a10c0e2aac372c7f5035d1a5e50c8aa10d2e20dc557469794323e045f190710c9e1a5c24f8aa88d2f181c406844b035d06b63ee9277035914fe1e48a0d159614fc5304215955e2254555416d82da085444e88af11521a5c61181db18411a5e0b688a9113a0854578816d079222a4457821503b602fc63c870d0be212240258c0703da0a143ca421582da1a5c44e8a7702da227434b8acb02da227434b91f9009641c43648a610db6028c10a88d68db7193453046a39492307c4fa46979a6647e2326c0a3050e440a228c3d70e2a21ec27287d720010ade1dd87c510dd05b622882b702da299c55081871a6644b4029845d8e7e293a228caad11422aac0ed8710856f27ec15b8a6685b727ec0ed8aab1156156419080bf15522a3440187ff0e32498440c8aa3049629ec1dd925f10dd0ade02985b3149d0a9644e88a903b62bc2119cc3b115630f210cc6db0365085e10b8c0f052a2f8210bc28f050e2fba0f0c34b14c9067684887bf0c5d05f614b828b05222f9a0a8c98d005b00b44a0414d804611441c840d3a37a06aa045c033085101d634b872a80a7012c306808b0282014c0a680d300ea1bdc119874101560f7414d81ef0762059c15b80d5072e078495c414d8116012c0a08053037e0544306814c82a3012c0a08053037e12dc045860903420544372803682a30f7425582a50109053638081aa81a712dc1ee829b076212ac042867f02fa1a8c8c681ef15ee06ac18d845d1b1d014e3ae804b028212dc1ee829b03de022c1d8860d0a2a19340a680d325fe06ac029815106c62cbc2ac838d229a44340319059090505460a081ef00960a6c1ee860d0a2a0ec425b864d01a606ac02983710116257c76d823502a206741c640538096050414d860d0a2a13ec1d883dd096e19340a680d313b2022c35a92ff03de085c1b18b2f0ab20e34886842500a62e7c5d38bad13322c9a10bc04b02820a6c1ee84b701160dc40f7895f043e05444dc40d380960ec40a0829b07ba19340a6860d0a2a0dc40f7808b034200dc10c80d30ab218dc0ce827303be0dbc248419d842e067424140d38432012c0a083b105360f7425b864d029a068401b80d30c1a14541b881ef01160d8c16d8235016e00e40a887eb04e635ac899867908fd1fae10b819d08fd05460a884908433012c0a083b105360f74326814d034200dc27d860d0a2a07bc04589d90d6a261402982188c9b07bc87d864c829b012c0a083dd096e0214255867f02fa463414d837101160ec40f7860d03560534248464d83de1934558414d90ba41c42f5814c8ee31c643f541418282022c3a188c08a93178420c85488ebb022c3a184908e632d6444c8b608e03214c01446e58dea00a2171c715021d0506025808b028244044f4402980522f744508bde84ff1e148964219957222ac55d41cb96ba22ac5b0414d8e060dba0a0c08b00960ec40a680dd1eb209fc0d0916b0432))) (q (ReplayFast.packedGroup 6 0x18bc31f8475129e3152038c07115e22ba456481a5133228a2038cae91592069c50585d500e2297c412829524820ea440c88e906e6069447a8d27145101c656481a7141614141f0807114ea026404ec1a514510266063828f014224f43f3407187623f2c386842f10be2b2425b829b03de06940a691b5145201c454d406f85a22a9c522806f15422aa42e986cf113e026450c81a313f6438c0508dc881331414555834f151a14948f7870d00e312246af85fd019239fa037c8a711462b9c0378a250346281c562811b11de25cc46c88f30142076c56c80bf00e22b748818a7080e3068c5038ac5014205842e991cb091217dc10b84a50a3614742008ad10bb2498c2a3406f869e2a5c1e38ac50ba62154301824915ba29c40638163078e2b148e58489022e17f40d7823111ee23ec49987f5013a02644a1913100de2b6432e852100e1178e06389b48b87068c5054249849247ba292c49f14cd126e3fa82cc880f068c50e43f7880e0fdc5544089a0e21bb471b85eb101a0f040b2885f07ce05b4292808885af1a94317427186420b5c40841bd8c8606f20b6c80d02da188c138407b86aa1fdc95b91d100f61b1424d42b7900233e493082b684e31c74138458b923e47022b2c39d079215922c4c6d707562062298c60d043113863db881c85af02fc38c896306420fb40b3885f0f021e240e3839703f24ad4270413f8762234a044c2710e3a04fc16b9261126e02244e881f883cb0ad41f387f706ae19a40f243a387761eec4848357056a46da0a0c3a3111e0502292c80d13561bb489c451587da262c2b045038e42474470a44f1811a07e4270cd390ac1126e08a872b0cfe0a62228c7890c310fc683885eb255e193c3e29276876f0edc3dd890919c21ba41f8403590ba259401a85ad1eed0e569408f60854b05a4098427383be09ca0f2c84f067a0cec34f81e4846718f41ca85c282030e741cd8be880971b9411940139472140c025845107d2004c25c810105b6076c69982a485b70b6c458874a85b72bac44e8aa8854b13c416d827f915e22c457341018026012c228860900a60fa425c81a104fe060c15292f1030e040444c86d3132e44a2080c60d0a2a02ec2e38aeb15ea1d9c56885f10912215c68688e9020223ba152ca5b1132298213fc635106a18c413f88ab0da6265c504427f95ce162c56841fd961222bc58c408f97de22bc6004013809606fc5238013113a114402581bf011e08542928aa30c1a06cc8388be30bd60f0493b831f0dc21eac38f869f0ff2162454f84310ca6475c240408f805213441528aae8027014c02581bf08a20fa40c383ef053e06840478013076a0ffc1a281fd14c2283424d8997183e1b24477933d12e61e3c4c987ff1396214c023827e83fb171c42b85f3145a028c4f88161183e23a447789730912264c4b08531147504064b089730a62264a047c29f0342014c0df85530052205c02384e1011e2984506810115e1023e2e388570be6223c52f8a0b15122a6c0518489132e05841d48c1f07a60ac436a88e911de1d444b088d912e607f44c980fd08b614c489092888027217430481670bc6023c8a586e1002513861ac92b706f63d6a25cc9b924021242228c04b0c1a12e430383eb09c2482483a888508a21242270c04b037e12e65238899148218340d8804b0c1a0a7c4f4860f09721eca10ec35b06b20ec41ee8391138e03ac59784e1043a00343d682be8957297c4f98a4b25e21c02085ca5d183e2822042c3d911ea279c67a841b026e030425580850e1a44cc085887a8ecf296c60f8a068e6314a43f44701a49e2952228c7230e4a1c040d541cb88a2072a25cd2f1076a12e2350c60d22ea2562288c98d112a226460044b983560c5c8389277135a1bb43b387f90972144218cc319111e2254603460f939a4ada2e4c7c71042077c1b145c58e3e1a822e1c357006916665ac88af168913c63068b79192222bc4588c9e88a321dc44a873087472c7c44a8b1a849707bc4e383910c7e00044d9414f94e222ac539409394ee2264538404b945e012c049859b0b8616642e385c90c1e053c43b8607192a18cc4a0870d034208bc5a8414f812617142e3804b029e092c9788ac08497024c2e380530496012c1d181a108a222545654451850e171c2288c7a8747171c2e58b17112a2c4a125cbff112a2fea0a7cd050127012c02980930306181c1f08885192a200c386814f074618cc31885eb049618cc2f585b313fd092e2ac8beb15fa2fec5fb88ab0496235c5fc43a387460a1c0f681b90b6613c40d08b5111422d3a278cb1511422c4a1d1d29b17f9053e0258093029e0e8c31985eb0c0e18c40c185b31412162c50043a38c0e18c40298183106d053e02580930306014c1d182870b2e07b42818607192a1c342ac81830b66053c0d088f109e1053e281814f11e30f3c4c14093812623c4565498d980a22ac60448f18126012c4788597225216cc478495998164cfc60248f180a6298241aca5d1156296a40ccc1f014a4662164c3ab0dae215460f80a511d223bc7c6814312360b223b9c773180622ac6034773914a228460044f1968222845a143a394ba228452f414f960a22845834141963a228458f409391320504562814100961dcc41a88190126053c1d181a114390e8e02581410ee620d440c809312b207b41eb88571522) (q (ReplayFast.packedGroup 6 0x224453040a594c2225c52e4037a1c60284477897319da1b2407580370931020e6ac88fb22623772021c043183d01c60529161183d01861e48347056201842b2401f8baa02940bb88ea802f28fc00b801f0202046c0d38071158a281c538899515d617545fa86c9034a28946ac80a122f901c60d3810102362654041879f25e201c45358acb13fe29fc560924f11d223d4053cd59013101c604192f1034e1e7c097810102362fd44ca81a50e5a0374053871301960a3c0388f491f2608941fe8f6f05963e82041c99501fa040408d8995034a020a08dc00317ea193c1da85dd10ba0f7414d81ef096e053430d8703034a069c16f827d129e4bfc59741018202296c5628bf50d92028c0d38a0713461d9a080ca39132a28b452381a706e62fd436489991446175460f840311dd03f65658893158d020e0418a27112628aa041c0831126127c53b4083893e29ca00fc017003e020c52040b981460a4449f4083810602e45508a67149e0a2411f86d313f60f0407e8d33081228641e285050146178a07ecaa114ce08fc4fd81ed155e068c7be8a188173020c05c8a5314d603f43cf8a7f11362b2c1a78a91068e15944a5894d11ea236c08089ff249e2b0457c8b6d0d7e2452080c34f1522068c8388a1d000a0c4c66a8ac281fb11e405cc08301fa1e7c05c8a4914960a341e4839b020227cc8c9834f149a0d1c1f9894d11b605cc92781110e762be43dc8b6d0a9a245491a80c48203068c08040b981061b4c14980b902360aa41b980bb1e3e06a40029287017d046e05c808303a208fc44d8a0c817303f404185dd10ba05940d1922f17c641c43d580050e0a046c30183130b8214b408380b882370a4c0e8871303da06e411a40fd81fa22b452e4101893e284207ec08301fa0764456811a81fb0a4c041806f1a66076445681ed2386289a041c0831542293c36980a301fa129c4fd40fd81062a841e081a30efe28644cc8aae8107122c3cf808314a629fc080829301fa27fc04f889b15960d3c1f582211522472c3eb83c7068e0dd40d483f3026e254487e856081fb0b941b0408389161e7c2528373052e226c07e89f3149629842508595069e0fac11088e90182293404187d7126225d42b040fd852e0dcc3cf88170da614841a791ef241213cc3868a3d01fa0834236c5d5183e23bc4b984a8841b27dc95389f881fb13cc3698373129625344a88979123223644e1820d0eb212242fb80fd08da1392290c6d311360dcc50684a78baa372460f44a58782068c3bf8297113608d453083cb01463922245c48b00dd12862ea9316891711e43bf83c1115a29740858a090da623bc2ea80a5080712242798938803f2904201801709161e7c7e987b9003e1e3c5608aa114d629fc14684a113fe0d840d18a1d0f3e29fc1cd83c92036252454844a189422a441a783608917007c5508479915a2b1a225c1a31425100e5208017077e1dfc00f8aa106c3226c5654349a156116c75f41e18672078211aca19113628aa00fc01f04690c7e03b848a85eb27ec551811314f508d6523889b1469078633e914904f50746533889b14ed0666242867708f9062653381e114e501be0378aab11262aba037c89b115a2bba00fc017077e1dfc1558017077e177489c86e910e2193c31d84090efe406c301806f0836007c57c83930b7e0c7c0cc88810cfe19f40c4849f102e287c50b80cb1f123e5c7ba8f8b080607447e44189942614141a4401f877e1dfc20d85dd08120e1431d823503b2007c1df877f20361d3c1b081d91b7e177489c86e910e2193c31d8603115a2a645138a870b7a062451e8137089616ac2bb423588360efc89c86c910e218ec3e382f5046a076404a84a5115a286423c8aa2894b289c56984798a0a173445b441b851e2b74533406f877e1774438878f0c761dfc80d841b0f3e2be40378071093e28644f78a1f0942285a20dc5dd0c760efc3bf81d90836127c513441b915a007a0ecca67115a29ca038c49f142901be53389f514ca298c2508a6c803f127c50c4017947e01bc0388017003e2b14529888d113e2b2c56381a7069e060c4ff8a91158633440d288e903b2287200fc06f002e1c1c038801f14b6069c3b3804391de25cc678401f8d9e22340d380bb06e6007c5308a0d0a0a3e343c78042803f1b3c44f81a706e606942e983ef0836007c23a8479128a264223cc23f08f111d60d381a508ea284a23cca1114921414482401f885e069c1b980bb0d9e007a20dc42f1f961b3c0d3837301760fbc00f8f1f04d23b9420d80c91321106e367890e810728447d18a4c803f227c3ab87531e623cd42898479088211cc7348f25003e020c7c68f3b107e28221b9c0a318c9046e11f8a08802f005c51c4099834a287200bc1a701320dcc04c8071140e438c47488f50762046c575888b1ab2106c5738a7101820f7414d81ef002e4adc24c411b830e046a1b9c1a51449046e08d88e114e10266038888d113e069c04c8249834a283a04cc6cf0ba60dcc04c82490142283204cc3e108ea02644f8447593ea29cc871834f030623a453281d914dd0dce0c386cf07620a6c08d8aef141a1414871882b256e028447488ef15162a747c688f512e61e7466a878f094e2b5c56f84010701092653b828f1289046e0d384b7053605340f783dd0762217c7e5842f0c321c8c39291b50f12) (ReplayFast.packedGroup 6 0xdcc2698a0d07521a6c47789730086069c2698a0d0baa23e45fa4083814e020c0d38189035e05dc11f822503da0a1c1f781a5132216245144177835e06945088177142506be1ec81af037229d40ecc9f503a30eb46e141b98bfe08c44f988c714bd06be432879f145e17fc0f09113095506260ec81d1069e0622041c083014f294c53581ed050e069c4ff81af159606e447b80a683730ea404f88db123233441078ac90d922fd20d7c28703da3f2c38681b90131020e04181a7035e08d411fc1a5142108d60d783ef046a08940bbcbf50d920fbc0f68991075205da11ac991046a0ea40f6828710321b5c04e4225834a284a0d7c5ff030e06bc2ff8224846b29d44458a7284633fa447b88db1232307c23b8a0a844b28bc0f0cfe911ee236c60f89f0835f292427a89bc8107020c0c4c1af034e07640e8837307c207840c48903041b23a447a88e10417357c53241e193e627d41868a0a8107020c0d741d194c229dc5068af107521b5c0e841af87de06940d389911422284c0ec83a9050e07b451486d71031020e1ed81a706e6020c0ec89f10312240c477891b035e298423b8a76835f069c1b9890311d223d42ac8a3d0bf206bc4708a48835f217c0d38373120623cc4f288ef12360eb41ed86d708d21e3c0d7817b056a0d548db828301ae46fa0d7c1a706e6240c47488f51fd206ba0c4ca5f0312153a0ecc99517ea298453b8a0d0d920ea40e8c1ed02ef0a1c40c4083834e0dcc1ed8399076a0ebc0bb85d502ea23a447988f513ca06240418559147a17e47f48a4908d206be23a879914c506265788a7514be0a1c06392a482ef0dcc4f989f5141227dc50581ed050e1e642e989e282e7222c504408382c6298453b8a8b03da0f54164401f947e005c00f8083146a05dc44881ae822f46945194083810628e2080c6a50de21de2041c083146902962fb810e810728fc00b801f1f56045c05281170106040208bca2f022e06247d58173141e0a2c1d081a303a2233450641d183b602fc51e870d019617dc08789f0822f28bc0c480c703a213bc28784890bfa045c11788fb0e1a44c4523849b147a1b7451b41d1830e06a42ef9035148d06be7d58a4482033eac0d78891051621dc08085fb01961c541b5810f0b8506be7d588911451020e7d58083014906267d58a451146290a0b9ca290516068c4b88a0a81731c3411740a5912229d2027ccf915e5007e51f8017009e28e451a801f09a6291c4488a4480872bc40218a0c803f28b414880a502ee02e41b980bb0f3e28c41e688570f3e17740b986c910da2db4726812f13e228ec00f811303fe3b9a0b9c4a713e102e60d18291133e283a052c0a509a602e444b810b91222bb205ccaef11462bc2052c4d3014a17740bb83cd01720dcc44b8a0902160a4447788eb12e605cc364913907760bda0b9c5d519d902e60bb81a302e602e40bbc4d3148d05ce44b8a268237078421b40fda58e22d43bc40cf85620c52027ca3f002e013c07e8aa1159605cc07e8a53154229ac0278acb09aa046c4ff809f02c2215c142839d03da032c38a9167112e21d40678921158e24643cf836914fd046e08d817391222b2208dd0710d92101c42b8a53050a0e740f68163018e356412a88f711ea23f448c894b0982225c105856515222b1c16183a314fd03f602780fd14ce292453b8857079a4bb4051889114ea046c35189f511de23cc0b085d511d625cc44b8a730f3e298c1a38a65091217ec27a893f19da168c3478a130d9203041628b6d147a1474536411b814629dc49f844a81fb013c07e845d155d03f6027811b061a03f208dc11b041a046c02781ed050a040402785dd02e61e7c39f81d1099505ce39f8a0d15de14fc360834d0d9244ec545411b8346013c08d8a610106284208dc04f03da0a1408d91c71455046e051828503da040483886c923ee245c47a8d590fd504068e38af0809f04045508a5314d60f240f68285009e046c50e80bf03461c3448e89fe82372154142839d03da058c063811b129615944518ac7069e2a4418288e08237093c17483e71521013e5508a531592046c4ff809f009d046e56482851a6602240b98a1d152228f467485bd11ea29fc4a5879f0aca0d2c56341018202174c08d8a6714921b5c05188a314e605dc6e486a282ef299c1a78a65078e174c2ef81a31252284c53485010bfa255a08dc10102360c34527411b8202046c186820c8237040430185df03460c3450880c7114629741a78929149a29442808489035e32ac3fa8a3c820304045278a67023607644fd411b850e028c55686031a660f040b98a19081228f41ea80c70bf205dc1188aab0a02160c42d84db154504060808a7514924bb4051811b009f06a405f804f0189046e699808902e6284c5328a3d079633542de88f514c6252c3cf8189151d040608080bf0e1a068c08d820d86e627cc145896a83b3307c0e8d0d90c99046e14283c90c9a032c2c588d48203040408d81d114be49dc0d441d182020f2414281a902ef046c40b85df125249dc5148abd0146031c28082310db617e451e411b8e3a20e2080c10114be284452e828b035202240b98a4d147a16f42c18a4b0f8e2952080c1a9050a0f24080811b09de028c063928282e71f7c3c9411b8bbe40d2080c285073a0f245148a27011241c40518a170d920d2c59991f681fb))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee0ae90cb01fe01ec2da833081271c5c012c02514c602e40128093004a02e40a78a71114a082c53a40b9841a00940c08a63017229d410c88a114e50836012818114c6093c0098a77111e29d43e3820c849f4cd43de42318c56490a112ca8911422a1a08ac5cb0229083e3c582be83f3309c4558c2482972a2c44c8a84804b0094518412d9512223c54541158a0e242a046c8ab161501c63538db4804b01c40c0808d00a600941d7820f01722302048d011156902360d08225002600941d7860b07da217c0b380bf064219ec3c683230716023436284f10ac233e40fc811506aa05ec0a593131932002c04891e3046204b420f847f156908960d080250c16188410ec225114229742d98a088423142c40f4025817e182c338821d04220fb40ea8025121208fe3068a41046b4cfc522423196420fd2112ca5f0b66282a10ec3ed03aa0864153421b8c1a15fc5aa933f15a108661ad8b350969083e1f68167017e0c8408a867b03e60c8a0c0c1811469028655688a5155101c6038914f030201c44fd8aaf09a2392c10a40718302086403887c7002617c42e581610b6613ec1078a4710ae225410d8f5d1212294c52b8a550d920284244923884371c540658ac715b62b4c2448ddd021e1474898836c843316cc10e888f043226e4014821b155908762d98219137200a45308211155d08661dd874302be3894288420f8f8e004c0f0889904322b620f0c013041e2b7a038c0291372004c2e581e110ae0f5c44784d115920f7c1d7821106b6075452f8283075207b43a88071055e06d417c87c116a907865658aaf15e20f7c10881d514c20a0c36b81e08437084452f42198afe2264568421187be21ca107c57f15ad0836536857f14dd082e1dd83ed0f760edc43780bf19361afa05cc32d017107a645888a915d107660f8902c830306040ec81e9113a22bc6998aee830307640c041eb91522bb20f0c1ed0865076645888a907de07645428a7115d20eec3dd82db12122f8c1f68c9b076e1b245038ac50d82296a0ecc3ef0c1a227452281d904322a2a0ecc32d1c963d740af890914ee2984506883d159507463fb91d110921c6438e8f6483734a1c3119110835f06bc37d8348835f114c22f84611d5d062675f844d1d6905de01e842482e716b42da8463195d04ae004812a817302e41dd80bf019e1c74138416f8dc21bb493088130e6105b686291c0829b0fac92d814d11c60dec0b68cfd08de18ba0b6c7ab1e990536314872512d103de2d2819e81bf203433491f50b4a3efa067c4a3057102e6406816d23a6201415b40a78af229f406f9138814b0fac10d85a523ca22143918976813b48ac60f409993de04ec4fc40858fc62a62041c3ad075627ca021c3a7075a27da01bc3bb0811007e39086690fe635aa00bc017147e007c0218fab0542069404184d3034e12dc01b8ac9143a2b2c4ff804512ce23dc02388db14fe240c9278095043a2b0201bc1a50106069c25b809d054205340f783dd1f5602144f78a290baa00da042c4b7068a069c0f783dd09a6069415083b11f5602642ff83d9014e011c05c80cf0142029448188e911ea33540428a3c819f0f6405c85ff09ea27dc24480450192033c47d8a3d226218042dd84eb09ce1c342158b0c81732a6c0e889f8814f3eac1d882a1034a134c1ee81a7096e02641ec81af03a2029605085d51f560ec415081a509a60f740d384b701320f642ff81ef09ea03246e180f7074a2af4544850f0b8a343c80e895e813b0a840a681ef07ba0ec41258637129e0e3418d871f138902660f78af1141a17f406483ad021e370c38683d1071a092c54e4083947206947d580990106069c04e8a1313de28a406583ad0bf60b8a04ec5ff07b229140ec84f51065020e0d28083013a288c5158a13075a3f2c0c180cb0e1a029451e4083834e209c0d28fab148a020c87188e911ea082c3f58ce9030628f204cc1a51f56069c04c81b907b229140e881728133069404c8a0e813b3eac04e40999f5629140418099041a438a04cc3ad030e438c47488f50fd63f2c2ac870d147a17e4472408393ea283427a8fcb091217f405c4043803e28fc00b81a7014e010c0b7808314a627fc5648cd111d223d402280988107010c0418047034e05dc4f9823f14960f641d28dc282ef069c0b7804307de05dc60f88ef12e606240d28cf1145106261d4891282ef282c678896f11ea01144c8416f8106011c0d3829f076a4bc45fa800325ea0c5c36486ed0f1e1eac422834519661ddc277817702de27fc53f8ac125e62a420b7c37302dd05de4f98a4b14aa4bcc526416f88da27c2021c083034e134c5658a610086069c2698a0d008e0a7c1da92f100064bd418b878f068a1e12053c01f147e005c04184d3014e259c5298083034e27fc1d4809f02c2134c5658857053e0f741da8bf50006069418b86c90dda1b8450e83d9008a23dc47e88db1232261c0b78ac10f8e1ec42e48a7f196609e40f58377058e0842053c01f147e005c04184d3014e297453081771116297a0bbc1a713e617542698a6106e62fd40d286c9142245f402240a7803e28fc0d38373014e05dc0c481a5037328a44458a268313069c1b9817707b206240d7ca091116282a0bbc1a717ea06943648177094e27ba0bbc3d902ee06261d48dc282ef069c4f840a7803e28fc00b8083034e) (q (ReplayFast.packedGroup 6 0x8520d8c2170aaa201a0cdca750376297a0cbc3e1076a065c37a81c70b4a125c1234181820212d20b9c7330835057e2fe822e829f1b0c00b4141a66e1e82094c6ef0421049e1bf8172821b1fbc39841099a0a005a07bc6230f89037e086820e815702ac0ec40d3879e090a050c76b025d009e01381bc813b044493840358e42362c01a864712d1024e7fc855d20fd024680b855d217501c6311807080f73d84363405f8072384201ac7210ee900a6444876e800b017c1608093000a1f3c03d829d006a08cc08a40058582024c02f800500521c5a03dc2db028202841f583b68053183441583dd0eba06ac10f80291c2a124202fc0050582024c03d8091002602748fa85af00be011c26481e501be21fc07b810911522a6c66a88f711b625fc069410981ee024403d82c10126017c023809d099247d42d78aad1542293c36b899712fe27ea07bc091002601ec160809300be011c04e84c910fe07a44548b5481bf28a44548a1880bf0b04049807b013a19a48fa85a50b5e1c84048801301be04541d7829f00be0c5c9058d550e123eb43ba867521da4784239854701ed037e160809300f602748fa86690e420fac048800510ca0eec06f86750d060424093820b115e072a093c5a5077621c414f83170eee09e413d82f103ea0364333921d02fd04260098a3c813b01ec0488013000a0b040498109008e01dc72583a3024e04a40a7889d1596298454e809d141904a656f889d1549049e515889d14310426048801303d9034e5648a5f183e282a048c07b01a601ec00282c1012618347b98029022a03dc39081bf192a017c0848669075e0c5c2d7867523c2024208ac11503d62aaa08ac8af0575017e14f805e8213042414f87210eee06ac25f83b882131c841d7829f037e325410691530b6219a47d6851f1aaa43b207bc58d037e2b32069c2c1012618340028047036101ee002860d03620b04049800504aa034c07b81c307ba075414184b9137228f403d8a45114a2a5c1e88467012a0ee410d40f7800a40f2069c255000a1834878406d91622a84527822713f50016160809301a60014415806d12c61d5403b406d8582024c069800510560fa416d83b70141001600287c701a60b04049806d0f8e0fa405089b906b602fc1908d9f0d2633f2036c963008e01da024ccb30301001606982c1012601b430681b30582024c00280c101a6011c08a400581a60b040498049000a01b672581a104ed001630681b306b6049c306816707d20d6c1d78129008e004c4dc87bb10e2242407b819b0b4a001450d82810212067a024c06d01a60b04049815f00920684156896300ef134403b404981a60b04049860d009218340d980d30582024c1ad827d024f182c3388fe3017e1c8c2df8079024e214213ec0d302be26e2036c0d30582024c1f481d500da392c13bc4d10142258c03bcaf111522aba036c0d30582024c1f481d523f1016e18f807700da016a0cdcdab033608646cd41278f7e09da07bc7bb06fa0e2c8db866d244e049c07b427799fa02fa094c357056a18f40d983af07fe47542f4812705f20004094424f85222dc20e4c27b04ee19cc7b0419ba62636aa093d22523c5048e2bf85851565034e160809301a6258c4f440858fb6021457740d38246034c2a982c1012605041d7863507d2059c05f832104ba049a094c2b5075e461c0a24123824606840a04123a3f2034c2a982c101260fa40b383af0246066c31a8c95064209bc093c7250645048e1d782c101260fa41ff817b01a6154c31a885f0c163254190856102461c946aa866b08aa47840e482ff1ff61f1c248412387160ad428a4115822a27c2069c2c10126048c4b189a901a6048c00993350582024c4b180288247048c0098adb11562b62091ca3d02460b0404983e90971048e06987d90c69045652081151459034e16080930c1a28f400980d303650476291812881a70fa408e81231b6248443f2409381a60094049824f0c1a43c43d9409381260094069824f06b618341f081d5035609f43e083b9024e0bf41a9885084fb154c138c60d05e507b60f6802884ab290c4558a40849f093c3e388c0849f154c56642198c4e188c40a407b875e217c0f2807a841b0d5415a91f30355082e2a98aed03db1f1c566414f9ee63d7472583a31542293c4fd87a5029d07a62a98b568397228455687c70b062a8a0a7ca1919aa2a320a0c27f155222ac55540a183d20282047c08f11562fc207fc599116222ac5a340d3947a03fc0498a2f039628bc01280130c1a07b40a78013266a014c30680d30c220c642d9859310fa05020a7c607192a053c3b841ed80a6082c2fa8fe911f6248c0638013266a0f542c6835b0432223c4048a610d56142c132820d03d9086600993350b1a086440488bf14bd086699a82650fae27b4578420d8e1a4ba43b7420b80a6060c3038c950e1a0f542fa8fe9018e23ec491883703db0a1c8e041cb8396014c0f686a1050e17b48d78aea83db004c0e5815f0c69072e00986070c42060c02983d50bea1dcc8808fe9018e07b414390ce82bb115c31740ff812600940ae80fe83031dd43bb869f0dc505760ae888f030628aa0aec01302be28a207fc093004a03fc0128013266a251a0a7c5e10f9210648a18127035503fe4dd80130bce18cc0e540b9a1221fd43ee830b0e32067431786a5108d) (ReplayFast.packedGroup 6 0x111a0cccc690479065e35781990d69063e0c78aad113e2aaa0c7c8ad114e2bb20c5ca25143222b4513418993f642cc55641878dfa10548e641858442012a0b6c16d08c2117c2248eb68303217c025416f948628d44518a4482db0624232844f216d056e93a87e0829f2814416414b8e5e4272096caad14f61e7455141298f3e1774291840a8247180c1c281ef03e62b3c1104115886e393c33e82cc821f148c295813082131e7c36840ff8a1a1de207bc09f1195034e1d882a11c39034632586510ef100160028b6e80ef0ea429d405384b247bc025c07700a6012a00bc005002d033e00288cf002d029605280aa818f17741c940ab87d60882052c95d23dd028e1bc8238811f12f455b408999ba18ba03bc0770112229c4488c9e8113315c4468c5e80ef3274651889b18b901b6036888b112e2e6a036cbdf11462e72029c8a3113e222c62d404b8096224c44b8c58809731844568ca08073001451f403581660d4437f80ea804b282c9278ad4803f0a5c127401387c2004c3928272802707bc14d83b101d60e44176400580da004c16d8005116201b400f81e4800b023c009801f000a00940258d331c962cda012c06d011e004c30682591a6603fa002c005009600d4036808f0026007c6128b3700720092025c06d047d00d6036808f0026007c3068259006a03fc04483bb0f8e009405f8c9b0e461c94025925f10de1b244cb807700a6310a036c00500da007c051889d1515028e00f801314f501b6047806d0156028c19680cf0f8e2d4a051c0a3003e023c03688af01562cf419a816f014902ae05188a900da023c00f8005167d028e009806d011e007c0028b36811f061c009871680ef004c047403583d222c40fc4013800a004c01a801f029500d603b80a325e2007c0c18034814b2ce42bf8b3a8147007c00981d880ef004c00f81b0806b2a042bf8a828027001401a8077266a007c0098a8b1506225454392f10afe2a0203bc005006a007c0964035803e0294002803507e2261451e8587150d00d6036801f142a048c01a801f149601dc2818a2e80ef007c01a8123030628f4525824100ee2a240688a7e80ef01b406e80a507c203dc0c18827022a055c0f180aa806b01b400f8a15014a0ecc1f0801f0246060c07b8a3d014628bc3348721053e413401a83170fda35ac27781c31ec23eb43778a89021201dc53f40a38246007c2cb8a7f014a0ecc0fd828701a61c3464a85a5021e09343f6806d0482037406380f70c1a028c27d859281471b8c2d885a5076602547b181850146384426783fd039a411c4284123803e0892052c06d2079028e371850b099901b600f89630049007e036801f0ec901de05186d710aa17bc67884d9019225bc47a8557031501b609180a5003e01b444e8077245e073c0f0406d824602940368077245e073c0098b5680ef01b400f807681531aac285818f082620a423d805d01523fb43549268824701b48fc40a5803e06f4036c06d02464bc4052801304e1048e00f89e8821f2c8c0e28184814b4cd4036c01f0f6500e605282e5029a01b200fc039003e14c2086d2f90f35007e00f803925e2048a069c445018e0f540b640398c1a08d401c40b781f216440c5408da1b6254a044c1fd1162023200fc01f04a900e6520801f821a007c04484b509c204340448183147a007c4b18fdd096a1a9405f870d064219ec0d080d307620a8409f86f103020d148f0803913e2172c0878a6514ea0ac488d812914d900e611b80cd0cb607c401c84bd016d04a61d282c1036a3ef49a081d6821f0e942f780cb021e161451c8859146d034e086801f034227c400f8963145e16cc5164089803e043404493350c1618c40098acc81130224086813f05820d8c086801f011204fc1508795017e1c643868321034224d419485610182072c1d285ef021e16140a781291576228455e4089803e258c27f810d003e068410e401f821a183400f808907e206aa044c10d003e4cd404480d300262882069c0890b0e289a044c2c1021a007c04480d3266a40f48388985147a1b240cb815b19aa297456388f70b8e028c72041978b0e2a62069c053032e04fa044c01f0c1a02240d5401fa07a230408683b307c203dc0f685e503a2034c334872123ea0a7c18b87ed10863eb42d78395003d034e0868183076607b40e881570be228f40698a2f01ba283c7f488f7018e07d451941d1a3a20d6495b876303a107d61ea8163056204ec69492e31459034e08680dd03da060c2f88a3d07c203dc1508827027e055c0f1834501561f545178a0f1fd2034c54880d11535034e0b182b1027634a47a78a45074e034a055c0ab10b2363c8a8843713d507b60868123830609c208ac8590245043629881150e2e076c4b18fdd064202fc51e87d70e1a28d4454839b0bde13ec54d8a75078e0d1c14580cb07e60dd4086894a83d70a7435b410d8aba2322068c16311c223ec47f913101a101262a48c330f5a0122053d201070604341bc87f50616029c53e87b710e1075e1698ed882df1f74900838306f204340b792fb03ad07a661288af185907960028a8483b32a144558a8683632a144528a8881a317bc06881b0839728244508a0a832328344f789f9032227d20dfc6e3037d071e66a88e114c900d6826803503ee007a0e1c761108609320dfc7750ef21c6416b41bd8e22))) (q (ReplayFast.packedGroup 6 0x49d400f82a9021a09443d1816284a3029c05f8017119e256c1f682210fda28f40ac87c103ea42144339082810f087404342418bb6137c0ac90d6837f0fb411087f30fda134c28681a5054606fa086c1670786043207cc1610516027c48580f90b3a2314260423f843a085474b4163848208cc11f4117813e27ea030c60502ce179c04080bf06424ac46928561036a49d2001c0170072496c00180811482018451a82ab014a045a030c01700721d0c51680811482000c14181a5132a069c5078a4713e2027c1ec8e48800700e40308345036628c40b192f100064bd40d38a3b0f1e28cc97989f082c706cc0408a41146a0abc1ae4061802e496c3a181b301022904516829504a228d40b18a0f034627c40b080611fba045a0b1c251146a06cc00b8743145a0204520829524b6058c03082af869e045e44d8a4680c328c408b8a331b7e018444d8a2f014a291a128c0170e8628b40d98a31010229041da92f5034a26541ff8a33141e291c1ee8251145d0a9e37391628113407404442a18a16005a14fcd8f002d0a4614880ed012302442af855b20190a46148855f0ab63d52149cb011086469c0b642919f5e15747af428f946a0a44516428d80be48c2144c0b3002d067e0f2819e850f3e9c2ae8f56850b39949488f2e81df0a140778286850b086c10a8284850f3aac1198eb681df03bc11a821d1e410a1675780ef1e4503a614280e9050a08740778ede850b0a140728e73042a39c2142ce61042a398a13fc21d25223ea2027c04f0e320aca11ccadd0471007e00f8295052e2d9213ec27d1d36087483f427d842e089474c427b8c020fe213cc051062249aa13bc1f51ea9052e202855d029509ce2b68fee80e701cc0d742578276026454d8a650af629320aac2ef264605520bac17504ae00e4150829f04e2069c51e8a2f145a15ec4f84271802e099635d803884af095c00b4259834e00e212bd335148905d61248038810b055c50480170062005c99a8aed0bae0eb454c8cd511ee236c0ba813b0a1a203c0429017248203cc52e82a12005026e428884f01361dda0aec1530dee435c34f853681a70a841ad81d5070637f401c8255070a04fc4138047002e1bdc069815d04ae1ca442542578a1a1aec910877484ab138c8bb86410d7a099404dc7810135093e37c865710d9028e1c28257014509361df836f1989092e793855d1df1091e2af8ef684873bd42ae8f18848341f410a9080847f086c83c4239972e0a3c5b9423588b628da119c459146d08be2808a36844f13dc51b422588c228da10fc581146d08762278a368437113451b4217889228da10ac443146d084622f8a3683b71a4451b4101853a0402038c50b00e106b614e81ac822b029c08a4129a45e04a20dac5690f0d049e1c38126806f00dc01c41b38f3e00e20d6c3e30495066e72b8d4c8307060c44b88a318f9060e63d889118f1056e08b8a34825b41144df81ae8257192c0bb4107802204aa05cd3031e9d029e3fa81830c0e02e40d9849b241248040ed870d070a06b42ef8617020e00c4467815b0aa236f405387d3108e06d46258ce502fa03743ea8f951f2204b4433819b1451041e10881b30c0e06b42ef8617069e060c0834211836608440678a36842306cc30381ad0bbe185c2208512835b076c0c181a882b706cc90083872412126c30387f5035a176409a85231b7a056a107c453146d0836276859f09d102e601c818301721e7c105ca35148a229c52041478fde051a102c55d0ab6400a101cff70abe421a100c1ef07620f741cb41ab8356080439b8fb71d8e038c79a42019d923ee40718f36835706ac39e87451f76038c79c41fd88e228da0fcc68500d21b3200fc01f1551016e51b86ad086e016a0cbc197035f06bc2428a3683ef00044ce86df095a0fe20fac42d146d07ce2d785270add07c60d18038810f021c0f88f0304063caa0f8c201040a40e20f6cae50071042e01c860515c901b60368bdd02162e620f4c30101990796302803883c700e42698a351486225c52341e1834a00e20e1c50d007105b6241816d146d06f63be80268377016c51b41b383062e020aec6f70a1a48c20a9c6f701fd017e210842700be2b920a0c5a720ed03d6300858e81772c046c3408181021bcc00b4081a0e2020400b933501761dbc28681b281e33b7c2ae8ed481771a7c35280810a8a38943d5837d02b9020601c81c30ebe1bcc07881d90bba02047d5879f0e1a06f40a0895b03c205b40f1815310d60d7c42780f5034e1ce41fd80ba81eb03142ee86170c0a05b407a8b7516ce06ec5c941e38bba185c30284d683c301f40dec1c30de607642ee86170c0a135c3dc87ab037a49820e1c5dd17ea41c40ec84dc81eb2cc45a48b4d0e7e2cb2078c1d90bba185c302869f0eb649dc07840bb838602ec03e8e591dd203d477641d98072143400b41c38386369a0ebd071267a458c0d941538f6e103a083c7f5061602e43b0835d109d029e2ef9035034605941a7860310be1e7c5f1922f20e21eac28984af097e17040bf8107134e14b40a980a683a310946478422839b0fac817407380e601f402e847a8397018c7c74101820232cc483410d821a0e5a0e2ce571af1070e0fd8373013e2c3a0dec6ab0a1e19f433d840d066d060642e8180836b46b442341b1987e222c62041ab8e8a1cf476641a18df2) (q (ReplayFast.packedGroup 6 0x69c0238099027601146c68a4c808f063447b89df008e27dc50085cf043e1b243204047831a23dc46d927119a229540898a4a8087009452383d9002e001c99a8039147a17ec0ba81a50a1a069c1d781d501a6011c1ad817b0706020c12b81c7032249c447b85d70222236c4ef8c9903a60bec48182550dbe1e3c04a926f10d1009652383d9002e001c99a8039147a17ec0ba81a50a1a069c2ed84df0b5e0094069804702f625b412b809d032100960038039147a291c0ba81a70086005c28684df0192011447b88fb11b644c44f885af002e1a548598cd103fa04443868715009226dc5244023802e4cd40ba850d034e176c5058aed0192011447b88fb11b644c457281410046009454483a50d2a07d411381fd09ce1c342cd89b72482297a012c017266a034c4b68a5f022201da011c017266a282c56a8025130e2a240698a5e800f00e40d28a41034e015c027800709fa297c00189950046291a027c1fb0072069402b8a41034e28f427e85f7009e0a5427e81a7132a3f2c5058a290e1a027c28c40579482069c44f888d000a282451380070bae032427e890b14b9013e52380570006013a02bc4fd034e008a027ca41111a282c52f8a29052a027c1ec89a08047224c5138a0914ba032414a80f6800f004c301801704b6008c00981a91f9610bc33d8877250e001a011c01303523f2c217867b076221dc00b829b009e001c36486eb00461142027c0cf0025006e0f783e312ca0a92009c0170e8647ea003ca470c06005c2ed8005000e0acc38680570352004c00d84d302ea013c06884c7090e28bc507822702bd004e00b8a47000a001c02b81a907622bcc40285590c060acc1f3885f0a1a048c4ad8013097a018414d8dbd00fa016a030c3ff121a46d40b18023003b1d345204013876200145238017002608ec11e80dd0faa0ff432f801c80af2bcc40083e70e86180c42f81651b1e0ef405990ef0a1a048c35c823d02d21f3401d8131067e12b42a14007802e1d0c002816f148e001c09f801a803b3e7c521401b800a005c3a18a431482227c5224007948e001c00b86030bb60ff400d8617148e3f2c217867b07620f8400280170a1a1ad406e87d500ea048c1738a431482076c6a2401b800a0d8a003ca47002e00140db81a9053607bc1d8823701d612dc8f78725124a134c1f586030bb6185c25e836300fa070431c805a800b291c0028039002e001c00d834f014a1bf40db80a7147a02ac3eb81a9096e20ac1a28a33141e4b7c518401b8036069c00380ab014a01e400b88cf022a47bc269814d014e0d3c0ab85db147a007c00e92630832151c0b1854d00fa456c293826904c609740bc812500d61a5a00ec01d00ae229c10f8ad080af087c56a401d843e2a8a00dc1a9002e001c05580a500f2233c08a91ef0036498c34984190a9a0ff41ad89d502c601f4077401b814e005c0868a3d09de001c26988cf069e087c50f8ad114aa2a4c50085f902760a54064809f016d001e0538a3d069e001c507813b1465001e00b88cf022a1f5406e80a7147a0d3c0ab8276800b291c01c8007002e0694002874312c6082a003c039002e00143a1860b07da059c05385db069e233c05f81a304421c3451e87d70fda1fcc0d286eb0036158409b866b192e015c0918d251b7a49d428d8241036a13bc29781f3008208e400387c1003a21441558740800f001c5568a9b06ea2a22003c061010e0dd40038a66810f001c532406194c6001e065800680af005c3058ae48037005c3058ae5014e02fc00b88cf12b6064c1a78d0900ae13e406d80c107da08843f980050fda1bac0d287d7147a1c340d185db0e86182c0b38d251b7a49d428d824121a613bc2978061000f17dc0fa820d12f625f44c0897911b624b4897895511ba249c4e08563000e281c54b8a7115520e7c56e83c71bf1001e0b988a713f62a345338189075a240c07d813904a6006c04b9291000e22cc1838759227e2404433811912560b52030caad1536282c5748a75078e0a5c1cf85f703ea08344be8981225e25544938df90ac5001600b8087000a06840a680f900c106860438005002e297c0df8a5b034a229c52740f987da088405f85db0c16059c053814d01024ac469280db21a649d2043c3ed014e005c01c88cf017e088404381cb0c3a1582043c08707da00e411087ed014e005c51e80bf119e176c305816710be0a0c28680f9097612f425685c1034a068c00f81b91416068404f81f50c963c6467e82a883730fb411087ed119e029c958925b02b106865058ae9013e07d479487451e5503e601c8017050614341f682210fe61fb405f88cf034a007c07c81a10cc206e207cc039002e0a0c0d281a30a1a13bc04383ed04421fb405f834f04a220fc03c916319fa2a6c5568a0b14ea2ba406580f884a300e400b82830a1a233c12842838072043600b85db2069021e01c80170bb640d401c8283014e02fc00b88cf021a256c05281bf07da08842ed860b02ce217c14584bd0caa106420e84ad0cb2325c2e081b5034a158400f92a9010e3a82145c03907da088408680a500f2029c05f8017119e256c0df825085070fb4110810d014a01e405380bf002e233c4ad81bf0ca209460d2801f03730ab40b1410d869e068c00b8865037e0fb411087f3017e233c2ed860b02ce029c42f872b1b7a256c0dc81a50d8a) (ReplayFast.packedGroup 6 0x19cc07b869f0ed21db40ba86230276008c032801b00be03341178096827719d433980f70d3e1db402581e502ea06a4365806c814b029435a407b8c5e32cc03d41398b52012a09bc0690095045e291811681fb01a43b4801303da03f209ac2a30d3104c600d804a82533ec49488e74824b42fc10e8ec8817f01a429e4039817e00e2042c0850071048e12d8038823f095401c40bd817a00e208cc2a70071045e8bf8038822b09ec01c411383f200e2086c1410071017e02f80388213074401c40f581ea00e2082c4df0071040e08a803881ff04a401c40fb81fe00e2067c0cf007103e63468038814b029401c40f7859a00e2070c77f0071037e3a48038818f1f2c01c40c5a3de00e2059c135007102b61c080388157031401c40a3a67600e2050d173007101fe4ca803880ef451401c40698c0200e2032c5d90071015e301803880ab142401c404b8c2e00e201dc615007100d63098038805f177c01c40238bba00e200dc5db0071006694882331d2d004e03f80388023001435a400d81c200e2000c29f007200ec006802304b20ef40d18165235600041b380132266056c00840138072006401d8023077a07bc0b283e3066605a480980351f0a07341de81ef00320f8c0b4803b202600d414e8012803300e412c800103460ef40b2838f10be0e24972801a800300e42ef83bd0076475c006802304b200bc1ae8039077a07bc0b2801903be068c9728e57000205940f783e3077a24dc0d6823d0dd605ac328864f00a900be01c81a3001a00ec8d585df077a475c011825903de0594025815b07c624dc0ef802f066605a4809803504c2015c056823c80af00e406380570c5e05c4092807680af191c327884c805f0e3c72b833d00f2015c0178415002d015e72b807910c62f0c06c921310a1012e01c81a3001a00ec8d583bd147a008c0f781650986052c34181e70666379c2ae8d7c8077008c1de816503ba0a7c00b861f0156004a008ca3d01f2028c0a5400d853e00e4011800d001201a4032810f0179003601c800d0c02008c12c83bd03de068c0b29013002200d47c2829d04c2097c45e804b007604c44ed810901ed00ee01c816503460ef412c8023001a404c01a829d04be18040088f85117a012c0f78125007608f405091870c3616e443080570aee15cc104832501662132050c1ef047a004414e838f152a0af400c81df049a01de104884a809700e4008801b152a0af419581df0f9604c401d824d009500d61de81ef01f60494050401b83de186c1cb800101bd00460f7868303ce0ccc3fe8001138e0602006c02304b20ef40b2800d002214ac082811f020600d40f380770ffa006a06fc9c7009501de01c86010aed00d601c86010d061a142be401b83de079c1f18937003607140c086f1053a0912017c4c301b1008e00b861f002600e400b861f006a00bc01183bd02ca217c3018619036e037c37e84b300a6065a01ac03504b2005c30f8076815700e405580a3a1a21862017c039004609641de85df02ca04340178a3d01460a741ae923323ae01740ad814b15f6004a051c03900460ef40f781a304e60a24051411180ba3e3a017c039004604342ef8601053e00bc08785751392185a086c03903463fca07cca3d02ae203c0a54023804600d601a80168047008c14f40d9890206ea02ac8470ff60152059c6470db102b638d868b10a101568b2843d0375008e00b80230c3e00e41a7801280a700e42ef8165095e0152011c03902ca07bc1f183bd126e09640d183670046002c00480ad007603e411e80170dfa036414082e10095008e01c825906ce005c1de861f0166014c07d8269021a0f8c0c280390166187c0b281ef07c60ef449b82590cf60c0c375880b198a008c38d8fbd00fa016c0dd410d8072187c2ef81650c02043c93a8149065e1f4439340fb83de3d1488240f983d632cc378868681ef00e41de85df02ca180408789e1033103be077823f20f103be11f82351d3103ae74d929104fa26fc84440db854204f2069d291210103460ff82d8819b060c0d88c3c8193089410b820f1d5502fe0ba835b166a095204dc699013500de1f68036816f134c01c40b1840a080a04fc4ad007a150c98840858ce61ad435889d700f2021204ed095046a3a9a015c02b082102663378278812f025c756821d2141025e11a82151d6902568358e4e810f08d473b4085859a02ac6de404582ee150c3118045001e10ea041c6f90832093c3e186490cb501de1fb800480eb17b4533406ba292393c4ad92792051018629c8fce80b7256c7278f42809f013c10d92911d71015e30091330d3a02f2027cec7043a42f2024c0491d6208cc7634049846a4a448574047808e3ae410a8eb0808f08d410e90a4808b189420c84928087051430e829880630a846b24025822e293a011c925016606dc0c38cf8800f005c01c80070062005c0039335148a291c44580390492005c0038039147a291c2fd8175034a14340d38023004a2824042817b008a23dc46d8cd11206297404a86f702a603340589284804b00e40038175002e14342ed80250086011c37b815311be057442c80b12621011e01c81a7004a005c0038175034a143402383db06b24adc1bd8049067a0cec17781550ef6239c24e40498a1a2d8c07f86410d4a0a32023c043004a291c1ec8007007228f42fd8175034a)))) (q (q (ReplayFast.packedGroup 6 0x262401440018d560a8445c808101b600c41b886990b8a1c246598e571b0e00043c480a10402012c0f281a8801f1aac1508337109e00cc32a800f1b0e028402585b100424cac79f8f6500a21a62010c00f066e1954355884f147a0a8402287af00421314028803100b2072c04880b101e601742ad824680bb3bec2ae8f2c80b312742358291016101460ba835c80431aac010835c808b1b8c03d400f8d56213c19b8081054218ac38f8101001e1dbc444835d03da1314175822303ca09aa019c6ab01020a840d7847b1a5e0174088862b0ede040452c888903da16c403b401380221aac15080130cd6055c0f281ed020a00cc19b932b00e500ce10c80331171004e35582a1002635d4331906102d9004e150810d0d56213c19b800d0862004c0d78ff3054204dc2d6804480270a84086800d08620cdc355884f026e16b40098265265647a4022c1e107d20d740ce82eb05be4752019c66b02ae02840f2804a80231aac150801100a20164019816d00c2011420b801680c31aac15087a9006101161508051066e016432a80a100960794008817503520a8c0ba86550142012c45d8f3f06b900ce19b8655054204342358033001a028451e804b03ca055c06e8291016205d402281a880b31aac150847b00b219f400780310ede0a8c37b801680b31aac150847b035e017402883370022221c21f8175162204dc07a826d05460d740ca90910f7e0b7c0cd405184e21aac1508219117201440f281ed020a022c05d842880a3488401882a10d56003c45c821900222104086826d0352012c0228b011b0e01446ec82a280a310a494a854a808b0434151835d117625fc04540118d560a848bb884f008a04dc0258219244222e40f2809b001e06a4151876f001e22ec008822905ba028a024c21d252209fc0718f2880831da4352869f00a216c40204047850a29e4094855f01c63a0a021c0691ef1010634f876d0272014201ec145000900d6002889b148100ae73d821b1cf100560d780550056036408b8015038602b4291806500d200d4246848f095e12c401e8107086a09647f0803a807f0aa40be8018807b036421d8681018e410c81081ab148100d62e0885d0302096411881070875005605687b50a46019449d812113ba047403480550386016435a80d92292005401585c110c6395c0c081e125ce10d40219169018d00ae0159291046a3802015ccd90466333200ac48d091e18bc21a8014804f000c015402182ea03ea008c22b0555003e0ba87768017004410e800b001e004411290b88023003c1138ec0801f002c027800b008e003c00b81c30d69003e06b864b004219d472b8035001e0044005883f03ae210c10e8fcf2136430c1678061004e00ee00b81c30415009e01a803b000e07dc87282fd150100860138021208e423c4254021802208740058027007e008401e80b3147a157c80780d70cca41944ce84ad038601047de8b2506b604ea020cfcf1c36035c84d88830082430a013c011043a002c010803d00ca192c81c89af218203dc0138fcf009216dc98e896d108a426c16588791711009e10e8e1b01ae009a024c52f102e3f3c02481bd2185012670d80d7008300d429e403d843a192c21086df2622070c81c803d1f9e0104861884521360b2c2d08be520c901067e7881700c206f2008c00b009e010476680170386290438780108083002c0238a03009d00ae003820a804f00d4007c09f0255002e0058401009226fc33b91d9204a002c2008087011200ec00780270eda08d473480e51d3d009e35a851300f2133a007c017001619dc0139197137e01a4044803b046a409474291490082035c24a81c30962003c08a86b520d600842a08e95062219bc2008e8f0c8a0254767870b0a6a273c89a802a812b205c06b88450a660274160882e8113083c11a8ec080a31d8c03d80890545011600d8016804f08d466f400f8012003c83887430169002e00b800b008a009c04c80bf229241bc00d80d7044a431c25680950042014493c8a3d0abe4062028c66f01ae154c03485c10ace406418880511222476c4c789b10e163f4482390cc817f026400b800b008a035c4df919700124c4408a84ad0025026600590af0cee409480589bf0aa6452482e80170036011406b80bf03861ad440b807920d600843588099045901e60348147091a084c03c862e817f009c11290ac808b38e4703864b0db1009e0058eb11d8e192c33b802702661092013c01b0c96337c06b89bf232e01a40048427022a12b4025400b81ae4a447588cdf04223b040138ecf208e39f4005801b095a02548a480211d2a056c2a980690b82159c1a08e84801719544118425001600243d3831d017d009e1088ec119be035c01380210ad602543408e4f008a10ec0048108812b006c2568094804f08447608cdf01ae1df4013801b095a452474a815b0aa601a42e0856702aa3a120adca3d24f2157c74240279062337c06b899d1d1e1e5c29780271cfa1e9c034804482ab206c04c4045808a3dea0a9c15321924a44762415384220894765414986ce28141b24145948a224451a40998efa0262069c145043a034a0a2ce9904363a720a0c85d0a7a21b200cc01920fa08d474e413f827e004c3d3413f916a108418484230c4604cc0b640c980fa025e0648096827b1d0c156413b9336082a066c07d0cea) (q (ReplayFast.packedGroup 5 0x17c9728018803b073c00480b700d900667b28c3280270d941f281488017000c45a882310a1002600b810b00e606a400b81cf00160004004806c8017005c132807300fa06a40ec81ed11764c3c151822701d50026039826d03b2015c025400380ee000c004807d02d9002603e8009000601dc06c800b006100260ec8009000601dc11c80051482034c43b870f1186049410d92911d7500260ec85130012000c03b80d9001712ec027800300ee07641fe801d01a50026001807701b2002401884bb007606cc8388743029a075c5b6904701b22ddc005400983b2144c001807701b212f425d81d90012004c09e807a8013036406282690011004e06c80098026034a001c04703b2000c03b807d001201e400c806b06ba06cc08182d080330aac11c801880d70ce403540798006001a004c003000e040c001804703b210dc28984390c4612ec0048079084d01ee0ec82d080f32db4168404780ee01e40d7800300f628f493c895b0672393c03f84c5044e011a03fc76f1482089c39a81530abe4a4480a407b80ee008403cd0450007029c138800280ef210c01e808501ee000e00191fa807b020401e807384e2001a038c8971485012603f8a44805721743a3879103ae12b4039400b81b205b43a3800b011e01c402480d902da1d1c005808f03b23a34733802b040e0bd48c98a4080e305b40ec807080e71e0c32a85c10a7a0562038c7451481007e0ec801f002e1d0c01d406f80de2902030c05500c1019e0f2805d0261018600d813680bb015403e405983da1ac2028c1371c9d011623e80968073043c05e40338002076409680c88063076428940298a5201ea010c1af027e05b2009c23903d20a3a008c019018603ba007c1cf00d900060678001001e05d41ac80db22ee193c08f400f801e0a8408281e5035202a400b400f802e00043558081054209940f680710b6207940d488bb064e003c19b884f06ae1f4c31582bd00220f8c009816d11ce3522009c113087e019c1a140118546221a007c7f10ff633040228134800309c40088013001e000410c802102ea020401e402183da079435582a1001e22e451e80db0062026c262802104de09d4139829280431274010846b0052092c07680f08053039407982868043127423580930486039c05c40018d560a840088013001e22e410c810d0102000401c802101b600c42e28cb3232a395c6c38789085211544bf81a88043000435582a10022004c00788b904320434040829d00420c3c8f08e57102a361c96480a108521dbc025854b04ce09742da917a80431c7c01440018d560a840088013001e22e410c808100020a740289177061e) (ReplayFast.packedGroup 4 0x3a400c8010804300845214027948601e4000400d836600b40a8817f209e00e2005c00d0016204c2468026800f001c015403f800e03e2000c001041500f60008a40807700040c54033800e41a2013c0070b810076003804a802b001c00d81270156005425d84ad0281005603e801d002a00d44df8027006500d6000800701b200fc1f5805a802b000405386b5002900ce000817d055203ba018c003137e393c427402f800e048a014c00711a1009e05b80a4804300f401a401d80ca020a00cc0010559003e00086b48017001c2dc804d1cad001e03480070032002c0f28057002e003c0d440198016015c037400b800201a4013400980062142000c073001600040f18008802701c451a400b803200240ec807d035207941f4802100520114325800b0c5619e406680130391002e32581d90d660164082800a80270024010801903520fa4014807d03b201140c980d5003a28f434f86750cf2004c0a7901f0295007632581d901fa010c2bc8675003900a6812919700c6067a010c0190352076403e81e503da008200cc019002d00762db80288033002430f8019003a00240ec800104ca01f408d828f04f900660f8802f03b207b42d785b100d200740008003006601f400c8041109e01440b640198002000c0ec86270c5618b46cc8769099a))) (q (ReplayFast.packedGroup 3 0x205c001ca43002e009c01780030036007403c925b160600143dc8b6d0232002442584af0cea00ca002c01b003a01740028553005e00c403c801b16060074003874300f20a3c00c80ee800b009c00b8743148600bc03c8a3d01fe0084551800d0006496c01f84ef0366008c58181a905ea00f453d89fb149e0094002801f02c20e9492785d110ae1c3c04688e911de23b406080cb138624bc1628a67151a00a41e982b10016050c427884b0d121e3c0688758801715c42b4800a801b290c00b802f0006009c92d874300f228f407f803f036621740f89071078202bc37384bf00a6238c409800d02fe043c42792ff0cee) (q (ReplayFast.packedGroup 2 0x20ec456812f05ea0032009c0050016004a00cc0670011000600580008023005c00d801c80130024002800b00750036001800500c215640ed800f1f99001e0028743000d0026004800b800600f4449889f0092291a004c03d0a2e00140c7801700061d0c1e08893115a291c52780e100e9001e00a80de800b) (ReplayFast.packedGroup 1 0xb8009000a000c00580190002004402a803d0026291c3a18d33006e003c0038015006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39389 : (runProg 6 (evenMask 217) (s39389,get4 s39389 0) p39389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h103 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u8 := (R (R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76) u84 84)
  have u39 := (R (R (R (R (R Z4944 u12 12) u20 20) u76 76) u84 84) u103 103)
  have good : Claims4 f s39389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3038,Z7340,(R u1 Z3 1)⟩,⟨Z1107,(R (R Z4914 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨(R u109 Z2409 109),Z6546,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3258 u128 128),Z7654,(R u1 Z195 1)⟩,⟨Z1200,(R (R Z4984 u12 12) u76 76),Z1200,Z1200⟩,⟨(R Z1868 u108 108),Z5847,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3488,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5101,Z1359,Z1359⟩,⟨(R u8 Z2043 8),Z6058,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2781,Z6949,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z712 80),Z3688,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1488 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2244 44),Z6260,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u113 Z2921 113),Z7102,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3057 64),Z7497,(R u1 Z40 1)⟩,⟨Z1132,(R (R Z4931 u12 12) u76 76),Z1132,Z1132⟩,⟨(R Z1759 u97 97),Z5584,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6592,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u8 Z262 8),(R u64 Z3276 64),Z7733,(R u8 Z262 8)⟩,⟨Z1242,(R (R Z5003 u12 12) u76 76),Z1242,Z1242⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨Z2660,Z6826,Z2660,Z2660⟩⟩,⟨⟨Z495,Z3538,Z495,Z495⟩,⟨Z1392,(R (R Z5193 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u45 Z2096 45),Z6092,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2822,Z6992,Z2822,Z2822⟩⟩,⟨⟨(R u80 Z806 80),Z3769,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1504 29),(R (R Z5375 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z6404,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2967,Z7124,Z2967,Z2967⟩⟩⟩,⟨⟨⟨Z88,Z3082,Z7540,Z88⟩,⟨Z1148,(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),Z1148,Z1148⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3333,Z7787,Z300⟩,⟨Z1307,(R (R Z5022 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6858,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3591,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1411,Z5255,Z1411,Z1411⟩,⟨Z2179,Z6138,Z2179,Z2179⟩,⟨Z2847,Z7040,Z2847,Z2847⟩⟩,⟨⟨Z927,Z3826,Z927,Z927⟩,⟨(R u93 Z1536 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2988,Z7176,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 (R u93 Z3150 93) 109),Z7597,(R u65 Z126 65)⟩,⟨Z1180,(R (R Z4965 u12 12) u76 76),Z1180,Z1180⟩,⟨(R u44 Z1836 44),Z5752,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2577 49),Z6721,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3417,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,(R (R Z5047 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u39 Z1995 39),Z6014,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2762,Z6893,Z2762,Z2762⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3639,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u76 76),Z5311,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2209,Z6196,Z2209,Z2209⟩,⟨Z2872,Z7082,Z2872,Z2872⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z3875,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),Z5420,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z6486,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3015,Z7320,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3045,Z7353,(R u65 Z19 65)⟩,⟨Z1116,(R (R Z4918 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1733 u33 33),Z5507,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u109 Z2421 109),Z6554,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3263,Z7661,(R u65 Z226 65)⟩,⟨Z1205,(R (R Z4989 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5852,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2628,Z6797,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3495,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨Z2067,Z6066,Z2067,Z2067⟩,⟨Z2785,Z6954,Z2785,Z2785⟩⟩,⟨⟨(R Z745 u16 16),Z3729,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 Z2253 44),Z6284,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u113 Z2934 113),Z7108,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3061,Z7514,(R u1 Z44 1)⟩,⟨Z1136,(R (R Z4935 u12 12) u76 76),Z1136,Z1136⟩,⟨(R Z1763 u97 97),Z5606,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2511 113),Z6610,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,(R u64 Z3280 64),Z7738,Z282⟩,⟨(R Z1251 u72 72),(R (R Z5008 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1948,Z5907,Z1948,Z1948⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨Z505,Z3547,Z505,Z505⟩,⟨Z1396,(R (R Z5205 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z6107,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z7003,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3795,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5379 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6416,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2972,Z7139,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3100 u128 128),Z7544,(R u1 Z92 1)⟩,⟨Z1158,(R (R Z4952 u12 12) u76 76),Z1158,Z1158⟩,⟨(R u44 Z1823 44),Z5737,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2550 113),Z6681,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3341,Z7806,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1316,(R (R Z5027 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1972,Z5986,Z1972,Z1972⟩,⟨Z2734,Z6870,Z2734,Z2734⟩⟩,⟨⟨Z554,Z3613,Z554,Z554⟩,⟨Z1417,Z5268,Z1417,Z1417⟩,⟨(R Z2184 u108 108),Z6150,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2853,Z7049,Z2853,Z2853⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z3843,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1555 29),(R (R Z5406 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6458,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2992,Z7209,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3183,Z7603,(R u65 Z130 65)⟩,⟨Z1184,(R (R Z4969 u12 12) u76 76),Z1184,Z1184⟩,⟨Z1847,Z5771,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6726,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3451,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1345,(R (R Z5052 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u39 Z2000 39),Z6022,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2769,Z6905,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3647,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z6212,Z2231,Z2231⟩,⟨Z2879,Z7086,Z2879,Z2879⟩⟩,⟨⟨(R Z988 u81 81),Z3881,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1593 93),Z5434,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6502,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3023,Z7324,Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3049,Z7366,(R u65 Z25 65)⟩,⟨Z1120,(R (R Z4922 u12 12) u76 76),Z1120,Z1120⟩,⟨(R Z1737 u33 33),Z5539,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6570,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3268 64),Z7680,(R u65 Z239 65)⟩,⟨(R u8 Z1215 8),(R (R Z4993 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1917 109),Z5863,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2645,Z6802,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3503,Z459,Z459⟩,⟨Z1380,Z5150,Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),Z6072,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2796,Z6962,Z2796,Z2796⟩⟩,⟨⟨Z750,Z3735,Z750,Z750⟩,⟨(R u93 Z1496 93),(R (R Z5360 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6368,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2947,Z7113,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u44 Z3066 44),Z7526,(R u65 Z64 65)⟩,⟨Z1140,(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),Z1140,Z1140⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨Z2522,Z6620,Z2522,Z2522⟩⟩,⟨⟨Z292,(R u64 Z3284 64),Z7760,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨(R Z2677 u84 84),Z6843,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z509 u76 76),Z3572,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨(R u44 Z2138 44),Z6120,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2839 u103 103),Z7011,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3811,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2978,Z7146,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3104 u108 108) u128 128),Z7569,(R u1 Z102 1)⟩,⟨Z1170,(R (R Z4956 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3357,Z7844,(R u39 Z320 39)⟩,⟨Z1327,(R (R Z5038 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1976,Z5994,Z1976,Z1976⟩,⟨Z2749,Z6876,Z2749,Z2749⟩⟩,⟨⟨Z558,Z3617,Z558,Z558⟩,⟨(R (R Z1438 u12 12) u20 20),Z5283,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2188 u108 108),Z6160,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z2857 64),Z7057,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z953,Z3854,Z953,Z953⟩,⟨(R u29 Z1565 29),(R (R Z5410 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6470,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2996,Z7278,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3207 u128 128),Z7625,(R (R Z165 u12 12) u20 20)⟩,⟨Z1191,(R (R Z4975 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1854,Z5786,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6738,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3456,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1349,(R (R Z5056 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u39 Z2032 39),Z6034,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2773,Z6918,Z2773,Z2773⟩⟩,⟨⟨(R Z693 u16 16),Z3672,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5323 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z6224,Z2235,Z2235⟩,⟨(R Z2888 u128 128),Z7092,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u64 Z1624 64),Z5461,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6516,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3029,Z7329,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u64 Z3053 64),Z7383,(R u1 Z36 1)⟩,⟨Z1125,(R (R Z4926 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1755,Z5549,Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6582,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z251 8),(R u64 Z3272 64),Z7694,(R u8 Z251 8)⟩,⟨(R Z1223 u20 20),(R (R Z4999 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1931,Z5867,Z1931,Z1931⟩,⟨(R Z2652 u20 20),Z6820,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z483 u12 12),Z3528,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1386,Z5187,Z1386,Z1386⟩,⟨(R Z2082 u72 72),Z6082,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2815,Z6973,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z758 80),Z3756,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1500,(R (R Z5370 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6372,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2959,Z7118,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3070 64),Z7534,(R u65 Z68 65)⟩,⟨Z1144,(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),Z1144,Z1144⟩,⟨(R (R Z1813 u97 97) u103 103),Z5716,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2526 49),Z6656,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3320,Z7771,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5964,Z1961,Z1961⟩,⟨Z2681,Z6851,Z2681,Z2681⟩⟩,⟨⟨Z528,Z3582,Z528,Z528⟩,⟨Z1407,Z5240,Z1407,Z1407⟩,⟨(R u44 Z2152 44),Z6130,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2843,Z7027,Z2843,Z2843⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z3818,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1532 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,Z7159,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 (R u29 Z3124 29) 45),Z7579,(R u65 Z116 65)⟩,⟨Z1175,(R (R Z4961 u12 12) u76 76),Z1175,Z1175⟩,⟨(R u44 Z1832 44),Z5748,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2558 113),Z6714,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3395,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1332,(R (R Z5043 u12 12) u76 76),Z1332,Z1332⟩,⟨(R u39 Z1987 39),Z6006,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2755,Z6888,Z2755,Z2755⟩⟩,⟨⟨(R Z562 u76 76),Z3632,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1446,Z5307,Z1446,Z1446⟩,⟨(R u44 Z2196 44),Z6186,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2863,Z7062,Z2863,Z2863⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z3861,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6478,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3000,Z7310,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R u64 Z3216 64),Z7643,(R (R Z191 u76 76) u84 84)⟩,⟨Z1196,(R (R Z4979 u12 12) u76 76),Z1196,Z1196⟩,⟨Z1863,Z5814,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6755,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3463,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1355,(R (R Z5087 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u39 Z2038 39),Z6050,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2777,Z6924,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z708 80),Z3680,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1484 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2239 u108 108),Z6246,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2892 u128 128),Z7097,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z4909 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1643,Z5477,Z1643,Z1643⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3033,Z7335,Z3033,Z3033⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3042,Z7341,(R u1 Z5 1)⟩,⟨Z1108,(R (R Z4915 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1723,Z5504,Z1723,Z1723⟩,⟨(R u109 Z2411 109),Z6548,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3259 u128 128),Z7655,(R u1 Z206 1)⟩,⟨Z1201,(R (R Z4985 u12 12) u76 76),Z1201,Z1201⟩,⟨(R Z1869 u108 108),Z5848,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2616 113),Z6771,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3489,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨(R u8 Z2045 8),Z6060,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,Z6950,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z713 80),Z3719,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1489 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2245 44),Z6264,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u113 Z2927 113),Z7103,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R u44 Z3058 44) 64),Z7503,(R u1 Z41 1)⟩,⟨Z1133,(R (R Z4932 u12 12) u76 76),Z1133,Z1133⟩,⟨(R Z1760 u97 97),Z5586,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2506 113),Z6596,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z263 8),(R u64 Z3277 64),Z7735,(R u8 Z263 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5005 u12 12) u76 76),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨Z2662,Z6829,Z2662,Z2662⟩⟩,⟨⟨Z502,Z3540,Z502,Z502⟩,⟨Z1393,(R (R Z5194 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u109 Z2110 109),Z6096,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6995,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z807 80),Z3773,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1505 29),(R (R Z5376 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6408,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2968,Z7128,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3087,Z7541,(R u1 Z89 1)⟩,⟨Z1149,(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),Z1149,Z1149⟩,⟨(R u44 Z1820 44),Z5732,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3335,Z7788,(R u8 Z302 8)⟩,⟨Z1309,(R (R Z5023 u12 12) u76 76),Z1309,Z1309⟩,⟨Z1968,Z5980,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6859,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3594,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨(R u64 Z2849 64),Z7041,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z928,Z3829,Z928,Z928⟩,⟨Z1552,(R (R Z5403 u20 20) u84 84),Z1552,Z1552⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z2989,Z7205,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 (R u93 Z3151 93) 109),Z7599,(R u65 Z127 65)⟩,⟨Z1181,(R (R Z4966 u12 12) u76 76),Z1181,Z1181⟩,⟨Z1837,Z5754,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6722,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3422,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1342,(R (R Z5049 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u39 Z1996 39),Z6016,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2763,Z6895,Z2763,Z2763⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3641,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2215,Z6200,Z2215,Z2215⟩,⟨Z2873,Z7083,Z2873,Z2873⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z3877,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z5422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z6488,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,Z7321,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3046,Z7357,(R u65 Z20 65)⟩,⟨Z1117,(R (R Z4919 u12 12) u76 76),Z1117,Z1117⟩,⟨(R Z1734 u33 33),Z5508,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2424 109),Z6556,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3265 64),Z7663,(R u65 Z227 65)⟩,⟨(R u8 Z1209 8),(R (R Z4990 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5857,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2639,Z6798,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z447 65),Z3496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨Z2068,Z6068,Z2068,Z2068⟩,⟨Z2786,Z6957,Z2786,Z2786⟩⟩,⟨⟨(R Z746 u16 16),Z3730,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2254 44),Z6354,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u113 Z2939 113),Z7109,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u44 Z3062 44),Z7522,(R u1 Z45 1)⟩,⟨Z1137,(R (R Z4936 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1765,Z5635,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6612,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,(R u64 Z3281 64),Z7742,Z283⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5009 u12 12) u76 76),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1950,Z5935,Z1950,Z1950⟩,⟨Z2671,Z6839,Z2671,Z2671⟩⟩,⟨⟨(R Z506 u76 76),Z3563,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z5206 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z7004,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3797,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z6418,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2973,Z7140,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3101 u108 108) u128 128),Z7553,(R u1 Z99 1)⟩,⟨Z1160,(R (R Z4953 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6682,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3351,Z7810,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1321,(R (R Z5028 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨Z2736,Z6872,Z2736,Z2736⟩⟩,⟨⟨Z555,Z3614,Z555,Z555⟩,⟨Z1420,Z5271,Z1420,Z1420⟩,⟨(R Z2185 u108 108),Z6152,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u64 Z2854 64),Z7054,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z3847,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1556 29),(R (R Z5407 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6460,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2993,Z7215,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z139,Z3202,Z7608,Z139⟩,⟨Z1186,(R (R Z4970 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1848,Z5772,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6729,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3452,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1346,(R (R Z5053 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u39 Z2001 39),Z6024,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2770,Z6908,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3649,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,Z6214,Z2232,Z2232⟩,⟨Z2882,Z7087,Z2882,Z2882⟩⟩,⟨⟨Z1042,Z3882,Z1042,Z1042⟩,⟨(R u93 Z1594 93),Z5445,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),Z6504,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3024,Z7326,Z3024,Z3024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3050,Z7368,(R u65 Z28 65)⟩,⟨Z1121,(R (R Z4923 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1749,Z5540,Z1749,Z1749⟩,⟨(R u80 Z2470 80),Z6572,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z244,(R u64 Z3269 64),Z7688,Z244⟩,⟨Z1216,(R (R Z4995 u12 12) u76 76),Z1216,Z1216⟩,⟨(R (R Z1920 u97 97) u103 103),Z5864,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2649,Z6809,Z2649,Z2649⟩⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,⟨Z1381,Z5162,Z1381,Z1381⟩,⟨(R (R Z2079 u72 72) u103 103),Z6078,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u39 Z2797 39),Z6965,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u80 Z755 80),Z3738,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1497 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6369,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2952,Z7114,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3067,Z7527,(R u65 Z65 65)⟩,⟨Z1141,(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),Z1141,Z1141⟩,⟨Z1800,Z5695,Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6622,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3317,Z7761,Z293⟩,⟨(R u29 Z1267 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1956,Z5958,Z1956,Z1956⟩,⟨(R Z2678 u84 84),Z6845,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z510,Z3574,Z510,Z510⟩,⟨Z1404,Z5229,Z1404,Z1404⟩,⟨(R u44 Z2140 44),Z6122,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2840,Z7014,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3813,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5387 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2979,Z7148,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3105,Z7570,(R u1 Z103 1)⟩,⟨Z1171,(R (R Z4957 u12 12) u76 76),Z1171,Z1171⟩,⟨(R u44 Z1829 44),Z5745,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3359,Z7846,Z340⟩,⟨Z1328,(R (R Z5039 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u39 Z1978 39),Z5996,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2750,Z6878,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),Z3618,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5292,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2189,Z6172,Z2189,Z2189⟩,⟨(R u64 Z2858 64),Z7058,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z3855,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5411 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6472,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2997,Z7285,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z3208 u128 128),Z7635,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R (R Z4976 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1856,Z5787,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6739,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3458,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1351,(R (R Z5073 u20 20) u84 84),Z1351,Z1351⟩,⟨(R u39 Z2033 39),Z6036,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2774,Z6919,Z2774,Z2774⟩⟩,⟨⟨(R Z694 u16 16),Z3675,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2236 u108 108),Z6228,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2889,Z7093,Z2889,Z2889⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1627 u16 16),Z5464,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2385 45),Z6520,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3030,Z7330,Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3054,Z7390,(R u1 Z37 1)⟩,⟨Z1127,(R (R Z4927 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1756,Z5550,Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6584,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z256,(R u64 Z3273 64),Z7700,Z256⟩,⟨Z1229,(R (R Z5000 u12 12) u76 76),Z1229,Z1229⟩,⟨Z1936,Z5868,Z1936,Z1936⟩,⟨(R Z2653 u20 20),Z6821,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z485 u12 12),Z3531,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1388,Z5190,Z1388,Z1388⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨Z2817,Z6974,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z759 80),Z3763,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1501 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6382,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2962,Z7119,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u44 Z3071 44) 64),Z7535,(R u65 Z69 65)⟩,⟨Z1145,(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),Z1145,Z1145⟩,⟨(R (R Z1814 u97 97) u103 103),Z5721,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2527 49),Z6660,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3323,Z7774,(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5966,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6852,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3585,Z531,Z531⟩,⟨Z1408,Z5241,Z1408,Z1408⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨Z2844,Z7028,Z2844,Z2844⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z3820,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2985,Z7163,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 (R u29 Z3125 29) 45),Z7588,(R u65 Z117 65)⟩,⟨Z1177,(R (R Z4962 u12 12) u76 76),Z1177,Z1177⟩,⟨(R u44 Z1833 44),Z5749,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2574,Z6715,Z2574,Z2574⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3397,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R (R Z5044 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u39 Z1989 39),Z6008,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2756,Z6889,Z2756,Z2756⟩⟩,⟨⟨(R Z563 u76 76),Z3633,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1452,Z5308,Z1452,Z1452⟩,⟨(R u44 Z2197 44),Z6188,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2867,Z7063,Z2867,Z2867⟩⟩,⟨⟨(R Z962 u17 17),Z3866,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1580 93),(R (R Z5415 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6480,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3005,Z7311,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3237,Z7644,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1197,(R (R Z4980 u12 12) u76 76),Z1197,Z1197⟩,⟨(R Z1865 u108 108),Z5815,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),Z6758,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3464,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6052,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2778,Z6930,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z709 80),Z3682,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1485 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2240 u108 108),Z6248,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2893,Z7098,Z2893,Z2893⟩⟩,⟨⟨Z1095,(R (R Z4910 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u80 Z1646 80),Z5478,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6536,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3034,Z7337,Z3034,Z3034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3043,Z7344,(R u1 Z9 1)⟩,⟨Z1111,(R (R Z4916 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1729,Z5505,Z1729,Z1729⟩,⟨(R u109 Z2412 109),Z6550,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z207 1),(R Z3260 u128 128),Z7657,(R u1 Z207 1)⟩,⟨Z1203,(R (R Z4987 u12 12) u76 76),Z1203,Z1203⟩,⟨(R Z1870 u108 108),Z5849,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2617 113),Z6774,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3491,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5135,Z1362,Z1362⟩,⟨(R u8 Z2046 8),Z6062,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,Z6951,Z2783,Z2783⟩⟩,⟨⟨Z722,Z3725,Z722,Z722⟩,⟨(R u93 Z1490 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2247 44),Z6272,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u113 Z2928 113),Z7104,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3059 64),Z7504,(R u1 Z42 1)⟩,⟨Z1134,(R (R Z4933 u12 12) u76 76),Z1134,Z1134⟩,⟨(R Z1761 u97 97),Z5604,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2507 113),Z6606,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,(R u64 Z3278 64),Z7736,Z267⟩,⟨(R Z1249 u84 84),(R (R Z5006 u12 12) u76 76),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1946,Z5883,Z1946,Z1946⟩,⟨Z2665,Z6830,Z2665,Z2665⟩⟩,⟨⟨Z503,Z3542,Z503,Z503⟩,⟨Z1394,(R (R Z5196 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z6102,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6996,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z813 80),Z3793,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1506 29),(R (R Z5377 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2969,Z7131,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3093,Z7542,(R u1 Z90 1)⟩,⟨Z1154,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),Z1154,Z1154⟩,⟨Z1821,Z5734,Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z6678,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3337,Z7789,(R u8 Z303 8)⟩,⟨Z1310,(R (R Z5025 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1969,Z5982,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z538,Z3595,Z538,Z538⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2182,Z6146,Z2182,Z2182⟩,⟨(R u64 Z2851 64),Z7044,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z3830,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1553,(R (R Z5404 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6456,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2990,Z7206,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3158,Z7600,(R u65 Z128 65)⟩,⟨Z1182,(R (R Z4967 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u44 Z1838 44),Z5760,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2579 49),Z6723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3427,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1343,(R (R Z5050 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z6018,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2764,Z6896,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3642,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5316 u20 20) u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2229,Z6202,Z2229,Z2229⟩,⟨Z2876,Z7084,Z2876,Z2876⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z3879,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z5424,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z6496,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3020,Z7322,Z3020,Z3020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3047,Z7362,(R u65 Z21 65)⟩,⟨Z1118,(R (R Z4920 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z1735 u33 33),Z5532,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3266 64),Z7665,(R u65 Z232 65)⟩,⟨Z1210,(R (R Z4991 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u109 Z1905 109),Z5859,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2640,Z6800,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z452 65),Z3498,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1374,Z5146,Z1374,Z1374⟩,⟨Z2070,Z6069,Z2070,Z2070⟩,⟨Z2787,Z6959,Z2787,Z2787⟩⟩,⟨⟨(R Z747 u16 16),Z3732,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2259 44),Z6362,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2942,Z7110,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3063 64),Z7523,(R u65 Z62 65)⟩,⟨Z1138,(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),Z1138,Z1138⟩,⟨(R u39 Z1770 39),Z5647,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2515 113),Z6614,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,(R u64 Z3282 64),Z7743,Z290⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5010 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1951,Z5938,Z1951,Z1951⟩,⟨Z2675,Z6840,Z2675,Z2675⟩⟩,⟨⟨(R Z507 u76 76),Z3564,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1401,Z5212,Z1401,Z1401⟩,⟨(R Z2133 u97 97),Z6116,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2837 u103 103),Z7007,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3799,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5381 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z6420,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2975,Z7141,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3102 u108 108),Z7559,(R u1 Z100 1)⟩,⟨Z1167,(R (R Z4954 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u44 Z1826 44),Z5740,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2552 113),Z6683,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3352,Z7834,Z314⟩,⟨Z1322,(R (R Z5036 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1974,Z5990,Z1974,Z1974⟩,⟨Z2742,Z6874,Z2742,Z2742⟩⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨Z1426,Z5276,Z1426,Z1426⟩,⟨(R Z2186 u108 108),Z6154,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z2855 64),Z7055,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z934 u81 81),Z3850,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1557 29),(R (R Z5408 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6462,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2994,Z7242,Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z141,(R Z3205 u128 128),Z7610,Z141⟩,⟨Z1187,(R (R Z4972 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1850,Z5780,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6735,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3454,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1347,(R (R Z5054 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z6030,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2771,Z6909,Z2771,Z2771⟩⟩,⟨⟨Z671,Z3651,Z671,Z671⟩,⟨(R u29 Z1471 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2233,Z6216,Z2233,Z2233⟩,⟨Z2885,Z7089,Z2885,Z2885⟩⟩,⟨⟨(R u29 Z1044 29),Z3885,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1595 93),Z5454,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3026,Z7327,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3051,Z7371,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1122,(R (R Z4924 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1750,Z5545,Z1750,Z1750⟩,⟨(R u80 Z2476 80),Z6578,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z247,(R u64 Z3270 64),Z7692,Z247⟩,⟨(R u8 Z1217 8),(R (R Z4996 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨(R Z2650 u20 20),Z6813,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z481 u12 12),Z3506,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R (R Z2080 u72 72) u103 103),Z6080,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u39 Z2807 39),Z6966,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u80 Z756 80),Z3739,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1498 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6370,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2953,Z7115,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u44 Z3068 44),Z7531,(R u65 Z66 65)⟩,⟨Z1142,(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨Z1811,Z5702,Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3318,Z7763,(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R Z2679 u84 84),Z6848,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3575,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1405,Z5231,Z1405,Z1405⟩,⟨(R u44 Z2150 44),Z6124,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2841,Z7022,Z2841,Z2841⟩⟩,⟨⟨Z883,Z3814,Z883,Z883⟩,⟨(R u93 Z1530 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2982,Z7150,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u45 (R u29 Z3115 29) 45),Z7572,(R u1 Z104 1)⟩,⟨Z1172,(R (R Z4959 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6704,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z3392,Z343,Z343⟩,⟨Z1329,(R (R Z5040 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u39 Z1983 39),Z5998,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2753,Z6885,Z2753,Z2753⟩⟩,⟨⟨(R Z560 u76 76),Z3619,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,Z5295,Z1440,Z1440⟩,⟨(R u44 Z2191 44),Z6178,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2859,Z7059,Z2859,Z2859⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z3856,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5412 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6474,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2998,Z7307,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3209,Z7637,(R (R Z189 u72 72) u76 76)⟩,⟨Z1194,(R (R Z4977 u12 12) u76 76),Z1194,Z1194⟩,⟨Z1857,Z5808,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6740,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3460,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1353,(R (R Z5078 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6038,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2775,Z6920,Z2775,Z2775⟩⟩,⟨⟨(R Z695 u16 16),Z3677,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z6242,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2890 u128 128),Z7095,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1637,Z5466,Z1637,Z1637⟩,⟨(R u45 Z2386 45),Z6524,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3031,Z7333,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u44 Z3055 44),Z7492,(R u1 Z38 1)⟩,⟨Z1128,(R (R Z4928 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1757,Z5558,Z1757,Z1757⟩,⟨(R u49 Z2495 49),Z6586,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z260 8),(R u64 Z3274 64),Z7703,(R u8 Z260 8)⟩,⟨Z1231,(R (R Z5001 u12 12) u76 76),Z1231,Z1231⟩,⟨Z1937,Z5869,Z1937,Z1937⟩,⟨(R Z2654 u20 20),Z6823,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z491,Z3533,Z491,Z491⟩,⟨Z1390,Z5191,Z1390,Z1390⟩,⟨(R u45 Z2084 45),Z6086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z6976,Z2818,Z2818⟩⟩,⟨⟨Z767,Z3765,Z767,Z767⟩,⟨(R u29 Z1502 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6386,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2965,Z7120,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u44 Z3072 44),Z7536,(R u65 Z70 65)⟩,⟨Z1146,(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),Z1146,Z1146⟩,⟨(R Z1815 u97 97),Z5722,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2528 49),Z6664,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3324,Z7782,Z298⟩,⟨(R u93 Z1293 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5968,Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3586,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1409,Z5244,Z1409,Z1409⟩,⟨Z2170,Z6134,Z2170,Z2170⟩,⟨(R u64 Z2845 64),Z7029,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z3823,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5400 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6450,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2986,Z7165,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 (R u93 Z3141 93) 109),Z7592,(R u65 Z118 65)⟩,⟨Z1178,(R (R Z4963 u12 12) u76 76),Z1178,Z1178⟩,⟨Z1834,Z5750,Z1834,Z1834⟩,⟨Z2575,Z6718,Z2575,Z2575⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3399,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1336,(R (R Z5045 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u39 Z1990 39),Z6010,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2757,Z6891,Z2757,Z2757⟩⟩,⟨⟨Z564,Z3635,Z564,Z564⟩,⟨(R (R Z1460 u76 76) u84 84),Z5309,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u44 Z2198 44),Z6192,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2869,Z7064,Z2869,Z2869⟩⟩,⟨⟨Z979,Z3868,Z979,Z979⟩,⟨(R u93 Z1581 93),(R (R Z5416 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6482,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3009,Z7312,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3254,Z7646,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1198,(R (R Z4981 u12 12) u76 76),Z1198,Z1198⟩,⟨(R Z1866 u108 108),Z5816,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2613 113),Z6759,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3465,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6054,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2779,Z6946,Z2779,Z2779⟩⟩,⟨⟨(R u80 Z710 80),Z3683,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1486 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z6252,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z7099,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1099,(R (R Z4911 u12 12) u76 76),Z1099,Z1099⟩,⟨(R u80 Z1649 80),Z5479,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6538,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3035,Z7338,Z3035,Z3035⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3044,Z7351,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1114,(R (R Z4917 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1730,Z5506,Z1730,Z1730⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3261 u128 128),Z7658,(R u65 Z221 65)⟩,⟨(R u8 Z1204 8),(R (R Z4988 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨Z2626,Z6796,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3493,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5136,Z1368,Z1368⟩,⟨(R u8 Z2050 8),Z6064,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2784,Z6953,Z2784,Z2784⟩⟩,⟨⟨Z724,Z3726,Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R Z5348 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2248 44),Z6274,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u113 Z2933 113),Z7105,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u44 Z3060 44),Z7513,(R u1 Z43 1)⟩,⟨Z1135,(R (R Z4934 u12 12) u76 76),Z1135,Z1135⟩,⟨(R Z1762 u97 97),Z5605,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2508 113),Z6608,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,(R u64 Z3279 64),Z7737,Z281⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5007 u12 12) u76 76),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1947,Z5902,Z1947,Z1947⟩,⟨Z2666,Z6834,Z2666,Z2666⟩⟩,⟨⟨Z504,Z3543,Z504,Z504⟩,⟨Z1395,(R (R Z5198 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z6106,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),Z7001,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3794,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1507 29),(R (R Z5378 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6414,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2970,Z7137,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3099 u108 108) u128 128),Z7543,(R u1 Z91 1)⟩,⟨Z1155,(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),Z1155,Z1155⟩,⟨Z1822,Z5735,Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3339,Z7803,(R u8 Z308 8)⟩,⟨Z1315,(R (R Z5026 u12 12) u76 76),Z1315,Z1315⟩,⟨Z1971,Z5984,Z1971,Z1971⟩,⟨Z2731,Z6869,Z2731,Z2731⟩⟩,⟨⟨Z551,Z3596,Z551,Z551⟩,⟨Z1414,Z5265,Z1414,Z1414⟩,⟨(R Z2183 u108 108),Z6148,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2852,Z7045,Z2852,Z2852⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z3839,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z5405 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6457,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2991,Z7207,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3169 64),Z7601,(R u65 Z129 65)⟩,⟨Z1183,(R (R Z4968 u12 12) u76 76),Z1183,Z1183⟩,⟨Z1845,Z5770,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6725,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3430,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1344,(R (R Z5051 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z6020,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2768,Z6903,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3644,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5317 u20 20) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2230,Z6204,Z2230,Z2230⟩,⟨Z2878,Z7085,Z2878,Z2878⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z3880,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z5427,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z6500,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3022,Z7323,Z3022,Z3022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3048,Z7365,(R u65 Z24 65)⟩,⟨Z1119,(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),Z1119,Z1119⟩,⟨(R Z1736 u33 33),Z5538,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u64 Z2449 64),Z6564,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3267 64),Z7676,(R u65 Z233 65)⟩,⟨(R u8 Z1211 8),(R (R Z4992 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1906 109),Z5861,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2642,Z6801,Z2642,Z2642⟩⟩,⟨⟨Z455,Z3500,Z455,Z455⟩,⟨Z1377,Z5148,Z1377,Z1377⟩,⟨Z2073,Z6070,Z2073,Z2073⟩,⟨(R u39 Z2795 39),Z6961,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z748 u16 16),Z3733,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2263 44),Z6366,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u44 Z3064 44) 64),Z7525,(R u65 Z63 65)⟩,⟨Z1139,(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),Z1139,Z1139⟩,⟨(R Z1789 u33 33),Z5650,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6616,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z291,(R u64 Z3283 64),Z7754,Z291⟩,⟨Z1254,(R (R Z5011 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R Z2676 u84 84),Z6842,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3566,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1402,Z5224,Z1402,Z1402⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R Z2838 u103 103),Z7010,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3800,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6428,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2976,Z7143,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3103 u108 108) u128 128),Z7568,(R u1 Z101 1)⟩,⟨Z1169,(R (R Z4955 u12 12) u76 76),Z1169,Z1169⟩,⟨(R u44 Z1827 44),Z5743,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2553 113),Z6684,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3355,Z7835,(R u39 Z316 39)⟩,⟨Z1323,(R (R Z5037 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1975,Z5992,Z1975,Z1975⟩,⟨Z2748,Z6875,Z2748,Z2748⟩⟩,⟨⟨Z557,Z3616,Z557,Z557⟩,⟨(R (R Z1437 u12 12) u20 20),Z5282,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2187,Z6156,Z2187,Z2187⟩,⟨Z2856,Z7056,Z2856,Z2856⟩⟩,⟨⟨Z936,Z3852,Z936,Z936⟩,⟨(R u29 Z1564 29),(R (R Z5409 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6464,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2995,Z7260,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z3206 u128 128),Z7618,(R u8 Z148 8)⟩,⟨Z1190,(R (R Z4973 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1851,Z5783,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6736,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3455,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1348,(R (R Z5055 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨(R Z692 u16 16),Z3671,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2234,Z6220,Z2234,Z2234⟩,⟨(R Z2887 u128 128),Z7091,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6514,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3028,Z7328,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z7375,Z35⟩,⟨Z1124,(R (R Z4925 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1751,Z5547,Z1751,Z1751⟩,⟨(R (R Z2482 u108 108) u128 128),Z6580,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u8 Z249 8),(R u64 Z3271 64),Z7693,(R u8 Z249 8)⟩,⟨(R u8 Z1221 8),(R (R Z4998 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1930,Z5866,Z1930,Z1930⟩,⟨(R Z2651 u20 20),Z6819,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z482 u12 12),Z3527,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1384,Z5164,Z1384,Z1384⟩,⟨(R (R Z2081 u72 72) u103 103),Z6081,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2809,Z6972,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z757 80),Z3741,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1499 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6371,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2958,Z7116,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u44 Z3069 44) 64),Z7533,(R u65 Z67 65)⟩,⟨Z1143,(R (R (R (R Z4942 u12 12) u20 20) u76 76) u84 84),Z1143,Z1143⟩,⟨(R (R Z1812 u97 97) u103 103),Z5705,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2525 49),Z6654,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3319,Z7770,(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5962,Z1960,Z1960⟩,⟨(R Z2680 u84 84),Z6850,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z512,Z3581,Z512,Z512⟩,⟨Z1406,Z5236,Z1406,Z1406⟩,⟨(R u44 Z2151 44),Z6128,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u64 Z2842 64),Z7023,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z3816,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1531 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2983,Z7158,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3121 29) 45),Z7576,(R u65 Z115 65)⟩,⟨Z1173,(R (R Z4960 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1831,Z5747,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6713,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3393,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,(R (R Z5041 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z1984 39),Z6000,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2754,Z6887,Z2754,Z2754⟩⟩,⟨⟨(R Z561 u76 76),Z3620,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1443,Z5300,Z1443,Z1443⟩,⟨(R u44 Z2193 44),Z6184,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u64 Z2860 64),Z7060,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z3857,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5413 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6476,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2999,Z7308,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3211,Z7641,(R (R Z190 u72 72) u84 84)⟩,⟨Z1195,(R (R Z4978 u12 12) u76 76),Z1195,Z1195⟩,⟨Z1860,Z5811,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6743,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3462,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1354,(R (R Z5081 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6046,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2776,Z6923,Z2776,Z2776⟩⟩,⟨⟨Z696,Z3679,Z696,Z696⟩,⟨(R u29 Z1483 29),(R (R Z5333 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u108 108),Z6244,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2891 u128 128),Z7096,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1640 80),Z5474,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6528,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3032,Z7334,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3056,Z7493,(R u1 Z39 1)⟩,⟨Z1131,(R (R Z4930 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1758,Z5566,Z1758,Z1758⟩,⟨(R u49 Z2496 49),Z6588,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z261 8),(R u64 Z3275 64),Z7725,(R u8 Z261 8)⟩,⟨Z1236,(R (R Z5002 u12 12) u76 76),Z1236,Z1236⟩,⟨Z1940,Z5870,Z1940,Z1940⟩,⟨Z2659,Z6824,Z2659,Z2659⟩⟩,⟨⟨Z492,Z3536,Z492,Z492⟩,⟨Z1391,Z5192,Z1391,Z1391⟩,⟨(R u45 Z2089 45),Z6088,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2820,Z6977,Z2820,Z2820⟩⟩,⟨⟨Z776,Z3767,Z776,Z776⟩,⟨(R u29 Z1503 29),(R (R Z5373 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z6402,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2966,Z7122,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3080,Z7537,(R u65 Z71 65)⟩,⟨Z1147,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),Z1147,Z1147⟩,⟨(R (R Z1817 u97 97) u103 103),Z5723,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2529 49),Z6668,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3328,Z7783,(R Z299 u72 72)⟩,⟨(R Z1304 u81 81),(R (R Z5020 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3589,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1410,Z5245,Z1410,Z1410⟩,⟨Z2171,Z6136,Z2171,Z2171⟩,⟨Z2846,Z7039,Z2846,Z2846⟩⟩,⟨⟨Z926,Z3825,Z926,Z926⟩,⟨(R u93 Z1535 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6451,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2987,Z7175,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 (R u93 Z3147 93) 109),Z7593,(R u65 Z125 65)⟩,⟨Z1179,(R (R Z4964 u12 12) u76 76),Z1179,Z1179⟩,⟨(R u44 Z1835 44),Z5751,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2576 49),Z6719,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3413,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1337,(R (R Z5046 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u39 Z1994 39),Z6012,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2759,Z6892,Z2759,Z2759⟩⟩,⟨⟨Z618,Z3637,Z618,Z618⟩,⟨(R Z1461 u84 84),Z5310,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u44 Z2199 44),Z6194,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2870,Z7066,Z2870,Z2870⟩⟩,⟨⟨Z980,Z3874,Z980,Z980⟩,⟨(R u93 Z1582 93),(R (R Z5417 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6484,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3012,Z7314,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z194,Z3255,Z7652,Z194⟩,⟨Z1199,(R (R Z4982 u12 12) u76 76),Z1199,Z1199⟩,⟨Z1867,Z5840,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3467,Z406,Z406⟩,⟨Z1358,Z5100,Z1358,Z1358⟩,⟨Z2042,Z6056,Z2042,Z2042⟩,⟨Z2780,Z6947,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z711 80),Z3684,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1487 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2243 44),Z6256,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2916,Z7101,Z2916,Z2916⟩⟩,⟨⟨Z1102,(R (R Z4912 u12 12) u76 76),Z1102,Z1102⟩,⟨(R Z1654 u128 128),Z5480,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2398 45),Z6540,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3037,Z7339,Z3037,Z3037⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39389 ok39389)
