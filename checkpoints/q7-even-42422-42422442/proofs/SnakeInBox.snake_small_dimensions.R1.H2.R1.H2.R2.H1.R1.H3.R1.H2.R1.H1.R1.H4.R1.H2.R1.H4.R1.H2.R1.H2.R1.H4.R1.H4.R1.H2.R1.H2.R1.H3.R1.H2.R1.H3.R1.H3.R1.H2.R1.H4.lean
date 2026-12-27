import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 918839886764146752) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200129670) (lf 936833943771676680) (lf 126458200129670) (lf 126458200129670)) (node (lf 140203773485231) (lf 7674584203072756809742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490004103) (lf 138548129792067) (lf 13490004103) (lf 13490004103)) (node (lf 61026049777679) (lf 7084333436405832597532) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 1071941933398343700) (lf 123709085556937) (lf 123709085556937)) (node (lf 113039213253971786519593014) (lf 8781587019075087368230) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 783713206178758790) (lf 864790095440904244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 9150548917749667250206) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975676) (lf 1071984262045827160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782145159) (lf 1008892088102420508) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 7896107283534492270646) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 1108019659154571380) (lf 15906676933) (lf 15906676933)) (lf 3178789))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 954875280852942924) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 698136016963354636) (lf 13490495625) (lf 13490495625)) (node (lf 893009) (lf 7674584206371291693076) (lf 893009) (lf 893009))) (node (node (lf 13624254603) (lf 918820090991370268) (lf 13624254603) (lf 13624254603)) (node (lf 167130062766124) (lf 9297978754052024352796) (lf 167130062766124) (lf 167130062766124)) (node (lf 1744981) (lf 1130533258909286422) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9002947957855609290808) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 954868679756505152) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 7822284272944942678060) (lf 12416639157) (lf 12416639157)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099197104318) (lf 1153055660595642472) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 1134993977180651550) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 9298077853035035983936) (lf 8523341871) (lf 8523341871)) (node (lf 1958119) (lf 7674584199774221926408) (lf 1958119) (lf 1958119)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 1144030863249358932) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1107970729880502284) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528305913909) (lf 140747555405846) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86321394720901) (lf 819744752982736926) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 7822338307344378200092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1130533259848810532) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872496543863466164312) (lf 1153055657374416952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537312389) (lf 136350381572174) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 9298276000423524368428) (lf 2039993) (lf 2039993)) (node (lf 827427) (lf 138004279394392) (lf 827427) (lf 827427)) (lf 3162371)) (node (node (lf 15100797085) (lf 819750799357165614) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 1008918473160114252) (lf 17248559295) (lf 17248559295)) (node (lf 1630363545496281130) (lf 9002947931467330224136) (lf 1630363545496281130) (lf 1630363545496281130)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 109962102702152) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 7822131141761518780444) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027648652) (lf 1130534357884059662) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104664461525) (lf 8560226089090658467876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 1135001675037114412) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1130533259983028262) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284664) (lf 1044949469739286608) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256777044238822162438) (lf 1144037459110920259) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 9150548926545760272430) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 140753058881640) (lf 1876069) (lf 1876069)) (lf 3195149)) (node (node (lf 319523) (lf 963869285968166964) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9150593984532266614870) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127590605) (lf 1153003977374351372) (lf 139104127590605) (lf 139104127590605)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 1008911879311720512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1044920334828765192) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407344877742) (lf 1153022669206519822) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1122437) (lf 711654507528044572) (lf 1122437) (lf 1122437)) (node (lf 131404458746023) (lf 7895990175650529263644) (lf 131404458746023) (lf 131404458746023)) (node (lf 123159329734856) (lf 747682760361295894) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905775538359) (lf 8707908129171172032550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9731956873) (lf 1008905279020490804) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 7527055302971760164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 1130517868833275972) (lf 794709) (lf 794709)) (node (lf 210015244697710) (lf 1099008059235991640) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12416376981) (lf 774706006990356510) (lf 12416376981) (lf 12416376981)) (node (lf 16980091053) (lf 8265060179407863906358) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 1135019265948090444) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 1130493675819008012) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 963859940924637212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 7822284264148849655836) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1107986671322464312) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7822338316140471222316) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621446814) (lf 138002668650576) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304359002305) (lf 1153056760375722092) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 103914386137229) (lf 819749699845537836) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 9150539929242110165056) (lf 17114341567) (lf 17114341567)) (node (lf 1892519) (lf 1153012773199069192) (lf 1892519) (lf 1892519)) (lf 3211577))) (node (node (node (lf 13221798021) (lf 89620802043934) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1144031962760986710) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 698140415144149006) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028083) (lf 1153051257046138902) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112710479126669) (lf 1008893184392585246) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 188024407908374) (lf 140748495478820) (lf 188024407908374) (lf 188024407908374)) (node (lf 13872496542763149099064) (lf 8781587035567761784900) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14295408773) (lf 1008922871206674499) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 819750794927980590) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 138004682096728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 12953313425) (lf 95667175931950) (lf 12953313425) (lf 12953313425)) (node (lf 1153027620231151800) (lf 8265105227498765598796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 1071931485487562760) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 1368199) (lf 112159850332227) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 6641602571436743295004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754050629646) (lf 140754333843470) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 9298276040563618513108) (lf 9076734923155465437220) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9961448981879698046982) (lf 864786796906020910) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 7822194193255813709854) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865737) (lf 1130537658029604902) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072827) (lf 1107999865461997648) (lf 2072827) (lf 2072827))) (node (node (lf 10671546503) (lf 1144052852273938499) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1099008061853302892) (lf 7047258149) (lf 7047258149)) (lf 3293455)) (node (node (lf 1400995) (lf 1144013271063314484) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 9372063005305799114848) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135037413930598604) (lf 828739303156154380) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178841)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 918844284810657864) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1071941932593037320) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976937) (lf 8781587005880947834894) (lf 7449976937) (lf 7449976937))) (node (node (lf 13490069641) (lf 783712101566103580) (lf 13490069641) (lf 13490069641)) (node (lf 1071952929991475342) (lf 7527082315773431414812) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229187940496) (lf 1130511268676403222) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775440087) (lf 9076897053841562697766) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 114908697043081) (lf 900819991971561526) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 696397) (lf 1130531062973005892) (lf 696397) (lf 696397)) (node (lf 1720444884563640382) (lf 1108019656671527000) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220745) (lf 864777999537930270) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 9150593966940080570422) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 639585919782993928) (lf 7047274535) (lf 7047274535)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 123154966773838) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249731208) (lf 936833944040112140) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 1153012774138593302) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797121271134789642) (lf 1116982328255512604) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16308920467) (lf 9298023790048298139676) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319253) (lf 828752501791981604) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 9003056044246666379320) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182981046450943836164) (lf 1008916274136809539) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526453) (lf 1008900880974069804) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490641) (lf 1130533262801600592) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751841) (lf 1153056760912593012) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 157232243326990) (lf 94567664304172) (lf 157232243326990) (lf 157232243326990)) (node (lf 12819226783) (lf 9150593972437638709312) (lf 12819226783) (lf 12819226783)) (node (lf 16712016103) (lf 882780299661443080) (lf 16712016103) (lf 16712016103)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 95668451541038) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 1135043455203901560) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 828747553117241358) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664576181) (lf 7674593222366639472676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835717) (lf 819749701120606252) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 1134992876326469660) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577716439) (lf 1130511269750145062) (lf 16577716439) (lf 16577716439)) (node (lf 141303956300009) (lf 140750642413636) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117110136348821) (lf 1008923975214694486) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 7822320302841473335342) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 17181925464) (lf 1876131) (lf 1876131)) (lf 3482023)) (node (node (lf 12953297041) (lf 1116988374764159022) (lf 12953297041) (lf 12953297041)) (node (lf 97926681115943860034904130) (lf 1008923970718318670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 1188989884648439812) (lf 117658684096598) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709974640019669132) (lf 774704903049543708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 828747553519894548) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298262528114529304756) (lf 1153049058962374692) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938927759) (lf 918829992434565166) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730988573316399126) (lf 8264925058224903012382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691900407449987498056) (lf 140754334040102) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2072701) (lf 9003056057440805912656) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 810733704497758236) (lf 14429642887) (lf 14429642887)) (node (lf 4094074925) (lf 8265060178308352278580) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 140753327317100) (lf 7852564549) (lf 7852564549)) (lf 3277079)) (node (node (lf 10773348923200854310916) (lf 100065222443062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276696404100) (lf 698139315229851656) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9298226494919463764140) (lf 8560226075896518934540) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342681)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 1117002668415320136) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 1107970729612066824) (lf 57730333745161) (lf 57730333745161)) (node (lf 909417) (lf 1153049057485979662) (lf 909417) (lf 909417))) (node (node (lf 1006739467) (lf 819740898585133084) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 7527091322972686172188) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 137998776336406) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 936849883469054008) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1204243) (lf 1116992771199623222) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 7527091331768779194412) (lf 66524816023605) (lf 66524816023605)) (node (lf 630813) (lf 1130534361507938372) (lf 630813) (lf 630813)) (node (lf 141304358887615) (lf 9003074085033454960744) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101165137297544) (lf 954849992085504030) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 8265042170506912530496) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 8707529810309797806088) (lf 16577798375) (lf 16577798375)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279761125512) (lf 963886878154211412) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128656552321162) (lf 1062934733606715404) (lf 128656552321162) (lf 128656552321162)) (node (lf 66528306159701) (lf 936831191771381782) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 112709673787531) (lf 1144003926019784732) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864357) (lf 8265042150715703230492) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154714497172) (lf 90170356072484) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528306077785) (lf 9076861034940148318264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14295408787) (lf 1008918473160097859) (lf 14295408787) (lf 14295408787)) (node (lf 16711622837) (lf 8265105209906579554348) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668560) (lf 1130538760359821392) (lf 140752589668560) (lf 140752589668560)) (lf 1157564759124410560)) (node (node (lf 12819095695) (lf 1116987275252531244) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 7822338331533634011208) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 936823495189987336) (lf 15638241481) (lf 15638241481)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 100066498052150) (lf 2617434119) (lf 2617434119)) (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 1062963875027697860) (lf 1044920335231418382) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104933028021) (lf 1153022670682914852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046280383705464964) (lf 963864884029186092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 137999850078246) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283577) (lf 9076861041537218084932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 30238650327059) (lf 1117015863829921888) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 954858784151945262) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1130534363923857512) (lf 1990891) (lf 1990891)) (lf 3227913)) (node (node (lf 1843393) (lf 864790094165835828) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9298167936022699835476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315497005) (lf 1153051256106614792) (lf 7315497005) (lf 7315497005)) (lf 3457359))) (node (node (node (lf 9731907719) (lf 123154966773827) (lf 9731907719) (lf 9731907719)) (node (lf 3154436111) (lf 9150359765465805717532) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 85222083985428) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 8707745999584586399782) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 711647915559436422) (lf 1135002774548742190) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617327796375) (lf 8265060166213724373022) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 1153051260938453072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118209782145171) (lf 918820095554846748) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 9371954894725486215220) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 1108016360619688046) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 15369347237) (lf 1116992772810670134) (lf 15369347237) (lf 15369347237)) (node (lf 15503908999) (lf 1130494775062216712) (lf 15503908999) (lf 15503908999)) (node (lf 8523735119) (lf 1153049057351761932) (lf 8523735119) (lf 8523735119)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 105562780581952) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436791942) (lf 1130517864806744072) (lf 15436791942) (lf 15436791942)) (node (lf 140203773452463) (lf 7674593210272011567118) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731907717) (lf 139648916652158) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 7379481341585722294300) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724066449) (lf 1098963531162615828) (lf 114912724066449) (lf 114912724066449)) (node (lf 113038991888536552793096246) (lf 1153035864956862502) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 79724190736521) (lf 900818892459933748) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 9150593953745941037086) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 140749837656120) (lf 2056395) (lf 2056395)) (node (lf 1153060609606910140) (lf 1099005860212703320) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7896026205551422750854) (lf 1116978479159509020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 8265042165009354391606) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 140753864188020) (lf 15906676901) (lf 15906676901)) (lf 3195173))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 963882480107700300) (lf 11208532105) (lf 11208532105)) (node (lf 15638077641) (lf 698139315498287116) (lf 15638077641) (lf 15638077641)) (node (lf 860241) (lf 1153035863748902932) (lf 860241) (lf 860241))) (node (node (lf 11476787339) (lf 85767142006812) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9371765730346996776988) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1071941933532561430) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372063017957968363734) (lf 1153035866164822072) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12013723795) (lf 963875884313002048) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 140750642962500) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 1153056760107286632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 1144001176435408926) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 1008911876090347584) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1008923973939626070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 140747891376140) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 8707908120375079010326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95117487743109) (lf 864780749256523806) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 7896125283639350624284) (lf 134702591025331) (lf 134702591025331)) (node (lf 188024407916631) (lf 1071946881670430756) (lf 188024407916631) (lf 188024407916631)) (node (lf 13872496543863466164280) (lf 936856480538820676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147990677) (lf 138546787237955) (lf 12147990677) (lf 12147990677)) (node (lf 499763) (lf 7822230230848925761582) (lf 499763) (lf 499763)) (node (lf 942183) (lf 129752774836312) (lf 942183) (lf 942183)) (lf 3195139)) (node (node (lf 1302673) (lf 864786795630952494) (lf 1302673) (lf 1302673)) (node (lf 12953559225) (lf 8265096220299510841420) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 1153035862943596552) (lf 16040960235) (lf 16040960235)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 109960827043907) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 8264852999531353325596) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 1098963530759962638) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 8707800041680603316260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25840603750411) (lf 1144008874291871788) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 9298275991627431346204) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 1071947981182058534) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933496) (lf 1062963868517204048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546515) (lf 1135043456478969976) (lf 10671546515) (lf 10671546515)) (node (lf 2056363) (lf 9150593962542034059310) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 140754334580840) (lf 7315726437) (lf 7315726437)) (lf 3244301)) (node (node (lf 352291) (lf 1008905282241953844) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 9298167937122211463254) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127590573) (lf 7674584201973245181964) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 1116998270368809024) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 1130531058946473992) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017663150) (lf 7674728318260832927758) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13490004101) (lf 774708756574732316) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912656949392) (lf 1130494776001740822) (lf 114912656949392) (lf 114912656949392)) (node (lf 140204444672231) (lf 1153049059096592422) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 114908697059465) (lf 1116991674574110772) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076626847213796245654) (lf 7822203208151649861676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 107762542116932) (lf 794701) (lf 794701)) (node (lf 1720444884563640382) (lf 1108015258624950360) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237129) (lf 783713206245113886) (lf 1237129) (lf 1237129)) (node (lf 16980091037) (lf 9371864823832450269238) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1144026465202847820) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 747682759690207244) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 9076861015148939018260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 963856087936163868) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 7896071240443822080028) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486509076) (lf 140747891458070) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 140749837107256) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 8265060173910305767468) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 1044949473161969744) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 9076897093423981297774) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 846763051944411276) (lf 864785696119324716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 9298113881832055013440) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 828737104132898824) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 7231862348606289805445) (lf 86871082819614) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1117015862554853472) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1130485979371716622) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641320661) (lf 1153052356557783062) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 112711552868493) (lf 1134993975838007326) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025317) (lf 9371864809538799108124) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 140754334023716) (lf 16577650899) (lf 16577650899)) (node (lf 141303956300021) (lf 1153035866970128452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14295670933) (lf 1117009263874179139) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 134150821412952) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 1286289) (lf 954858788178526254) (lf 1286289) (lf 1286289)) (node (lf 565315) (lf 9150593979034708475980) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 140746615881736) (lf 16040943787) (lf 16040943787)) (lf 3227973))) (node (node (node (lf 1122313) (lf 9664315459) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 6715389547731715719196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1504262754050629646) (lf 738675560972320788) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 9298276040563618513076) (lf 1153035864822644772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9961593105863866925062) (lf 900815587817930787) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 8264916051025648255006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769417) (lf 1107976778201088038) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 140751447720016) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 711654512695427100) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 1130537662727225452) (lf 7852630117) (lf 7852630117)) (lf 3178773)) (node (node (lf 1466531) (lf 864791193677463606) (lf 1466531) (lf 1466531)) (node (lf 1026937276964864197) (lf 9372081019704308629600) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1135037413930598572) (lf 1153022669072302092) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 109960827093064) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 1130534357481406472) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976913) (lf 1153035863346249742) (lf 7449976913) (lf 7449976913))) (node (node (lf 13490069641) (lf 810737553593761820) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260750) (lf 8264952078723155656732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 936833944711200790) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440055) (lf 1153055656166457382) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14026940557) (lf 1008906383028650038) (lf 14026940557) (lf 14026940557)) (node (lf 35737953558581) (lf 7822230229749414133804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1024085) (lf 1062957274601717828) (lf 1024085) (lf 1024085)) (node (lf 141304358953199) (lf 140753863868504) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1515669) (lf 900806796556959774) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 9298167919530025418806) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 8707502788712033533960) (lf 7449927719) (lf 7449927719)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 136349106503758) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772262603) (lf 85221547114508) (lf 15772262603) (lf 15772262603)) (node (lf 16309182643) (lf 1153022669743390742) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797121271134789636) (lf 1116978477548462108) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8929043885775664726162) (lf 9371810766343270563868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 882795697320525860) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295513) (lf 9076843020541638803512) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981059645083369476) (lf 954875276826345539) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 8265096202707324796972) (lf 12953526453) (lf 12953526453)) (node (lf 15101321425) (lf 1071971070926241872) (lf 15101321425) (lf 15101321425)) (lf 141304224751809)) (node (node (lf 157234323775510) (lf 954857688666898476) (lf 157234323775510) (lf 157234323775510)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 15638257865) (lf 8560172030501967134728) (lf 15638257865) (lf 15638257865)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 95667175841838) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 1144050654458658936) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 882790748645785614) (lf 114912724033677) (lf 114912724033677)) (node (lf 134706483601589) (lf 1153012775078117412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112711552966797) (lf 864785697394393132) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 936839992360697894) (lf 14967038103) (lf 14967038103)) (node (lf 141303956299961) (lf 8707908145663846449220) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117110136283269) (lf 1008923970718318659) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 8265042160611307880494) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 15101075613) (lf 1135002773273673774) (lf 15101075613) (lf 15101075613)) (node (lf 97926090784102505085681668) (lf 1117015860944044110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792478797) (lf 8781713103371979554824) (lf 68726792478797) (lf 68726792478797)) (lf 3375433))) (node (node (node (lf 1188989884648439812) (lf 117657408553027) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763625100) (lf 7822194192156302082076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 882790749048438804) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040562678857908) (lf 9076861023945032040484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938911371) (lf 1008901984982138926) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 8264952079822667284510) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481672) (lf 882806692436803640) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1711436585663037500) (lf 1153049061915164752) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14429905047) (lf 819740903752515612) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 140754334613612) (lf 7852564517) (lf 7852564517)) (lf 3326231)) (node (node (lf 10773348927598900822020) (lf 954863186225037366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839556) (lf 698140414741495816) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1135037413527748780) (lf 8707800028486463782924) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3162487) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 1135017066924834888) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321028) (lf 1130538755527983112) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 909393) (lf 9076861011850404134926) (lf 909393) (lf 909393))) (node (node (lf 2885804043) (lf 864780749122306076) (lf 2885804043) (lf 2885804043)) (node (lf 385069) (lf 7822239228152575868956) (lf 385069) (lf 385069)) (node (lf 14430134419) (lf 1044920335768289302) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 8560226100085774745656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058262908980) (lf 7822239236948668891180) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1024029) (lf 1098986071620747332) (lf 1024029) (lf 1024029)) (node (lf 9445881521099734106334) (lf 9076861061328427384936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1286299) (lf 963857191340261406) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 9150485886046581620800) (lf 4228309023) (lf 4228309023)) (node (lf 1908967) (lf 1153002877594271752) (lf 1908967) (lf 1908967)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 127555698213000) (lf 1008922874427998292) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679437) (lf 1130533258238197772) (lf 1679437) (lf 1679437)) (node (lf 64329148440629) (lf 1153035863883120662) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 95118293049483) (lf 1144000075715338268) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 9150485866255372320796) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 1044925283906158628) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 1153051259327840312) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 1135019267223158860) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 9150593961442522431532) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 140751448268880) (lf 843877) (lf 843877)) (lf 1157564759124213952)) (node (node (lf 8191210140077751713934) (lf 1135001673762045996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9150503904843137646664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16712016073) (lf 8560226073697495678984) (lf 16712016073) (lf 16712016073)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 100065222352950) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 6641539521041959993372) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 1130531059349127182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905641205973) (lf 7674728330355460833316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7527046286980976582794) (lf 1008900885470511148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002839869819446395028) (lf 9298122869240100470812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 1044926383417786406) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905641238713) (lf 1153051260133146692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30238650327047) (lf 1117015860944044099) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1099005862830047336) (lf 1925283) (lf 1925283)) (lf 3260681)) (node (node (lf 15101075601) (lf 918833289694380084) (lf 15101075601) (lf 15101075601)) (node (lf 117111747322053) (lf 9371954912317672259668) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127639757) (lf 1153052355618258952) (lf 139104127639757) (lf 139104127639757)) (lf 3539279))) (node (node (node (lf 9731907719) (lf 136350381768824) (lf 9731907719) (lf 9731907719)) (node (lf 7449468967) (lf 9297933718055750565916) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 1044920335634071572) (lf 6510223437) (lf 6510223437)) (node (lf 66528440148023) (lf 1153029267886997542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 783705509597364358) (lf 1135002771931029550) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 7896161313535881281566) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1062950677531951160) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 1153055658985029712) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488007) (lf 85771571281948) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 9372080995515052818484) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 1130538762373087342) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 12148056197) (lf 1135007171320184886) (lf 12148056197) (lf 12148056197)) (node (lf 15436792008) (lf 828747552714588168) (lf 15436792008) (lf 15436792008)) (node (lf 8523735087) (lf 9076861010750892507148) (lf 8523735087) (lf 8523735087)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 954868683783176256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 85221278679048) (lf 1646665) (lf 1646665)) (node (lf 139654017663206) (lf 1153012773601722382) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9731907717) (lf 139647641436227) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971431) (lf 7527055294175667142684) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556881) (lf 1107970730417373204) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204444672243) (lf 1062940778773020710) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9731956877) (lf 954862087988478004) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 140754334187576) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703804) (lf 1108013059601662040) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1237141) (lf 1134992877669023772) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 9150485880549023481910) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 140754334679156) (lf 16443547845) (lf 16443547845)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 1008918476381487180) (lf 15637733541) (lf 15637733541)) (node (lf 14027399305) (lf 698140415009931276) (lf 14027399305) (lf 14027399305)) (node (lf 1657385143260479568) (lf 1062930883168370708) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13624270987) (lf 954852741669879836) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 7527136358968959959068) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968363702) (lf 1044936275599753272) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 7527172396562072010796) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002361) (lf 9076870070726705397868) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1279055281468375052) (lf 783720902826508332) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12953575607) (lf 7896161332227578953792) (lf 12953575607) (lf 12953575607)) (node (lf 2023655) (lf 1153011673687425032) (lf 2023655) (lf 2023655)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 89620667826204) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 1117010364996714582) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 140754333827084) (lf 114912724082885) (lf 114912724082885)) (node (lf 112434676557187077582389332) (lf 1153049058022850582) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 112709673787525) (lf 963859941058854942) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 8265060165114212745244) (lf 99517816152213) (lf 99517816152213)) (node (lf 188022394642454) (lf 1098968479434702884) (lf 188022394642454) (lf 188022394642454)) (node (lf 13872496543863466033208) (lf 8560226106682844512324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14295474325) (lf 963886874261880899) (lf 14295474325) (lf 14295474325)) (node (lf 417835) (lf 8264952088618760306734) (lf 417835) (lf 417835)) (node (lf 843843) (lf 138004547862616) (lf 843843) (lf 843843)) (lf 3219847)) (node (node (lf 1581215) (lf 900815592649981998) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9150539935839179931724) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 1044909887320686600) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 1171591) (lf 112159850332195) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 9297870667660967264284) (lf 130303739076749) (lf 130303739076749)) (node (lf 183625824469071) (lf 1107970730014720014) (lf 183625824469071) (lf 183625824469071)) (node (lf 139104664330421) (lf 8781587017975575740452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43432789794827) (lf 1144008871808360492) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424767508519) (lf 9372080982320913285148) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 1130534359494672422) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315186360) (lf 1071971067906162768) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 1144050655733727352) (lf 12282159251) (lf 12282159251)) (node (lf 2056347) (lf 9298167915131978907694) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 1071986464089030764) (lf 7852597349) (lf 7852597349)) (lf 3162383)) (node (node (lf 1351843) (lf 1116991673299042356) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 9372062999808240975958) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497500845) (lf 1153011673955860492) (lf 130307497500845) (lf 130307497500845)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1135012668878323776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 1062934733338279944) (lf 57730333745221) (lf 57730333745221)) (node (lf 139654017630382) (lf 1153029266276384782) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13490004101) (lf 774704902311346204) (lf 13490004101) (lf 13490004101)) (node (lf 855780147877691534) (lf 9150368772665060474908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329734800) (lf 1130504671606538262) (lf 123159329734800) (lf 123159329734800)) (node (lf 140204444672215) (lf 9076861025044543668262) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14026940559) (lf 1135006073083625524) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1024097) (lf 138001863344196) (lf 1024097) (lf 1024097)) (node (lf 210015244697662) (lf 140753326932056) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1515671) (lf 810734804009386014) (lf 1515671) (lf 1515671)) (node (lf 9298023808193998979228) (lf 9150539923744552026166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449944167) (lf 8707493781512778776584) (lf 7449944167) (lf 7449944167)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 116557896908878) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 828747552983023628) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662515) (lf 7674584207470803320854) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217805837) (lf 1008895937198424092) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 140754333909014) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 8707908139066776682552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190509587) (lf 1135012667535679552) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 6510288977) (lf 1130531063778312272) (lf 6510288977) (lf 6510288977)) (node (lf 141304358969537) (lf 1153055660998295662) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1302559) (lf 900814493138354220) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8265105220901695832128) (lf 12819292319) (lf 12819292319)) (node (lf 8121032777) (lf 1153022668803866632) (lf 8121032777) (lf 8121032777)) (lf 3309881))) (node (node (node (lf 1105927) (lf 94568939913260) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1135030261064368224) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 738675560569667598) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 1153055655092715542) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 954848888547295260) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1130504672680280102) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554793) (lf 1044942872669519940) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516339626117) (lf 1135023662652096579) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 135250333057112) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 1581213) (lf 963865987433283630) (lf 1581213) (lf 1581213)) (node (lf 1613893) (lf 9298167931624653324364) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8707908112678497615880) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 145136138895364) (lf 116559172468820) (lf 145136138895364) (lf 145136138895364)) (node (lf 1062944631225090188) (lf 7084324429206577840156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 183625824460814) (lf 747682760227078164) (lf 183625824460814) (lf 183625824460814)) (node (lf 9298276040563618382004) (lf 1062939679261392932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 96216999387275) (lf 900815593925050414) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 9297933719155262193694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987498068) (lf 1130538757541249062) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056435) (lf 8707908152260916215888) (lf 2056435) (lf 2056435))) (node (node (lf 14429708439) (lf 774704907478728732) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1108015261108060268) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 1351717) (lf 900819990696493110) (lf 1351717) (lf 1351717)) (node (lf 954875284611965060) (lf 698134917183275016) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1067481769849749676) (lf 7674728317161321299980) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 954873081829687368) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 1098963530357309448) (lf 48933703852041) (lf 48933703852041)) (node (lf 909421) (lf 1062927584633487374) (lf 909421) (lf 909421))) (node (node (lf 1646729) (lf 810733699330375708) (lf 1646729) (lf 1646729)) (node (lf 1071961176664227982) (lf 9297969746852769595420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130517865746268182) (lf 16309199059) (lf 16309199059)) (node (lf 136905775308983) (lf 7674728341350577111096) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026940553) (lf 1008906378532118582) (lf 14026940553) (lf 14026940553)) (node (lf 66524279136309) (lf 8264952087519248678956) (lf 66524279136309) (lf 66524279136309)) (node (lf 696349) (lf 1130533261996294212) (lf 696349) (lf 696349)) (node (lf 141304358953151) (lf 140753998102616) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416360585) (lf 918821195066474526) (lf 12416360585) (lf 12416360585)) (node (lf 4362592287) (lf 9298276005921082507318) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 9002650693891923230728) (lf 7986798631) (lf 7986798631)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 127555698213028) (lf 138548129792078) (lf 127555698213028) (lf 127555698213028)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 8707745990788493377558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321394720907) (lf 1134996726765027356) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 900805692616146972) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 936838892849070116) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528440295481) (lf 1153049060304551992) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312403) (lf 963882476215304259) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184565) (lf 9150539918246993887276) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 1130534362313244752) (lf 17248821471) (lf 17248821471)) (lf 141304224555201)) (node (node (lf 157234323775502) (lf 963864887921655852) (lf 157234323775502) (lf 157234323775502)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899593) (lf 8707745983091911983112) (lf 136904835899593) (lf 136904835899593)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 98966986424372) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 1144052853481914492) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 936833944174329870) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028069) (lf 7674674287159932289060) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6346382602072256233604) (lf 918828892922937388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936804533563976614036) (lf 9298113862040845713436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577650839) (lf 1130517866820010022) (lf 16577650839) (lf 16577650839)) (node (lf 136905775456441) (lf 1153049061109858372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7822230220957683957892) (lf 1117010363385823299) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 9150485876150976970798) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 1581201) (lf 1144009972528431150) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 1135030259721961550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 9003074032256896827400) (lf 8389501005) (lf 8389501005)) (lf 3457353))) (node (node (node (lf 145140366778374) (lf 123154966773795) (lf 145140366778374) (lf 145140366778374)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 1130511268542185492) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 1153022670817132582) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 1008901980485607470) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 7822284265248361283614) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 936849887965347896) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 8781713142954398154832) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488019) (lf 864776900026302492) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 9150593965840568942644) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1099009161364930670) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 12148121765) (lf 963870385479794742) (lf 12148121765) (lf 12148121765)) (node (lf 15503909065) (lf 738675560167014408) (lf 15503909065) (lf 15503909065)) (node (lf 1957999) (lf 1062926485121859596) (lf 1957999) (lf 1957999)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1144024266179592264) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 140747891343368) (lf 14027399365) (lf 14027399365)) (node (lf 7315726417) (lf 1153052356020912142) (lf 7315726417) (lf 7315726417))) (node (node (lf 9597722763) (lf 864776894858919964) (lf 9597722763) (lf 9597722763)) (node (lf 532527) (lf 8264961085922410414108) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 1130531059885998102) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 8707800052675719594040) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695606) (lf 8264961094718503436332) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099734106302) (lf 1153052362060709992) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302683) (lf 1008893187614048286) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 7822338327135587500096) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 8707538817509052563464) (lf 15638257831) (lf 15638257831)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 127555698196616) (lf 1117009265485086804) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928820162629) (lf 1071941932861472780) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727597867093) (lf 1062931982679998486) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093899) (lf 774708756708950046) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 9298059818845317169180) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154714382484) (lf 1130531060825522212) (lf 134154714382484) (lf 134154714382484)) (node (lf 66528305946681) (lf 1153052358839484472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 117108525670547) (lf 1144026463994478659) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581241) (lf 9298167914032467279916) (lf 1581241) (lf 1581241)) (node (lf 942181) (lf 140754334384208) (lf 942181) (lf 942181)) (lf 1157564758855778496)) (node (node (lf 1302685) (lf 1144008873016803372) (lf 1302685) (lf 1302685)) (node (lf 12953575609) (lf 9150593976835685220424) (lf 12953575609) (lf 12953575609)) (node (lf 1117020816129425608) (lf 8707800026287440527368) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 105564056191040) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 7084261378811794538524) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 1062934733740933134) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905641205941) (lf 1153029267752779812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7527046286980775231620) (lf 1008900880973979692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 9150593952646429409308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1130531060959739942) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 1153055658179723332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 47832447049751) (lf 1135030262339436640) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 8265096203806836424750) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819)) (lf 3293449)) (node (node (lf 1008911880251736208) (lf 98965710815284) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907840344261) (lf 9298276022413756923988) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639725) (lf 1153055654153191432) (lf 139104127639725) (lf 139104127639725)) (lf 3244369))) (node (node (node (lf 1122439) (lf 136349106503747) (lf 1122439) (lf 1122439)) (node (lf 7449468943) (lf 9371720694350722990108) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 1130531059751780372) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 936839987864404006) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206245908618) (lf 1144009973803499566) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968418967) (lf 8265096195010743402526) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 1153060609606975724) (lf 1153056758496673872) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 118208171532423) (lf 954848892573876252) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 7822284278442500816950) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 140753461534830) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 15369412773) (lf 1144014370574942262) (lf 15369412773) (lf 15369412773)) (node (lf 14362935430) (lf 882790748243132424) (lf 14362935430) (lf 14362935430)) (node (lf 7449731119) (lf 1153055654421626892) (lf 7449731119) (lf 7449731119)) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 963875883037933632) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 137997836812296) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712696983726) (lf 828740402667782158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110510650499205) (lf 734173611149213724) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105872015) (lf 7822203199355556839452) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085524113) (lf 140754333892628) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775538391) (lf 140748629147686) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 114908697059469) (lf 1008905283517022260) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 9371954882630858309662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021966727823514) (lf 936856485035114564) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089087) (lf 140753058463832) (lf 2089087) (lf 2089087))) (node (node (lf 10134659209) (lf 1144000076923781148) (lf 10134659209) (lf 10134659209)) (node (lf 12684992669) (lf 7822338321638029361206) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 140753998405750) (lf 16443547813) (lf 16443547813)) (lf 3260709))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 15637880999) (lf 1117004867438575692) (lf 15637880999) (lf 15637880999)) (node (lf 15638012041) (lf 738675560435449868) (lf 15638012041) (lf 15638012041)) (node (lf 7986913395) (lf 140747421188116) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 954848888547205148) (lf 13624500363) (lf 13624500363)) (node (lf 12282405043) (lf 864776895597117468) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 1130537656955863062) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 1098979471933505592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 1008911876090257472) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 7822320301741961707564) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 114359611883600) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002337) (lf 9076897092324469669996) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10537312397) (lf 810742500590780460) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 8265096213702441074752) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927)) (lf 3178809))) (node (node (node (lf 13221666949) (lf 85771571191836) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 1135024763506229334) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 698139315632504846) (lf 130306155323595) (lf 130306155323595)) (node (lf 112434528969722038816768052) (lf 9076861016248450646038) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 95118293082253) (lf 1008895937332641822) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322573461) (lf 9150503880653881835548) (lf 134702322573461) (lf 134702322573461)) (node (lf 1540295949653041174) (lf 1107975678689460260) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 13872496543862660726840) (lf 8707800059272789360708) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12147925125) (lf 1008922875703066708) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371881738282) (lf 7379517380278345973806) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 843811) (lf 130852286480472) (lf 843811) (lf 843811)) (lf 3227907)) (node (node (lf 1843359) (lf 918829991159496750) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9298113888429124780108) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 1062924286098604040) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 1237127) (lf 112161125957708) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 6420241642551826022428) (lf 130304812884109) (lf 130304812884109)) (node (lf 183623811194894) (lf 140747891392526) (lf 183623811194894) (lf 183623811194894)) (node (lf 134705544077493) (lf 9002947946860493013028) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 43433863667727) (lf 819750800632234030) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508503) (lf 7527046288075924013086) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769429) (lf 1098969578946330662) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410180968632) (lf 1098992666073038928) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 1144052854756982908) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 9372062977818008420398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181)) (lf 3244303)) (node (node (lf 1368227) (lf 1135006071808557108) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9298276029010826690656) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127393965) (lf 1153012773467504652) (lf 139104127393965) (lf 139104127393965)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1144019868133081152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1130533257969762312) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144045712696983726) (lf 936826793724870670) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187977) (lf 783715955829489692) (lf 1187977) (lf 1187977)) (node (lf 1071961176664260774) (lf 9297942725255005323292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329702032) (lf 882790749182656534) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204444672183) (lf 1153052357631524902) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9731940489) (lf 864791194952532022) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 7379508371979579588652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794653) (lf 1044942876092203076) (lf 794653) (lf 794653)) (node (lf 210015244632126) (lf 140753461166168) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 12416376969) (lf 819742003264143390) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 9150548930943806783542) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 6051171642093026263048) (lf 7986815079) (lf 7986815079)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 15637717129) (lf 117657408553038) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 882790748511567884) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880275) (lf 1153011674626949142) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797121270128132100) (lf 1008892084880957468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 9150449837458353291292) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 747687708499165220) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393817) (lf 8781695115361749106744) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 46732801187861) (lf 1144019866924638272) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 9298077842039919706156) (lf 16711622839) (lf 16711622839)) (node (lf 193520556769360) (lf 1062963871671484496) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358772929) (lf 1153056760509939822) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1288063580368977934) (lf 918828891647868972) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17114325175) (lf 9150548936441364922432) (lf 17114325175) (lf 17114325175)) (node (lf 13282196222757368004680) (lf 7674728314962298044424) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 94567664214060) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 1144037460319125600) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871693) (lf 747682759824424974) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 1153056754604359702) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112710479093893) (lf 810742501865848876) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915996881045) (lf 1008892084881047580) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 882796796832153638) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 1062957271447437380) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525670533) (lf 1144030862041055299) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548443) (lf 900815588220796974) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 17181139032) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 1843357) (lf 1008901983707070510) (lf 1843357) (lf 1843357)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 8781695088973470040072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 1188989884648439812) (lf 116557896908867) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1062952877763674252) (lf 7527046286976412385308) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 9150688575524852891828) (lf 140748494929956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96216999387271) (lf 900815587818102830) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855638) (lf 783713201815928862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495457864) (lf 140748629696550) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056427) (lf 8781695128555888640080) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 783712106733486108) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 9150485879449511854132) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 1130538762238869612) (lf 7315693605) (lf 7315693605)) (lf 3162391)) (node (node (lf 10773132750418740527108) (lf 918834389206007862) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878649892996) (lf 698136016694919176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1135037413930401964) (lf 936825694213242892) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293529)))) (node (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 1008916277358231624) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 1130537656016338952) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 140747018534926) (lf 7449944145) (lf 7449944145))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7084369465202851627036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 85222218203158) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 1153029269094957112) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936828446616682632) (lf 1116992774085738550) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524816023607) (lf 9297969755648862617644) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024077) (lf 1071964473856475204) (lf 1024077) (lf 1024077)) (node (lf 141304358887647) (lf 8781713156148537688168) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1515657) (lf 86871082909726) (lf 1515657) (lf 1515657)) (node (lf 8523358271) (lf 7822320312737077985344) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 1152999579059339272) (lf 16040927463) (lf 16040927463)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 127554490237064) (lf 139647641436238) (lf 127554490237064) (lf 127554490237064)) (node (lf 15772246155) (lf 1130531059214909452) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 1153029266813255702) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743115) (lf 1134992876326379548) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112082825364) (lf 1130517866685792292) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528440164409) (lf 8781713129760258621496) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12147925139) (lf 1008918477656555596) (lf 12147925139) (lf 12147925139)) (node (lf 1515701) (lf 9298113870836938735660) (lf 1515701) (lf 1515701)) (node (lf 17248821457) (lf 1130537660848177232) (lf 17248821457) (lf 17248821457)) (lf 1157564759124410592)) (node (node (lf 10671546511) (lf 1008900884195442732) (lf 10671546511) (lf 10671546511)) (node (lf 9371810785588483047582) (lf 9372081002112122585152) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712016101) (lf 1153029265873731592) (lf 16712016101) (lf 16712016101)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 98965710725172) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 6346391615862070296604) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 85221681332238) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028053) (lf 9076626836764408348708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7526974222789667537028) (lf 94568939372588) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759972) (lf 9371900838335818137628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 91269867700262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 9003074065242245660740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1135024762163740739) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 8265060175009817395246) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 1071984265065775208) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 1843345) (lf 819754097892048948) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 9371909876321398472788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 9076861008551869251592) (lf 8389500973) (lf 8389500973)) (lf 3359055))) (node (node (node (lf 145140366778372) (lf 123156242235488) (lf 145140366778372) (lf 145140366778372)) (node (lf 3154468903) (lf 8264916049926136627228) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 936833944576983060) (lf 6510223439) (lf 6510223439)) (node (lf 69827109511255) (lf 7674728331454972461094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6420178585566483398790) (lf 1116988376039227438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 8265006123018195828766) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 101165472350264) (lf 1827019) (lf 1827019)) (node (lf 141304224719037) (lf 9076861048134287851600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118208171532435) (lf 900805697045331996) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 9298167918430513791028) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1130537662861443182) (lf 15906709733) (lf 15906709733)) (lf 3359007)) (node (node (lf 11611185285) (lf 1008906381753581622) (lf 11611185285) (lf 11611185285)) (node (lf 14430052487) (lf 747682759421771784) (lf 14430052487) (lf 14430052487)) (node (lf 8523735147) (lf 140746884317196) (lf 8523735147) (lf 8523735147)) (lf 3490145)))) (node (node (node (node (lf 729663413244969092) (lf 3277175) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8486322024707295297670) (lf 112159850348620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 140754333794312) (lf 15638012101) (lf 15638012101)) (node (lf 893033) (lf 1153003977911222292) (lf 893033) (lf 893033))) (node (node (lf 11476770955) (lf 900805692213452828) (lf 11476770955) (lf 11476770955)) (node (lf 532525) (lf 9150404801462079504412) (lf 532525) (lf 532525)) (node (lf 1089988771796639890) (lf 1062934734277804054) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323383) (lf 8781587028970692018232) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013707411) (lf 954868685058244672) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 9297978762848117375020) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 1107993270875504708) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099733975230) (lf 9076897090125446414440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 1116979578671136798) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 8265060184905422045248) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 1153003977105915912) (lf 16577847527) (lf 16577847527)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1135023663994601556) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1098963530625744908) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867061) (lf 1107967979624792086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552835723) (lf 810737553727979550) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 918820091125661724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1062939682415673380) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 9076897063737167347768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 117110136283283) (lf 123151745400899) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 9371954890327439704108) (lf 16711688377) (lf 16711688377)) (node (lf 827459) (lf 127553751547992) (lf 827459) (lf 827459)) (lf 1157563659344150720)) (node (node (lf 10671595665) (lf 810743600102408238) (lf 10671595665) (lf 10671595665)) (node (lf 141300197744825) (lf 9298167929425630068808) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939)) (lf 3473729))) (node (node (node (lf 1122439) (lf 105562780491840) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 7526983236581629083676) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 1071941932995690510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905641074869) (lf 936838888352776228) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7527046286980976582788) (lf 1116987276527599660) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424645268) (lf 9298167905236374257692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 1062940781927301158) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284712) (lf 1153056757691367492) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256632915856606773254) (lf 1135030259721961539) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056371) (lf 8265105211006091182126) (lf 2056371) (lf 2056371)) (node (lf 1089999768121016482) (lf 1130538761970434152) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326217)) (node (node (lf 303139) (lf 954862086713409588) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 9372062998708729348180) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307900154029) (lf 1153056753664835592) (lf 130307900154029) (lf 130307900154029)) (lf 3490133))) (node (node (node (lf 13490004103) (lf 138549405024380) (lf 13490004103) (lf 13490004103)) (node (lf 25841409253391) (lf 6641611578635998052380) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 1062934734143586324) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 113039213253971786519593046) (lf 8560226090190170095654) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 783713206245908614) (lf 819754099167117364) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015642742935) (lf 9150539910550412492830) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 1098979474550980664) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 1062977062656868440) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782210711) (lf 963856091828633628) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 8265006136212335362102) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 15369281669) (lf 900825488254632000) (lf 15369281669) (lf 15369281669)) (node (lf 15436677254) (lf 1130511267736879112) (lf 15436677254) (lf 15436677254)) (node (lf 69826438094895) (lf 1153003977508569102) (lf 69826438094895) (lf 69826438094895)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p30772 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x396c20f83fe835300a40d480771bc7403c3e443d582e610020d4ccb7196a0f2c01483d707aa129403b84a1088638843ae8de3023a1fcc01f87ad003e0c6c04f82b506ce06a40aa509d85c2397c02880750eae1d7c3ae8755105e1edc3f9882d0f921fc43d6876f06360ad484a909b1cd21304843509b8b361a5484cc6cd0802399c20f8e5b212f00a483a509580a2397c188806b2126396c1e5802907ae0f5481984a1094a110c7348e211bc6130401f81610232069c0aa509382ae166c20f8401143212fc0cc84ef02c2072c02384a102320552819c02907ae41d42508e670af240ca848ce5f03ce166c35b86bd1cd2399c2bc86290abe39a42cd8cb7196a100c26584d10a0e1724844508f883e396a846c1e10b2a0ba410742a181f6070c080421f8b3a079c10f8275054217642de841f07aa396a839c1e105c61e3610790730f19422e13c820ca1131854732507d87ae129483e508789de14242785085808e0662841c6d11cd5420627b8458a0ff158c2d7507d830a388283dc27b041941e637a90778bd615643345075879615c425183d6a0e720b43aa8074a0e31a94300855ea0131084804506f80d23e5a836c49309ad41ae31485850abd41a60c88e20a0cf12941eb479185d21e42832c7f30eb90c362d2805f08010c2e18583530619040e01b8103206d3fd60ef8ff4a0c719a415585f28f23078482e47678f2220743b3506183c2083482fd01700e541762c88059041d1b3e31486cf0d4d416e0f0811b05c6083c0b090598f261dc64078770a0af01941ff42df83f6054c16dc2df06960b6a82ac70d20a73cf40d9505182da413e29284d6a09b051425c4673885215ec2de466d8d1e3f2a2f9c6730a9e19b22f7c5f30a9a17ba825c48108c141262c48204a08f12bc28350458c5219aa821c6290b0a19aa09dc589040a04ec0a8801f017a0fca820c3ab060940fe2ae801e9de340ec81f8ef11dc140fe81d8e9a9de31af47784e9d9d363a7c3088e9ca07b1edc40541f183be00b412d81f0a07740ec77386bb1d3140ee35f86b91d4140e60a882d8a06f027406c5035813a007a819c6290cdd40c61d38f8ea05f210c3dac3470f8a1ed2816c2ef107a1e8e41387a2a057167c38986a4a053027406b50278342066c06b5025892a18d240bc82f102d408e04e80f8a04307a4123801e9e230b941074ebf802e157a754cebf0d761ae47544ebf9d7e1afc788501f8f0e20664078818a03b0a9c1b34ea58d621abc752501b869e0d84134501983ce168c2af50178c161d5280ac34f0a0d404e80989e70c7a277a809c63f0c8228fa808c0710f071e0c807c82f0ead403630588029f8300547e0500b848a0a32804c03d07e1401e2af86ed0c5e141a802c04707e1400e0048781105a1d02412c36d07751d3e3a78824a0030f2c1ea4fff8a0a116a7fec1df03e13fee2cb85bc9fef1bb47fb4ff98796159c20483d49fef18ac2834ff5856e15a401881f29fe7159c20685ae9fe30c6c3c6882d0f4d3fbe33287009fdb05b429281ba81bf149c1da872081b7036c00680de9fd70f6c22d4fe98dd6148c350871e9fcf0e7c07381b49fcb1984327855e9fc71ba432b87049fc30ea43904fdf898e3f763f187788e071ba438087030c5215fc2af4745808e0fb23a1c0090e8a1d0a7edc5c908713f560338fd49fb31bac342871f09ea18d27ebcf3b0fe93f5626a85a508053f4e1d987229fa315ec1f54fcf80ee13bc3f6875a9f9b15a40f84fcb875e1c727e4c30909ae0a9c2498154895b12b42834fc783463f1629581dc9f871a0c29e85ae9f83006407c4fbf855e0d9a7dec2a7060d3eee7d687a89f730e141c482049f6f05cc20147238dd61c8a3d5c80f0f553ed60f28049003d3ece24985069f63107c7d34c6198c2317c2834faf8b1201241f747cf8fe61f3a7d6c82f0f053eae25f84ee9f53108c7d3c59b07fd1e2e08f83668e9b1d343c540a9834202a23f6c80f0fd93e9605280f89f4716847d0c5a9051d3e7e0fb801e9f2700640c147779f261dda7cec5f505253e6e2338f4d8ea21dea3eccf4d0fb13e662e186049f2f16a41ff4f9583ce087a7c9c8390fe93e4609c8149003d3e3e12282929f1b16a42014f8b83ce16a410f4f898e561cb43928bb28f971f2c3b1c81d0ec51f5e41c87d68edb203c3b64f878dd21c0a7c2c82f0f911f8641c87e08ea31d443ec47e58ff21f923f1c74f0fc53e0e3e787f30f113e061228f5e8e3b1bac38e4f7f8f9220bc4024f7d833a068407c4f7b853a27127bcc5c30bd53dde122828e9eeb16642de4f738aaa15643024f718a96153430248378b3e1a92408c83710722042409c75110251c262fc87089edf0c3c7b6c35b052d3dae0f481eb06cd3da6122826e9ecf10d42834f658dd20e242f387049ec70e447a7477590661dd27b0c381048a07d47af845504d53d7e0fa838104d13d763dd879d90661e72430c861003d3d6e068820104e13d661f3801e9eaf019c1ff4f55854e3d4e122838106cd3d4614f89ac9e9f0a9417747c38b0a0fc2306c7810c1720b43c640ff8c16154c30640fd81fa004c07f47538ea61f0a7a6c815107d3d2e1d983a70e713d2624984b89e8f1ee47a2c8390eed3d0e2fc83a31e831c3c79fc1b51e7b21043bec7f90ef93cee41c88369e730e041354f37906e20e43dc4f35872a06ca799c43308b1) (ReplayFast.packedGroup 6 0x427436a8e690b2a078417486db1cce189c3558e5f09821a0c40f880f0f26083a84ece610b3601d4202909d1e223682851d01700d9427673080751cbe103c85348018f2e15243db8800a0d3166c7004f579eae38b282dc06709aa10023d7ce610b3601d420287af1ca13fc602c905a8f9339842cd8075080a1f24788c05f07fd380620283fe8f9308cc730859b00ea10143d7c06907fd1e6e1728ff10fd51d9641687648ee7416c834475d90721ebc1a340759cc201d4026806900ce017c7288e2d1b42428c3ae86ab0daa1b6c72f8e691cce0ba42ca84c10c4e1a0c40f8821101e1edc3ad87731e211d7685180651c02017c6d080671c5a01a4728804d1cbe427400082e90eae1d74734882f0fe61f243ca908b0a761e6c853c21f1cb5428e03480651c02017c6d08067009a428a852c5b70abd428e7288e551c5a427e171909c843f166c10f509d83c209e400090170411426e08d84a5006604ca845c1e12115426631486a2a12b009403950938aee097a848c5590c1101d603a8da11cc2423e2cd842707fd403e341900f0f2d420e34a830aa0f3153430450058066129408d83d702c21f1c3b7c82d0edd15062a0853b12330b8c10744a78086129a3f5c1e1123113ce3e484a5105e1fac2794fcf823605827d5c1ad20451e362ab801e8df7014c03946818f9220bc7d5453f8aee010c20f84a788ae0fba168c44d0a0d087e2bd84a6835309d407d40759cc206a42a0853b00ea14fc73482d11ca2087c02982e50f190b4603a8e5f00021d7c3db87f10b3a1aac2b085bb05a2401229fd08300e90bee342855e80eb150429d907900ea158483c8e5f0b360bec1138e5500021d743f987ad0ebe1edc4108e690d6e32dc65a85bd083e396c2b88e670a7e0b847c58e6b005201dc25090331f9d14fe29e853b0d020c7438383b91cd61bd439c42fb8a7641e42a082fb00eb3944029807485f700043ab882f0f92079c2b090791cbe166c65b8cb50b7a107c72d80290ae2399c314855f0b8a171c29f82fb213e0c0626584d10a0d0bee17d830106cd14fe2b0853f0df619ac3348381094217bc21d83d2a0f3398c2b68fb11cb540ce25f8402a01f1edc41047fd905e1ff42a4481b905a206a802ce670dae39aa7d5c75700dd3c460378303800a0582133c01901b906a673082670351087e10f8e5485a310041688faa84cf099c2cd85bb07fd0b4625082d084cf0c0c73482671caa089c72881e100a6165403ac0750eba1fcc3ca820d04ea166c13d907d1cc9099e1818e6900021d743f9879504ce39440f080531233165478842679cbe00043ab882f0f920c0c73486b70b3615dc65b8cb5200a0b847c583ff083e396c1e5802920ea0f5c73384a100ee39aa12fc5c30bd901de48c90790dea099c12f90631e960d9a000c075000201da802c59b0aee1d5c3ae882f0fe61f243d6831b056a16f4802841f0796396a802c59b0aee16f420f8e5b005241d41eb8e67094239ac37a85f28607397c2cd83031ca2014c03a87570eba20bc3f987c90f2a1eb48028e550f36403a802d005211e014c0f0859b0aee0c6c10782b50a8a40cc72d84a7883e16f2181c4a71cbe4244000805100ee38b43ab84d5060620bc3e4909ea123397c2cd857700ea1d5c3af882f0f6e1f243f8908f2122427c25f84ef094216f420f8e5b005241d473383d51cd5424672f80750eaa20b43b7875d0fe61eb43af87b70fe21d5c41787c9062201ac17083031c5a0c6c15a90931cb60f2c819508f8b3615dc35e8e6b1cce0f542de84a1083e396c844c3cb00520f5a83ec5c30c1138862cb8608923341e437a82451ebe17ca1eac6290dea19a20d4ce611cc6397c0d48e5100a60f5472a8075043e1d5c41787c912323e9c20f8e5b079600a41eb84a50f36388473482e9031238b23cdc3cb0f35246602981e10eae1d7441787f30f921e5410785450b2a39a47d3841f1cb61e6e01483d720ea12948198e67059a38821eac0531cbe166c03a87570eba20bc3f987c90f2a0f543cd82e305ca38b473484d521311e6e0f0820f0b2a420c73443d587aa397c02980750eae20bc3e4875d0fe61e543cd87ad20fa38b448c82e51cd2135484f491980a60784107891906362e142ca82b5083e39a48198e5aa0fb397c02980750eae20bc3e4875d0fe61e543cd8755105a1dbc3d6875f0f6e1fc4171831b056a42521eace5f00a601d43ab882f0f921d743f987950f361eb40f0859b05c24274107831b1c5a15142ca82b51cd2426c1ea9033211d1e6e02986ab0d6e39ac734879b200b0b84171909f09aa38b23cdc1e1041e08242c982751cca1c4c07f41a98352129e1138e54843f1b7473541a99cc606a4844821e85a3128c2538e5b200a388210fc21f1c5a397c2cd83ff083e396c01480770eae20bc3e483cb20f9087e0f381a91f16397c2cd8cb7196a014403a87570ebe1d7441787b70fe61f243f8879b1cd642441738e690da2427c25f84ef09e214ac1ff841f0b72396c1e58029206641d4252821f1cce38841dc862905a20b1c39e855f0e2a42861268366a13f166c20086a7083e18a472d90971ccd424602880750eba1fcc3aa882d0ede1eb43af87b70fe21d5c41787c906360ad484a85bb20dd42267318e5f0d561adc35e8e6b1cd2399c314902b211106a672f81e70b360b84848909d1c5a0be417f81a9201f)) (q (ReplayFast.packedGroup 6 0x15d40af82b70fa21d340f9418784aa438a0afc4a507ad00ae0c5802a8267186484d402b9c8e00ac70d805500be04cc78d84270452207474684bf046209e475c82e304121e4c3b88fcf21b904ce02f81330b16436c1ff413380be00ac09984bf02be3e34746415f897e057c81241339c8e04cc74681911c563fc486c415f880a061a099c095215900ae8018f0b005637ec86c81330d561afc35e8f1b1e4e15e42cd85bc8267016c7238133013a057c3d487a71f5a182c3b6830d1e3608a4746805903520822186c30d1ce51db602d82e105c63a3411490d50e971d2c78d415f9ce6057c170876d05c63c6c1148e8c8edb0c4402d85ab046a43543a5430d9fea43720afc31b056e4372099c09d00b608ac111822f1d723a3478d80590b22246417186bf0f26182c3b888031fe63b647da81191f56057a015ce471e1600ac70d8095061a016c0558e7304da00b412a89ad21c23b6486c803d03220c447398e2b02360adc4d381ef05b61e1c2c2876d07e21284099430d832238ac0cb8eb9044608bc7468f1b0b220c347f850e38aea3ff47c183d6a1c3101c2068ef71f523c6a801c427084a083c78d474b8c323c92015d0dd032e00aa3a3c7630e8d00ae0158e470236026402a8eb9200639cc75c8e47044608bc746830b1e360b8c2c8874aa00700ac05581ed03be095415b826d109e400c0f7508f80be423a0c3c421030d426e8578f24801300cc1e5811b0012426a86fc05f1f4d43760c88e2aa1b71094107c6231ded061e76c8f0b1c36015c2c881971d721afc107867f05c638ac0c38e46a1b3065c75c48278e26209a85ec0332179435e5228a4b09b228f286ac28b0b463e52869c3ad0611434608d815ea19f19242af50cd874a0f22865c2a705a943261578fc2a18f09342af50c58252007a861c4c10d05430625983f2a17f154c2f4482d8b3e20b23e5c56d013200bc12c80af0f96400285ec4a507a542ee36b8feca1730ebc1b350b79ee61aa285ac5a1080542ce0d181dc89e713cc3e2420f8ace1afc10750b1827e04a2853c5650d7616ba65ac02f196941de2b883d6a0e315ec1f74b5b8142035a5a4cb5b02ba2d2282ec9dd14660c64501505b8a76400282cc4a51429412625987c2a04b017c1fe500d80be2072804c52703753fe621a80a89edf0eac7b7474b83c2216c65b874b0f293fbe21f90009f9b02842268fda9ec7015c8534ea58b22083265ac43f1ff120e637386290dc920ce2c083ee905f04643a140b5816a007a416cf730d45209e7b98cb4903f165c7cc476781d61d9c10640098eda0022200c5a9080120762cd8400902b038c3a1480f8b3e41c209dc1e502752036029879a8fff013c85347f980a6422a2a0c0590a811fde3568ea48fe7077c7e647ef8dd23fba0f7c1df03dd07ce0ef81f287a30f2c1e843d387960f4a1ecc3cb07b11f7e1898f6284130784104420d83c20832105c1e104151f1620690b087ab1b2c1ea47a58f8a1e923bfc7c50efd1f763fc87f68f6f1fe43ef475f8f6e1d7a3a5c7f30e951f563f987ee8ed31fcc3b447b3902a1f523cfc8270f3d170641985c08e9320cc3a447a190721e823d8c80f103d1e6640e87dc8ec320bc3b04741905a1d022e0c80d0b8115263ff8548868f1ecc1a347498f620d1a121c799048500263a480088e8f1d1c00447418e8200223a5c74b00113fb637a857f20ed3fa62d083fa9fc307948244fc38dda40920f8c56f03e13ee60ce8fec9f171bac7f04e6b83ca3ee2094c19f025118d637686348e371bac38d471f8dd61c7a390c6eb0e4106ae0cd81aa840b079410245cf8dde173a380c6e90e011bfe37486fe8dfb1ba437e42b383d60aca0ddc19d03751c1637487049cd3169482d4e5f875e3fa206fc6eb01bd396e0348f8a9cab114c1f74e5186b60d54183479782fe084407e407580ee062c03a467f881a4032139c73d0cae1cea107c59103c23f0c10740758cfe01dc03a805d0f2e16a4700426d84da0d341394e2d88420ffa03ac67f00e9202e02c81e11f9e416482e47f1881a39aa3b9c5a507fd0c3602f84bf07f901d603b8e2d1ca2016403a85911caa1e5c2028e5f0ee60c3403b47979cbe38b403b80751caa1afc8598e5103c21644171905d0f2e1edc3f8880b1fe616bc72d85610842402425084ef061b12fc260830d1cd142ce85990ad00ed42ce04a8076a16300cc73550af8b420ffa856c05f1f2d42ae2e185e8894f16042534f5587563d52854c43508b932d62cf8cb48cff065c03b453d8a7a19fa83fc5231fa5419e2cf85c30abd40360198ff31efe39aa7e1d00d0b5d39ae1e5856720cd399e01480729ccb06b40ee4e638242141a6d0c1e1050208321ebc3cb07ad32de0f0820e923307842c88918996b1c4c35143d58afe0f5203bd0a91b42397c73380750b5601dc11b48218f6e1d7c000407780ea106400084bf00d201d420c8cb7196a1d7c3db87f1101620847c58e651cd2163c35985af20fe13bc2b085651cc6128403b4e658b523992410c821101601d417082f71cd2163c3598fc29ccf01d42d58e61046d01de7338e6b0db201da854c0750b5608f283dc1e120f5429e2c8908aa13b01942014e6580ea187c30c8e631cd6399481ec5c30e2618127abc5c50a0d39860348f8c8f93170c37a85e88f5f40f43af407580ea1014730859b1eae1ebc02c87c91cc2) (ReplayFast.packedGroup 6 0xac6eb8f1b041e013402880531c8e3a342d1828b1cb643e4201879702660434218420f9e360bd4715820f0e96168413380651c0243e40158dd7083a41da6b7c11f05650bd678d874b0b42099c0328e0108060bd4739802b1bae3c2c6b78ed90052159c03987570eb641947c287ed101241d41eb8f270942161c169911f0d561afc3378eb91e52156431581890c0a1c5c26b511f85ea39cc1698f1b0e96168413380651c0216bc2c88e8d0516088472d911f1d7135be13380651add449e03190d4a0ef41dc76c5107805601cc6eb50fb804e404489242f583da099c3a5802b00ca0bd46fd809d046e0a2c87d42f59e361d2c2d0826700ca38040158dd7004e07b4892823d046e1e2486a906505ea01c40288e469e4b3c943c45103813a43ee08280faa1f30194857509fa22216ba83bcf0b1c37009484a8de30fe135be0998f1a902b12a483b4267902a064c75c8d6f0056375c70d804f04ce3a3487c909f1c8d43e60c28814a1bb026410490d181d21d0e0ac87429adf35bc86e8ed89adf35bc78550498eaa3fee30587fe9adf35bc6fd90491e36443477b90f91ff541260158dd708323fee89382671d1a00ac6eb8e1b0eaa182c7fd87ff1e353fee3ad87ed1ade37ec40a80470e96165c2bd910d1dee43e420f83f109420fec25f84ef0d563fea6b7c815008e099c7468e1b0056375c6b78f1b0b2243448248f270aca3c2c20c86b922361ebc2d750d184ce3a340158dd71ade3c6c2c88e1b080a446c3aa860b009e32dc87d90d11d7142462aa9090a1f7099c746881505c6061472350d1832620526b7c57b102a1d2c2cb8047083e0fc42578d6f09ee3e9c1fd806709ad35be40a857b008e107c1f890ad0e96165c70d802b1bae026401180ab009e35bc6b6845d208e0fec29180ff04ea01b43ab87550ec2182c881912f1d7120561338e8d0056375c70d804f1c5600948838eb900da1d5c40a8f851c8e434429d85911e36019c78590fb22630094207815ea1a3386c0158dd7009e099c7468e2b004a44c240ac7550ede182c3ab81e11fea0b8c08d854504122054868513180da1d54305908a83df0adc0f7512f84ce3a340158dd71c36013c10482e31c8e108c87951079c56441c8978f1aa233162488c512f84ce3a340158dd7004a386c02790a31ec5441e0158dd7004a386c027806d04ce3a340158dd7045a39cc3a58597004a386c02787570eaa3e14305908b09e214ec79385790db63c2c88384050b79441e0158dd7004a1d2c0af8ed90a8f107c7fd44f18ae60af4036878303e5099e2788f1b1c361d2c2d182671db2089c75c91070af6151c15b82b91c563c9c2598047083e0fc2133c4f11e36386c3a585a3044e3ae41128e730a8e00ac6eb80291c36013c2788f1b21ba01bc3ab8fad044a39cc2ba802d1bf613c478d82670aea441a133c2b50056375c0148e1b009e13c478d90dd00de1d5c7d68f8507ae4004250843b1e16057c715803f044a39cc7fe8251034e099c0aa50dd805643746eb512b830a38aa417c62d0565151e0158dd7004e013c03687571f5a43b479381f30aea3b6420f90ff1e5113c63a585a300d238040158dd71c36013c8958ed9005201c48328809225e3c2c2b387571f0a0f5c20184bf0fe238ac27884e71fe6151c800843b0a56123483a8f2709420f2c2d59131047a01141698113039637ec0aa8099105d44c68958ed90e96168c0348e010056375c0148e1b009e01c43ab8f851e161fc40c98e2a89e300ac6eb804f00e21d6c3f684f10d7e064c75c512f805644ac3a585a300d216ac21883fea25b010c1f6512b80d204ce0998623083a3bda894c4d30805449e01580011bad44962b4802ca247162402483f2a243048424f511f8e96100c30480ff097e15642a68e5f223e3c2c27784a10cde1c94338511f8d7e3c2a88ec5590a9a19ba88dc023009e01c288cc04907e1445e03987571f5a00b288ac43b2001444e20e9108a2232024792d06500011d2e792874aa21f15d40af510d8af610a4884510b808e4122884c0431ca9441e1128e72a1f73ec476c50f98056375c20a8f0aa1ef15ec856507b8b2641ea792cf2521ee436c87d50f79e4a00ac6eb8e1b21ee3ae487c860b2202089c74650f9a1ee3ae487c802b1bae013c882c75500d9440e87c857b008e08b41f78e730876095405750f98056375c013822d1ce543de0158dd71e4a43dc6fd90f90042009c0148e731db215f478591030eaa000420284151caa3bda881c02b1bae182c8808e8d21fb01a47d850f98056375c792804f21f21d5c3aa8fad0c164404746859d21fa08947948e7321fe43b479351018b261fe2876c2b921d943fe2bc86d70b7943f6792842321f7186c77b50f78056375c792827d009e008c04c90f90eaa1d94075846321ee108c77b50f9805601b46eb50f78056375c0278f251f4e01a40368e8d0eaa164c30587f8a1eb419403650f380ce3e9a878c43b21df15d480050db8b36436a870c59300464382876c57303e543ae2ba8feea1d3052c16c50e78866173a872c2a706113eee7dd831aa1c30a0483050dd881e3c2a86dc42320ad43667d48ef7087e42f478550ad883e0fba84dc43b091100b601682551ff9400e01982b703e53fd602c82e3196d3eae2a583fe9f1b0e047b44919819611823b6c14b1e910c360b381288057023c01541a9806a))) (q (q (ReplayFast.packedGroup 6 0x41943c2876304b2445c88d8007015e110446b8c55083e43e2339d0f918a915b60718259117a00841a7836104de14140cf850103423f3c3398fb5008a15f40fd822d08be1a042b6844319e6333c029806d0eaa182c3f58d1f0c521b3425b866e8adb165c1a78b11162e3e1c87f8405163231b463980530ad92c660cd8a6f0a0246e258bc19b14de2c4428091b916220d5c1ae8c7318e22c5c596866b062a18a41838b18962f16ec592840f18f11a06282845f069e066c280870509761a045888a6f165e2ca4321812f19051a062218cf31a3631cc15d85d5162d19ce12c806b00420d3c1b0826f0a0232bc11980530d021c1466286730876110c8de8cb30b76011c25c8fd08ce7165c0358505237e470422f86730dba33228e0cb2f19921b7459686730c7e18f40258b1102a62ca2340c5790db646f434091bf8c4201d2340c5970ce616f465984050adb15b43409000a37b165c2218441196619cc03a4fcf81c608947e791bb8342067414581009f9f096403588bd004231347e78099237a1d5c3b080af088632cc21491baa37b008409951bb8876122429b8cc88f97110c3e54fcf869e0d84137850508ba045c03a8441135d2c4e25482bd16252c265848049007a2fd2584cbfd007632ca071c36106ae038c149861f0c2a18846ab90db1a65038e45e834f06c209bc8dd861501c52b9e0288fce8107020c4d740e3a346330c2b78c3d004207c43c287890ec641943e780e3007a304428284fb0a0206840ce813302023182071cc3d004214140ce845f1a2e110c5848ae72002038c0448c1081c7141427d8501081610440578d331aae038c86d8c60a37722f41a7836104de14140cf819b0a0206847da804508be185468b8c3d1902110c12c8a6f03f62c448dcc12f096e2ca28dbc6191aa5468e8db91a3187146de12a8259197d46ce8d9827d04f2338a8d9c50509f61404627827b18c146b60d0819d020146ae667827918a522f68d6819f034222f412b8259184e079400f50618c4230c246ac1a1033a040413a9060917b0d3c1b0826f235646b48d9850508be22f47be88d5021a235a8dac395077523560cf81a111aa007a46bc8d7088210f461748d79862110c68348bd86c2067c1ab81a1033a0a348d2801f11ae22f446a80e718a6110c61051b3a356067c0d08fb5003e155c8d7410b82163df28d8c10d1ef946b68d5819f0342007c0f28557235a344c8d7c3ff0842107c11b51ad869e0d8413781e5197e30e412a85570a0a0f3422f88d5087e34bc42683ff1f52024c11b51ab833e06848d4c1e7003d469e30f8d0ea34b067c0d088cd003d468e12b8c268fdf0e143f751a18422467e195823aa33b052c19b8198a33713942738a18a33316042bf84b485d70e4417583bb232f1e8c3de51958dde464e2e4850682fb07a40f3828c82ef05dc0be801ea323124c25b517985a645e28c7c24b0525463632886630abd462e2aa854b0cdd4626218859b08051dde3bb852ea30f161488583f1230b033c0d5518389fa13dc26b51818b8a10e28bfc38b0e0145f61a09176a2f7050c16d512f869a0d24109912ea2f3161c1025177842608ca10bc32b042e08ca8b4c3b3052b1a34291871e85230a541aa8290970b08441854b6f8d4245a25b4cb8516de0c5c5b44b8586320c4c5c25175828a12da8b9c21122e33944147516f87661c828b6c49b025145ae1bf8f86a2d305cc184516787461c3a3cfc79f057d0b36166866aa05f19e4152902f0e194596317849e9f3b03847ce51638d1e1c7a385c5fb0e1545861c58f86868b0d1412982bea2bf17cc760515d8e62456e32c8700a2b3147c3915157843641028aac397220d454e1cb870ca2a307d415482d4a29f0e2428f8727075e3e1c38f87210bba44d28a2c0c32289453612283b30525452e1d1911ea29307d416a51478bf61c3a8a2c0b7003d44f632b913ca28713dc22e51418b020fc289fc4fd08b944f61c487310e0144ee0a584b8902320443125139840e0bb23bcc7a30ef144de2c283eea26b167c3815133892e04a2897c0ef051944ae3a9882aa23f17e438751078cee1c3286cc6f504d542de0fa82d6a0ef018c00f5035819609ba806cf4d08d140162cf90b69f7713842974f3f87463cfc3864f298b4a0fea3ecc7d908c93c9e2ff870e9e371c3c3ec84689e170d6c1354ef7892612d276cc6c50e9e20f275cc3a705253a3633e870c9ce70e7433c870c9c8f1f944204e2b8b4a3c426fdc4390a0d375e2bf866b0ab217a23cbc1570cea0c223a5c211051918ae03383fc85eb15d40164267884e4032107d0ed05723eea099c04f00d904767929002823300fc0aa819b0a0d00ae3a5826721f204cc20f8ed90056375c0148133080a083c3a5859704ce0194211910708063c2c77b87570eaa12fc7c28fad0c161dbc17a8e730232391c08e8dfb21b244aa08ec133044a3a340f2802b1bae00a410782670082027400f811d02ee38ac080815f04ea14ec1064119826608b475c82251d1a07940158dd700520f2c10782670a820b8c802900102c238ac21f8119008a40d46fd42f58056375c0148f0b080a41d479381330b7616e4133874b0aea43ac0f9815f07ae37ec15a8e2b09420274337803f0aba18ac7b9801f0a46047426b420f8e9604cc2cb82670056375c026805100a6391c746828b1f6e396a099c2670e96) (ReplayFast.packedGroup 6 0x12dc61a8405083a343c69f84a5030e32ec011800700021d5c3ad8f850fda205485e8d5b08762c2c12885ef0dea3582585c1a1033e079400f8d3f080a355c63191ad18b209f40fb8b0a98c7001c1b08357051e16a420184bf1ac213bc355842e830f008c0c34b13962609a2620c023005230ba5a1cb43053a0a6c4d54b439686269260cc50f12dd2d0e14f89c2965b3d444ff4b2785762d0a592c19f0342007a58cc32505b12c5e36e86db0e010f567d483d48f93009c0118c2687ab001c58b83d5059a30d46048d0f00461f2465d82f50aea1e248328b11222e446c0298c592376336a3e4cc09162216842e1858304be1f2458c804f2376316258cc58304be10ec1ea8d0f00e21d5c7c290010ae2356c58c8c7b217a34fa58cc04522f11f263e490ae962f0d841a782690342067c589c1e51f3d1f261b0835703420674241860901f20a32166c2cd0f922c4620290ae961310642088d0a956f419409947c9859a1e3420c87c88f97186468b458d86c20d5c0d0819d02023e8482b42cd8b1a0b343e4c6191a8d163600382cd0b1a1f2455b81a1033e3ed468585670b4240f43e58d4d19ee163c35a909e956f170c2c181e509f60d5c2d0855f0806181434b871e8f930b343e48c3287ab16041ea47c98b1a0b343e48cb891af3e5c11b48bd84ea46b23f8c6191a651f2687d861900a6013c6a38cd72376315a3c6c619182116361668c048a7b167c81e44418c463002166c58d059a2ff430c8c110c461e3460042cd800e0b342208c2f222218643118d171a0e348c2e187c90eaa206c2d08403207a181425f8d1f0e0e163c29e84428f97001c2c181e50b86067c1ae85010342007c2d080450abe40f425b86350db210ba3e4d11b2362314a220c00706c2067c1a781a11f6a09a422086190c4630f4618878d883a42ba220c4410342067c7da85810c32188c661807507ab114412f42cd800e0d840cf834f03421aac35f86b90d660b347da82690f1a0f5461f8cff198a43ec30c8053009e35d46738c6305ee43523c6cc41198e43ec30c8053009e35e467591bb18c90f560d0819f1f6a1f241ea8c43199243ec30c80530f191f260d0819f1f6a1f24621844119911f2637a8581033e06842f585ef0ab63d62166c50119e6346c69182cd1a3d163600383cd0b1a1aac35f86b90d661f242808bfb182a307460c82cd8afe0f5431486f5059a12da3e4c0070b1a000435986b90eae3e1430c87cb0b1616442b387c88f97186401485670eae3e141eb84a10f9635e46be83d51ae91f2e2d085c30c321d5430587571f0a159c3e487ff00a6083413a91ad0c0e319c3898c648b1b159c0cf819b0b1a16bc33f880510123e147d6906500022fb45f8802f05ea0f5c83a8bf50942305402282d385a605522c6c58b0b1a163c3f88757117a00043e547f19f0a1fc245ec00118211fc62c8858f0b1a162c2b387c918221f2e60c903d18391f26014909720020f5c21d84a10f9235d46c0903d1b051f262bf878d1af21f246c3478d8afe18a41ea8d7d19de19ce2e190188adb160404144438b1e1acc2d7442f8dea0d841a78fed0be604be1008268810f067c0d0903e810711441f7402d833e06843c64007800e0d3c1b0826f117a00b46898083181a00ec8d1850508be30e409790af010e10944d7843f1a5d04be0038d65236e001c45e8083181a00ec65f802d1a2600848d1803918fe41a487184a51a85020e003834f06c209bc45e802d1a2630e4010812f197e01140418d53082210bc22185638c323592221d1ad051615b466f442f800e0d3c1b0826f117a00b46898021187204bc65f80450106354c2088c7f18ba013c70d8d42810741a404187571f0a31fc689819b0a02350c25b90bd094a10fc6978423164e02b455b412f885e04bc6a9442f85ea1e248328411223601c430c8c5d00a635948d6828b19bd04be17a87890f9e4194834911b21d6317486d8d2e805b0084024803d008e468c65f8c0d18fe00b4041c0831a85038e028806c8107000409984150832317469790db1aa500b661c87571f5a3ff489281ef0ae6354c67d8d690db6087a003c8bd069e0d84137850501c6001c0168259025e00f422f8083010e110c21788d7135d10be21791a68887096422189ae810700f4282845f005a00f412c856311ae020a2b1c115091504be071812f215d0b7604c80ae825f22f40718007069e0d84137802d05ba14142b183cd0886117c097456397fa10a430f8c08825f101445e80e3000e0d3c1b0826f005a0b74602825923622fbc3e589af033629bc1a7835d16122ff40f6804717e20f8c594812f1622075c16a833b1656139c59642dd8c423002016c50517da00f401d803908be468c30f8c35005a0b7446b8c23185e140461984b7094a2ca216ec597085e43fc621402d9846309c617834f06ba140461f82dd09762c4a003c0e3117a008400385a10ce630d42b187f1005a1e241ff9065080a00023f8c021033e06847da8045185e308c2088c330fe2208641087d08ce7001c7d49060805b468c7fe8c26800f038c003867300591a0687a87888ce716841ff8405083a19cc8d8861f18b119ce3e591a68adb014c2c888d488833c94892402d800e188430f8d2a800f038c45e856d1f5215bc016878920ca1e143b1825900421a04202806d000e013c05784410ce51a062b7802d0f12)) (q (ReplayFast.packedGroup 6 0x107c7f78d128ecf10546a14159809e067c0ce80670306135401587eb02b11516140859308c61d9a0acc18d19f503a60f087650c16083410480e90a8a05643a04c2784f2271a611c06523590406031810097db34cc83d8cd2962f3f9c589cf47077521862318c3c8f0b066c0ce81dc8e8f0ee40ee4471a07a1c0a16ec03905ba01945f742dd807201a45fb827906ae03841b0828d00ce2fb41a784fb0a020b742cd847104de303412c89a5022e108c30a8c11183a03fc1fd858d8e26135a238c2dd0b3600e4034835701c20d841468471084641f4589447185ba15dc2cd803900ce16f42cd84fb0a020fec60e86d109ad11062d0907c85bb04b401c806917ee30247b1878f1f0a08ec11b836100160d3c0c98337180a2fc43e28bfd083a3f847d7845104dd04b62208c088217168c83e4085804a064c6114039825a0254003834f06c200e413481f7005a07e40f28087162e177c2af4039825a067c0d08c63000e04b40428083033e068401c8471022a21343a34039984e00bc0968085000e020c58b80390b1a10ec17a82550f0a1d8c16e810a8b1b32e42068fa9197500e60cf85010342045443089ad007211c412a84b718d6416465c408d806a15d404682f4821704b404280070106042c62b8c53081a30bc62c90af0b1930be7d48084984f001c0968085010630bc6138c33190630cc6178197032230b40d48c22990710347d48c3498e3135c8124b17825a02240cf81a1162e154400f4b17833e068400f800706c20d3c0f2855b162d020e2c0803d0856020a3a3c089003d02367c19000810b04b404281e7033e06842d4801f011a0ffa238cc83185d02160428f7d010a0424096408586c231c43a3812d000e0d5c1468471010a46cc6758c4d19fe44943c487cf1a9a32d48d54d4d807a00b47164cff98b209e466d4c4d995e09e46264ceb8b863882042c47106ae0d84146834f18e209a4096819b010a155c466888f015a23c47168ffe810b1d1c1ab8361051a04b40cf81a1010a007a238c35706c20a343a3812d1856308413c8470998f1c943804471833e0684042802d003e0ffc0498850810b141401e845b010a271c4e48471011a2712641c255196531c6096819f0342318a3a3c12d033e06843a38c6383ca00ec00f47478e8e334c618812d06c20d3c1ab826900ea0954084828d18aa09e404291a4962f09a42f647479efa334c618812d06c2067c1a7835703420a3462a827910a2007c01d826900ea09544d2442f866e08ca1eac34f0b7a2c5c11942cd804601ba0c3c06f1bc60f4a096c187059a10bc695812d0c36355a096c187059a10bc6048d2b186a06840cf83d503ce007c01080070a0a04b422d8d0f0e8e32ec2e1858319051d1e2058c62825b001c2e182cd085e30d40d0819f07aa079c00f818706c20d3c2c08fb504d232ec0ef82550bda011c63d8c09186a00840cd843b07be0f9c87c811718b226cc4b6884f009e026416e812d0e8d10be0d0819f07aa079c00f8187000e0d841a7835d0a0215dc21785c32032089413485ed0bd63ffc1ef821f08021a1c61fc6490c6910be1ea822720d210ba46bc8d71a16102c69348d7881e1054683442f830e10bc69d861b1af910be6388505030e3ec422d81a1033e0f540f3801f0042001c28088d7185e30cc00087571f0a41d461f86d70dea10bc6eb815382a612da46bcc711f620f540c388d71a0e00043ab8fad05ea089403a48d7830e31c42828fb108b606840cf83d503ce007c010800711ae33cc00087571f5a08941b0834f04d232cc2f790ed0dea346a46bc8d70c36351a46bc43f0042186c00087571f0a43ac85e8cc3008a320245ec2690bdd0f561ea9069030e0f5400385770a0a067c0d088d70b8622f40f28fb5003e116c641c1f70bd922f600383d511ae170c0c385770a0a0d841a78269117a116c2f648d791ae31c60c38b139802186c60848d7830e0f5400385770a0a0d840cf834f0342235c6158053190631c422d8c4100e21d54305907b162630f2638cc8311ae30ac02983d5033e06847da841f18e21f2461e8071202e41ea641c8d71856061c618819f034210142058c2f1f6a31c43e48c651879235e1ea906911ad31c61a783610342067c7da826907aa061c1ab90f9043e045c1468233067e2d0a632c053214641ea46bc18707aa001c2bb850506c2067c1a781a111ae116c6328b138b862c4c2f64c658046067c0d08b2d03ca007c0228c6500a601c43ab87551f0a182c83d8d331a2e320421f90bd1a8d319659681a1033e079400f804519a6333c636843f00021d5c7c290bd19ad2cb60118b2d19a6333c6578c6385ea3e0c8754b2d8046014c03887570eaa3eb4305907b19860bd468b48d79f620f5245ec41f21f2087c08b8233067e2cb21eac187059a067c0d08c35181234ac66d83d51a1e3ed411b43d580a6008c21f840b00e21d5c3aa8f850c16400429d87f9041a22f462c4187859a0f547d48c351aae3024011818718c6336c029907b0f1e1e547d6906500e210142c68c5911ae00b402380451a1e0bd465d4c63833e06840f385a9003e011c0228d0f19760bd43c4906511ae46c462c48d79c02446a0c3c2cd1f5230241ea819f0342061c6318fb511ad318e1668fa918120f540c3858d186a31646ab8d0f18c63e5c66d4c63809e4384585c40f1a7d061e63d8501083a) (ReplayFast.packedGroup 6 0x1dc042819f03421f1465d81e50082007a3e2c0850f9601dc66d805304be343c01480710eae3e142ba82d3007e1f1463d47cb80ee021412f8d0f1a9a00fc0208c7b197615d40008d3f0eae3e1489847c582be34fa169c25f1a1e15d4014819b034201c465a875704a23e1488a80dc84bf001c0cd81a10086115c06e825104ca32ec12f8d4d19b5097e013805300e21d5c3aa8fad0c163ff429d87f9041a316413a8c2280ef0214035800703360684311825f004200a401380251a9a327c65f80dd188e099403b425f8c46021400382d318661f1461a8c33000e327c6a691bb008600fc0208c5318e632cc02780710eae13c47d6825f1a351f1604282d30f8a353402187ca8f8b021431182d31866001c3e28c470fe11f166678d1300a61f140384c478b02444a3e2d1b30f8930ce003800b009a01a40328c4701c601c4667904918a50b4e3118085000e0d840cd835703420b4c619800b009a01941468c4708aa110406e825104ca01c465a8c4d0f89311e6238cd298670b4c3118085000e30cc61ac10719a6014c61a410786c20d5c2208107051930d62c88c34988f31fc62a4c35800e0d841ab844111aa0a32619c2d30c46021468991b319fe013c03887c58eaa182c7528c3485a702146a68041007e16a403485670c46001c88887c518d631dc30c84551902170c8dd8c4718f2013c2218cb5190a094481e82d28f8b353404280410c46001c00087571f0a3eb461988150f8a34bc0038cb91a96097e3f9857f04a2097a697c0691a9a0104035836106ae344c1498e5b065608f2689c0e119ff186428284fb0a0231840838d3299bf04140ce9022997f32cc639858304ca0814164823a986710ec6198c9f88aa115c6834107820e3df264dc26501b931fe82480708fff31743ff870298bb13ec1ab835d0a0218d437a871e9867159c80047ff8b861c4c3034085807201ac0348085046d038e20e856c810b0d5c01c806506c201a41468067009a01ac003823b18661104071808518be186462c4085810a1d543058c350ffe44046ab4c3599b6186467140e9883a30e2071c007080a30e46208c5d01d210446678c8f0ffe1e5483280e281d331746208c351936336c67f80e898bb31642088c52986701ac01c806904760d5c0328361051a019c02681171866317462c841718a9317662e8417192630c466980231af1317661a8c9b19b633fc01180e9813203a2619c06500ce01a40268c33186a326c62c8cdb19fe3592619c04d00d2019c0328c2f186646cc4e48c5d189e317c6108c638046319262ec08508c61d547fd8ce2985f31546498c3119a602140118099185d0216038911b010930e62288fae986711040034c0d8b4218225a4c10f00f200e2577c00b006e00e23b3c455204d158e5a48aee85a70d3c2f785ed0afe1c020acc19f0342156c00f407b8b3e1822003c07b02b234bc00384251819001e2b18d1305a632fc01a807b080a001c039876718fe0b4c65f807b0ac6344c2ba8035080a0d94282819f033613ec28087571f0a3eb41eb81f309420ad40aa81191865001e3b38c7f009a014c66f8d4d007e001a3b3c2d3197e01ec6a185631a2615d401a84051042057a169c2d30016010400342d380f6056469782d30846354a169c07b05a6025460642d38ac6344c2b381e500f610140cf819b034200a400f8d43009a386c63f80730eae3e141eb909709420b4c6b4456382b234bc20e807b8ac631742b18c9f1ab6344c2b1800b02b234bc03d8767181a009c0118cbf1872162472a407b8ac601f460681591a5e356c689807b18c630e404c8d6d19be158c0268d7480f735b466f8d5b1a26158c026800b02b234bc03d8c0d1ae230e46bcc0991aeb09e40744d71a21a39542c4823681d303a48824d6d80d2158a62ec06518b9327e0338c9e9acb008c88d809901d21d526adc56300d2337c3b38c0d0052356c2b1804d02b234bc1b0835700ca019c62e828d193e09e403889c50eaa044c07480991871356e3b38c0d081e350a67dc27905c604cc80b82088ecf017c2b147638ec61d622b1c7671aa642bc2b1460d8c1a3ff2631c04308a6409a3b3c1591f5234ba0acc46f18c6056461c876706c20d3c135810f18ad318e3b38159187233ec6318043046635360cf81a103ce01a400f4cfb98c6188c6a98d710dba087a631c767197e344c2ba803508de141422c8c6318ba056461c819b034233ec606840b009e01c465a875704a23e1406e803f18fe44c46a14cfb86c20d3c0cd81a1006e09ac06e4cb58aea00d4641d0111ff9318e3b38159187211bc1b0834f04d6041462bc5050336068406d80d5008611623b3c1591872067c0d081e50082007c026876718c6337c02f806500ce303462e8c9f18ae344c01482790c4601c46a987550c160824171822d19f5315e03380650ece318c62b86231aa5315e64f8c5d19be0d841ab835d083e08b41468cfb060a09e41718b468ecf315c3b38c0c98af017c62b4c6380d2315e0ac8c39164b01040f28b2482b3056462e80ab00ca001a0acc0ab02b2303402f800682b302ac0ac806900710566055815908de141422e84170816354c689857b215a30ce005800682b302640278cdf02b2327c011911b185f1d5413c80e882b3337c011804f0ece446c3ab87551f0a30bc3058cb705c20562617c53b0b2216546a98d6d1cd2)))) (q (q (q (ReplayFast.packedGroup 6 0xb416e8c0507a62fbc0838c010216166c29f8bfd080e044c5fb828d04f206a40968b4e8353118c83e8c10825b01dc01683d317de044c5fb827906ae0d84146810b000e067c1ae81a1033a06a409681e5045a007c03383f717e60c142b1412d80ee00b408582dd000e14fc1ab83d306c2044c1468bef17ee09e40968193046504b65fe8c050a0204b20d4cbef17ee09e41ab8361051a0b7429f8bfd180a140401f812d97e212dc2528b58822701dc0168c05020e300408582dd000e14fc5fe84071a9a089401f8bf517e206a41138bfa821700b403b812d020f0f4c03b802d180a0b74003836103360d5c22a8441020e0a341498d4d188e008401f804117fa2c440898bf117ea036c252825121c5041e1e98077005a0b7400381070216167411282d309e2097a169c22705ba2fbc608827d183a2fec8868bfd0b3a30141a7835d0a023534211803f21fe2fc425b82d5182a1294593410b80ee00b4604878d020e042c0034107888201dc016800705ba11540838c110c323024211819f034215dc2cd82d302b2007c2f481e507a91106016807705ba001c005825e87a7019403b802d05ba06748118077005a041416e402d96922bbc0cf81a10ada46a42b68039033a408c2b6803915de001c27d81a106c2067c1ab828d005a3134428801e805b00b4202800715de15b401c83d3204e10ec22b81a1033603541288429084e1104687456d80fe00b229dc07d007100b65778f1100be00b2214c575085114160c584d689f7066c0d0826501a911063118d06885300d42b6411380ee044c16e43d382221d9a042c0350aea3ff203bc3d3010a01dc035800706c20d5c6a684410072019c032828d19d646cc2148117139213ec2828d33082a351a282c06b022e0d5c1b0828d007201341ae907b0f2a41942828305138214ec2318c9305c633d229dcc4905c63142282c039009a08b43e4806c89f7334c627846319c510a60428d4d000e01dc1e9842909f6333c2078cd689f701dc1e980851a9a110401c806700ca001c1ab8361051a33ac21487f10aee166c20285bd0a0a013427d85010a761b5426b83fa8a7714ec2078c651a2d14ee64b8cfb19ed14166278c6518bd11061e98405000e129c46b8007010a097a1e9c085000e01dc2bb8361033e0d5c0d083d30fe2166c6a6842321b60a342de8441236623b400f804d00ce097c1ab8361051a46cc47588ef06ba01c43ab87550c161d94282907b1856313c6448cef0f961b741828b468a0b141427d8501187a338c63090dd19450f4e3a183d319be02146a6853b00a6013c627453b86ae02146a68361051a06840cf83d3003e07940ac874300ee001c29f859b0c121f121e9c74300ee001c29f80851a9a0d840cd8357034201340338065051a33ac8d987c504ca08b406e843b0ffe00a403887570eaa3e1430583d320021fe4250853b2176083467747ff991e333c68b8cf30b2641ca3fcc029200214ec2b8820d19cd1f163e2861b1a0e2fb4014905e8f8b066c0d08cc31a2e009c65a807104a21d5c06e8f8521e11d0e042800700ee15dc035836106ae00e43fc87c51a9a01948568743051a045c80d909323662cb44e4886118411d0e04280390ff21f14026800700ee15dc035836106ae35340338065215a0a3408b8c4100e21d5c1168743185630946108cfb18591d0e1ae8357060a06743ff8ccf1912313c1e5843f013221944ca874313dd1ffe46a87ff191e205462448d599e6314440ac43f184d1ffe1ab835d06220b8c67d830518a610fc4f747f9809a30c46a6806700ca008c6698c93185e315467d8cf48f8b3ffc01c8017010a001c03b857700d60d841ab87f90b363534032828d022e27148d985c30c0e157c3e2821e8ff33ffc20f80768fe3009c014819b034210a46208cb308aa326a08ec5c3069e04723e5c09921a11f1627d835706ba1404342871f21fe18d22b6d0011f063ff2214c4290ad911c60829022823b11c462e4085801600e403b806b000e021410382d300a6166c020803f00860084008800b000e15dc46b811d0f8a31ac0388cb50eae1d541288f850c1643bc83d843b212632023e2c04311ae014c0208021000e42543ab87551f0a182c83d87c52262400465c8d47087632d412890928f8b0104003853b0aea0834661827509e300442bb834f0b86157c30387ff03df17a406885ea823b235c029800718e632cc84a8c6509e21d5468b8d1b0c16170c2af86291a3e16543fc88d518a5021603b800b1f5201dc0058039008202143e2804300421f2c113811d00021d5c7c28fad03de33cc8878cb083df002c01c8043007e01041a7835d05aa140425b8021000e07bc6598815217a331421d8cc90dae1bd46eb41ef800e1fc40f790ed04a2346c85d8d22823b342c65c8cf70aea04723f8c57520051f2e042800b0072010401f8c6b008631cc2ba8c77004201dc00380010eae3e147d690ef1ffa10ec1289093001600e401f861b19011f16042800b0072010401f80430042333c6368caf0aea00043ab8f8502be335a169c59b001600e40208577084616f41a08232810b002c8348077800e021403b8405094e2c2403b8085000e10142538b0b1a1d097e089876680ef01dc3e58cdb00a6021412f8d0f0052001c0cd81a10f8a002c03282d318b201c465d87570eaa09947c2860b01ba422c21d905a8f8b) (ReplayFast.packedGroup 6 0x42ea860c09503311e7e84b82fa868f1e7c1a350bd8cae1b8285dc5f5052d42de0b584a4a15b0e7418a82a5102a3cfc817883d01c208fc3d191390519428e31486a4a1430e9c19ec33d0791427e19f83c8a12f178432a86fc99f70ebc67d50959f0e1c042ed85e1219d424e1d283270791422e2cd855e9667145459950558c6e415283fc6570df9344e3928d12a0f308447b74f8384221d2c148835b1f0541de2dd823aa0e70eac108832720e61df4420881522ce19d42fa9170a0e70c9c1d18fef036641a60708157192741a43a541b18362055c5c287f90e26324a834c35b0ff1419e15687f8a0c303843a5505f8cea44e2816c39d0cfa40b4588505b84360a3282cc2ad06cd1e5e7a28f3b0f2e0d6c659505583da0afa829c0ff1d7941262be826ca0833f4427e8fea8cb7196c3258c3ca07f15e4338503d87220eea659c3a3196530461cd8c10a0730e7488f477982ba0bbc3bc81b2a04f02ac230501b874e0f2280ac65b0abd404600d801101ad0106020803f05a9386e70d87b8a0130e5c88f4c3d8c0230f276cc6791db132e619b8cb8a007004c00580d8a0030e8c0d94ffb870a19943824fef874606d20a9c3e702a53f862be857905b53f7e2fa80e105213f461ed84b69f9f15fc2f547a58f4a20aa7dacc2d0e1d3e0e3898f829f6307a40f3828e9f43148c3914f9d85260a3c03190229f2f19f43884bf1854e19743268bf09f2b1bbc8504f83850a0c1a7bec5f9159d05ee24983db096905d60bd8175003d3d662fc8b309e830d6c1494cb9854e32e2629c6ed18a53c9601f804105b53c2e1c28cc78cb2331a754c6590e4a45fa6bacf870bb635d264dc3831935391e72384c2998b126c283414d870605346624ea783ca07ac16b4937926e007a746c65f1d191e5e1d18f451e761e5a752c3af22c53a360a88f489cab21043884e21846a08f402e8f949c373cec40a4cc3828e330a700c5250375378e2d286a49b0f0a9c5964d438b2e350a6c1c67b0f89360602d805d051935f60b791569aeb1e3489a80de8e170e643854d7187e6448c02182689a170e041008d0a9adb1ca41e44d698cea055c82a4d658cee3cfa6adc4990d0e193463c4d578dae1cda658c3811961354e1d1905322cd347e1d18d1e9a970a9c1824d478cd20b5a6a1c5990e4534ce2cc86a4893f127c2834d2f87462c440ae9052858b0b141b34d1f848a0a347bb80e10bea3d0268dc2030ac50bc63bc82f09a2f10142d74cd78766335a689c68f0f19343e2518e969a1703341344d078cea055c1874cf3825633ca67fd01f0c8d33ee350872299ef0db41b58a7699e702ac0d2470b8cf21c2a673c65f19c7052c16d4cdf83ea09b266dc6031fa5335e301860118c1334e2d686c8999f169c1474cc583f60b52661c1fb05b532fe3328bf299770d541384cb984221d92616cc2d10851e5e40a879703651f261cb87c89967459c7ce81b49963050c5fb48318dde09241b347c9906220d43e48c2c995f124c8264ca3833e0aa47a945b58b6a19743714c7b81ea31ea64fc201028e0b6a64dc14d2309325e1ed919099270d6c1474c8f870640e2644c157033132161c0835b058a09a2640c54b20f131fe1ad834d06c23162040c213010208e263dc0f3003d31e6155863498ef175c5954c738a2e31b628d8ac498d71a3483f4c658552007a630c3811ea63dac155855e98bf0f6c5fe84b4986b1a7c61a4c5d87661bac34f869918b33dac863836698a70aac1b341af82ba06ba628c54f0a961a9a627c04307e518be317855e989b10c402f840288b30f6c22c407b8f1a01ec06f4c498bea311e29383b50e4531060a881aa987b180c2af4c358d32157a619c211012a08ea618c495096930be12490e6985b1d4c1dd4c2b872a06d2613c38701a609ba612c60121cd308e1c380d3032606aa610c38701a63da260ac2490b9d30460ae81b297fb13f422c4bfb870205445fbc0d303552fd60a584bc97e70f6c25e4bf18abe1a2410e83068d131a24349855e97df0a9c8694bed83ea08f25b7c24504d5151602b854496b3014c67d434586e20d125a7c40d1c3513ce20684f28277011c09d48618cbe21823e5c5850f952d261d09146825b159409645478af6151a596c3af16dd085e03e8216964f124c8ba4b19870242da0afc03521c500ce019815e8487015c84541e383c6090a588c39d1d192c2e01a90ee9613103c84b4aef8b4244a24e2cea90d5a1ad43598ea68883160c220411f858e047a16ec58505b91006034840091df01247f048ed8dd2066c1c587050bc2176c28384990abd23ae1d48f8b20ce1c7a46bc6e908a2111480a8f8691ab0ecc30182151eed21967d784a704d1053e0a781aa90c30a9c0a88b18902b0e8c38647ff870a052c33282d88ff3084482047f18a3e0ebc38f47cba30e0faa3e4cf451e7606cc173870c8f8b3f7c0d9474b87561d2a3c6c527076a1c7a3b3c65f22751d960b583ad06091d0e1ad834b03ea09aa2b6c28f0526027483b456387023c2c85b453f8d1a1b8227dc047208e4502278c5e71f0d0bee34582fa894b0ed4804444180820994102442d8896141a1eac1b9076603f208fc11f105d0f4e0298ea485bb011c86042d3885a437a12fc5c303531684302412d8b1e1ab42d7411380160ffa085c6050d1a3ca2083c6570e0101de22885e8805b001c1b0835700ee)) (q (ReplayFast.packedGroup 6 0x413e28791ef23d635d67b2896d098e46926b6c6570e4a3d94083909712da0d2c1a48fd91ada1c72384c50f12f6131c4ba91ef0e120e2490647098a1e131c4ba850912fa47bc8f592070e1223ae7b2920c8e13143c263897512d60e54667850912fa21148f791eb0c9e199432b897113060da418c83bb0f721f047a287dd1fce3eec4b7897f187a148c34e916f0abe1bd461244c78a1e14244be884523de47ac1bf8829240e260c38489870e520ea48b584f10fde1c046ba85db12da25c431b864f12d623ac291897f09c235b438e8675186a25cc0ae8315098d35b64228c3d053625ba384d1ef0a1e14244be8829130635b424987090cea19e44b9921112d605fc82752118a1e25ec2fc8ccf0fb2452a384c50f24221c244bd5211907e1d442878ccf12f617e42324d6d8a1e47bc284897d1052260c667897f09c219dc4bd8d6d0e11469614f897490531ccc8d247e587661c72263c6c5098e1f94414520f89e2483614f896ca4173ee40708466a413166c1fd4d6d9fae14ba667c50f08ee25ea318c35b23d647bc873834b0a1225f49038353108a35b43188ccf0abd439e2ed90e69adb14244be91ef23d60d4c38e8fd3188e1c94291896b130625fc6b68fbaa40f178433087049adb1fd479d8d6d130e48161d191069adb1fd47a28c1112e60abc1a9834b108a35b41ca89750e521c047c386610bb630f461a871c9adb1fd47a28c1112e60a9c4b887fb0ea635b44ba920386d243726b6c35306960ca46b6500d9fce17f4073900c997f052c65f46ff87121bfa0d7c39b035d419e195906699870cdc6614c25849a3092639c50d18e53c9e1d08f2690c30e0c430449d85621272577c06715dd443e1b0802d0ba20d3c137502f804e01d22b6cfb10ad915561ce902e823b155408e4dc587c642c400f4db1833e443a68dc5791a3510266d884091b890c261a48308a4031aa43714ce78676339a8ffc01300160372186c137061920961ca8824a3fb004c00580d4a3f716a42af4c4f88ae313a8fcc24f0b9d47de27e84b8a3eb0e1438251f38032003c06c51f185563f0a81bc1e5206d47be286850f130947b6286850f157931061c18c40a163125c85851eb8a1e142c4bc51db8556476a8f4c4111d85479e132917aa06f07a41354b9d8a1614245ce4f259e4a40da6f9c5d100590c3624d830c95072a0c2758a8c97cb142c2848a2085870e14374819b06ce0b0c3824bdf84ae09546f94bab8af60fc2580c50d0a122eaa57fc67b1c7d1ede3db87c09583143c285850915812bee57f84e109ce2bea57fcaff09b22c025ebcbdf09c2139c5eb4bdf97ca13645ef51e5870a4634382449f85520d7c155849ea3ab07948ea51e387de00442af51e1818a007a858c2a921610c36154830ca3bf2aac2708aaea3bb199c16b4ac98a1a143c2858ac8a3b7194c7e151d98a1a142c51451d789321a5c26b4ad58a1a143c2848ad4a3ab079c11951d38b020faa627c581189d47461d78699223543160ca818f2189473e72d8236a38b0b8c10750b98dd60a9c85c4baf836e06625cdcb9b13212e968e28baf09ce2e926a5c2a9026e04a2030c06100c6352a8cdcc1113d52e86286850b1741435e1c1819b18cb3dac6328366942b466c51e84eb142928e629590d709c2139c51c51cd8aaa152c3344d4783ca07ac6a351cb80c2016c0cc442f83ea10ba6a3c55d0aa2351a5cdc9890532262a5cbcb97175213945cd51c987220bb28e3cb1303692e5e27584e7172d2f1e286850b0a122f1a8e2c4e109b22ea28dec32f011e16c48de50158c9640526bac3b51ae92c1e1cb8395160d048e0ce81230375470e7f28700a38305bc10d830a85e70d9c179828ca37f05140d551bd843208ea8ddc5870cd546e63c18ffca36f0cb41088e510e9543ee2c386708247048c1b342fda1f62dda091c2fd024503e6006800b01f118be31785068dff178c32a86fea22308d488882329aeb06743758f6b1ae946ce291916e8247048c8d651b1866e07ec0448232a35b18c415951ab854a1de61cd8778a0cf059483351a98cbe43a2816c15d20592fde1c38bf6829f0e1c066814ea34f0dcc8564f97873a3e5a3cbc3ab0f2d46961bf810685830da416047df82ae1f7a8cbc2ad232d20060f088010415468e24d812906be141a803c5a5200d38862a585831c41465e19687f8847301f411c4d69875608441d187f91ad20c1a871cf790b86438a8c3cef91bae3bea63bcc77179a176459e4c778baa31da278c38909e146161528391207a465c17651798712192438051759e8e40f28b8c38906cd458e7b285e70e261a746178fe4a2af17742f18c3481f7006400a80faa28f1a34836433d86f60cf289dd043097144e60fc85e504d944d6350906ca26318cc24d82b2a24b19e470d50cfa19e2db48688b6aa19f449486890cea24b2ec418a8b7ea2370abc183511784220eac68f511584220eac7bb4fb5872e3ed224ec49d0c690bae15282eaa22302542de42eb86260baa887c6ed05620d9a882c5570ab61812659cf451e7632ca880c36921bd43fe32b8f64a1f70c4c5c950f583ca079c11a50f18d2a1b92877c733213d43ae01b80d6a1c7152c30350e18b2232da86fc39721bb0c641dd50d58f723cec88350ad8cf242b2869c67b0fbd4346189831716e9433e18c8b90a18f149483650bb9e8a3cec7f7916701c2) (ReplayFast.packedGroup 6 0x160c2c3876f0b221e0e30f8ce08edf187c8538d6a8ec3167c303474d8dd603fa36ac6231a69191e2b385651a39191688c8481224517661bf8c5c8ae3095c7fe45438b0a3d222a0c5d90bae28a229dc4a30ae2191a1d0c5910b5d0c0e366904485a70e847f385ff0efa395215dc6eb19ad057e1c2915c822b0c5c81e410b84ae320a010c06f0daa1b3436886ab080a008408582bb02be08bc1148e831cf63a4c7438e530ae2128c01a90ed04ce1e1c3c484bf0fda1f3c27683d90a5610ec08a849082bf1b44366806f080a008415d815f05a6436c18184d1a0de36a2181c029081e1d347898e87026608943ab8e6f1f5a43b2169cedd1cf636dc11290db1cba383401381330f0643b215dc6ab0da21b3436a806f00420aec0858ecb080a436c706805704f23d5c6db8e691c6e0b8c5ac8209000a1e4c3b88161097e3ca215dc4051cd21aac36886cd00de008436a810b0576103c20283030ae2128c169822f02be367c86d82e300b2365c13c82090f1e1e4c7c287710fda3ca425f816109da0014295909b07b10c0e35586d10d9a01bc01086d502160aec2078efb1eae3772169c6ab0da21b3403780210daa042c15d84a30ae2103c1698035057243b42a087810f0e38ec305881921b6191c6ff854304850b4e36884050b323c446d242bb840e10147688f131dd60aec6e58e6921b61d843a642bb845e39bc01a8e69238a3902085c40508de057c117822904ce39a425f810b05763b447898e6f1c8200d4171805921da1e04305907b04123c3c13c90f91c2d0aee2038edd1cba413c71b87a705c601643b78303041d042e73d84071d0d0086368810b00420aec87e8e8685770aec169841521fa36a215dd0fd1d05008608586cd0da2205c01082bb1a76353c6648415045e307215dc6d10d9a042c29d8817004210147348c4500de16dc2cc86ab0c8a39bc0f291191f5e12842a082bb09a2389a322c6d10d9a042c29d8817004210147348c4500de16dc2cc86ab0c8a105403a81e522323ebc25085410576134471146458a760b4c36886cd0216205c01084051cd2311403785b70b321aac6d281e522323ebc25085410576366c268c3fb0d0e1344322855e8a830b8c18d87a70f52182c2a048179e263bec20a82d31bb9008603786d1021610147348c4505c616dc35582b90ae600841f884a106361ea63d487a7102e182c8404c459c76390420a82d31b3d1916219904680430084107453b8216101403785b70daa1b342cc86d106a21bb43778d511b0a34f42af841503ca079c7538c1f199633c41338e6905721a5465682e311fd042e20285b70b321b4488690db188a14ec1ac83510dda0d8c3778c690216157c8f18d7f03ca079c2288271199633c414b8d7304b60a04466453b988a436c2028e69221a01bc36886451956319c87e8cef1a1e14ec60e4d0f80462d62322c4050c8a10142cc8112988b44343688c4521fa379a622d10d0da201bc2028e691bc2310c3668dfd188a1aac1718645004201241078de48c8b340c2db86cd0b320fc41f78445208e1912681c4d11e511f3634090ec8ec3103c0148e8716b239023a6ce17081e38320afc15f1b6e372c2038dc282bf057c20a840f1d95057e768840b1dd504460648460815f10cc22e406f80de044436a86d11d5616dc20282d31b5a1054751911321b639a487e8deb1c1238cc73a8023009e35e2037c6d10daa044403782d31b5901be36886d5022201ac0af8e33210a43dc21d80510b6e1d34751911301c6436c6f58ebb1c12008c04c806f0eae1d8412c80ae8e9b1b442cc86cd0daa16dc088815f083e01ac84290f708de1d341f88d031a0a1f342268d0f208d1f3608885b7083e1b4436686d500d6057c84283f10b3243dc3a684af1a0634143e6842d1a1f13441fd47cd8b6e166422e8f291f4e10cc3438ebe8e9b01ac84283f10c8b3d241fd415f8222107c73441118da21b5474b8eab0d9a3b040888dad16121f443af80291aea01bc0288e330b7639a2088c6d10daa35d43668ec11d2e15c47558d0f0b6e1aac0888ebb045e396401a90750f8e1f343e8860b10321d342dd822902be39d412886451d7a41ec02c8e691c5d19163058f790de2191487c854304863822088c6d10daa04443108ea2822335d436886cd0daa3aac6878e97045e39640af825104ae095475d8deb08aa04442f7917f01b535d636a86d11d2e3aac2cc84051ae9413e74b8edd1cba38dc8748e7a9c5f3934719904f1c5d43a617182b90635420632385431fe9413e01a90ec810b095c042501fa03e07ca7abc05f1f51343e6878ec0985b30b48a94d75881e3c446d64d6d89fa12d2508c47d1421333e840853898bb1cd438048eba33217a43778f568f3f0a9c19190e88c6319648fa44c78a1e47ac8f7850912fa131c4ba86311306195c47546318d56143c263863123de47ac29589750e7a483a384c72520fe1e342ed879e8c63143c8f791eb1aea143c263897523de14244be8657130619944b8831906d219843278709076a149c0ce8ccf108a35b481e83bb12e60e4c4b78c3d01be1c8c31886f718b935b6287897b0e120ed466787b90f821f5c3ee8fbb241625fa384c50f098e25d4667850912fa21148f791eb12d60e544bd87091ada260c827864f0cca19844b8836906320eec3dc87c11e8a1f747f38fbb12de25fc1d98c3d1f41))) (q (q (ReplayFast.packedGroup 6 0x1c2166c6211aa90b2e377836306b21bac30280ff0b460a32164c6231aa909de0c88c7c841b1ba4375873683c31bb437585a705ee1a92074c6e90dd60f1c29b873a805f101c6a04025804a00bc202906e805f0094112802f03ca01dc2c1858701d216a40f0420b8c3e34c20f0c6ef0dd6078430f86190c0a359a0f0c0291aba3504410907481d303a4012822503ca344403b85830c3e3452074c02503ca162403bc6ef0dda47ea017c025044a00bc37786ed03ca302c2d4855f0b06187c607403b8b4e1a8a012c02f0d5208340128bf90076334466c86ef0a060d9427c81e500ee33b480385830f0501de208856700521bb4374858f0d66110c33f880518de3e1416480e920ea128487d8ce880770094106843d0b42186467240258d520d04017820d0b220094354803b1006182c1058077100a0b2c60b8565180e0784202840d08262ffc6018c3904ed078660b82e1064e306c3138c071f0a078437786ed0dd213fc0f282cd087a157c5ff84b50b060f2c2518c0f0ffa2f742e983d0859b0b841938c1b06c60d642d0828f18260b3413d83f516a90c9e37686eb1bc50b361b183590dd60a3c609827b16ce19f45b0420b841609d413d874d182501de01786a9004a083435582cb182e1ae4603403b805e0094106803b17fe162403b42cb8dda1ba43c340778dde1ba4311861f180601dc607403b805e1aa4012820d0b22159c01d8c17059616bc20286190c1e304a165c6ab0d5a306c60f86ed0dd21bac30c8c130e720c9c41b40718d723fca01dc025041a1644354802f0dda1ba416584ef23750096012860b10061e54832878f1f0a0834354803b059a01c421e403b80760b36166864700a60f5c1118d1d0d7234321ebc3a10832104430c858a859b1bb437482cb0b0e19c48dd84a10db23494074c5670822422201dc6ed0dd203a416591bb0db200ea074c0e9083a09de2c4836306a213fc88c9109097209bc3d440718c461684081402580a608340128419082201c201dc5bf007501c683d858a804b083435486ed0dd20b3401282cb23761b64692802907ad009602986a9041a0b3413b880920ca088c02986a9041a0b34404906520f60f4c13a85490f2232440c48071004a31d22a4cd190dde1bac3b08d2084ef191c029907b0b2232dc17083d304ea187c2d786ab0ad604b42e0802907960f4c14e827700a641ec2c88cb703c21bec3ab90651f0a152484445c18dda1bac69088371a3115ae37580ff1aed152637486eb0c8218f431c85490b8220ec3858bb706622dea1ebc5670dda1ba416585870ce246ec25086ab07ae3dfc1d042cd80a6083483d82cd0daa15ac1064787859646ea2b5c3d304ea1d32166c20d0c3e014c83d843d0b4203a46b3420d859a15ac354822d1a221e1c3d3802f18160cdc0148cdd00a61bb437491bb1aba083403942cd902e1e1c354822d005e302c66e80531ab241ec3ca9065059a399c68842cd99ba014c6ac907b0f2a41941668c370b12444a40bc6a9045a34b42df88018c3635623d4c2c911dd1e1e354822d005e302c3c38d11081e3502307c6ef06c60d6437585a121f20a3430747878d5208b43c3833711dd1e9e1a086a88f0f10f42d08d590f0e30dc13286151aa91e1e21e85a11ab20d8c1a880ab04de03a430d8d2c8d5300bc11d81e50d511dbe375873703b21ce2358d0650df51aa62be86838dde1bb484545bf8dde1bac0d4458b9a1a35242b5c5a1087913be3558ff3180d088e2088e66841b1d5c6a08f85161100be01784051c56062c017840509f213fc63841038c3234d201dc6191afd00be1178223045600ec017860b19f23374081818b1939040e37786eb00b23fd4171907b0b1608243d48d58807700bc305822b04461bbc375803b100a3e140c584ef0b223d8c1068c8d1896326402d856b19521bbc281836509f207942d29007087a160c2c38c911942329c0818c95084a415a2b5c4f909fe19d417284d7041609ec85a8ca4841b01647fa8791041a41ec67e8d0104ea1d82277c18b0446322c1158ccd06be0d64182802f0076201c3f6881b09f213fc27785a519da336426b84c105ce02545c044ef8ad61bbc37681e5087a157c668858719d21aec2778ced05ce189c34184c119b113be37686eb0d5212fc277456b8dde1bb437581e50b16163c21e855f19da33442c386a90d4a33a425f86ab09df336425184ee805f200c3e3822b044600ec017443d8dde1bb40f285890abd040e2b584a3087a0f42017c22f0446337411586ef06c6140c1b284f906b213fc0f2876f1a2216fc6af90070ac2160c2c381f91a8212d46aa8d5d094641d41e8802f087610f461b8d2d020610941468c5b04f22d422dfc22f044608ac3b78d110796337467c86ef0dda0d64375835f03ca19d42ca82e5060e1e1c2af85610b06161c6aa8d5d0d62189c2df8d590f4e1ea613a860e8f4f3374172859500be082c3c987b120661a0a2dfc27b0b7e20023c3ccdd05ca0d8c1ac85a1051e356413d8095168d1dbe66e8cf90dde0d8c28186ed06ca13e41ac835f03ca162421090070abe357c18385a105ca0a3c6ac827b168d00ee01d86ef0dda07943b785890abe168430f86190c46359c0718d348edf1bbc375876f0c3206a467e476f8dde140c376836509f207943b790070abe162c2d087870c3234623c3c5670c3216bc35a8d7a8edf) (ReplayFast.packedGroup 6 0x14c11187af0741063e3328f4883130e248bc86ff1f0e17742af41878b3e3e1c2e1870282fb1a3c3f8412d80ca0ff2094c5c30b42157a036c04f004601b2085c46111de01d2081c6290d961a9a021c043189e0fcc074c5850e09025e2e280a1087102361ff85530871020e291868d0e3501de02f8e2c806f00f41f64009a0de0022019c5371a6d00be189903c801300242d5802f18b9002600480330dda00bc377807723aa00da03bc6e90ede01da02ec1d90e6d00ce004802f00ee13e41ac835f09fe062c11483050066135c13340378b624292019c6d118d10026017802506a20d7c10790f5046a017401b808305aa009465e836306a20d7c27f818b011e022464e8129003e002461b826904aa269a004c0971a8231f40128cbd03be027462d80550012344401984a71aaa095c4d340838322083a01bc20f004a32f467c82b704ed00be03b80e9010600bc01b808d059a34b2046c0370c46082a02dc02500b6042c660405b84ae095461d403780661bbc37485810bd500ce012836306a209a42538786805f020c012805b197a34b4688802f04a200cc605840b196a014c8378cdc806700941288cbd0aea00d47fe87890f9e06546a08c7d080e00ca017c08300b63444696802f0106016c6888d2d031220046968d41004a32f40468c370dde1ba43758f7921c617bc7e785510876357401b84a3181608dc0c3828b009e316a02dc18900ee188c0818d09004a01d437786e90dd6016c601841102fa09442f790e31f9e10ec13a8d3716161f1c7c2860b100a0f4c0968d390da6063a0bec411004a01d401a86ef0dd210a43f9843b0f1217a43e7857f1a6e2c24694405b80b60d643a6803721f205f202dc02506c6140c1a886e903c100de02d82cb006e0d7c27f809d2189016e02d82ca83c3116c45e41898106062430f86211a59063e69c81e119a906261648d3082170964614408380ee1ba437586dd078e1ce203bcd5105c6362427c835906be13fc03b8d25010632b426b84c1080233c418782e9170210342078d6304ce307a041c07705c6362404190f31ac5020e692810b0b1e1acc33f8189190d01de17180770b52166c6b18083031e10640c58c1e831f0b8c03b85a90b36020c6788307031e307a041cd891ac61acc67884f906b20d7c27f8cad09ae0c3c26082e9171e202c15c86de80ef0b8c6c48025199613e427f82e51ac615a404184431006182c03b8cad09ae1e442008cf080ef0b8c6c482e51ac6009466585690106110c4028fad031e307c01387f3060e33c40f380770b021ff2183c025199636246b185690886009c3588808831f063c085408385ca358c20c8413183e34f402f90af010635fc3088d7285cb1bbc376857b1d7e0ffa171c10b06220b8c6b1806f065631a2171c5a505c63c4460f42e39cd232b40858d51004a332c0138051083201cc3aa860b05c61aac0f0832719e20b8487042e39aa239a465680251996009c20c805100e6419440485690742207215cd10b190d042e08582e3041f009411e410b8216083c682802519960b8c60f835106be35441838d8905ca361416b86e10572189c485880d087e33c4692857b00ed0b962bc8683060e36241718c1f1a0a3544085820f004a332c0f38cf105ca203448882b7081e321c8858d24860f042c682802519961bbc376835106be166463485b70d9a00842af8d8505ae0ae4481420f9a0a1aac1078c691b121adc6a8420f86ca3542085c2e3183e31bc6b1830703ce01dc0128ccb1a0a009c170820f1b0a161469284110afe35cc2008173195a01440854c6f860e079c03b8d05004a332c1718c1f004e15e42bd8d851a4a43b43c487cf16123542183c35906be0c1c734830485c7017c1714c698dda1bac69942e385c620768378cf085c7062c6568d0505c60d641af8207060a1bbc376881d064e169463480210b6e24442af4c69840e31760128234903b081c01284f909fe135c40e8234989706ac25b84b90086161422683ee988b09bc135809d1f3d01861d58245054e3d5465181a1221e010400f806120b530e61d48fa081830d6c1a682d4817302e48f040b5818202d260dc5830ce52c965928038830f00a40c34c17a3a230f2609cacf1e862b82603c14322912ffe1a183ba97f33c9c79e8fe697eb19648bd4bdd86da04525bdc73d0fdd2d9e39e84f08eaf1a543ab4b618a3e1c6a29dc36d0a752d5639984f090430e944104b51874e3dda5a3cf2b04f63a42508c0c704d120de3948f8a90430c7c872481b86fe43ba40cc1cd098d205e77a86191dd91ff612b8d728f0f0d8c3c347a986a20d8c01282688c8f0de432347a784ae37923cfc10500711e1e012826a8f070e148ad4761a2ea30423abc32d17091c2e23d8a108df71c9427846d5811e10ba35dc67900551aa60a28bf68c730e5c31c46a3871606aa323c31f2199174e1bc85d28c7b19641c282d88c730da486a90de8c1f0a9418a867b0ef1174e153831f05b11706153831f074a0c122dfc33903ea0b6a2d7c65f17e9169e28f87270a71168e33886e68b170e9c80545718ade15c22b5c3af1f05159629185068a930a9c1c091488a770e5c1dd410b8ade042a277c54b0aa617b221fc573006a407c29d443d8cca1e7a046c43f01190f5e25b91370971083e35d820e87a3169483543659a0a1afc6b142f788424092038d0751efe)) (q (ReplayFast.packedGroup 6 0x154618982a5058106e61d3871a81ef005c00d81b901ed043e7c387050dae1cf206bc193096d00ce008801b0066043c36980d6821316b4084403383d20794019859f021d00ce0f481e506fe09a4019446981ce17f42398e10878b0f144ae43c9865e15d21bbc72b05290cd628d8240846b0c8411a42538f723d1479d8550848322d428688ad03ae211202dc2530396094c02d83771162075c287895880b7016c19584690b160f24129833500b6155c36785d7066e0902171c15d05c509061b6801d002e060c18881e703ca065c0eb82370b5619bc46388c1118a138433d82408cdf143c4a889130cf605743078e3f09c2241a2ebc887112e22a419b860f112511a6355833508d2016a2a8cfef1fbe459a234c5570aa2079c00b855d03ca0cdc0c984690cdd162e1e486ab066a016c01985570aa2079c00b855d03ca230c19583370326243c480866f0c1e248c234c493235e12da1e4c1c304a50cd619a83c90386071c43b43c9866a0f0e0e1837d837a131a19ac37d06ee016c188832b066e064c19a887b03ae072c4ac850f11610cd601983c9066a072c087433587860cd42c58893117e241c47f82cd02ba11a428489048b17162c44b850f1225162e2c588870a1e231a2c5c60f0b1622b445485091e9222922c5c51508d2143c4a344698972124c28789508793073c0eb885510b22124422860f0a2a21c47a4886c878b075c1df43c3872a0e4446043bf908a146c43f43bd8a3a14e21bec37700b600cc494885d0386230c19583370326072c48789011136183c28a89231e92247a1bbc34100b50cfe0f381e907621dba19ac36906d6233a129c033021d042608483ba84831b1c4158753022a46d44604109a2561b1a02dd1d50066079c0f4805b021e0424146829107664412087c85d053e213202dc05b119a0a7c474405b85360a74469403380b600cc1a481eb03ca0cc416a819123a9016e01983a7074a016c12088d080b7043c378805b00660e9c1d283a90ab6155c2a8855d0c0e0cd4352866b067e094c471433f8ab6154437885eb067e233447b85d70d750cfe0f38b470cf20a6c46f4335821e162c19a829b0a1a236a19ac033074e1434479410f80660ea41bb803303aa0e941d485570aba079419a86a5077a215442c887b021e213219ac1cd03aa21fc414833510d9016e19f805b03aa21fa1bbc1d511050d660ea885086a309f413d8e0480b7143402d858b03aa21da19fc63700b61ccc01983490e010cd628a82d783aa211202dc63700660d242ab855103ce079402d8701077e4442129c29b11f9090614d88e6821f19e41b883150aaa094c72b405b80660e9c1d283a908d2016c1d483a5074e043c31f851b0a1a224c0e98702821f09041bb890b021e259212cc35906ae124c77b851d0859090648b863f11fd043e47b8241071e18fc15287b510863c9c4a0405b92ce258c486891b11f20dc412085548067043c01981d5039a1544374855b0022006c06a85eb00b500ce12c85510aba043c37482d70cd6156c2348d85066a17ac6b5862100650cd612c85510aba043c37482d70cd611a437587371b090b5e19f810f21ea16ec0044259821e0d440f581e504b20df419a83c90dae0b5a1bec10f06a21ba40f581e506660b540a58d4684b30cc487a410f83d207ac087837f0e99043e1e1810f04b223841be851b111509661e18259021f07a400b81eb06ce066c087803884b30f141be83c30eda043c0f282590f4d043e008801b021e03521e1c3c303d207ac3a6c36703aa1d323b6c02d0eda3daa3b7c0f105191db61e1837d0eda146c047887e8edb023c42243c383ce07941e182328e9b004400b801b0336035401c471b83d207ac1bd90371be60d9a381c959120e18fc4ae46d38bce0e2481b46b1811e47522c5c1d70b1621fc0eb81cf0a36211233fc32d0b761b8a2c5c1cf0b15183624085388b171cc40eb867f0c1a162a33fc0110036035427890108c1b07a40f2829f109a167e1c482688b17075c0ec885c8aeb05cc84145698cae3d222a0c523228d140e39e8f8688d3237c467863f11c1110e18991aa887f30d47e5442988e611a21d0c08903ee08ca1b2c6650ed90d7e2cd909c864f11f423b8a12846b08447de41ef9496293c33c89f680c715044d785d513750176031837906ba01748a44063846a0e9c7a98743074e0de41e4805d1f02099416d824518a615fc11a82c703de018c0e2847083df027413282db0afe1bd412285c303de472c63242c7852619cc1464063a062018c5a8405d848a08d41bc83a700ba3214887836680bb091402e81f51e71017602e857703222fb202ec3a7046a17440168f53058e09141bc8c53007e328c2b683c90b86069c63082bb2032167c2cb858b020a40a42f386e300b908d60ec835f06f2009416b86e90dd60e9c1e487371aae197401286ef0dda08d487a82150abd0c3e1498fb118f50c1e009800b01ad0b960ae83150cf60e6c7a742e389ba360a166cb1303650b2e153832305b10b262f38c26849b093487342b9826a06aa15bcf471fcd09de0c3871e84cf1a7434b855e84af3cdc29d42558bce3082111c245044508a61228f8f04470a347b48c1b04d1083e291871a81c7147429c907f0cae3d2477b804701c5082e39383850e01078628f871f030e1c820efc02700a6183465b408b811601fc00f41958ace) (q (ReplayFast.packedGroup 6 0x21c4354829f109d21c6284886e90db214c435485b86d20dac44a88cf1119214e23b88969017179c7b284b3123106fe46581bf11011f6e23b88a280870e2c02186a3008e0b741f985810b3d119e0ec846710d91b062d686c08f6f0ba440544ab8f6e12aa233c4671172071c45a81d710d61f6c454885309c613a443888c711520f2c0eb886f0a3621cc4428493110214742ae87270b4e216c46b831701ae3a5a20dc3cb0b5a11d420d48a58a3a41b2429c8a903ae0e541e588c70b5a11d4442887b0836214c07087d30fae119414f85f5229a213a438c8711149234e3a6801f07ce12da468c0cb0bce337a467c6651ec922a60eb88a8919b3f7426248c788ea225a462c73109e122a60e3887d08ce212c431839510d611d44298897110a147c3958ea5076645bc42d82950bea22a443948c387f60ff42a5800b07dd23061f78ef690a721ac4498852917f169482b48bd87da0fac0058faa90e3073c43848b983ae218a438c8b9087621c245cc1c7116b075c42548a988ca3d34608489381ce21ea438c87108ce229428c88b7112622a445d48b186ae0d3c00e48ad8bba099a454c5a703ae122a452c1d710d1226e1d9801c911f17e47da446783ae119a42ec3db192e05ec09586f5204e069239ac2a706462cb2233c467038e212a243c4731e35119e42e87350b4e1204243886910d6119c42983b3003a0e2c28c884690f73e6c0da47358e6a075c442473590ba226c39a886d10f61f6c44d914b10861d4c42e8731111e14540eb886910fa21bc8808cbf10ad226e0eb885d111e21a4278884f03b20a7c42f488f911e21ea43fc86b10be21fc44bc88b2011224e451888f88e6452c445c5f90fb1221e2fc88a291070dbc8da487f90d611cc434487b83ae21aa43bc091033121c628d8517114121b60eb885e90cf147c39585388eff057426287e70efe30423e2c67b073605743e2485d90ba075c440485d8a361f6a42cc8bb10ab072c44247db83ae073c423446781ce11bc23387db0efe3f9a428c379203921362d2807683bf0ba40ef425d8f0e06ea06cc25d01b121261d58211051e094c1ad83111ad121161d591728ac7176c2af437b8b6207d479c837b0ac60924326855e906f11448e9481d86a63db2408c3b31eed203e3958b60901311cc80485f91021082613c805704110af615e8808901b189c35790c2901333fc0f941758afe17142af4011802205d210dc011043515d6008857483d700440f54277802209da16bc01105ad0cd60088334887f004421f408b8022022a133c01104cd04a60088128830f00440c341898022062200ec011003901860088060900b004462240b5802202d205cc0110171200e0088c1687a300441e8470980221c22341c0110d0520060088dc48ffb00448f2462f802218ba3f9c01123851ed600890148f4f00448ab45578022155a3cbc01121290f1600883c48f23004461e465b8022196a3c3c01118f51dbe0088c3485f7004417d476d802223b2344c0110d1105de00881768e9b00447c847418022463238dc01122891c0e008914e8da7004440746cf802241aa35dc0111fc9157e008855e803f004400f405980b24232358c51d080500ce1d880328d4b064435142ff83f22dba0bac0f501e6007c0ba919685f30bfc17c836680ab046c02a87408cdf0ab48b6460789ee13d47f58cf31fa1175e0cd852309260b4459340218dc20084373459f87161c122bac19f228a443a114c2450e95086e1d58245051a086c3748389045245140cf905884530e2437483ab048a443c7df82288abb148c2ae449f86d2127a1e2c32507890b8e1cd82e28abb05cc89a444f80a641ea21ec38508790c0e2bc830286a30d541a8417d8e5605f204bc44f012d156e2ef8c2e85e70eac1794557a2c613c224fc31323090f161d58bf087830d7424f42eb86d20baa1dfc5771c410dee2bb8d1a86c70cec8d44359865e43c21a8c36318fd04762ae811c867f1c4c83643358a463f4c126826685af148c133871e84ef148c0f5c37f075207aa120c2af0c6907ae3948277106d07a632b8cae83cf051435141e58e4a041a0f0cfbb1fae48120dcc7970f7103de32b838b028a3f8c5f984bd094e1a8a02dc3a90e5a0a5200ec72703c1006e1c485e72069004602d855b0aae079c0f481eb03ca004400d837b206e09a42e8802d03720074019860707820d64120810501ed09061a88e1d04f23a3a00ec1cd003906e60f481eb0dd60ea41b3401d803a21fc45a81e903ca0dec13480cb0a3224ea00ec51b05ad006e008805b03d2079400d801d0da606e42cf829d11e21464447401d803a06e614e885080671ba48b8401d853a07940f4859f066a23e200dc05b00360074369885d03ae15d200ec92b0a36226c063885c8037016c0f481e504d20e241c3892b0a36226a008c05b03d20794008801b10ba167c44d80330da60072019c91d03ca07a42cf85191135007628d892a8037016c0f38b5103721bac882401180b600cc00881e503d2167c19f81e703d6221c12086b1066e1ba41c48311112640dc1b485d104a600b445c801787660d9a008c0330a3607940f4859f00221b4c28783c48023075c0088017003a006c28c850f126d00ce2eb83b900660efa2ebc1e903ca0e1c13480d310ce073c28588768b3f0e1c508425384a646d22c5c2a5205915d6492850b1239) (ReplayFast.packedGroup 6 0x1b2449885ab01220f6c2418430898b119c49f81c912be212c3e98823053a106c36488f5126216ac1958c3288db1f5c3f084c502ae129426180e10cea3124236484b88ce0c6418b8909087a2452423c36d02ba0b3234cc3af0d321c8a3e5c4670392257c29187cb10961ca449388591fa6211a42cc4670392257c064885910c619843f3486390b2218c23381c912be032432787e690d314b4464486388ce212c0e4895f0e52249c3c8884690b7126463c485988ce07244af884b0e52249c064829f11ba3d9428c893890ab0e24463484b88ce1f2c291871f0752249c1d98847853a23d23e5c46701921f2c3f3c51512911f2e23386a10392257c291868d09261a5c34e80c90a5a23243e5818720560d3c8ca86bb04ce146437e85e112711f2e23385230cea1a8448a81c912be07ac493868d12b6232c064836d236a1ee47a28391127e3f9c0da88f501c20ecc1b28909093e14641038939052e0cd41a692068e13178c382452d88ce14b2362c6bb02f5175e249852709ad14b60e188788393146c06441bb88ce0f2a064c0c908ce21ec45741778a4a05dc0dd40c98392142428688a7116e175c414889d11b6072428688b70a12229c2eb86570a162284064852d03ca1c24392834b0692228c444909720fe3f6480685db11220bec3c887e48baf072428688b70a12229c28588a1019222cc27584e1113e22ac64b8cbf02f604ac44a86370bae227442d83190d8a157444c903d1eba1542362c1c91166175c46d889c8baf0724064850d116e138445581c504ee222445d83a3108d07262eb81c9039621b20e4c8550192143436281c910951db639287e68393072442c84d9111907260e4876d07ea148c44b85e10bb6157c107826709321bd426b849d10bd1db644b81c90bc2176c10781cb0ed9083e13382d7041e0ecc606476d8e4a28520e4c1c922c21c940e58897142a148c374819b07ee1f2c3b6845e8f9710cc21a82b90892033c0b3918304ce214c255c09508610ae61c586a30572050400f41c98716010c0df83df083a07248b087250956148c1fb87cb086a113415c801e8f971ba40cd845d0edb141c24d80ce839306fc021844b03921c9437a84ab0a460fd43b641c9989e1a8c02185db089606fc1ee819b22fe0f440e4852307ea3fdc2af41c9837e107c25581930dc906fe1c581c90f9606fc351485f82e2033c42bc1850d451a9603f86a5019f02f4067801e830f1c4c0c348538af215dc2cf484b8a122532362c50d0d8a212c45c838b03ca03dc285893c90971b1428688b91052072c07b887e8fb70f6c2418d6d08b51b1644980c90d8a13ac0e58b270a1621a41ed88628d8b072c43e81cb09c221ca255c4ab12aa139c4a244ab89c213644a540c98956143406441c9808e442c8a0859e819303240e485d7839a217a064c4ab019207243ed81bd0396142443985d7028a21ba2ebc88110de05442b485d71096215c1b491b51f6a1ee43e08f450fba3fbc297846310d5175e437815110ae0c6443e44ab90a607221e5c1d510f106fe627859e819307243ed8467037e22142eb895f12a62584438846704ee249c1ca895b11960f2c064812b028a25242558143121112ae1b4864109560eea064c46712b609dc49388cb0a461a8c06488a9031e1b141b489088193119c06488788d8b0e541dd87bd0e9e124c7a486370d8a19d426b81570599232e2338311062e0c6448a8d871211231e14f88dc9127072c43e45d7839214242eb8859839621ba2ebc1c90a16175c0e588688baf224c0e48885117221640f3c6e90bae079a45cc1cb1101217e0e5885e82a3124c33281510971224e3ed81c9111b072c439485388ce21ea0e8c73f0f1906fe0e487db08ce074442981bf111a14344a9805b124d22364ab805b125906fe44281bf12ad221e2368f4d036906fe0df83951286119c4af84770a5e224c3fa88fb0fae31ac232c5f508c92216233850d10f7072c43c48538fb607240e8896908ce14344b041d190a60744392893d10f603dc4a7487b88ce14244b041d190a621ec49e84f111ca0a7c49781d1110921ee429887b0fce24d4278829f11b11f9e8bf87e722c121ee1c5810708ce21ec284895304ee249a43dc94504ee2482429c46710a61c94285896090a710ec1c5810711511f9e324857f0252020a0e4c467115e1f9c43d888910a6072243dc7e707461f9c23388af108f221c387883f0ea2228c23b84648393211c0e4889c8fcf1f6c45588bb0a461f9c44e8467115e14340f588b68fcf22ec3f38889072a119c45788a308ee4034297887b11221fd407083b30fae119414f85f51f1e2232427c3b51f711f9e0e188468fb7213c42387db09861f9c3a988cb109e231c45c889c8fb7213c463889d08ce22bc28688b70a12229c33a87db1166235c46dc8bb10a7214c45148d78cae1c94370c3410dc11f6e42788c7113a211c23388af0a1a22dc28488a70cf6226421e889506321f6c465c1c311111f6e233884f115e231c44e850b0a12229c450850d116e216c8da87c10fba1f6c29748c7909e075442348b9909e119c4578509114e142c450850d116e216c3bf8395113210f444a90dd1166195c7b2829f1119213e23381cb10f2213c0e5850b10d122d618c89089153119c44b89490a2224e244bc5090a1624ca427c1cb039a213c233887890e306f4464484f90be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c23048a39c723ba4174906f1cf922861ca920282830e1c00f80cd028113ee1c380cd204205060a081aa892332c41e48a1509210f2609a852b09f6123c24683f717ee06141e444fb826a13ec1fb83c902ce03341c38185035513ee09a868d0a461bac0cd8be501a62fdc0c2918309f51c2e4f789f3079e27b2248c52b0e7e12443858eea879306f434685230dd60e1c0cd84d72306208c24c849b019a06ac0a0801f204202a41ea80fd0e460d9c14583c91add227e158916c91330f5407e87230c060ea47b4485782e2059c06688568587208c0b88013061a050c34b869d07521ff48b082490e2a0b0c0cc808b1c5522062ee911d0b3d060615d856c82a306040bc801e826b04d40a888718a1628aa0a8c1351102226443881e902a2142c51389db143e0da418c888e913b44044c64871826a2f92348c69110e2062244cc135112f142c50048958a1a2952449d06f079122464e98bf9146921f643e8b26911b294c2738a4090470e1c0a1830d1045190e528864313c922262e7855e910304d48ec487da26e32ba09ac52b01a62fdc440887d1eca2d9c324865504aa03fc0a081350ab621a41fc855e910b17942ef855e90d321a400f488190fa06f412a80fc90ff1434506487d8d5221ee28487d290f319647b244fb88b613ec22e42c5804a0b12439c0a9230610dc0e448718d0e1b2c42c425d87620972437c49909ad21b624987b5039221ae1f284b490d340847fc4867a0de43e47bb48638b3e178c2ee81c90c6a157a42cc3a90b3d18d624c863490ab006424d8dfa903709147af884b1a16206a425c33703ea01f48bb402f86d200ba3f2c1710fc9208e0d580cd8176033215cc0a90571206e05d801e8fcf0914134476789261d9a3f2c167003d1f861fb870a8fa7143451f42db870e301a060c0c121b20b6a3e5c59705211ece108832b22351d7683f90bd0bb61a22390c389020d1bfe17d87e4819b033400f46738286196419d863123ce1a8a08fc68b07660e2c0cd86e91d521c94339917f22c2192432a84ef0f223164336811f056647cc351467387161c948bf90970f2e1924339468b8e4a1bfc0c491790ce71e4434587e48ad71c940c4413d892e04f2214c50f0a162b0a1d4c5e30bba157a1bece1b17b90cf62408c5e81931bb47df405581920152164c5ad0d8d09d6240886683c7169462641238a6e3b4207dc831024603ec15941d38a1e2b6a0d8c2110ad603840d8415b87120072075c5fd01ce3f9c7a68428813703ac521809b0f6503ae04d837d1335026e13a8a4301d6056c0e9809b0592273204dc09b02b609d452181e30e520a745034275839e074a0f1c15b01d613c433941d383a6281c075815b0712026c0f1889b053a27320f1ce6503a703ac0ad809b07521ca419e415b948e056c52181cf0a3625fa0adc50d148d03ae0ad81cd01d6056e3ae8a0681d703ac4da809b0e520a6c13a89cc81d725fc28d8a468137292404d89cd17f228ba04dca4903a603ac4f0809b136a0dc414f81e3140d026e07589e102b6026c164872081d7056c07587cb1369074e52481d3136a056c3e5c29f039a281a3dfc2a7064235a20e9ca471492056c07589e10136074c2868a428ed30dbc2fbce731e6e0452075c0eb02b717dc503875d02b627842fb809b940e026c189911713e9056e2fb8a0702b61d7614f89b482b7056c4bf41e3874e41cc40d81e28bef25fc28785f68593091416486738a16288a09ec13d1fa117de0ec8a4284eb0dfc85041e3948a42b44fa415b870207d40f18b6e813709d414f89b5222e27d404d89e103ea056c1c08b6f12fe078e28c851b1446179c523415b853e26d413a911713ea026c4f080eb870e07d45b782451a163d7c0a1833705b60b541a982a9055615fc68f86730ad9026e1ca8369054a3ed48da82cd0bee17e43dc815b1e8a1d747f7809b01d61da40f147b3838e266a390c1d314851bf61ef9188879716941e5452d8a460d241a78721232a0b5a262c52309261ba437e8f870cc20d241a782d723261c820ddc58507d503260dd850f0191119e35d86fc8837197c2e943cb88063f54129c0650949072634886870abd06ee06484670376249c0e4895b04a624e428a851b1292257c32b8f65118d094e28c80c88393119c0dd8927039225840648253062214ec3dc8f3b22a619e4195891484a7119c0e4896104a623d443c81c311922fe449f425388ce0f2c48a887908ce094c0e188c884a7084423381bb124e07244b080c906da35a412982a711690f2e23381bb124e07244b080c904af0c5c33c825722a5072606484670fce119c0e4895f0796256c414892710aa07921e5c46710d2119c0e4895f079618dc20d892710961f2c4a980c9072a13144238914898b119c0e4895f098a10f448444c588ce24fc23381c912be0f2c31b841b124e212c0648373072a0eec3dc8f451fce06d447a887901c2086c463446d8e021bf41a585e10bb61dbc21f8fc30f21106e1bf87290e010f2e233841b0796249a20dc4670392257c425841b122a0e4423387cb12a6032442388688837119c0e4895f109603241b687cb12a624fc20d84e3126214b44648395059a46d426087b90f7a3d143a78fe70d8621e447a85ab0122468220dc467127e07244af884b0f96254c262846d119221e4064836d08ce46d428c87bf0f7a24e43d9874f0836) (ReplayFast.packedGroup 6 0x14541528bc3067e24ea09bc3370fae04dc42f42ed853a2a2a02ec1cb00ba23da13fc27f05d9017602e896913ea14644a481cb0386298c54e8d2f15b22844549836906263df47da4a11861a1f5a4fac1cb0a3227d24b4c1cb053a1464545456d871209147b483b30dd6328c2b686030c021ff24a4c21120ce08a4195894883ff0cbc34791c1011e46dc108906704661ecc42280ed03fe007a4a4c0ef01da0e8400f493f871225223ebc2450fad247e0948f8680f301e48be4147826e051c00f405d80ba072c28c8c7315bd01760e5805d11ef1464556405d8a320172336c29d15e115ae347866d065e15ac2cb86e4902309148678ca30faf212c48f479f848a0ecc1c4821b020a03bc3cf8f6911ee03241d48791043a20423d3c493127d11961958c9280bb072c0e18a6315c22b3c0758a8b00ba284418f84650d1625a2232c24507120ecc10d810501de1e7c47b8f6901921e443d38fca80bb072c0e18a6301d62a2c23983950dd21c94508805d153a25a40c08a93005e1ee47a287d7036a0384232914c80bb1c9456e839500ba086c54980e106d20c648e34a11839627d2503c29d161927d614f8a7693c3099c42d49cd8a2a2d724dacb4b16c6211c578499b96762bac4238b1c92ff14545d3496994c62b6456e8a9d062e057433d877906860b32423c317108d1b268da83bb07262bc2361c6c909821b0a4b3c201003d121e2fc84868d83481433b84e3107a1d3c360401d870a0072196c3ab04220cb4344911a929b2534608467d872a19e418b8f3f22a6038441e884305221e8c3a9820717fe0bb2221c67d08852596892910092c70dcc2aa49618ede1c8a4afc313108d257629b8e9a86fb19e41be495b8712178c2bc870492b30fbc006800b0119255e7628ee1081e36ea17fc3890bc60bfa4aac5a120de0a424a9c59b086125463a98882929f1cac8b445738d1a203a15ec573057925363be88411f2d252e2fa8844929309ac82a870483ff07fc3c843258702331a02ec6eb1eaa01742ba832501de086c39f4935849624d24a3c35b069a0b624a2c51912e9250e2fc8d529283038411447838e661e0a49fd199098924f61b58369134d24ee7e9905f052124e624c8c3e86630cc480d4937a01226c249ac3ab203924ce076893181de007a471c32d0422024c83b4491853e29aa192c32500c10c7e1d9852322de180416b871f0d2e180c1c4849084070a7c534418187120ecc1228ca3030200b488785d101863ce4382856d040619443c84181876609144718f8d1e72030c101818080bb0c7c02e427d9db239ca13dcac910522b0213cc27904fa09ec70145cd8b9a10e2497c519154524b628c897a8b9b17341b342799d0209e4708492b833e468a423c39b108d0dee19c837a8c2b13f462542cf8c421852162c2cf05891ece1d587b290bf0e048a842db866e0b6a428c16710bd0e961d2885081c71cc4071492986762fd2493c135013508d61d58234859b0e54166430f87620c3a030c38100c101c62068070924b0e143a08700924711dc55349218a1e142c54240838e4a020a48fc71b1ebd24764e485fb146d246e6ad865d0abd246621b91f8832b10440ca49178cf225ca478c8f10ac924564b78bf912f5244e4e28f02922327440738a32921f27447f38a32921b28b428a897a92172f9441491d8834f03340d3916c90cb3ebc432826a826b206409a41df8b2a077a484d0432321241e1d280c8920b17746fd45658dd61592481c50b0a122f12480c577209123fe2918cfa91fb126421648c78a1a143c46348fb8d36157a120c499048103060fa80c08cdf41bc715830a82f305e433742418d36090211bc1f9046d23e61b388f1235a135a41cc54b217d088e28088f083ef09143f382231ff207dc6d8801e902f205c30ac6150c3e3bba3c5c19f0f15168e41c85a291ef09bc2c1826891eb3fdc81f48f39b622212478c4ff22620d9a476c515140923a620c840d1b5d239e07e82c291cb0e047ad48e38a4617742f182bb04ce3f4a470c14b192d237e21b830091bb42bc183826e91b727542fe8a3691931c4c46448d98cce21aa46bc06720d9232e8ce80951c5523262ad8266918f2b8c2758abc917f1e4419a48bb812a2eba45cc73f1cbd04d609a84c6916f28cc2758a12916b14342878ab09167143c2848aa8915f135c0b890ae915722fc82848a98afa08ca019c2450065190e80986429147226450246438c8628f244cc51512e921f628a898690d30dbc1b6898490ab067c662482389322212384c3890caa1c223f0c96b0a2a2662161c869017e007a09ac19b070e04d43758523037a0b0c249814f0d522c9c0a2850710fa06ac05d87e507ee3f340a0902322da0d4c7c7850b14021c2e14e89c689f711dc23d8a1e87930a744c542c3826a0b0c39a83af1cbe148c67d83c9070e066c295873f1102168430482450192157c248c3a905fd0b0e42a813509221c2c16184fa8e1714ac09a88551962124441187e1091a0f2450a804310ae0b0c76188a30e15124642a849107ee208a248c49110ab0f2409a85230dd614ac454887b110213ec34b869d04ce0ea4429859f0d9e161c42a848d01a609b242ac19b114e10c442a807f019a09b227dc857037a148c1c383f709ae460c24c849b019a13ec44c82b8915314ac247887b037e229c5f240178dd6091400b48a781a6)) (q (ReplayFast.packedGroup 6 0x143c55d4409853a274a1ccc47714690d1e2918c6b0d1a196c457434586a20a3a176c30505d90cb6007800b03050c1618288e912ad0c162038413082a36ca176c4091b710ade02383ee847f4244640867081af064c89d80d683031ba410d8f5501de15d2062c5e30cc2167a049c35506b60cac182405d81260adc02e81cb0712179c27887331fc601741c480cb0bce3da4062829d139a2a2a049c1d501261c1c02e8b670301024e11f809305d908fe11f809300ba1bc47c484f1056d08fe15b809305da017406585e719be01741c485e701963da42788729169a0cb45bf839903962ab47b28637219e2db41b982a5003609b411f81ed068d0cb602e85e7019613c43948f650396006c13682490b0e1dbc06286bb0656086472842ed83aa2ed215bc1d50301024e0e1805d0712024c0e5832d0bce13c47f1872517b61454570409381260cb402e83890196179c7b4866d05da0db402e83890196179c7b4834517222f4c5b182b719be43421a2c36d00ba13c41dc873d0712032c2f38f69053a2d2c4da831710be0b340ab89cd0a46155c83642ed80ba0e2406585e71ed2072c17640938386024c1a2805d07120cb42f384f11fc61c944084093812601745f4879f053a2d8a049c05d0d56024c1968f6509e20ee402e873d0f3e23fc39a855d08cd024e1a2832d00ba13c435583b90e7a1e7c336805d09e21aac1dc873d0f3e3d9431b85e701960a7466f8b5f072a032c1b68b4506321b2416687b90f7a3d143a781b50d8603842d6809316a5119e8c5911d0c110d764059040868b01740e58ae10f3e0bb2196c3b903010bc626e84c2821f043c5da42ad8b924062126c95507fd061e076918e822b0ab409c9132821f2fe45d140c592fe2ab202ec1c300b901e629e91f10f21017608a805d03aa2c8a02ec05d022a11b202ec07908ce075402e8115066e031432c86ff0c622ed42ed85e10f7e2dfc6978bad1ab6266a062c337011e075402e8115176203145da873d0a061efc2ed8b7f124a19e410a8f3f047603843e540c5866e07541c286e90cc60ecc3fe8b7f175a0b8c5d3866502960b7c3ff818706b60d7407680ef18c901e608a846d068a119c0ea811500ba072c55686ff176a2db40628b7f00f2043c89782a5011e0d0437f8bb50746072c556823d046616dc2d88207049a14545d390bd20fe19d42ed886d175a05741788c10849b0d341a581cb155a1bfc5da86f70da234bc5d686350a2a157c5d3824d0ad20a2c4b44079822a01740628b7f03962ab437f8bb500f2043e4778d2f175a14545d386571ded01e6047834100ba072c55686ff176a01e411e85b70b62043c3cb86f50bb61b442af8d2f093a2eb431a849906b614545d3856911a603b44b440c5811e0d0410891a1237a08cc2db88ef040a0314196824d0b86172422f432d865a157a1a2c115068a11b60ea8af6868b119c0ea811500ba2db45d881cb155a11b45bf90cf0c1e14545d68ba3174e0d1419ac4930ff2148c19a88bf0d2e193c457434597620dc45da873d12c6452c856883b06921e743808637068911b602e8115065611b45da8d69108a2e8a236c32b011e0844119823b0afa47443628791184a284a233c1d508cd024e0498483022d119e08a829b169910fe233846d0bb617843278791087d04560e1829f09762c7438e88f71656072c53b8cf707722bac08a8b3f1a5e2ce47ac8fb506220c4c18b8b151676140c32c8d5b0bb617844cdc55f039221ae2d886e2822b2bac58e83910dfe2cec4cd811516721ee47a2886b166512ee0e1871d053e2bac25d8b3f06562cc46b488459e860d6c83044bb853e1c7447b8b2b0976198c58a44bb853e072c47b8b2b0e3a1bfc59d8cf715d60c64166815709751c7614f8a068e2f254c35d4503870a18c4281446b88ea11aa331c3230cc647d449f82348cc70e141d986630e2d0b2627182c88d8b178449f87b306561e444224467984a11b423386610c0610fa17dc725212e079432b907f06960d247ec85db05f6157c38e85970dbd08761268f6f043a1b14837475d865e425c3ae48af82f622ba3fec7fd0bb6178445f826710b7194442d47fda3ea30943fe86630c060cd2435c523092606cc0ab906d0d2e22fc3fcc66110d51c5e32889f50f223ef4126821d0e8112ee19587f8830f0ecc1c287ff1e82481c37486010c06061c3c887f30d7612547e187170e0a12ec1ae842c94271dbc42247f98ff20d2c0478211170a08ec119857d13eb061c126876e8dff0ecc39290970dfe1e5c1a589f50f2209342af49f58e4a19247ec46ff8aa6180c37f496982721d3405c8ff8927f176c2f0876e92770ecc291893b0e46180c30087fd0e82178442d88be92770e2c34b869d030e22fc12685e10ff923de1dc843b00b9217e0d68b5f056e2f4210bc217048e051a408c51517b50ade15b86c88e931e743a4823f127d1f5e1a9835b05560b1a0dcc1b907750c7e0e18af280bb01740c0831e867f0ecc65187d6863f2f340e58c6c830301740c081c315f1060602e8b9f03022f3c0e58ac506da0a745ab829f165625245c48d2f17920c7c1898a1116e10c7e7da85f91781060602e885f173e0e5437481cb158a0db447b83b30f3e1a2c5c48bcb1022045442382cd0f722f240ab8f450f420c7c0c081b516e2038419f48f7853a2d5a42fc05d173e0a7c595433f8a46) (ReplayFast.packedGroup 6 0x6ac04d850d1682119c58f41ab866e06ac286850b165d07ee0e6887e829b0e0c19b814d004a432a09fc33700f208e40a583c30a560cc410687370e7e0de409f809b09ca432c33c82a720ce35f40fd44e58a1a143c3e58aa108cf13843e24331878614ac198413f827e119c2f744d989b2146c4fd44d98a1a2a82198c33103b9119e375814b0926148c09f84b7042b1744016842c827f0cdc0a583790e0e04fc10a8ce305b247dc0fe82ab0f22222210ac3b30cce194c3c8855f051e3ae42e782131f4904fe09f8653128d01e611c8215094e08e419b87ff0cca052c4a38215116e31041a981cd1ff61fbc1e1852b0e7a01e47ce421584720f0c2958215059720a40ee421584720f0c29582cb0e8e0852165c36501360b2c26c8cbf1f76119c297421584720cdc3328ce30296251c3ff8353055607f41b2809b087a3fec3fa8f45182213942ed855f042a42ec4fe86b513d5139611c836501361fd47a28c11066e19940a589470ffe0d4c21e84e50d6a1e5a272ccb30ff113661b2809b059632fc19343c59f76143c53c42cb89f63eec236414d866e0e0c15390670cf235f40a6801e847316d416582390786072c1e0c29f13110b2e11c85b50786072c0e6899084fb050c1c1819b054e0eac1e282ca84730f0414f852b078616d411c827d10d50f062da852b078608e413e81cd160106ae18681430706326c0d580bd019e1f9445f427d8676050c75486a303961964494863d0c62251c1a982ab0b06025c13e86331e4a0b1a13ec529078108e62da81cb0b6a09f4272864d0cc613641dc852b0e7e28e419b83b30dd6050c1c1830d0e6a148c8d984e70e3e180464d8267035607f47f080bd019e1b2c11c46638c9a139413e85b50286072c33183370ce2139c3fe8a3889cf0dac284850b1206139c5c38317012a322416646718b6a13660e584d88c9b16d433884e504fa16d40e6880b17491396326829f09c91936435885f04fa16d40e586630136142459a87c5163513962da81cb0c9a217c13e85b50396073404d86630a1213945d446638396198c06c485f911a0a7c42f886a916f0cdc0fe917a90bf09f42da893b0a12217a446c5b50ce209f42da81cd101724ec5ce4671839619362da81cd0c9909f62da827d0ce2072c44683c301361efc405467184fa223433885b502860e0c18683370f7e22dc1b588d10356033c0b888be91a3142428589030bee2e1a45fc07d033122de13e85b5039614ac45b87370662193245bc337028607345cb8095033221445ce488d8b6a072c44646718b6a072c33848af8a1a2eda13ec27d0b6a0a7c0e681cb10db1424502427d84fa21ae2868509166d09f62da852b0396073439e917f0c6e21ac4de87bf0a122cd413e8b1a90d716d40e685091641217e2858b288b6b16d4287850914e516d614f850f0a122aa40ea897c89cb1f145be44d9936619c426c84e50676026c2da89ac908b143453246038676356c3468c6b0c0618043c8891b1fc21b8a0fdc1fb003d16d66ad868d18d616d43c848118a1a143c53d480b97ae2bec26c84e11a5e2e320a3c2a71afa19e40a347f9925e2e2a33cc1a11269193633c8a0c86a319341a843458f220d123e5c50d0a1e2b8a3cbc94514011dde71d8efd09823baa11ac68f04691dbe56b8d2f15351c762418fea8e0f180c34e8c388def3ccc30246cb850a084c86b465d85a209c21a8c65d06a21e4406f43c59f2a0f121a8c65d0c9a1b2c37b413f86b604fc1a845b38b6616e42af46f78f22311a198c379066104be1228381025d1b2603383ca8d8b092c7fc41538926054a361c15d15fd1ad639487ee847b16ec11e42b3856607ac0ea809a8cb7146c4dd43338536295a0f5c2b303aa0acc0e681eb15920d9456041eb8786161c159865b039a14ac0f5833315aa1d9c470873701fa0c9c2478e131dd6039c45b43338566196c2c381cd03d60d9433641eb8786148c0f5805b0dd60ccc29580fd15aa124c0a588e10972236435a84b7064e123c2a98433095a16f46938c5519ea34ac35f89108d6b124c46c8267181a30e232dc2b30786196a34bc9a10a3625aa32dc1d5039a196c1b284eb8a1a2682273c4eb09ce13945dd44eb978a13ac5dc46798a262812338c9b309ce26e226ec50d0a1e1372336c50f0a122b5c5fc8acc8cc314342878a648cb7143c2848a6083a714340e946338706196438285e10bb607246ad855f067621aa2b4c50f14b90ace2c3856903960acc14e850f15550ace2c3856903960acc14e88b48b630a742c345af9fce11dc3bb42b38b0e0a7415985688b0f0e142c381cb0a1e29fa2c3c385137d13be28589c6894f197c19d8c8f055631047468861070616bc0f28ffb01ee129c27785bb240115d61e18fc4870b14341c24569924e2d0a1c2c38503aa073460c45578a1e14245434385870a155c0e589d2870b0e140e58569124223440e5850f049115a61c281cb0a1e2a021c2cb43018214244e540d986460a9c1c2819b02861a8c85c82d50082027c06c45578a1e2a3a159c1cb06ca22ca124c29f14cd03ee31982b280f71bac0ce807b049203ea1e5c3cb216a311a060c7ef02960e0419b80c08a7b0a6c536413f83fa4772092d0b1027e049425c450388ee2b3213ec31704f9137614c8a7a89873c5475586b51e0d12ee2f38502848f091c7fc446d8a1e142c563446789be))) (q (q (ReplayFast.packedGroup 6 0x42c03c8105019e043405e40cf80f2042c43f80cf0216026c03c81050de2142450280f7141604f47dd40cf80f2042c05e850d141a0414067810d83ce21b2067c10b01361fd47a280bd00f204141e189910a1a304450689eb071621b40a29207022a1a8c0678b4302de27d415540bd878601e408581050a562644507887f017a282c39e916122fe18dc2848a05028a04fc08686a30136115422b8d2f0d8227ac4ff81150d4a254a05ec0790216041407b886c80f3059414f810b020a02f44de81ab036226e428689bb03ce026c03c8fba8363042c14f80bd137a059417d850d137506ae085829f017a26f41e18989072a00844d3893d0fea1fec7a287531e6a00bc90183bb02ae26a44dc83110d1e0c2c1088b42817b0a7c1e1810b131200844d3893d020a05940a2819b0a1a26ec374838b01ee1a8c4dc80bd0c7217dc8808319013626a43dc8fb5192e124c42881151e8a17d44d8861511a60194180821d1fce26920b2c29f0216083209ec46f028a0e64193813d07b62fcc35284a70862193c2ed85b2827f0e2c8b085db0fe504360a28b2708ae1a8a040c5bb06820202085c1cb020b143c2ba81ab087e06ac09f8a6d078629740b28ab30042248c286829b15622a0404781b1065608448d08105021a08cc0f688ef0afa042c22d8803127e13dc7e941b18dfe08d419a88b282cb03847a18aa6822b059408a41ab8a1e0f0c7e284df027e03841ca81b50efa21047a287b90042080c1b4802f240606ac0d8829f14d607fc53c41b183560ccc1b191670bea212209fc50f036204fc27341b18a1e06c2232c32f02de06620d8c13f09ca0f0c0d88465087e143455882fb066a477a232cab312462a9c44584d8836304fc0d8843f8a162a920d8c13f08ca139423b89230a5e14343fa8ab11e8a0bec19a8235087e0ecc0d84477827e248c09f83c309210cc617287a50661119609f83c30ad104fe09f853c878b1bac2498523192e16d41fb8139068f068423e413f827e143c14f850b14dd04fe287813e83fb124c1a3413f827e07f4272829f004229a42328a7108ee137453e82fb066a0f1453a44dd86d217e46a984dd1f6916d664b83f70e99160e287850b14bd14f628781aa83fb0f0c28781fc83630cac0d844e589ca22ca294c3130ec1139628784e488cb1fd43fd8f450ea63cd4017815708c9139e29e8a8089cb142414f8a7289bf0f0c0fe44dd82ae0c4c23244918a5e1fd479d84d888cb06ac2328490833f05540cf8e6289b32acc553914b14b9129e5fe84b688fb141c21a88d282db124c292816d20da16940ce86e91f6610cc35d817b096a22ac2168e0106921c1220dc639144d0f064c3897112ea18e44c14383853e26f21bcc29d13a90d8e14f8a7c866729ac14f8a9686630c5433d82c8865b0d0437242cb8bf22472155c32b170909265888f37005d08e61898319153d06ae14e8248824b0cb48ff8f9301b901e623b89b080431424287850d00420aac03c83c3070a049433081cb134104963c181ab0472129c0924239853a29720d5ca57094e2ba2092c29915e9008603c8385024a008428681cd0661008609282b500f20e14155833b056614342878ad510222b240a5865f17e647b401081ab053222d20d5c72d083606ac5724125855601e41e183850a560b2c0e681cb024a08e2165c2ab056a01e4159838505960ccc28785091e160de41b1843d053a22ca1bcca7314fa10f46978a6a86c70ad403c8385073e0acc3b782df02ae06cc3be884105322d2455943338aea0b2e3c182ab855601e41e182cb0a1e0aac03c83c306660e12165c1cb039a2e6a155c1fb055601e41c2850d05960cc60e589bb05322832165c1fb055601e41c284dd11690aae15a82ab0596072c0fd843d00f20e1415984bf0a1e08d414c8a6b08ce29e2165c2ab03f60ad403c82b3070a0b2c14c833108ce282a198c43d13d50b2e15582b500f20acc165846713710b2e21e89a88557143c03c838503f60aac0e5850911660a6453942ab83f601e41c282398a12083414c8a04841b14244d941fb83aa2062077c15d12e501e61e1807901de07ec0ea81cb14ba07f614f8a5683f70f0c077807907820832092c4a7059503be11c81fb0cbe0f0c3b3836305be03b4077812483f701e411c83c303fa072c28781fb108907f61e18079066207f414f850d15d907f619b833100f208e40a583c30cca1fbc3ff8ce3128e0d8c0fe82ab06a60ee4295873d0f2225ac7ce8c4086c70cc41dc83c31f8d0cc603c83c3066207540e5856883f714ac0fd433180f20f0c287820d932207344b5407984720f0c03c820d0cbe0b7c07680ef0ece0496092818281df0cec0a5865f128e03bc109912f051a0d4c1b142df811e467213dc47d08ee2ad211acaaf152e119c555420d847201e40e581d50a5607ec09f88b481db0cdc153821120ce35f48d8801f01da092c3a541fb866e07540a586650fde3fec3ff82df19c6251c39e835305560aa40fe8791058e061c498413f853e204203cc079027e07342868a0d053e26ea09fc0790a560f0c11c813f0ece026c0fd81dd0296197c106852f04f6137c5f991ec841b13ec5f9832683f70f0c2958747047204fc32f8079029607ec11a87bf0ba622ba0fdc079047204fc3b3809b0fea3d1460884d8835734bc550413f80f204fc0fd829f047201e409f814b029a) (ReplayFast.packedGroup 6 0xe1c0018a5513460dd42848a41039a05148df8a0f017614a44fe83ab022a05046c0846481030ad40108079070e095409a8657028a46fc0a78fe3097a02ec82684411066125c0408140826b01e4010825517c902f606180bd10f6049e15e91d8823b000c44a40bd818602f40e68021000614ac03c825517ca2dec08440bd8186073406f8127017a06f415e811d04f502f615a8003141e02f406f4127800614ac39e916100f2179c5f2411d8c722644500847b03c102f615e80bc81bf01e4061892680430f0c0618020807727ec43089e68043008428489990a16265415e84c68043037c093802100760474697850b026a2fec26341358042476421e88cf13dd047601d8003112a008400188cf10e100ee15a81b1024e0e1408e8d2f0a1617ec6a981570a1228844f9803b0fa504760018509148100ee01080030a5621e47b284bb0ca2170401d882081bf037c08e8509098e0af44e5411d823a037c5fc8509098e01e43548a2c823b037c00180790a12131c3548a4081bf13bc06f827b053a242c44b40df90321aac14a809b0006225c05ec50b017a28aa06cc15109ad000e37580d9000600841d98ca3028e07ec0618135048a0e04295811d03a206742938c5301bd07460fd80030186036401086eb0766328c295881b03b9047606c800300420ecc12283810556000c06c8021018609141c083b303ea3d7c1398b6f1f3a047462940df81be0cec1a88c9f04ba06142df40df8e7e074406f8c510da50aae0ce8c5304e70e040fa88d507522dba0a3c381064619e40a382a7219635f44b34247a3362642001c0c30a1a091c00189e6848f030c26380d9048e095403c42478006042628589da81b3036400185b081b307ec06c824700f1036606c80790e4a1c8413940d981860f0c0fd852b216603640018587078607ec155810914b90aae00181fb00f232c44ec40d983f601e44ba8247078601e40fd89270566264400181fb08ce276406c89ea80070aac287850d000503de14e896e80070ad40018079018601ec07b898480f70ed43928d1307121a2c3c6868500f50aae06182ab01ef030c0de807906661aa400180f723b10cce14a800301360cd4199887a866b01e45e3833506d2000c392811f053a262c294856b13810cd606181fb066a000c07b887e866b07ec436427384e60cce37d807884e707ec5ce40038186131c0de8333067e0cd403c827307123d94903864f124e0da4001899f0a5227e414e89d10f22445219fc00305650cd6001827a8667000c2848a3c864f038461542b383f6282a001c0c3098e06f4061827305560acc18c832700f210ec0d1825104aa249c0698bf709c2042c0c880fd1bd236ac70380030ec601b2193c2b3064e142c4ca4327852a026c45087c10fba13ec7dd43098f223e72159c2b3061108e617f8238861307ec44b42b3855609cc0fd82b2857b1aa403c42b3932201e43548255026a2e944e185af14050aae0fd8fc4852b04d403c427b8a16289a139c50d00f2030c528827303f6030c09a809b0632138428584c7145214ac611873f1d5509ce0fd80c31419091e5d08b010d5222d211cd1150422200a03dc52700f508d62ce830a84670cbc34486e4843b066442684b68437115c7fc420d939614544b742038a2a28820f5c68d0dc9020e14a835303560d24041891f0caa1c020f2c34b0611074e38e83db08661ed46b641758122120c1ed87db0e3a11844a9864b02e904168d9860105ad030e28780c280c30c8c03040c383aa072c06188b50186070c52e8079020a2a04084caa712464032082c245003610fa061c50d03ca030c14e8a8e8187030c10181e515922b54286839506d2083410d81d30a4607ac082855d078a41b457188c704722af433a81088437143403c83690a522524550420d80f2030c10181e50a1a2b9410e850d06d217e47da8313222e2a820f2c0c3040601e40f2820d04360a74490421b8a1201e4065821b08de09ec1ae8502843701e4278872503ca0e5414e8557151a480c3e087dd1f7614bc54483c515050836284850b0a5608347b284f104e619b454341e580f20e24285839506d2091400d8ac104362b2c0f2879f08da08e454c9203059a0a9429487bb02ae10a43a4852320da178c456421b80f2091400d850b157e091400d83691e8617e40708fb504360c4c54c421d8a1a2b42106c29d1509080e10181c3053a2962101c079048a070c2c1801b0cc1030e06182030a1a2a52101c0c30b6201e4122820d15910606375833e8187080c2858079043a2a442d88079018606045658a991a5e2844561421d8712032c2f38f690b61080e0e18a5b04060a741c2420384062112106c0cb1ebd080e03c82450036160a0f6c08f066e2fb2061c6eb0766030c651856d126617442f187d7005a3d4a0f5c6eb0a46124c2a0816702e2079e1a388d2828f0c8c0a3414d82860532097c54f13c1030e061812e836312fc0f54033833a00ca0d5c687127105be2c38b44824f0ad415940fb824e03ea0b2c0bf048d04fe374890481673f5446540b180620af2001c0b3000602c2086cbdf00e901e603c81cd021a131a09ececf1c4a12a4784410d83aa01e2085c1930d4501e6285810d00f2042c500410d8a160a7c03c810b135d04160ab8173059a0c641898b9481ef0e2c0f240cf8a12266205ec41b13b501e603c810b10fe)) (q (ReplayFast.packedGroup 6 0x2e0a1c5c00317250e1e0018a3a870b000c57e437580062e9a1b1c00317b10d760018ad886a3000c531434780062c0a19fc00313390cd60018bb28667000c5cf433180062e62193c00313c50c7e0018b768613000c4db430580062cf217ec00316450bb60018a7685c7000c55642d380062b82160c00315710afe0018ac4857b000c54942b980062b4a159c00315b90abe00189808557000c5ea429580062b3a13ec003146109ee0018a4a84e7000c545425d80062d3212ac00316c5085e0018bd283f7000c58241e980062efa0f0c00317d507460018be8837f000c52741bd80062ef20d8c003142d06ae4b9800303ae2a720d3c33917d9066e723871082eb3c3c4168f1482df1dcc26b40d98d4203620a7c69d19b5051e2bb90aa8283000c0eb8bb2826b1cc429c41278dda1bbc2af411f83ea0e047af82172195046e0018a0913ee0c4c4f14017802e0b6c154881a8217000c05e8aad0006017428d8bb2817b000c05e81d700ba042c0e1810f16ee2f8c56f8b050236257c5c9411b8006017408d811f03fe2d9208fc00300ba2f54001805d0bfa039c0758fe7179a1dec06587510a2a11ac5ec8175177d046e001805d053e2cf2087c00303ae043c08d81d70386146c001836f15b2298c2948a9c8237042c05e81ff0006075c08f410b8006075c02e810b17c62fac0e18b05053a046c5b2829f12922cf2085c00303ae070c093813502162de209ac51b00062b645708a6308862a72093c003024e146c5318c1301c20a7c1148a76824f000c08fc29d0a362a2a08dc00316ee02042c58b928217000c5b98af31a5e2daa05ec29f000602f40938003017a046c0eb8add1676070c08f8b02817b000c08580bd03ae2b6428d8be2817b000c08580bd03ae2b7c59e81c3160a211c5c9829d12922d9205ec11b03ae070c28d800314ee298c05e8003026a2ae42418c72826b000c1988a9d053a252454540bd800602f455c8091114231cc3dc80cb1e8a0c9c08b40bd8c7e0c6405e8951105504c633d87de8237000c08d80030262000c0eb8a93063e000c58a8847053a2dac4a4816e8263075c5b9412783ae2f8208fc95f053a2e444a48b628237075c5ba410f8a362a4a085c00303ae0172084c3db08b21bd425a40e58e26246413340df81be0392021c1cf0085039648989c51d621adc78f40df8c6e1fdc4e28f050d7a3aca066c453225903161768305018a255c2058ecc818b105c8f44043802e000c02140bb8006282405d89b68187000c4f18a090632292a05dc299139d010e09a8020802f073400b40318a46163200bc043002e00c405d80e1037a073c08f8255000628245278a2514622c1c24340bb806206f407e408180060bf2018c0310087073c04086a90085020600181cf029e293202ac003139e293c4ce82d31461010e00180c3149900c60de81cf0076026c00b88570d2207a43b69183008606fc02a8245006242bc837881d034e0ae2018c70907f201a402f8189010220740188862810306247b988590db21b5c11d4055891e03fc4538003139e28944ce84691461010e01d809b002e215c34891830eda1c240f481cf07ea062402a86d7006203fc12a8043091a12aa02ac8570d220fd41fb870910b206ac24e835b019a21cc0a040318c921bd460a855e802f073c00b8003149a278c0a38a08802f000c010808104aa278c52583690632005c0018a4f111e28c200bc0031462278c5258319144a00ec04d819b0a46123423980170b3e32bc2f185dd1476099c3208fd31d421e440858499017604fa00bc00303360e1c00b82a3037a26744f18a4b10ea068c31b839506320da445082cd0f721eec7a2879d036a0b0415f80e5023600c402a876b0a2204c2060c003169a043c57b4081800628244f18a4b06320da40de899d139e000c1c980808077073400181cf141204d400180c502862fdc01d81cf029d00ee01d81cf023900ee062803b018209f40e786f1037a049a060c1bd018a073c060811d0076053408440c1818a073c01d8021029a000c0e786f1037a1ba406089b706d6037a060c0c5039e00ec0cd8f55019e0302062c1cf0006278c0e68021018a06c4001813500061aa406141b1818a000c0a7c5171449051e525863f028e000c378873f14960c6431f829f136e308c354915e828f000c378873f144a1754518848d08e6461a062c003149a03140108147037a000c4ce844313ed051e010814500760314010825500060e5c5128a311282121a062c003018a293401d8003023e293a062c0c50006292c31c8a08818b06f40018a4d1412293c0628145800604d614f89b6818b000c5048369133a031429489f6818b00ec122819b0716005c1d982af026a46fc0628308826b066c1c58017055e220446a82ff0abd049e001811d1d5226744fb8d2f149d04760018a4c82130084001836f01bf267452589f7062e1d82060c003149a030451d40cf8006267452582e313ed030e2898a3a80e7101403940bd89c6334a040cb17146100ee01d81cf00f3000c4e7403b853a073400181cf1411008650480038186131c06180bd037a0084275807901be073400180211a5e0204286803a8103008443d4079823a00860108079039a000c33982550211000e0de81350102000c09380cf01be092403c80210a12445c4f94135810221fa001c08101be008403c81bd048a) (q (ReplayFast.packedGroup 6 0x20548b380e102ae19d42fa9079023a0df40b688c503d108660f781c503620a7c41289ad071223142f39117048a09ac0fa8b6883df07147bd41e9838a3d420a2c145026207360e781b0828b05140b5c51b038a286a0a2c1b102d605140dec1c51326071c0d8414582da07140a2811d1ef6445c0de414582da06c41be8144837b0e5c1d587bf042207340de87b91e8a3cec85d81b3102a0d6c68341cd86320a7c58741c583ae06c60d8800303d2072c28d8130837f071479081bf1e6107160e286ad0d723c520e2cf230d5e3c1a0dfc6b31e2506f68da910106d62c3a0cec3a31e8a3cec800870d240a055c33a88a5013505b650c81d7037905ae0e781310e6205ac39085190a2a2ee20b5c1d71ea105a60d990690369058e0ec81d713fd05160e781318582075c4bb411d93da075c1c9411b989e025c2568f4881f70fbc2a183ec80f70f8403d40f5941a03ce28d897481e30ecc8ac40cf8f86161436784ad08660fba05dc51b04e501e603c851b039609ca019c1cd006501560e6801080670754008c2af0a360abc05d8011023a1fbc2704011855e004401980f1019e03cc193837308fa0c9c232833f04f609dc0df81ef00aa0e9c85640f381e202ec157851b01e60472067c09b017600cc00882af01ea0c9c07d80cf070e1fbc23e40fb81e202ec32340f581360abc23e801104f600cc19f860f08ca03c405d80f386fe424a05dc0bb01e300cc0ee40bb855e03c401980bb08ca03cc03c833f20e606fa079c2af01e200cc19f81bf17f209f2078c72908f902ee019833f002209ec15782e101e203cc08e8729037e07bc6978b491e7e026c41e87a301760e6c1b982a5062a09fc2aa40f38a360aba078c2af002200cc19f847d00f20e9c13d8729037e34bc8d3809b01770c9c1b284e080670a6c18480f3006603ec05d90b7047203c205dc0f300660abc0e2802106da004405d827b037e08cc33a8677013605fc5f780f481f701e40e2832481eb046c079c1c5004205140e28021002209ec23282af17ba1ef43a78033017603cc07a80fb0262026c0b1838704fa02ec13d8baf012a06c424784e908ea3a620b1c36508f904c633d82c9117606c207dc14b09c103d61c081c50042004413d8465055e2f743dc87a101ea0ed43758391006602ec0ce884f094a026c0ab8169030a058c33d82ef05460d9c16a8201204103ce0e28021002209ec23282af17ba1ee43d080f500660c9c079884f094a04c404d40f3804209ec23283270a36047428a838717ba1ef43a787bb0f3a149c05d81b701f605ac04d82c9036205b431b8f6501e505b62a8812b117505ae0ce85d70926159403280a50e9a087207dc6750cf641b404d40f5855e0714010836d00221432019c32b055e0714010836d002202ec2858337038a0cac00882af0a2a146c1c3811d006605b4079c519078500ce0108145064e1194010827b0a362f743dc87a10136434c0ab84a50cf6127c103811d076a00cc7bb80c2806700840618527033a03cc07a803305fe03ec1588790823705ac0df8327055e0714010836d002202ec13d84e50c7213cc119407b8e26476c3c8401184320714008852904320abc010836d00f606fc163811b111e09f2163c32500f211f40ce83b107020914629833b0dd219646518c9f0f0e09141c081f505fe0b1c5b74325853a008203dc47d064a01ea008c52b00420864294832f018608a410883a1002114ae0e282188a530c2410c829b838a0a7c010421984320f0c28c82ae84330abc0ee821900f2146c08e8b55053508660ee82af074e086484f837f08f90866399821885370a6c184450f80ca42d2149c3490525143605d850b804206fc0f782328a13029c1b3434587660d12078c0f1055e03c423e40fb8712091441780fb1eca04fc40242ad8496463c054828d1ee23dcc15645039f460ffa27dc61b1d5d13ce04d8675218d0d8e28a836289db13b446044ef8b263682276cef7008e3d22275cdd90c22376a074c3eb23a603a2273c1f504d61d0c020902089cb0abc270c515070d137e2f0856289bb00f484243218642152226cc517057d131e74e84c71d6e187475744c79d3a131c30b8eac898f184c74e44c58bca0f7482544ab800612ac0fd420fa32a083a25ec3af12c112ee1a48cba89570aac21480eb08a908d61fd8f290b42203a083c731020d08ce1cb8c2c83130cbc0c487090aa61a4c11a82328953436c2528e6900ce42bc62341ff800607fc253c33505fb0a7422a425d84ba116414e82fc84bb0a6c14f825c89230ce4372448d852a17e4169447f890204d21d6c1c713110d86182800306110bb64b681d705d90b6e35b8f228433047428d81cd055d05367cc86f6807300e45928361069e00b42e8826b18ad030e14e8078817709ec01080bb062e119205dc0c3054e086416d814d0175086601082a706220abc3c281dd075a1d9465c821900f20a641848381163220c43a0847d8a36047223dc0030e7d0b3e16788170c36188c78b4477826e0202236c29d04e5119e35f846680bb124c374851d116213143d385070b8a14b413387f30b422d82001c00300b907be00181ee88d7000c63b44698006433a233c00309e5119600189f688b3000c586445580062d92221c00308fd10fe0018be68853000c5e6441b80062b7a1e1c00314490eee00184ec8733000c54e43938006) (ReplayFast.packedGroup 6 0xb340ab854106c502e602d81fe80ab000c02d84a70396015405d40b38a26146c15c4055853a148c02d868d0dd6145c19980770a260dd2008c33b00aa005c02a816d00b6072c05980550022180c0e5846d02da02de28d82fc816b05b4059c3350a360b8a008c5230022053c63586011236356c3c8868d0b6e1b8a03dd0f320d9004602a814300221cd472d805500b61b5412e4055929e15cc395852300b61a3402a8539090a1244675837b16850156346805b0e56253c2b9815f02fa0ce4248805506f6075c5a140778926235c836816703cd00c6343886e804b120c24080168037173428340018092162403485a920de01dc20e80010036396c0188117004a0fcc03d81150e3501ee00d8e5b11de1624024802507e616a401880691f6e0b7a012c02500923534837841d000216a403b8031022e01a411280cb0172115c47782cf00f6126c201407b85a22bbc6a540318b52162402482251a9a0094837841d00f60b3c0348001002e07a400d8e5b01460fcc01885c50abe100c21c82410d36029c3299183043a0812018c0310a0d028e20180a30abe10cc42a801f049e086c48c40a384821a6c7fb9183086a054203dc01b0b52182403d801703d201240128d4d0036396c00082210b5201a421991950806126c18084cd058623bc87283af01fd01ee00b81e90b1201246a6801b0b5201a41f98609232a00c624984028037000401280491a9a41bc20e85890b5201dc108803100360fcc03d85c302521254051801703d214e412f872711d5028e2c4804907e6070c08b844104ca074416f814b0be2063c092407b8b120124012906f083a0004018801b07e608842d4807700f6045c22082650fae028c0e8841d0b5201dc08b81c307e60844092919c8147107408b8d4d00d2025c05180dd030e0d240599047095a0b62059c4d32339028e05a90b109a6215203dc02500923534837841d000200c400d85a900d2005c0f4807b04ca036c09d811b080501ee00b81e90b120124012906f083a14e4000803100360fcc10882210b5201dc0348225040e01ec12580a90b8a100c2af80a30166476a051c24b015213f48c783b31d72012400c830f0b12005c1f981d10146061445288730cea06c405b80df13b227a44f2867d1319037e24f8315141502de4f589f90632275a051c4b903321bd40ab80c90306280428b8a0c80f7005c0f48589009200946a6906f083a0004018801b07e601a400f84972302141a00dc5a900ee01a422b844b022e1b1400b801b003d00c601285890092089483782210002028c1448285083a16a403b806903a201ec10280b703d214e40f7819901be448c0aa819f024210cc85a80310c09037e2d48077033210740f48539051201a43a684af01be42d401882ac83df00942c48049044a41bc10880a3050a0a2403d8205016e07640eb81d100d2081c0ab90b5099a037c1378e6b019203d40c1c2eb13f6146c4b940b780020094024906f083a08842d4807700d2005c08b80b70e36100c130878b0fca21da03dc0250b1201246a685a900ee088483781d1044a000410880a305120a1420e806917da0b140cc807b022e42d457784cd1f9a141a03dcaef05120a1420e8069002e14e40c190b50fca0ab47fc807b07e5060e0e3806901aa037c00c84cd030507460e58101839e005a06fcd4d03d2075c1688b5b0a0d03264f3851b12e1028e20e82ce800341bc20e822500020a2c16785a9213a037c891800105060a1c01280491a9a08842c485a900ee06dc05184f503a20324102826311e5032615482c522d9028e22580250a0e126444288ef058a066200dc40303d22152000c0df2246088401280491a9a16a42c48e5b03de085c2258219060200042928bef0a0e208c1024001804a01246a6821901be448c10b844b0b12089411081ef1cb616a407e8101014600040fa801b04c622140648907093209041d785070be607a439d85a2800300940248d4d20de448c22583011cb6107420282210b5201dc11288ef056a0e9487283af047216a483e80008473216c26f4001897e396c170825d03d214e439c81b10d560c6c3d690650faa00048438db90c36372210cc5a92139085e2c4906f01be448c0f7841d0b52427472d85a900d2440c89f914308ba135c21988fa83df396c2d480691f6d06de26684d30859037e0db84af004a012406f813903a33534034801f1266029400b81e90a0d037e0348025009235340db84af0966088411282a10b5201a420180e1014a1594283830103d2149437180df068e085c0e882550bfe0e8c44341b7844216a403b8199004a01246a685a900d206dc11c821903dd08e6110804920de16a403482391cb624cc0b38402847321dc0b9909c843b098c17c41ef897244a40f74219892642720f7cfa5095907a62d480690d61073616588da838b24444cf40c5818a10c408e41bd88f204720d8c1b109f625720d8c6230c323a7a0b6c003002d05ae0e580168187398484e828c80ab0efc8554021879e047200bc0550042030c008829f002e0c220b1c03b013504760a2811d02c60cc20a2c1d9006504c624988ea823b06c40eb8f7b038a04741288f50823b04740d8813103ae2872098c1b1039e0ecc0d8813102b6075c4d6413182d604c208ec145039a04c40de81c5023a146c50d411d83de0e5c0d882190f723d1479d8c2b0366))))) (q (q (q (ReplayFast.packedGroup 6 0x4de088807521b616e42db8137023a000c70b4137822201d486d82310afa15dc2bc85611b1e364c6ca8035010a1e243e7818f07b2128c6c84125804e1a042b8411180ea15ec2bb85b700063b6c2db857b0afa08c403a800321b636dc72e80270ae21e2483281331c19000e1e385370e7e1cf44298003024a0772063c5b90876031c24540758afa0444118857b047a01d411385770af216e42db854f0ac20a140ed81371b7a36e42b884a30f121f3c1ec818f818e063c00b4137850a047473e8ee30ae21e04305844f1dca43e4707820904860b842ca8ee9205604da142cec71b5e39dc2b887810f12182c832844f1d9243e40998e0a84ff0c04794421794160a744e841db9b820474773418f818e10ec08885b9031e24042a583ff039e0c1a0c7c57d0876122c010857b0aee15e42a5920907fe3bdc801810d1365031e2db85770222063c0eb80030876076c063846a83b7000c10b8ef8818f240406385190101063e2dc843b03ae12220b5c0b3031e371a088c46f0af615dc0ed827f02d6044414282878a3602020b5c5b9037a05ac142c1d704ff16e40ed81b1002e073c28d897a83b716e40d8857904fe076c00b85d91469076e13f85b90362076c142427f8b7206c413f8017050b000c155427f8b7206c40de846f03ae280c13f8a2912b60a0e14f89ae84ff15ec2bb85790a96118451a8f6510a647f41ff41178cca045a13ec04f00e509ee15b904704ef152c0e9c1d300260ffa139cd2702a234fa137c53701890996398907e84c73fa4794872284c3405c036425584aa3b3c0af8ed284ab07ac08e8efe84a71424283424b831e061c767423d80ea40bc01a8dae83a715341f2843882bb3c1c0a88eea826f04dc7688eeb031e372a09bc1371d96061c6db4137816604746e1407980f21152065c137002e070c06580810a3612aa09bc017000604fc09b80b48197005c05a8003019604fc09bc0ed0179032e00180b5026e032c09f811f017904de05a8137053a116209bc29f0169043e0a181830d8d0206019824b05da02041c082e302ba07d43f3846c8103043c01982e3002e000c20d82bd02ba094c2898081026e0ae418c82b3112646f40e941378066005c001810f057a094c09f848d0e76092c17689490656414a087c033002e000c087873f026e09cc14a801700660b8c001841b06de0e641278351021e0e541598317162d04de01982e3002e000c20d824b05da04dc05e823d076646cc300815d05ae44e4639423d80660b8c00b800308360e6408782b30ed20b4a0aec0170006106c12582ed01961362087c03305c6005c1cc824b05da057408788430ea600bc09b82bc821f0a54087903905a5057614a824f06a2043c1698bf904e5043e01982e3002e000c20d8295049e0d4412582ed00220d740878181067609cc07381f5011e339c11e815d0571094e15a8033017a0b8a127c1c3002d092e019829f05c509063648253079508fe4848f48847337bc6c5815f1be108d66e881b91b6d08866f68df1037237ba10dc0a104350876810826a8437112421c41a98e2606a20e0c1c1002d086628e8fb2807b00f41f7854b1e21085e1e3873e84230164174900e841f002c1f8416b841e05ac28d82be841f05b421441af833a1ee2025c04b003d05760be815d119a06ba105c1d9002d036606c899883371c9c27840d983ae0e1200cc00f0032126c06c41098306066a03fc3db0dd204240f384b5086601fc38b4175802e147404d820b02ea146c08d417582ea005c1088a050436147404d8a030a3e283c29089910e6217e44a6875d13d505d610b897511da282c00b851d013613dc10d8175041e060c28f8a0f0cee280c2fc81b10431083e2408fea82eb02ac00b851d013605d41078a0482eb005c501851f141e17e428e809b141619dc10d84f709ea08740ba82190a621ce408481b0843b005c29089910a3e283c1d1851d0136441c41d8775043613d40c18fd10256052c01d89d912ea0dcc0d242198a3a147c10c421b9402085c4a2421982ea14c477288271dd1085e00b851d02c5084600b851d0136083e01d8898841700ec4ba419b874619dc2fc819a840b00f407d41ff83061b0a0fecf131e4206e476e41f7880a110a0f7c405210d0476207811c83d7104408e41b9881a04720d8c4750239063e205811c830f105408e418389c604720bec4db0239057e20c811c82a3105c08e414f882604720a1c5ad0239030e7d180c2823f0cdc08f40d98a46036209fc011117104ee008823480bb1c9c02e40438772010a097c05709dd049621184a882431564097411b8282283208bc20b02d90456291814e803b00740b640df82be05b206ec3a3037102ee0fb8f8e8173179c09f408380161bf202dc1270c5d015681292090189004602a81cf017201544a7805b01062d0c00888c50916169a008c05b00aa02ec041837706aa0d244a785730e560044291868d0dd62d0c06e886501be122c06240df828e237206ec077047e1b8205dc05506ee0d5c39580110a461a340cb850503d614fc27e849311e9020e2dd80550e561a3436f80bb129e15cc0088083047d02ee02a837706ae253c2b9872b0a46124c640820e8173075c02a40b3880e0472040c4d90835015600b80810396015405c81fd016502e60e58c730103072c0e1800303f6016c19a8011063e0da420d80b90102) (ReplayFast.packedGroup 6 0x65c0a380c50b0217a42e390ab0bde064c09f81731bae3d241f980f900320a4c6b84019832e051c06281931bae3d248918019239d051e41c8193027e05140b981d10aee051c2f48337044e15646eb81c70e720d147a4801d01fa2434106847304f107760bb84ac802f077400b421984de005a0d7c1af002d084619e80168413099400b42038432005a0cdc19b002d07a60f4801683f7183400b413b8276005a083c107002d07e689e801681c7038c00b41ed918a005a02ec05d002d079623f801683c3131400b4135826a005a0adc15b002d048e091801683b309d400b41d796c2005a0eac89b002d072e4528016838f0ef400b41c584b2005a0e1c5a7002d069e66780168347191400b41818e06005a0bbc51d002d05ce0eb801682db147c00b41658e4e005a0a0c521002d04fe0e38016826f1cc400b410b8e56005a082c539002d03fe29b801681e314d400b40ed8a66005a065c0f1002d0306060861b0c463c040c38dce818308e40608e7f1dde318c6dd40c18c323b940af8dbe817b427405ace610521028e00b851d077a1b4403d40918b2e33ac79986088103152c1f8407980be42d2019c1bd0039009e147850f0519005e0e8801703aa009c0b68081016a0a7c28d8304804f05b405a8027053a01e2013c0810066028c0488026814705b428d843e804f005c01980a301fe02d405e80c101da1584291847b22de11a412880cb1d6a065c6e881f9046e39c489380271c3246e409940918146030400b803301fe02d405e852308f60ecc38f867501da032c0b6814301220a1c1c5831f093e081c11b40ff802e032c0f64033820a005c0ea8033002e032c047810b034e0972019c081006603fa082c01100660302001c0030b79032e00b81d5002e032c0e580810182000c07f80ed802e004423d80ec81970744040851b0209028e0658287014504160b684a681ff146c060816d002e050405e8181053e0d82076c3b302090376375826700ed030605181d1050d028e051816d002e05040f080c10656005c0d180ed02da050405e831f03c203041b6824f03f60aac07f843f17f20c6406e807881ff005c080816d11c60062076c16d002e05040f080c101fe0d8414c80ed08a903fe0b6801702820784060824f02da07ec15582fd12823d0a060c36d02da0aac00b829f0bf20bf418284771f6902de0b2817681470744040404580ca3e9201fc29f025d00660808173016e03040e3851d003200fc0ec87390d2a0fd41fb80ff0cfe135c86085bb012a13fc280826f03ae137416e858501fa028a01fc329065e1ce200cc32b11fe04041fa86090b9641f435080c1075e006405b872f0a3a05cc0f290c103ae07447e4803f008a04da060c0c1006604fa060c0b700661cea05bce5f038a070c0ea81d703a2020405b80c0838b005c0ec8017077a04042118e5f06b203fc00b81c7042e07347878f1d0d721acc0e28f2d1e5e0c8c0c9823f0be5071607e8ebd1c3a1afc0e241f3865641bc0e0830a83bb04f40e7812303d63c1a0e7c15f023a3b5209ec2351b9504060b9810102e641bc09e906f233e224c0e0c0031ee9033e06280cf033b06740e08d2b02be30020e0c187029e30220cec273180904f6195830a826f09c45a14101832e19ba00ec01d0416280200ec137132a00740808979033a276c09e8a2901be289c1be89ef0f7e1c2a00eca2b033a276c09e8a29003a0ecc385419d802e06740e78978833b080c00b81c1026e26541058a010a3628a445087b9033a28ac02e809b0c1e27bc38182828383082c5008a27027a28a415a8017008625e428a8a21053e44f44d7413d802e073c28d8978825f005c0e782ed027a26e4087809b041626ac00b81cf05da07044de812f06ca269c88087b91e7624da0edc65b05d9070600b805d0cb506be0d79100821f043c10589aa821f043c097c9bb002e073c28d82ec821f043c4d38017025e26a40e7843d031f0bb409ec515136504de0e38016825f26e408789a7025e262409b89bd22aa210c3a9813d17ba0bb209ec12f0382262209bc3b5003904be4dc8017108e073c176410f9372005c18c81cf021e26a433d82a50ef20eb2087c2ed13720c6400b81c71312146c31c89bb137a147c39387f10a7219d445087bd0e9e043c0128519135d04964f880e71381046612288670519044625891208037094c00d40038a9616e478885b920de000c45440c7804e1f3203acddd023a3b7201ad0231f4a117a001c003026e044411382310afa15dc2bc85b90b6e43cc0c7803500ea15dc00182271d0901d62db85b90af215dc2be8231044e044409b800321e6063c01a8f09022215842dc85790aee15f4118800321e6063c2db8227026e00d46e3802900ea0f643e8875f026501d62db85b90af215dc2be8231044e044409b800321e6063c01a8e3d022216e42bc85770afa08c400190f3031e48242db822700ea04dc01a8dc7005215ec08c80c71cd9046655b8788818f1284014854b07fe005425f854d0ac20bd40f982b50c761904042802b1a06132c6a2813d1bea086c08c40858b2a084201ac54f0ac204746d18da71b3a375401a84a307b21f1c305812f041201646e982e1005640ac6ec400380ea16dc0018125022201d4118857d0af215846d28ddd1b9600d404284a30f121f3c06383d8824b04442be85b9023a39bc09b804f0249)) (q (ReplayFast.packedGroup 6 0xd601a82c3049a2d0a025c09500fa02240c58e2b07fe072c04040498032008404a8bfd018100e624d80c0806f3a5c09186bf1da900ce26181b905b63ad2010c021012a00b60b9848a804300b40c88095011203ec0b9801d006600640c89191012a008476381310c3e3b12016c191012a022407d9191032e05cc019801d006e00840168e94806f025400c843b037a175401b80211d8d00b60bb8135028a025421d80370202023c03e80890032046c4fd831313ce0c340198ec702360c4c4f3843b00c607d41c0821c8043023c0e88095004225f421d8037003200b406d89b3021a02b41178220805b023c04a810113e6074400c803904da00b48754039845608bc0fa89df00720c4c1058a0480733a6c0dc8e98805b027c0e8897d003209ac1c4851b147d006e4488a54800305dc0168001032206140a4906d0b4a006c0048131033a033c18080c503a613b200dc001030a05dc83685a50292052c0c88193005a071c0b9801903a20fdc3a681a10036031416e83e1024e039418084370c0a0074263905d08e614647788982803706842d290f71dee0c0c37488df0d7500060168493096e00e41f190f7092612dc01c83e31e9216140bb83f508420fdc093800107a213540ac8199095a10dc400801f01ae05e40e190a280033d2424984b70b0a00e41fa812708420f8c01681c702ee00640e881cb031a1f940d084ad086e028435d855f0ca618b40009091059d00060bb8f4b00360e34000826c8073124c25b8f49005a05dc0048131040a0f5c0ce800d00160234256402d892605dc0168c971e9212dc004813107ce01dc2d28f11019d00b60e3849302ee06440c2814b027241b4016817b07b601fc18180c4805b06140bb906d0b4a064400c800902620674062820307ca10cc2af80dd1ee60b3a00cc177005a012c0438019092605ec25a8f49001204c4216819103390066025802d028a05cc0e880190bce00fc4514019807200642bb8581018a06440c5854b21823c4201cc04b028a05dc082802d0e7200e446480490e32025c09f817301f2012c068800b0bbe021c2d081290c1218d41a580ba812f012c0bb810511921bac04381290932127407a4049809605140bb8105005a1ce401c88c90dd6021c09f817301963e8407e83530c6a221404b885500920fe41614097809605dc27e844b0a0a166c06240498072012c068814502ee0414016873911923e841aa834908b601241344039812e012c2f58f790866171c05c8177020a002c0a2802d0e7223fc0e8838d02e6035438a803911e103560658b42817305140bb804b020a00b439c86eb0866215447f85c703a20e340b9815304460ecc5a14097828a05dc0258105005a1ce4043813f02e6074418681211986035405c809682e300fc50540b98026221405c82c281ab012c0438cc3028a05dc082802d0e720484186801f01aa0fe444240d58096021c661830d003e05140bb8105005a1ce4375815309fa05cc0e880d508b60fdc8a04153809605dc07ac0a7005a007c1fb80c10262450406240a783423d9a043c177009604140168019028a05cc2bf86f50e721bac07a8fed0be6418c334830d07021264053818502e20b5410082c3003e021c1ea825281eb05140bb804b020a00b437a87390dd615fc24980770d3a411418688e102a6079c098805f019d012e0b9801d03a205cc0a2804b12890006000823a809700b400c81730ba207440bb801d0356012c08286f501ea260c4c3897b08e640ec404404b805a05140d58177009506ae0b9801d03a2070c07a81158a2e261207ac17301d3146400e40c182ee38ac28240b9822a03f2025c739020900b60088177026a04fc0a2817303a200b44d0898514aa046c204829f1376445c4fd804b0f7200bc4f381f519ce02a628a8a3e80973cec8a58a34805b146c2e8801102ee25ac4ba8987053a0a7c1b7896f05da091488b89730f92145c379801d0a2618dc2ef85e512fa07140e48ef711ae0f6c281401982ee041401680190dba04c200cc02d001200640cb80c5033a112c101914100160ffc0168197018a002400c819d0b0205dc21684990252115c2d480c0805b05cc0bb8019020a06340c98197027e05141fa802d018a02e4225858108ae0f7c1fb892b024e007c0d0842d060212642af81290b8e02a407e8fd306821ce2016c197031a0fd40bb8019020a064c0a2817303a21b7411685d1005a15dc093821f07ee012c26f8885012f00fc07a404b82ee126444f8507086a025c02540b9818a1ba40bb83f507be0fdc26f808711f9029e0bb91d680330d040c98197027e05140b981d10032029c0bb81050df21bd47a480e907ea16041f981c30dd2174401680b90bda170c2e380f9003a2d0c179851912d6260c4c389750cfa06aa05cc5d1005a16041f9800d02ee0ea424c80b8814f065c0c6801902ee041437c81930dea3d2407486e9027e05140b985d103a203141fa857706560cdc1168227005a083428385c5012e10e42f680a704d108362e8802d03863e640bb81050df21bd47a480e90dd2126424d85b30b8e23e41c783b70522038400e890d090e051e28c898681d303a406281318b36000a00cc19702ee20e400c8003033a031409891d2803320e40c68197028e03142c083f7024e17a42e28019041a072c1f18159060108362f783810b0217a42e38d708033) (ReplayFast.packedGroup 6 0x372a001c0090026001402580231a9e372c0188f15005a1114228845320de000c6fb8e8700b21e3c3ca8fad20ca07c40368e6f1c2e01f40d140319a9e00c2011c005004600a40258031801202b2014cc1d02be3582011c005009605cc00980290982026c0bb906d034620dc066800300461f0c005906f215e00c42758dd08063057c7388df91d1615bc12d81de804700a426081bf004500a66ef815f1e45008e837802302be3a2c0318f20804737446ee808f1b510016002800b1f5100160029209002604c401186ab21b6385c6e5805102e612fc0bb80290db61b347558f1509ae41b4173849b20de3a1c01b87eb0b2a0ad43c98ff10f56389c18e804302a900a625f81311b96014478980311e2a01bc0148e87044a031c73740299b963b4401490db16b2385a018cf1302621aac313906f010a3a1a002c03d000a04749048177097e436c6cb813102e6002400980310db61b34836918309a2377c6d682e70d56016401b85950f260ad47f887ab1b360c74021819e806304749048131097e3074355859b02e60024009807509460eec3f4860b091641bc0188da9060201646ef403d8262004c011d07117561114886800921b643f4904817700f6080c0378c1d18ce33bc6878c42800b05cc245813121b638340098db700a2166c691800920de482473d84bf00620c0476f805905d21e4c3ca877120ca05840028132802732b465580231c76004c012803d1c8a166c7d48131211e48240058d9f02ee00c47d98e41023a2eac71b403d9c82008c71d8013004a06e40af8e371b3e00cc17b4013809a387c0098d9f008e391472080231c7600f42158e3708ce065c719404d802606446cf4013808e39140118e3b00d6004a01ece41008e39140dc815f1c6e00f46cf4047804638ec0b984230915008e023804d004611bc029c1c7241101360118e45029e3902011c04d1c6e030401182f71b3d008e21d80c1009a38dc1ed81fb00d239140b684f708de3984718805300e2378422e802300e61d543ac860b0f320f4c0fb85fd04be392a038c04d1c6e313c06b4069809a107c71b404d80d205cc0388047018201341e6846f03f6069c4a9816d03d20d7c40f8e311bfe392c1408463017a2722038c427009901a60598e40809f01e4062404d8c463912009cd9f01aa004c6568cab0146393c18084bf1b3e107471b80291c82009406780a51bfe013c5a7827d1c3e1d6c3f6819303de1afc71940138146393c2d28d9f083a38dc0148e41004a16ac6558cad1cc2100c7188013009a16440388b4f1c9a387c314811100d2033c355809f0a0d035e30e8e4881ab057c72040a39c82108c72286b3084a107471b858f0ace345c40387ed014638c473084bf03dd028e6cf8e410d660652034ce451c6e159c0148069014638c2067cfdb2302392c3088e48818305dc0fd40bb82e62d0a057c0d3015d02e66a98990815f157c44280ae816306dc31540a38b22014c68b87af00e5023e260808e813f05b484c404782e6011a01cc09f029205dc01c40a181de25aa04fc17723220f9c01cc03900ed026607f9209002d025e09f8990811b05dc0b74081931e26444d1825712d500060a28000808f00740e88473125900362d0814c800f243c4cf40038006001c0b58dbd023a3b8a003c0ff0006376408e8f0c800700340238099012e000c040906f1d12001c0b98eff030e3bb422280a100560234315809b0982390a046c595000e12fc0bb8507099a390c17480590f261dc43d88ae7101a38a48858f188103000c00680470132001c2cd92091f4e43cc0058bab040600c410f4003808e3b4c2cd90f31c6a482425f906f1cf2003404c800700061aac0188301005602143138ed70dae3b6a018c177006210cc2db855e801b011c04c8097000e0034016824b1d8d00364618177010203ec006800b07fe02342a583eb095a13b204ccd551a2a15ec3414097808e36d46e6857b0b36025c08983ee812f166c2bd8c0f000e48247d3906f20ae002c6d38d9307e2080c222844d1b7a028c6c68547013215146e94047800e011c6da8c0f02e6371c0a78dbd012e37548858d9901621114050906f0056369c04f84bf02ee141c26687b71b3902c62c281bb07de003400588c3011a077204bcdc7029e36f46078007012e00ac056cd0301421694794808107fe002c07d40a1888a09fa04bcdc7029e36f40b98c0f000e189c04b844520de369c04f84bf02ee141c266808f1b39027e04d862b0982367204bcdc70d72303c0038faf1b4622f425080b11b32230c0bb8080811f1ab40314047808e023a040c27b0e89011e0a8815f1dc6011c2008e850c563ca4461812d1c7a00ac2298e1500b209846fa404782be05447718d45000e05dc02384930a0e111413b8958808f22f48378e85019a37d40bb84bf1a8a001c2228507060213340158e3d05d201643c987950ee24194573806d1c4a3854023808120ad02561fe83fb0a96083a047c5ab04a902261b68fb4810f0db4166407d840604b2031c6270109015e8378118809704f40e78f0703d63b42024c033204900e60bb87e5099e029a01bc0570f3500d60bb91830b9206a4082403380fa022404a804b009200e401080ff032246440cb813f028a05cc8478e2b0dca00d42788171006600da01ac3ff0aa6152c715908f0dca473401a85eb058603f47b0864303f9))) (q (q (ReplayFast.packedGroup 6 0x6c1768029130a445c44180a112e6026c18987670191006e0b9800d03a200ec01183b90056001c004802f2012210c3a9829f10821df4412851b1376006c88b89fb18220c4c04d876713cd00be0b98696801300140b9800d201220f43f1802307721ce40fd80030012055c01c80590136267c33b84c8800f00140b9800d0062001c0fd829f0092179c097400782e60034018900910861d4c41f88130bf206c4003899f028618942e88ffb1139001e018800702e60034018802f13ca00f614f88cf008500be0b9810901360d94080897106fa275a003c173001a06bc0b9900910861d4c420877d000e0a7c0da802f025e038411489f8807705cc0e88a3702e600344c3803b13d2268c011803d0062294c18c808702ae05cc001800d14a622843dc87a10046011c02481b101fe05cc52981430002026c172818313fa07cc7704049800a00941ed8bfd00fe04e425b404782e600342f38382800700140fd80028063001408382090cae011c09b8135069e176c0188341088e012c2cc805a807b05cc0248986807705cc0248173001a008c4678382804700ec09f802303a200f40068173053e063a01ec1d102e624340b9800d2012210c3a9803d12fa25c42899101130a07b44c1403d82e640244218753053a145406c89cb13be445c01789f2804707440b98023007604fc029800d061a01a44cb896b00c617e400c8089053a0c444c58f8d109600f2034c13f004600ec029838100d201ac0b98515145901b628d8a3480d705cc006836d053a00cc80485f912863ed441d815706221dd4028819901fe04ac00c81a5015614547b489ca80d305cc186897b00523d0c4a1824501c2055c02880ff0032239442582c280c705cc006829d1ec2262a029c00d053e010e0b9812f03a2037c0ed403b82e629040e8887c804705cc04d803b02e604fc3f081730086008c09f809b001a34bc0298a2d13e60a7c5fc89b3222e272a029c1730136014c697851502e601b44b94053800a05cc00683b90a2a0f040f285131309010e0b98042804705cc0118043948205cc0b1887c8047008c2fc81b1001a1f64804402382e6026c5168515007625ea006c13f02e6014c0a28043013601a4507806b00c6282c4c88d6501c2481441e87e31406008c1d5802b10821df40d98157004a19dc73082f1140a0f6c0068093052d01ae0b9814500c601a450780430136282c09f89910212280a031c00502e605140348a0f00d607ec0318a0280d7051409b811b02e6010c0a2816301e5010e0b98053028a01a4507813f1322280c2fc8bf900de270c3ab8173028a01ac03480c10e7201c40b98053028a04fc4c88069141e01ac5018bf91386445c4d587bf13b20dc48a5883b0eea14540218a0480df05cc0ab817f017101ae080805280d305cc029814500d2397c0b2806a80d305cc0298145075e01bc012806880e307444ba406f800a098a036c7bf0051014e0a28173012e05cc4f58053141e01b4012806f004a00cc008813101fe005a037c1730136058c4ba807100de2812038c17d0efd01be0b9851b02360bec08b8a0b0c1e2762036c17300a6283c034c1c300d5014e0028173028a014c03481e500d501a6029814502e6280c034813700d7046c0e880f280d305cc031c13f1322016600181571285014e09f8173028a280c4f5839d0bf21c3c420877d1322091c800809b02ae074402888a301fe0002028c0c1000500a60b98028800f05cc003404380860302026c0250105012e09b90bc808f04dc84b4043804a217201ec38109cd00ae0b9802b07460e54507402b82e626441cb89a2800b05140b9803d005600140bb8163013605040b684f9133e268c14f80810c7226244c68061079100f60b98174805705cc002817702c605044b58173000a05040ba851b13420a7c28a898903f20362002c173007a00ac0b6800502ee058c04d81cd22ce21043be8fef129a24546a9812502ae2d0c07881890a36006a01ec173005605b400281cd22ce21043be883b0eea05d40bb816301363fbc4a68915121e0a7c092836d0c72043c14e89bf023e33cc190402b82e605b4002837902e900160b9817502e600ac0748173008600140b6802b06da05dc04d84f9008e012c529884713fa01844f488a106321eec04387750079012e0b9816d21fe012628d8a54808f05cc0b680050a2a2902021c173000a05b41c1402b82e605dc0b1816d130e00160b9817702c6026c0ba8d2f053e0014176911712e500160bb80471e7e038405a817302ea010c3dc80471e7e03841d1881510821df40d9800502ee14ec188816d02d24012002c17302ee026c0b680f101da3bf40f486230c420a44002881f0055011e0b9817500861ee429d831102ee026c69783a30cea011c3be8841223e459c4a589f0808f05cc0bb809b0cea0e8c0b681b5036603840ab84c101e203b43bb81e90c4618841488005103e3c32021c17302ee026c69783a31e8a3cec0da81b3223e459c40a80e102ae27c42fa86751cc23dba01ec157007a03c4001403d804a181a01bc011006e07541d9834d018500de0b98145168500c61a086e6805b05cc48b8986805324544b5402382e6039c4e1401782ee04140048003002e133422285070052353a009c39f162d001678384c11e45000e024800300a600140098ef3030e3742009c15f029e370a002c05302ba) (ReplayFast.packedGroup 5 0x1bac0048001027604c4001801700163f5431584cd0e460d241aa83570066086488c80b10cb9002e005800f0066002c003800902760054001400f8012409404c8054801700040048095000a00040049119002e001c001801b001e002c06883e9011a00e439184bb08a2006200dc0010012005c003813b026245041678009000e03fc0014017800e002400180010e3242bc005801707e2015c6404017800e0024857813b0006017c00ac1310431000e0018fd500ce42bc0eb4001800a0024000801500f6482200ac001000e0054085832c802b00140b980070012000400a809b0c56090413183af0766006a00ac0050dd601da000c009002a007c0128027000203fc7158016804f00247944025801204ec003401f8d9a070200ac009000e3ca47ea8ef700a20f944644009800a001c01281d903f600241ed8015003e009c38a81e31a86040c61886a6804f001400380271fa6066c0e8802a804f0014012800907b6005400381fb0e32013c0138090803f00141ed81fb03b200940cd801f0e2600a401780310a9615e462640318cd6052c190402f8f664242014c21121921794094401f800a0ebc1ed80250ab61c8c34c84bd0d3e078c44285790421005600483c5000d00260b98009002a001c09f81d11f82453401740158012005400380250dd642d4002885502ce00d2004c00d000e066c0ec8025005200c409f801f08c207847ff85d10252424415d81d10011007e002800703f600c438c80d101a602fc00f83f7005e009e7308245004d00c60e88005000e1bac01880a70052022c01d8025009a034400c8460806300a401284fd08b6034406980bf007500a6002817303f6001c1ee83df03a200a401e80391fa6311c01888e6807b001401481d107be001c37580a7007700c400f4029800a001c01486eb042a00141ee800700761e4412281fb0e321264061403b8052177c606403991924592014c3df004a00a401c81d1006100e600f82c3013a42a2018c0070062032c0174031800a001c0fd8715005e0914109828e80530f740128007005215642a98c25015e00be003819b005700340b9829d0812146c4b74029800a05cc00381fb0e320f7c01285a10c1200a4015804500ca11c422e402b800a001c1ef81fb0e321684304824505860fdc061402984821e1c05b400982e600240548984801305cc32180090de620d43a9851b004705cc4b58983114225c200dc173001a0ee414e8217079207fc4e0400982e621a2003c13f02e6008c00681d10076001c4cb8009006228cc0d7803d13b900260b9806d12f5001e0b981d10076008c00683b90056001c004900910861d4c14f802f1286)) (q (ReplayFast.packedGroup 4 0x5cc002800301be000400e851912e1000e0e88002800f05cc00085110039000e00181730002007428c8982800b07440024003827e05cc355803f02e60744005896b0022003c00187a9000e445c4b8896512e5001e0b981d1001625ac007800700c20032008c17303a2001c008401382e6004600081470039003e0b9800902e6074407b400782e6000c35581d100020074005896b0022003c0b9829f000d00460b986ab03a2002c4b58001003a25c41b483190a2e2614008896f0766056c01f401182e60744009897a800f3e04097400382e6000400e80070a3205cc0e88002800f05cc00081d101b6001c1c0800b00220a9c1918041205208a407b401182e6002c00081d101b6001c1c0801d000a00340ea800f92de03ac4bd400d82e607444b983170002261c0168d2f102a08cc04d883d06861e8c8e48207004210ba005c17300130004074400782e6000400e851902e6001c00081d101b6001400489730302261c14e911712dd00260b986ab03a2001c4b88005035a008c3dc8f450002007460889650136261c02e851112f9001e0b981d10002007428c8002800b05cc000801d0a320452001c13f12d500060b9800d0002001c00181d9007d000e0b9800d0002001c0018011007d000e0028001000e00341dc8263076602ea000c005000e) (q (ReplayFast.packedGroup 1 0xc004897c800705cc00281d1000604fc08380e303f20d2c04d800b001a092414e829f131226a44d2832f1ad1003600281d1000607e401b80128017) (ReplayFast.packedGroup 0 0x173028a000c00081d10f2d000e0b981d1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30772 : (runProg 6 (evenMask 217) (s30772,get4 s30772 0) p30772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h56 h64 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R Z4850 u8 8),Z926,Z926⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5998,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2828,Z7087,Z2828,Z2828⟩⟩,⟨⟨(R u84 Z177 84),(R Z4043 u8 8),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1167,Z5104,Z1167,Z1167⟩,⟨Z2067,Z6218,Z2067,Z2067⟩,⟨Z3021,Z7608,Z3021,Z3021⟩⟩,⟨⟨(R Z352 u103 103),Z4426,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,Z5300,Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u110 110),(R Z7819 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z558,(R Z4763 u8 8),Z558,Z558⟩,⟨(R u93 Z1531 93),Z5666,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z6702,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨(R u84 Z1017 84),(R Z4869 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1848 99),Z6030,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7207,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5136,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2136,Z6276,Z2136,Z2136⟩,⟨Z3044,Z7709,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),Z4527,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),Z5457,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3261,(R Z7841 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4782 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5723,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6798,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R Z4888 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6094,Z1940,Z1940⟩,⟨Z2962,(R (R Z7382 u64 64) u108 108),Z2962,Z2962⟩⟩,⟨⟨Z284,Z4206,Z284,Z284⟩,⟨Z1330,Z5158,Z1330,Z1330⟩,⟨Z2199,Z6384,Z2199,Z2199⟩,⟨(R Z3073 u64 64),(R Z7731 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4638 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5506,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u49 Z2494 49),(R Z6632 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3317⟩,⟨⟨(R u80 Z807 80),(R Z4814 u8 8),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),(R Z5791 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2705 u37 37) u61 61),Z6860,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4010 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5066,Z1138,Z1138⟩,⟨(R Z1976 u110 110),Z6156,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2989,Z7540,Z2989,Z2989⟩⟩,⟨⟨Z300,Z4362,Z300,Z300⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨Z2248,Z6432,Z2248,Z2248⟩,⟨(R Z3101 u108 108),(R Z7797 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z536 u12 12),Z4707,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),Z5574,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z6670 u64 64),Z2522,Z2522⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4832 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5854,Z1752,Z1752⟩,⟨Z2777,(R Z6931 u64 64),Z2777,Z2777⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R Z4854 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7127 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4123,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1192,Z5109,Z1192,Z1192⟩,⟨(R (R Z2077 u103 103) u120 120),Z6242,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3029,Z7618,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z384 80),Z4451,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6540,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7824 u108 108),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4769 u8 8),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),Z5675,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1025 84),(R Z4874 u8 8),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6048,Z1856,Z1856⟩,⟨(R u113 Z2921 113),Z7278,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,Z4166,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5141,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨Z3051,(R Z7716 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z455,Z4542,Z455,Z455⟩,⟨(R u76 Z1445 76),Z5474,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2433 u103 103),(R Z6604 u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3294,(R Z7848 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z714,(R Z4801 u8 8),Z714,Z714⟩,⟨(R u93 Z1583 93),Z5735,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6817 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3982 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4893 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z6106,Z1954,Z1954⟩,⟨Z2973,(R Z7391 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z288,Z4235,Z288,Z288⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨(R (R (R Z2215 u35 35) u41 41) u47 47),(R Z6398 u64 64),(R (R (R Z2215 u35 35) u41 41) u47 47),(R (R (R Z2215 u35 35) u41 41) u47 47)⟩,⟨(R Z3078 u64 64),Z7744,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4655,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R Z5524 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),(R Z6640 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3323⟩,⟨⟨(R u80 Z811 80),(R (R Z4818 u8 8) u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1654 u88 88),Z5802,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2719 113),(R Z6865 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4015 u8 8),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1142 u88 88),Z5089,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2001 u37 37) u47 47),(R Z6168 u64 64),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2993,Z7544,Z2993,Z2993⟩⟩,⟨⟨(R Z321 u8 8),Z4378,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,Z5215,Z1380,Z1380⟩,⟨Z2256,Z6440,Z2256,Z2256⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7801 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),Z4731,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6678,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4837 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1757,Z5867,Z1757,Z1757⟩,⟨(R Z2781 u120 120),(R Z6985 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z967 84),(R Z4859 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,Z6014,Z1834,Z1834⟩,⟨(R u56 Z2841 56),Z7148,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z185 76),Z4135,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1197 u88 88),Z5118,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2082 u120 120),Z6256,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3033,Z7630,Z3033,Z3033⟩⟩,⟨⟨Z392,Z4474,Z392,Z392⟩,⟨Z1413,Z5434,Z1413,Z1413⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6548,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7830 u108 108),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4773 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),Z5699,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R Z6741 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),(R (R Z4878 u8 8) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1870 u108 108),Z6070,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7331 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z271 u8 8),Z4178,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u93 Z1299 93),Z5146,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2172,Z6358,Z2172,Z2172⟩,⟨Z3056,Z7720,Z3056,Z3056⟩⟩,⟨⟨(R Z481 u12 12),Z4571,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u84 Z1450 84),(R Z5483 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2469,Z6612,Z2469,Z2469⟩,⟨Z3302,(R Z7852 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z4805 u8 8) u103 103),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1593 93),Z5744,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u84 Z2663 84),(R Z6841 u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z4901 u8 8),Z1095,Z1095⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨Z2979,Z7493,Z2979,Z2979⟩⟩,⟨⟨Z292,Z4322,Z292,Z292⟩,⟨Z1352,(R Z5170 u103 103),Z1352,Z1352⟩,⟨(R u99 Z2232 99),Z6412,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3083,(R (R Z7753 u64 64) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z504,Z4674,Z504,Z504⟩,⟨(R u93 Z1488 93),Z5544,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3335⟩,⟨⟨(R u80 Z817 80),(R Z4823 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1733,(R Z5823 u103 103),Z1733,Z1733⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4026 u8 8),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1146,(R Z5094 u103 103),Z1146,Z1146⟩,⟨Z2031,Z6190,Z2031,Z2031⟩,⟨Z2997,(R Z7556 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨Z1386,Z5230,Z1386,Z1386⟩,⟨(R Z2267 u12 12),(R Z6448 u64 64),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3158,Z7805,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),(R Z4755 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1505 29),Z5620,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R Z6686 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3427⟩,⟨⟨(R Z906 u20 20),(R (R Z4841 u8 8) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1762 u97 97),Z5962,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2785,Z7010,Z2785,Z2785⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z971 84),(R Z4865 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7162 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4143,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),Z5129,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),(R Z6268 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R Z7705 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z406,Z4503,Z406,Z406⟩,⟨Z1426,Z5445,Z1426,Z1426⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6556,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3246,Z7834,Z3246,Z3246⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4777 u8 8),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1564 29),Z5712,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z6759,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1039 84),(R Z4883 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6082,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2949,(R Z7370 u108 108),Z2949,Z2949⟩⟩,⟨⟨Z277,Z4186,Z277,Z277⟩,⟨Z1322,Z5152,Z1322,Z1322⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6374 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3066,Z7725,Z3066,Z3066⟩⟩,⟨⟨(R u76 Z489 76),Z4603,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 Z1454 84),Z5494,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6624,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 Z758 80),(R Z4810 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,Z5754,Z1606,Z1606⟩,⟨(R u84 Z2670 84),(R Z6856 u108 108),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4002 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),Z5059,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1971 u110 110),Z6146,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2985,(R Z7521 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z296,Z4347,Z296,Z296⟩,⟨Z1356,Z5178,Z1356,Z1356⟩,⟨Z2243,(R Z6424 u108 108),Z2243,Z2243⟩,⟨Z3091,Z7761,Z3091,Z3091⟩⟩,⟨⟨Z524,Z4698,Z524,Z524⟩,⟨(R u93 Z1492 93),(R Z5559 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6660,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3353⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4827 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,Z5845,Z1737,Z1737⟩,⟨(R u56 Z2750 56),(R Z6877 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4031 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1154 24),Z5099,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2042 56),(R Z6206 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3006,Z7592,Z3006,Z3006⟩⟩,⟨⟨(R Z348 u103 103),Z4414,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1400,Z5280,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R Z7811 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z554,(R Z4759 u8 8),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5646,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨(R u84 Z922 84),(R Z4846 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u99 Z1811 99),Z5980,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u56 Z2795 56),(R Z7026 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,(R (R Z4851 u8 8) u103 103),Z927,Z927⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6000,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2831,Z7099,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z178 76),(R Z4046 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1186,Z5105,Z1186,Z1186⟩,⟨Z2069,Z6222,Z2069,Z2069⟩,⟨Z3023,(R Z7611 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z380,Z4430,Z380,Z380⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨(R u109 Z2325 109),(R Z6530 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u110 110),(R Z7820 u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z564,(R Z4765 u8 8),Z564,Z564⟩,⟨(R u93 Z1532 93),Z5667,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),(R Z6706 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1018 84),(R Z4870 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1850 99),Z6034,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7271 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4159 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5137,Z1254,Z1254⟩,⟨Z2150,Z6278,Z2150,Z2150⟩,⟨Z3046,(R Z7711 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u65 Z446 65),Z4530,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1442 76),Z5459,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2420 109),(R Z6566 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,(R Z7842 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z671,(R Z4783 u8 8),Z671,Z671⟩,⟨(R u29 Z1569 29),(R Z5727 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R Z4889 u8 8),Z1065,Z1065⟩,⟨Z1943,(R Z6098 u64 64),Z1943,Z1943⟩,⟨Z2965,Z7383,Z2965,Z2965⟩⟩,⟨⟨Z285,Z4210,Z285,Z285⟩,⟨Z1337,Z5159,Z1337,Z1337⟩,⟨(R (R (R Z2210 u35 35) u41 41) u47 47),Z6386,(R (R (R Z2210 u35 35) u41 41) u47 47),(R (R (R Z2210 u35 35) u41 41) u47 47)⟩,⟨(R Z3074 u64 64),(R Z7741 u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4643 u103 103),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1469 29),Z5514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),(R Z6634 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4815 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u80 Z1644 80),Z5797,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2708 113),(R Z6862 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4011 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5068,Z1139,Z1139⟩,⟨Z1987,Z6158,Z1987,Z1987⟩,⟨Z2990,Z7541,Z2990,Z2990⟩⟩,⟨⟨Z314,Z4366,Z314,Z314⟩,⟨Z1368,Z5190,Z1368,Z1368⟩,⟨Z2250,Z6434,Z2250,Z2250⟩,⟨(R Z3102 u108 108),(R Z7798 u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u76 Z539 76),Z4722,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),Z5578,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z6672 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4833 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨Z2778,Z6951,Z2778,Z2778⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R Z4856 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,Z6008,Z1831,Z1831⟩,⟨(R (R Z2837 u103 103) u120 120),Z7129,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z182 76),Z4130,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,Z5110,Z1193,Z1193⟩,⟨(R (R Z2079 u103 103) u120 120),Z6244,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3030,(R Z7622 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨Z1410,Z5424,Z1410,Z1410⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6542 u108 108),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7825 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4770 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1536 93),Z5679,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2575,Z6723,Z2575,Z2575⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),(R Z4875 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1857,Z6050,Z1857,Z1857⟩,⟨(R u113 Z2927 113),Z7285,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,Z4167,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5142,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u41 41),(R Z6290 u64 64),(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨Z3052,(R (R Z7717 u64 64) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5476,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2435,Z6606,Z2435,Z2435⟩,⟨Z3296,Z7849,Z3296,Z3296⟩⟩,⟨⟨(R Z722 u110 110),(R Z4802 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1590 93),Z5736,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R Z6832 u108 108),Z2628,Z2628⟩,Z3585⟩⟩,⟨⟨⟨Z87,(R Z3983 u8 8),Z87,Z87⟩,⟨(R u93 Z1082 93),(R Z4895 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z6108,Z1956,Z1956⟩,⟨Z2975,(R Z7394 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z289,Z4247,Z289,Z289⟩,⟨Z1348,Z5164,Z1348,Z1348⟩,⟨(R u99 Z2229 99),(R Z6400 u64 64),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3079,(R Z7747 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z501 76),Z4663,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),(R Z6642 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4819 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5808,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R (R Z4019 u8 8) u103 103),Z141,Z141⟩,⟨(R Z1143 u88 88),Z5090,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2002 u35 35) u47 47),Z6178,(R (R Z2002 u35 35) u47 47),(R (R Z2002 u35 35) u47 47)⟩,⟨Z2994,(R Z7545 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R Z323 u8 8),Z4381,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨Z2259,Z6442,Z2259,Z2259⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7802 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4751 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),Z6680,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4838 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u97 97),Z5868,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R Z2782 u120 120),(R Z6991 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),(R (R Z4860 u8 8) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,Z6016,Z1835,Z1835⟩,⟨(R u56 Z2843 56),(R Z7151 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u84 Z186 84),Z4138,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1198 u88 88),Z5122,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6262,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3034,(R Z7631 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z394 80),Z4494,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1414,Z5436,Z1414,Z1414⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6550,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3242,(R (R Z7831 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4774 u8 8),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1555 29),Z5700,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z6743,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4880 u8 8) u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1905 109),(R Z6074 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2939 113),(R Z7352 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4179,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1304,Z5147,Z1304,Z1304⟩,⟨Z2182,Z6362,Z2182,Z2182⟩,⟨Z3060,Z7721,Z3060,Z3060⟩⟩,⟨⟨(R Z483 u12 12),Z4595,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1451 76),Z5489,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u80 Z2470 80),Z6614,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3303⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4806 u8 8),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1594 93),Z5745,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u84 Z2664 84),Z6842,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3995 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1096 24),(R Z4902 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨Z2982,(R Z7500 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z293,Z4326,Z293,Z293⟩,⟨Z1353,Z5173,Z1353,Z1353⟩,⟨(R u99 Z2233 99),Z6418,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3085,Z7754,Z3085,Z3085⟩⟩,⟨⟨Z505,Z4675,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5546,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨(R u80 Z819 80),(R Z4824 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1734,(R Z5829 u103 103),Z1734,Z1734⟩,⟨Z2742,Z6874,Z2742,Z2742⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4027 u8 8),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1147 u88 88),Z5095,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2033 56),Z6194,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2998,Z7559,Z2998,Z2998⟩⟩,⟨⟨Z340,Z4402,Z340,Z340⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨(R Z2268 u12 12),Z6494,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7807 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4756 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),(R Z6688 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3430⟩,⟨⟨(R Z907 u20 20),(R Z4842 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1763 u97 97),Z5966,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2786 u120 120),Z7011,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3850,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z4866 u8 8),Z979,Z979⟩,⟨(R Z1839 u35 35),Z6024,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7165,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4146,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5131,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2122 109),Z6270,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,Z7706,Z3041,Z3041⟩⟩,⟨⟨(R u1 Z408 1),Z4506,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5447,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6558,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3258,Z7835,Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4778 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5714,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6763 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4884 u8 8),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨Z2956,(R Z7376 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z281,Z4187,Z281,Z281⟩,⟨Z1323,Z5154,Z1323,Z1323⟩,⟨(R Z2187 u110 110),Z6378,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3067,(R Z7726 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z491,Z4614,Z491,Z491⟩,⟨(R u76 Z1455 76),Z5500,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2490 49),(R Z6626 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3314 u120 120)⟩,⟨⟨Z776,(R Z4811 u8 8),Z776,Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5758,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u84 Z2674 84),Z6857,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4003 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5060,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z6148,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2986,Z7523,Z2986,Z2986⟩⟩,⟨⟨Z297,Z4350,Z297,Z297⟩,⟨Z1357,Z5181,Z1357,Z1357⟩,⟨Z2244,Z6426,Z2244,Z2244⟩,⟨Z3093,(R Z7762 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z529,Z4699,Z529,Z529⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3355⟩,⟨⟨(R u80 Z823 80),(R Z4829 u8 8),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1749,Z5846,Z1749,Z1749⟩,⟨Z2768,(R Z6880 u64 64),Z2768,Z2768⟩,Z3688⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4038 u8 8),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1155 24),Z5100,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2044 56),Z6210,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3009,(R Z7596 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R Z349 u103 103),Z4415,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1401,Z5292,Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,(R Z7816 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z555,(R (R Z4760 u8 8) u103 103),Z555,Z555⟩,⟨(R u93 Z1528 93),Z5652,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6696,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3464⟩,⟨⟨(R u84 Z923 84),(R Z4847 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z5986,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u56 Z2796 56),Z7029,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R Z4852 u8 8),Z934,Z934⟩,⟨Z1818,(R Z6002 u108 108),Z1818,Z1818⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7106 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4047 u8 8),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1187,Z5106,Z1187,Z1187⟩,⟨Z2071,Z6226,Z2071,Z2071⟩,⟨Z3026,(R Z7613 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z381 80),Z4442,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨(R u109 Z2326 109),(R Z6532 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3209 u110 110),(R Z7821 u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4766 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),Z5669,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),(R Z6708 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R Z4871 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1851 99),Z6038,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7273 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4162,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5139,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6280,Z2151,Z2151⟩,⟨Z3047,(R Z7712 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1443,Z5464,Z1443,Z1443⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3291,Z7844,Z3291,Z3291⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4799 u8 8),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5732,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6805 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3978 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4891 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R Z6100 u64 64),Z1951,Z1951⟩,⟨Z2967,(R Z7387 u64 64),Z2967,Z2967⟩⟩,⟨⟨Z286,Z4230,Z286,Z286⟩,⟨Z1341,Z5160,Z1341,Z1341⟩,⟨(R (R (R Z2211 u35 35) u41 41) u47 47),Z6390,(R (R (R Z2211 u35 35) u41 41) u47 47),(R (R (R Z2211 u35 35) u41 41) u47 47)⟩,⟨(R Z3075 u64 64),Z7742,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4651,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1477 29),Z5516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2497 49),(R Z6636 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4816 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1648 80),Z5799,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2713 113),(R Z6863 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4013 u8 8),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1140,Z5071,Z1140,Z1140⟩,⟨(R (R (R Z1998 u35 35) u37 37) u47 47),Z6162,(R (R (R Z1998 u35 35) u37 37) u47 47),(R (R (R Z1998 u35 35) u37 37) u47 47)⟩,⟨Z2991,Z7542,Z2991,Z2991⟩⟩,⟨⟨Z315,Z4367,Z315,Z315⟩,⟨Z1369,Z5192,Z1369,Z1369⟩,⟨Z2253,Z6436,Z2253,Z2253⟩,⟨(R Z3103 u108 108),(R Z7799 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u76 Z541 76),Z4726,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1498 93),Z5579,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4835 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z5861,Z1755,Z1755⟩,⟨Z2779,(R Z6958 u64 64),Z2779,Z2779⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),(R Z4857 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,Z6010,Z1832,Z1832⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7136 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z183 84),Z4131,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1195 u88 88),Z5112,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6252,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3031,Z7625,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z388 80),Z4462,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z6544 u108 108),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7826 u64 64) u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4771 u8 8),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1552,Z5690,Z1552,Z1552⟩,⟨(R u49 Z2576 49),Z6726,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),(R (R Z4876 u8 8) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1860,Z6058,Z1860,Z1860⟩,⟨(R u113 Z2928 113),Z7312,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z267,Z4170,Z267,Z267⟩,⟨(R u93 Z1292 93),Z5143,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,(R Z6292 u64 64),Z2170,Z2170⟩,⟨Z3054,Z7718,Z3054,Z3054⟩⟩,⟨⟨Z466,Z4547,Z466,Z466⟩,⟨(R u84 Z1448 84),Z5478,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u46 Z2446 46),Z6608,(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨Z3297,(R Z7850 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z724,(R Z4803 u8 8),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2645 56),(R Z6838 u64 64),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3586⟩⟩,⟨⟨⟨Z88,(R Z3990 u8 8),Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z4896 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨Z2976,(R Z7396 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨Z1349,(R Z5165 u103 103),Z1349,Z1349⟩,⟨(R u99 Z2230 99),Z6408,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3080,(R Z7748 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z502,Z4667,Z502,Z502⟩,⟨(R u93 Z1486 93),Z5537,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),(R Z6646 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4820 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R u113 Z2726 113),Z6869,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4022 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1144 u88 88),Z5091,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2003 u35 35) u37 37) u47 47),Z6182,(R (R (R Z2003 u35 35) u37 37) u47 47),(R (R (R Z2003 u35 35) u37 37) u47 47)⟩,⟨Z2995,(R Z7547 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z329,Z4382,Z329,Z329⟩,⟨Z1382,Z5220,Z1382,Z1382⟩,⟨(R Z2265 u12 12),Z6444,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7803,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4753 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),Z6682,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3417⟩,⟨⟨Z883,(R Z4839 u8 8),Z883,Z883⟩,⟨(R Z1760 u97 97),Z5954,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2783 u120 120),Z6993,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z969 84),(R Z4861 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1836,Z6018,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7153 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4139,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1199 u88 88),Z5125,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6264,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3035,Z7689,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z397 80),Z4495,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1417,Z5438,Z1417,Z1417⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6552,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3244,(R (R Z7832 u64 64) u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u76 Z605 76),(R Z4775 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1556 29),Z5705,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),Z6745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4881 u8 8) u103 103),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,Z7357,Z2942,Z2942⟩⟩,⟨⟨Z275,Z4182,Z275,Z275⟩,⟨Z1307,(R Z5149 u103 103),Z1307,Z1307⟩,⟨(R (R Z2183 u108 108) u110 110),Z6370,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3061,(R Z7722 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z486 76),Z4599,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,Z5491,Z1452,Z1452⟩,⟨(R u80 Z2471 80),Z6616,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3306⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4807 u8 8),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1595 93),Z5746,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2668,Z6843,Z2668,Z2668⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3998 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R Z4903 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨Z2983,Z7514,Z2983,Z2983⟩⟩,⟨⟨Z294,Z4334,Z294,Z294⟩,⟨Z1354,Z5176,Z1354,Z1354⟩,⟨(R u99 Z2235 99),Z6420,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3087,(R Z7758 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z510,Z4683,Z510,Z510⟩,⟨(R u93 Z1490 93),Z5548,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4825 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1735,(R Z5830 u103 103),Z1735,Z1735⟩,⟨(R u56 Z2748 56),Z6875,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3656⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4029 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨(R u56 Z2036 56),Z6196,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2999,(R Z7587 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z343,Z4403,Z343,Z343⟩,⟨Z1394,Z5261,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6502,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,Z7808,Z3195,Z3195⟩⟩,⟨⟨Z550,(R Z4757 u8 8),Z550,Z550⟩,⟨(R u29 Z1507 29),Z5644,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6690,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨(R u84 Z920 84),(R Z4843 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u99 Z1799 99),Z5974,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2787,(R Z7017 u108 108),Z2787,Z2787⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z4867 u8 8),Z980,Z980⟩,⟨(R u99 Z1845 99),(R Z6026 u64 64),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2852 56),(R Z7169 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5133,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2128 109),Z6272,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,Z7707,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5449,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3259,(R Z7839 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4779 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5718,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),Z6774,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4886 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1936,Z6086,Z1936,Z1936⟩,⟨Z2958,(R Z7378 u108 108),Z2958,Z2958⟩⟩,⟨⟨Z282,Z4194,Z282,Z282⟩,⟨Z1327,Z5155,Z1327,Z1327⟩,⟨(R (R Z2188 u108 108) u110 110),Z6380,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3068,(R Z7729 u64 64),Z3068,Z3068⟩⟩,⟨⟨Z492,Z4619,Z492,Z492⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5501,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u49 Z2492 49),(R Z6628 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4812 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u80 Z1638 80),Z5780,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2675 u120 120),Z6858,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5062,Z1127,Z1127⟩,⟨(R Z1974 u110 110),Z6150,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2987,(R Z7530 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z298,Z4351,Z298,Z298⟩,⟨Z1358,Z5184,Z1358,Z1358⟩,⟨Z2245,Z6428,Z2245,Z2245⟩,⟨Z3096,(R Z7767 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R u93 Z1494 93),Z5567,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩,⟨⟨(R u80 Z827 80),(R (R Z4830 u8 8) u103 103),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1750,Z5850,Z1750,Z1750⟩,⟨Z2769,(R Z6882 u64 64),Z2769,Z2769⟩,Z3691⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4039 u8 8),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1158 24),Z5101,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2047 56),Z6212,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,(R Z7605 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z350 u103 103),Z4418,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1402,Z5293,Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3205 u110 110),(R Z7817 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z556,(R Z4761 u8 8),Z556,Z556⟩,⟨(R u93 Z1529 93),Z5656,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),(R Z6698 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨(R u84 Z924 84),(R Z4848 u8 8),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5990,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u56 Z2797 56),(R Z7035 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z4853 u8 8),Z936,Z936⟩,⟨Z1829,(R Z6004 u108 108),Z1829,Z1829⟩,⟨(R Z2835 u120 120),(R Z7121 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z180,Z4122,Z180,Z180⟩,⟨Z1191,Z5108,Z1191,Z1191⟩,⟨Z2074,(R Z6232 u64 64),Z2074,Z2074⟩,⟨Z3028,(R (R Z7617 u64 64) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z383,Z4450,Z383,Z383⟩,⟨Z1408,Z5306,Z1408,Z1408⟩,⟨(R (R u109 Z2328 109) u110 110),Z6538,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3211,(R (R Z7822 u64 64) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z593 76),(R Z4767 u8 8),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1534 93),Z5673,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R Z6710 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1024 84),(R Z4873 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u99 Z1854 99),Z6046,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2895 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1281 93),(R Z5140 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z6284,Z2152,Z2152⟩,⟨Z3049,(R Z7715 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z452 65),Z4535,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1444 84),Z5466,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2424 109),(R Z6602 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3293,Z7846,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z708 80),(R Z4800 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1581 93),Z5733,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z6813,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4892 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z6102,Z1953,Z1953⟩,⟨Z2970,Z7390,Z2970,Z2970⟩⟩,⟨⟨Z287,Z4234,Z287,Z287⟩,⟨Z1343,Z5162,Z1343,Z1343⟩,⟨(R (R Z2212 u41 41) u47 47),Z6394,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R Z3077 u64 64),Z7743,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4654,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5522,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2498 49),(R Z6638 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3321⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4817 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1651 80),Z5800,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2714 113),(R Z6864 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4014 u8 8),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1141,Z5088,Z1141,Z1141⟩,⟨(R (R (R Z1999 u35 35) u37 37) u47 47),(R Z6166 u64 64),(R (R (R Z1999 u35 35) u37 37) u47 47),(R (R (R Z1999 u35 35) u37 37) u47 47)⟩,⟨Z2992,Z7543,Z2992,Z2992⟩⟩,⟨⟨Z320,Z4374,Z320,Z320⟩,⟨Z1370,Z5213,Z1370,Z1370⟩,⟨Z2254,Z6438,Z2254,Z2254⟩,⟨(R Z3104 u108 108),(R Z7800 u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u76 Z542 76),Z4730,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1499 93),Z5585,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4836 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,⟨Z2780,(R Z6970 u64 64),Z2780,Z2780⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R Z4858 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨(R Z2839 u103 103),(R Z7145 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4134,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1196 u88 88),Z5113,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6254,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3032,(R Z7629 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z390 80),Z4470,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1412,Z5433,Z1412,Z1412⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6546,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7829 u64 64) u108 108),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4772 u8 8),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨(R u49 Z2577 49),Z6734,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),(R (R Z4877 u8 8) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z6062,Z1863,Z1863⟩,⟨(R u113 Z2933 113),(R Z7319 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4171,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),Z5145,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨Z3055,Z7719,Z3055,Z3055⟩⟩,⟨⟨Z478,Z4551,Z478,Z478⟩,⟨(R u76 Z1449 76),Z5479,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6610,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3300,(R Z7851 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4804 u8 8),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1592 93),Z5740,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2652 u20 20),Z6840,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3991 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),(R Z4897 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1960,Z6118,Z1960,Z1960⟩,⟨Z2978,(R Z7397 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨Z1350,(R Z5167 u103 103),Z1350,Z1350⟩,⟨Z2231,Z6410,Z2231,Z2231⟩,⟨Z3082,(R Z7749 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z503,Z4671,Z503,Z503⟩,⟨(R u93 Z1487 93),(R Z5543 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3333⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4821 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨Z2731,Z6870,Z2731,Z2731⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4023 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1145 u88 88),Z5093,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨Z2996,(R (R Z7551 u64 64) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z332,Z4383,Z332,Z332⟩,⟨Z1383,(R Z5227 u103 103),Z1383,Z1383⟩,⟨(R Z2266 u12 12),(R Z6446 u64 64),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7804,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4754 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1504 29),Z5614,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),Z6684,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3422⟩,⟨⟨(R Z904 u20 20),(R Z4840 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1761 u97 97),Z5958,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2784 u120 120),(R Z7009 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R Z4863 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,Z6020,Z1837,Z1837⟩,⟨(R u56 Z2846 56),(R (R Z7157 u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1200,Z5127,Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R Z6266 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,(R Z7696 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z402 u88 88),Z4502,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1420,Z5441,Z1420,Z1420⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6554,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3245,Z7833,Z3245,Z3245⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4776 u8 8) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1557 29),Z5710,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),(R Z6747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4882 u8 8) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z1917 109),Z6080,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,(R Z7361 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z276,Z4183,Z276,Z276⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨(R (R Z2184 u108 108) u110 110),Z6372,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3062,Z7723,Z3062,Z3062⟩⟩,⟨⟨(R u76 Z488 76),Z4602,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5492,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u80 Z2481 80),Z6620,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 Z755 80),(R Z4808 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1604,Z5752,Z1604,Z1604⟩,⟨(R u84 Z2669 84),(R Z6847 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3999 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),Z5058,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,(R Z6142 u108 108),Z1969,Z1969⟩,⟨Z2984,Z7520,Z2984,Z2984⟩⟩,⟨⟨Z295,(R Z4338 u103 103),Z295,Z295⟩,⟨Z1355,Z5177,Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z6422 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3089,Z7760,Z3089,Z3089⟩⟩,⟨⟨Z512,Z4687,Z512,Z512⟩,⟨(R u93 Z1491 93),Z5554,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4826 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1736,Z5842,Z1736,Z1736⟩,⟨(R u56 Z2749 56),Z6876,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3680⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4030 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1149 24),Z5097,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u56 Z2038 56),Z6202,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3005,Z7589,Z3005,Z3005⟩⟩,⟨⟨Z347,Z4410,Z347,Z347⟩,⟨Z1395,Z5263,Z1395,Z1395⟩,⟨(R u109 Z2319 109),(R Z6506 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3197,Z7810,Z3197,Z3197⟩⟩,⟨⟨Z551,(R Z4758 u8 8),Z551,Z551⟩,⟨(R u29 Z1509 29),Z5645,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6692,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩,⟨⟨(R u84 Z921 84),(R Z4844 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u99 Z1800 99),Z5978,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u56 Z2789 56),(R (R Z7021 u64 64) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3855,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z988,(R (R Z4868 u8 8) u103 103),Z988,Z988⟩,⟨(R u99 Z1847 99),(R Z6028 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7187 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5135,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2133 u97 97),Z6274,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3043,Z7708,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z440 65),Z4526,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,Z5452,Z1440,Z1440⟩,⟨(R u109 Z2411 109),Z6562,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3260,Z7840,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4781 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5720,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),(R Z6778 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z4887 u8 8),Z1042,Z1042⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨Z2959,(R Z7381 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z283,Z4202,Z283,Z283⟩,⟨Z1329,(R Z5157 u103 103),Z1329,Z1329⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨Z3072,Z7730,Z3072,Z3072⟩⟩,⟨⟨Z495,(R Z4631 u103 103),Z495,Z495⟩,⟨(R u84 Z1457 84),Z5502,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2493 49),(R Z6630 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z805 80),(R Z4813 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1639,Z5781,Z1639,Z1639⟩,⟨(R u49 Z2682 49),Z6859,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4007 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1131,Z5064,Z1131,Z1131⟩,⟨(R Z1975 u110 110),Z6154,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2988,(R Z7539 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z299,Z4358,Z299,Z299⟩,⟨Z1359,Z5185,Z1359,Z1359⟩,⟨Z2247,Z6430,Z2247,Z2247⟩,⟨(R Z3099 u108 108),(R Z7768 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z533 u12 12),Z4703,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1495 93),Z5572,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6668,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4831 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z5851,Z1751,Z1751⟩,⟨Z2770,(R Z6883 u64 64),Z2770,Z2770⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4042 u8 8),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1160,Z5102,Z1160,Z1160⟩,⟨(R Z2052 u8 8),Z6214,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3020,Z7606,Z3020,Z3020⟩⟩,⟨⟨(R Z351 u103 103),Z4422,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1403,Z5295,Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z6522,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z7818 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z557,(R Z4762 u8 8),Z557,Z557⟩,⟨(R u93 Z1530 93),Z5658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3467⟩,⟨⟨(R u84 Z925 84),(R Z4849 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5992,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2807,(R Z7067 u64 64),Z2807,Z2807⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30772 ok30772)
