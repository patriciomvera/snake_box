import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 792711602964267022) (lf 57349)) (node (lf 1302559) (lf 13087506460) (lf 9076861048134287851600) (lf 1302559)) (node (lf 35737953542169) (lf 131954281152576) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 792710508485935116) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 13356032135) (lf 1139544861982818492) (lf 6125057705276382412822) (lf 13356032135)) (node (lf 3825524745) (lf 918841536836894748) (lf 3825524745) (lf 3825524745)) (node (lf 12953575607) (lf 8855301930079440338968) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 101165472088096) (lf 14832803997) (lf 14832803997))) (node (node (lf 14161191059) (lf 3490079) (lf 936856480001851424) (lf 14161191059)) (node (lf 34637770711055) (lf 100060793167926) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638143173) (lf 7527136360068471586846) (lf 15638143173) (lf 15638143173)) (node (lf 15906709733) (lf 936856482887630916) (lf 15906709733) (lf 15906709733))) (node (node (lf 7895918115861830975622) (lf 3440975) (lf 7969930278730879074340) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 9298077846437966217268) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 6789149491433807593480) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1597575) (lf 134705544077493) (lf 9002749776382260445198) (lf 1597575)) (node (lf 53328528793629) (lf 13087801408) (lf 53328528793629) (lf 53328528793629)) (node (lf 105565532881048) (lf 138552693194836) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311441764505) (lf 747682759824424974) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7453250302387237781643) (lf 7584096321) (lf 7969786155846221561878) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 918841536971112478) (lf 3154485291) (lf 3154485291)) (node (lf 106115557171377) (lf 6420178592157042720796) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826975) (lf 747687708499165220) (lf 1826975) (lf 1826975))) (node (node (lf 83418980840616371656237060) (lf 3506477) (lf 1108013059601661984) (lf 83418980840616371656237060)) (node (lf 96218744414351) (lf 112155421147171) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 7527055302971760164908) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1044949473161969744) (lf 7449927751) (lf 7449927751))) (node (node (lf 48930482233365) (lf 3490135) (lf 6789194543922755797030) (lf 48930482233365)) (node (lf 134702322458773) (lf 116558836432926) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 963875879145553984) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194347) (lf 6124958620587021942796) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 4630814725) (lf 135805189939383) (lf 1098959680723746836) (lf 4630814725)) (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 7084261376612771282968) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 828747553519894548) (lf 680011) (lf 680011))) (node (node (lf 112711552966797) (lf 3260681) (lf 792723697592205344) (lf 112711552966797)) (node (lf 90671650296583557193433100) (lf 954857689941966892) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11953940565911115702338) (lf 7084369465202851627036) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709958062288) (lf 828753601303609382) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 7822230220957885309074) (lf 3408183) (lf 7305703376888051138596) (lf 7822230220957885309074)) (node (lf 4362477615) (lf 138546787237955) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323533) (lf 9298113870836938735660) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145191) (lf 6051171642093026263048) (lf 16175145191) (lf 16175145191))) (node (node (lf 101715094446217) (lf 3162467) (lf 7969885249331675054128) (lf 101715094446217)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 1080981565829988430) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584210993) (lf 6125057699778824273932) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 4764803079) (lf 7852597305) (lf 8707836061681529323540) (lf 4764803079)) (node (lf 6912598055) (lf 954846689523949592) (lf 6912598055) (lf 6912598055)) (node (lf 12953559197) (lf 7822203197156533583896) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 738672810515529750) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911371) (lf 3211543) (lf 1071947978161569824) (lf 96217938911371)) (node (lf 103915460010125) (lf 954870335063883822) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027736550504384708614) (lf 6641602572536254922782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 1062946279485440048) (lf 1925351) (lf 1925351))) (node (node (lf 100615582834835) (lf 3227973) (lf 9076626836764408348708) (lf 100615582834835)) (node (lf 131954281685166) (lf 94568200896536) (lf 131954281685166) (lf 131954281685166)) (node (lf 100949364581849158054887438) (lf 9298023799943902789678) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68726792429645) (lf 747672307484590088) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 18143888187405) (lf 3449251) (lf 7969885253729721565240) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 123157382692916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 882790748243132424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507191877809) (lf 7231952416195958210572) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 90119) (lf 2007157) (lf 1071934784021987342) (lf 90119)) (node (lf 86441664369572614550798358) (lf 13087522846) (lf 9076843038133824847960) (lf 86441664369572614550798358)) (node (lf 3825639449) (lf 117661435084876) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 936833944040112140) (lf 5973401685) (lf 5973401685))) (node (node (lf 10268778631) (lf 16510730430) (lf 7305649325995941199894) (lf 10268778631)) (node (lf 3288637449) (lf 963856087936163868) (lf 3288637449) (lf 3288637449)) (node (lf 12819292335) (lf 8855355973274968883224) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 107760394469408) (lf 1826911) (lf 1826911))) (node (node (lf 1220629) (lf 3309861) (lf 936857579513495584) (lf 1220629)) (node (lf 91277957880799342247591950) (lf 1080963973643788342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564335753) (lf 9298023791147809767454) (lf 14564335753) (lf 14564335753)) (node (lf 16443613413) (lf 1062957274601717828) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551422750854) (lf 3211601) (lf 9002947946860493013028) (lf 7896026205551422750854)) (node (lf 101716973740181) (lf 116558702215196) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 7527136373262611120182) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 9002758780282980319240) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1335443) (lf 1103514964915290292) (lf 8707800029585975410702) (lf 1335443)) (node (lf 35736342732825) (lf 13691805772) (lf 35736342732825) (lf 35736342732825)) (node (lf 516147) (lf 131956428636256) (lf 516147) (lf 516147)) (node (lf 15101272277) (lf 882790748645785614) (lf 15101272277) (lf 15101272277))) (node (node (lf 42333143932933) (lf 3227907) (lf 7674674279463350894614) (lf 42333143932933)) (node (lf 11611234443) (lf 1008913529518686238) (lf 11611234443) (lf 11611234443)) (node (lf 106115624304816) (lf 9297870667660967264284) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510321745) (lf 882795697320525860) (lf 6510321745) (lf 6510321745))) (node (node (lf 99516339626131) (lf 3457327) (lf 6494001601647080685604) (lf 99516339626131)) (node (lf 131404458746023) (lf 954875276826345507) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132727140421) (lf 7527082324569524437036) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927463) (lf 1107999867945271376) (lf 16040927463) (lf 16040927463))) (node (node (lf 31338296188937) (lf 3359067) (lf 8560118003799113007142) (lf 31338296188937)) (node (lf 9002839869819446395028) (lf 138549069316126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 8855392024062220468288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221568645) (lf 7986913369) (lf 6789140490831622602772) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295240175770) (lf 7895918115857467949080) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 936833944576983060) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453707914) (lf 3195149) (lf 936838887815544864) (lf 918828892453707914)) (node (lf 90673421238059478307602444) (lf 1008900885470511148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 7822284264148849655836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 972868789379727398) (lf 942181) (lf 942181))) (node (node (lf 1237015) (lf 3522871) (lf 8707655926492527198244) (lf 1237015)) (node (lf 7583703085) (lf 1080980466318344259) (lf 7583703085) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 7527082325669036064814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 666607513789169672) (lf 7449976939) (lf 7449976939))) (node (node (lf 972861642219094152) (lf 3195245) (lf 8560262124484747264048) (lf 972861642219094152)) (node (lf 105015777091751) (lf 11677581358) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 108862054031430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194641) (lf 7674584201973245181964) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 2617434119) (lf 729145) (lf 9076861015148939018260) (lf 2617434119)) (node (lf 819750800901554310) (lf 1134996726496591896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16980091061) (lf 9297942723055982067736) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 882790749182656534) (lf 6241820749) (lf 6241820749))) (node (node (lf 95667109314694) (lf 3424537) (lf 882802288551657504) (lf 95667109314694)) (node (lf 8707709976289488486564) (lf 1135014320159031342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564253893) (lf 6641611579735509680158) (lf 14564253893) (lf 14564253893)) (node (lf 1990891) (lf 882806692436803640) (lf 1990891) (lf 1990891))) (node (node (lf 118208171548823) (lf 3162439) (lf 8560172045895129923620) (lf 118208171548823)) (node (lf 7717953587) (lf 105563317338136) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412365) (lf 954858784151945262) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 1044909887320227848) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 51129237020685) (lf 3391869) (lf 8560262128882793775160) (lf 51129237020685)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 1044920334828765192) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 8707800028486463782924) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1106053) (lf 8389566517) (lf 6789140487533087719438) (lf 1106053)) (node (lf 122606218043535) (lf 13087653934) (lf 8781713156148537688168) (lf 122606218043535)) (node (lf 106115288719541) (lf 14227767374) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 1071941932861472780) (lf 5973401625) (lf 5973401625))) (node (node (lf 1006739467) (lf 1024113) (lf 8707601875600417259542) (lf 1006739467)) (node (lf 7046733833) (lf 1134996726765027356) (lf 7046733833) (lf 7046733833)) (node (lf 1564847) (lf 1080947480969461784) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 114359611818016) (lf 6376054863) (lf 6376054863))) (node (node (lf 29139004497941) (lf 3309863) (lf 1107994367903711264) (lf 29139004497941)) (node (lf 97318524510351) (lf 105558351306816) (lf 97318524510351) (lf 97318524510351)) (node (lf 972891882010476680) (lf 1008893184392675358) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346069) (lf 3391829) (lf 8781623046772594769956) (lf 48929945346069)) (node (lf 134702322573461) (lf 138548935098396) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 1080963973643878454) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007367613317292) (lf 8560117987306438590472) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 872488965) (lf 7986798679) (lf 6051207677487115059220) (lf 872488965)) (node (lf 10625612834976808796184) (lf 14227767363) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1007667) (lf 6346382606463792283672) (lf 1007667) (lf 1007667)) (node (lf 1008925627905638552) (lf 1044920335231418382) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9002839852772854530070) (lf 9887797121270128132100)) (node (lf 8633859947400709554314) (lf 878297596391964716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 581699) (lf 6715398554930970476572) (lf 581699) (lf 581699)) (node (lf 6510223393) (lf 936838892849070116) (lf 6510223393) (lf 6510223393))) (node (node (lf 99516071190661) (lf 3162419) (lf 7674593222366639472676) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 1080976068271767619) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 9297969755648862617644) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 1062977065811017832) (lf 16577847527) (lf 16577847527))) (node (node (lf 84628054252200188107210772) (lf 3490139) (lf 9003056034351061729318) (lf 84628054252200188107210772)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 8855446067257749012544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 747674506507845644) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 11074183301) (lf 974905) (lf 7969732111551181389844) (lf 11074183301)) (node (lf 810742502000967812) (lf 774708756306296856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4094074925) (lf 7084324427007554584600) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1071941933398343700) (lf 1827027) (lf 1827027))) (node (node (lf 25840603750411) (lf 3162383) (lf 1071946878649925664) (lf 25840603750411)) (node (lf 130303739125925) (lf 1135001675037114412) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295801989) (lf 918820091125661724) (lf 14295801989) (lf 14295801989)) (node (lf 942187) (lf 1098969578946330662) (lf 942187) (lf 942187))) (node (node (lf 47832447000599) (lf 3473723) (lf 7231952429390097743908) (lf 47832447000599)) (node (lf 106114751783085) (lf 1135024762163740739) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523139599) (lf 7084369475098456277038) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269787) (lf 3211631) (lf 8707908134668730171440) (lf 1269787)) (node (lf 135802102669479) (lf 131953073193006) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 698136016694919176) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 9002749775282748817420) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 10134560903) (lf 2072701) (lf 828744798566613014) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 774708756574732316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9298023808193998979228) (lf 7084369463003828371480) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165))) (node (node (lf 1204243) (lf 3440925) (lf 1044931877552914464) (lf 1204243)) (node (lf 8707709976289488437388) (lf 954862082686738484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077639) (lf 7084360459103108497438) (lf 15638077639) (lf 15638077639)) (node (lf 8929278100447367282850) (lf 936849885817864248) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615985488019) (lf 3293511) (lf 9076680879959936892964) (lf 100615985488019)) (node (lf 16308936883) (lf 117657945423896) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771788) (lf 7084369478396991160372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057873069) (lf 6493992579054663139336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85837127663781805736280076) (lf 3506557) (lf 9003056044246666379320) (lf 85837127663781805736280076)) (node (lf 3825655861) (lf 123157516910646) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919390896) (lf 6051198666989325418510) (lf 1085498367919390896) (lf 1085498367919390896))))) (node (node (node (node (lf 1597573) (lf 139104664576181) (lf 7969732108252646506510) (lf 1597573)) (node (lf 999903581552459918) (lf 12214362166) (lf 9076870070726705397868) (lf 999903581552459918)) (node (lf 105565532897460) (lf 16912449614) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288921) (lf 85221680873486) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476770955) (lf 8389402689) (lf 7674593214670058078230) (lf 11476770955)) (node (lf 7046897673) (lf 810737553727979550) (lf 7046897673) (lf 7046897673)) (node (lf 4362543153) (lf 8855401009271242670104) (lf 4362543153) (lf 4362543153)) (node (lf 1843423) (lf 129752774836256) (lf 1843423) (lf 1843423))) (node (node (lf 46732801187861) (lf 3375405) (lf 1107999865461932064) (lf 46732801187861)) (node (lf 131403519221927) (lf 1008913531800387648) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 8855392005370522796062) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1071965573368102982) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759301641) (lf 3359063) (lf 9003056033251550101540) (lf 31337759301641)) (node (lf 101716973625493) (lf 100066161770526) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503521126143666995278) (lf 8560262102494514708488) (lf 13503521126143666995278) (lf 13503521126143666995278)))) (node (node (node (lf 1409392645) (lf 16577880247) (lf 738671705165398036) (lf 1409392645)) (node (lf 303139) (lf 15033720928) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 7822122132363240767512) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 85222083526676) (lf 1007709) (lf 1007709))) (node (node (lf 112711552835723) (lf 3383707) (lf 9002983967960930648086) (lf 112711552835723)) (node (lf 26941055082509) (lf 918841537910636588) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 8855220867485170778140) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 1071946881670430756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136348821) (lf 3473717) (lf 8781397866791225835556) (lf 117110136348821)) (node (lf 1450033) (lf 117653516173347) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 7896125292435443646508) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 1071986464089030764) (lf 16577781927) (lf 16577781927))) (node (node (lf 119307280507029) (lf 3408225) (lf 9076626843361478115376) (lf 119307280507029)) (node (lf 93696104730989123407855654) (lf 117659287601196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007239381) (lf 8855401037858544992332) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211049) (lf 1044912086343483404) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1105927) (lf 958569) (lf 9002839851673342902292) (lf 1105927)) (node (lf 8412526040113556504708) (lf 864774695835664408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 6641611576436974796824) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 85222217744406) (lf 1728667) (lf 1728667))) (node (node (lf 9961448981879698046982) (lf 3326223) (lf 828753594659684384) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 864786790463569966) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834057990151) (lf 1080949679992717340) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 891809493645049904) (lf 1925349) (lf 1925349))) (node (node (lf 84023517438318590189256710) (lf 3408193) (lf 8560118002699601379364) (lf 84023517438318590189256710)) (node (lf 105564995961004) (lf 1135039055815114819) (lf 105564995961004) (lf 105564995961004)) (node (lf 61028331806735) (lf 864786791201767470) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478797) (lf 6789077433839769534472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1302683) (lf 3482023) (lf 9003074054247129382960) (lf 1302683)) (node (lf 135802505322663) (lf 112162266251316) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107217) (lf 7674593209172499939340) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 11208351879) (lf 139104597410012) (lf 1044917583901622294) (lf 11208351879)) (node (lf 7046750245) (lf 810733699330375708) (lf 7046750245) (lf 7046750245)) (node (lf 4362592287) (lf 864774696573861912) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1107970730551590934) (lf 16980386013) (lf 16980386013))) (node (node (lf 3422740499) (lf 3359007) (lf 891813885987192864) (lf 3422740499)) (node (lf 26941189316623) (lf 1080962877555081268) (lf 26941189316623) (lf 26941189316623)) (node (lf 15637995657) (lf 7084369466302363254814) (lf 15637995657) (lf 15637995657)) (node (lf 7852630117) (lf 1071957876786708536) (lf 7852630117) (lf 7852630117))) (node (node (lf 118208171532423) (lf 3440973) (lf 8707755005684329529380) (lf 118208171532423)) (node (lf 1482805) (lf 86871887822876) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 8855301945472603127860) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990878240020267148) (lf 10201096216) (lf 9076861041537218084932) (lf 990878240020267148)) (node (lf 3825655833) (lf 12885540928) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 85221546655756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913395) (lf 6124994650483552600078) (lf 7986913395) (lf 7986913395)))))) (node (node (node (node (node (lf 90117) (lf 16577880275) (lf 882783596853854222) (lf 90117)) (node (lf 18144022421519) (lf 10603487262) (lf 8707908156658962727000) (lf 18144022421519)) (node (lf 4362543157) (lf 138551351017536) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 828747552983023628) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 7305658333200028598407) (lf 16577847519) (lf 6493992586751244533782) (lf 7305658333200028598407)) (node (lf 7046897703) (lf 89620667285532) (lf 7046897703) (lf 7046897703)) (node (lf 12953575599) (lf 9298023787849274884120) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 101163324604448) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013723795) (lf 3522847) (lf 972885277557686304) (lf 12013723795)) (node (lf 61026049777679) (lf 954863182198366262) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564237449) (lf 864777995108745246) (lf 14564237449) (lf 14564237449)) (node (lf 16443580645) (lf 972885279906660420) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026205551489900690) (lf 3457359) (lf 8560226089090658467876) (lf 7896026205551489900690)) (node (lf 93091568007182266614972436) (lf 105563585773596) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16175079633) (lf 1080962874132250676) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590573) (lf 7969741112153366380552) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1204363) (lf 1135041812513980628) (lf 9076536752677232869390) (lf 1204363)) (node (lf 35736342749209) (lf 13690830883) (lf 35736342749209) (lf 35736342749209)) (node (lf 516157) (lf 123159664394326) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 747675611723776014) (lf 15101272279) (lf 15101272279))) (node (node (lf 1155085) (lf 3162371) (lf 9076590800270807924758) (lf 1155085)) (node (lf 3154468875) (lf 86866653634590) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118384) (lf 7084261378811794538524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 747687706351681572) (lf 1843297) (lf 1843297))) (node (node (lf 86321931657363) (lf 3522861) (lf 1108015258624950304) (lf 86321931657363)) (node (lf 131403384971431) (lf 112161125417036) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 783720898397323308) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927719) (lf 1062963871671484496) (lf 7449927719) (lf 7449927719))) (node (node (lf 31337759285257) (lf 3539287) (lf 7969786164642314584102) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 117658348077086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 1080969471202017344) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192090799) (lf 6051198665889813790732) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 9463472261) (lf 1112522164304265398) (lf 1107966880112705556) (lf 9463472261)) (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 7526983234382605828120) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 882790749048438804) (lf 1007699) (lf 1007699))) (node (node (lf 774704907278172292) (lf 3293449) (lf 828752495148040224) (lf 774704907278172292)) (node (lf 90673421238059478307651620) (lf 963864889196724268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953868503918561476612) (lf 9297978754052024352796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709823844560) (lf 882796796832153638) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7822230218758660702340) (lf 3424567) (lf 7674638258362913259556) (lf 7822230218758660702340)) (node (lf 7583703087) (lf 963886874261880867) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 8855401020266358947884) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145189) (lf 6124958618387998687240) (lf 16175145189) (lf 16175145189))) (node (node (lf 119307280490633) (lf 3195235) (lf 9076689893756261417008) (lf 119307280490633)) (node (lf 101717107957927) (lf 100067235512366) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 1135039055815114830) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 6789140486433576091660) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1543626759) (lf 7852466233) (lf 9002983966861419020308) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 963853888912908312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980123837) (lf 7895990173451506008088) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938911367) (lf 3277079) (lf 1098969576328445984) (lf 96217938911367)) (node (lf 130304812884133) (lf 1080959575597277230) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503909063) (lf 7084324430306089467934) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887))) (node (node (lf 118207768879251) (lf 3260741) (lf 7305793448880598712356) (lf 118207768879251)) (node (lf 131954281685164) (lf 95667712540696) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929465358) (lf 7822338317239982850094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 792708304429383688) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537319477261) (lf 3539321) (lf 9076689898154307928120) (lf 33537319477261)) (node (lf 9076626847213796245654) (lf 131953475846196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 891797947497889800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 7674674273965792755724) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 155659) (lf 8389566579) (lf 1107963581577822222) (lf 155659)) (node (lf 86441664369572614550798350) (lf 11544059948) (lf 9003074076237361938520) (lf 86441664369572614550798350)) (node (lf 532537) (lf 123158993305676) (lf 532537) (lf 532537)) (node (lf 48934106603545) (lf 972862741059141644) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 10268778629) (lf 16510599358) (lf 7674584207470803320854) (lf 10268778629)) (node (lf 7046832165) (lf 1008892084880957468) (lf 7046832165) (lf 7046832165)) (node (lf 12819292319) (lf 954846689524039704) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 108856349032475) (lf 6510338135) (lf 6510338135))) (node (node (lf 15944596496403) (lf 3162407) (lf 972886377069330464) (lf 15944596496403)) (node (lf 91277957943850287122169870) (lf 1135007169977540662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077577) (lf 8265060166213724373022) (lf 15638077577) (lf 15638077577)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 3244369) (lf 9076734923155465437220) (lf 1253401)) (node (lf 134702591025331) (lf 117658213859356) (lf 134702591025331) (lf 134702591025331)) (node (lf 7718232147) (lf 864791189248278582) (lf 7718232147) (lf 7718232147)) (node (lf 8855504637150434525356) (lf 6789194527430081380360) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1597587) (lf 1135041811574325428) (lf 8560262105793049591822) (lf 1597587)) (node (lf 53328528777241) (lf 1335374) (lf 53328528777241) (lf 53328528777241)) (node (lf 516139) (lf 138553498501216) (lf 516139) (lf 516139)) (node (lf 123709622493337) (lf 891797947900542990) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 42334217805837) (lf 3260675) (lf 7969822184643240591382) (lf 42334217805837)) (node (lf 15772000427) (lf 1080950779504255006) (lf 15772000427) (lf 15772000427)) (node (lf 106115624272048) (lf 7527046286976412385308) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510288977) (lf 891802890870751259) (lf 6510288977) (lf 6510288977))) (node (node (lf 86321931657349) (lf 3506479) (lf 6789149506826970382372) (lf 86321931657349)) (node (lf 131403384938639) (lf 954875276826345539) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 810742496161595436) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1044953871208480856) (lf 16577798375) (lf 16577798375))) (node (node (lf 48930482233353) (lf 3391835) (lf 8707691956389057855526) (lf 48930482233353)) (node (lf 9002857884217955877012) (lf 95669054717996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911023) (lf 675616912067182604) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 7986913337) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 99517413499013) (lf 878287699444989976) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 8264852997332330070040) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 972862741596012564) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980775231620) (lf 3244301) (lf 972867685371379744) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 1080958479508570156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295867589) (lf 7896071240443822080028) (lf 14295867589) (lf 14295867589)) (node (lf 827459) (lf 1044926383417786406) (lf 827459) (lf 827459))) (node (node (lf 17044108140563) (lf 3359035) (lf 8781442902787499622436) (lf 17044108140563)) (node (lf 62126769446957) (lf 1135023665269669972) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 810743595673223214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 6051198663690790535176) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850667668) (lf 3244397) (lf 8707836077074692112432) (lf 972878684850667668)) (node (lf 105015777091735) (lf 116559910174766) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 129752774959212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194609) (lf 7969732107153134878732) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 4764917767) (lf 7047159865) (lf 738672804677025814) (lf 4764917767)) (node (lf 1035927981531652258) (lf 1134990677303123992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12684992669) (lf 6715425574329711493144) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941))) (node (node (lf 95668115988618) (lf 3522841) (lf 891809487940616224) (lf 95668115988618)) (node (lf 8707655931444491223180) (lf 864790088998453300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15637995717) (lf 7084333437505344225310) (lf 15637995717) (lf 15637995717)) (node (lf 1925315) (lf 891813891691561016) (lf 1925315) (lf 1925315))) (node (node (lf 100615582834823) (lf 3211591) (lf 8707745998485074772004) (lf 100615582834823)) (node (lf 92487031301390908245950482) (lf 112160387203096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 963865983540903982) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630434348) (lf 1062924286098145288) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85835946946058649289785356) (lf 3416479) (lf 9002983986652628320312) (lf 85835946946058649289785356)) (node (lf 35737953558581) (lf 12214452278) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 1062934733338279944) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587536) (lf 8707836057283482812428) (lf 1085498367919587536) (lf 1085498367919587536))))) (node (node (node (node (lf 1138821) (lf 7852433461) (lf 7231862345302922264590) (lf 1138821)) (node (lf 855771350710796430) (lf 12080930868) (lf 9003074085033454960744) (lf 855771350710796430)) (node (lf 101717107974297) (lf 14362001486) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288981) (lf 1107970729880502284) (lf 6510288981) (lf 6510288981))) (node (node (lf 2885787659) (lf 1024097) (lf 8781388851895389683734) (lf 2885787659)) (node (lf 3825606665) (lf 1134992876326379548) (lf 3825606665) (lf 3825606665)) (node (lf 1564831) (lf 7896161310237346398232) (lf 1564831) (lf 1564831)) (node (lf 6376054815) (lf 118753161642011) (lf 6376054815) (lf 6376054815))) (node (node (lf 46731190542357) (lf 3326247) (lf 972891874627551264) (lf 46731190542357)) (node (lf 131403519221931) (lf 954868679756505152) (lf 131403519221931) (lf 131403519221931)) (node (lf 1044949476048404616) (lf 1080950779504345118) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 18143619768329) (lf 3424597) (lf 9076770951952484466724) (lf 18143619768329)) (node (lf 103916265447589) (lf 94568603549726) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 8855401025763917086774) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 7986667575) (lf 7969669061156398088212) (lf 1409359877)) (node (lf 10625756950164884652056) (lf 14228676692) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 94905178124558540946620442) (lf 7084252369413516525592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1062934733740933134) (lf 778333) (lf 778333))) (node (node (lf 9887797121271134789636) (lf 3482023) (lf 9076626829067826954262) (lf 9887797121271134789636)) (node (lf 1417261) (lf 810742501865848876) (lf 1417261) (lf 1417261)) (node (lf 614467) (lf 7084333436405832597532) (lf 614467) (lf 614467)) (node (lf 106389051217826615441096736) (lf 972867689868099620) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 117108257235077) (lf 3375413) (lf 7969741127546529169444) (lf 117108257235077)) (node (lf 8781505959783715651726) (lf 1080976073842098252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 7084369473998944649260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 1071984265065775208) (lf 16040911047) (lf 16040911047))) (node (node (lf 84628054252200188107194376) (lf 3539291) (lf 9076861025044543668262) (lf 84628054252200188107194376)) (node (lf 65424767508503) (lf 112161729380396) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 9298167925027583557696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211053) (lf 792710503452639244) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 13221666949) (lf 7986815065) (lf 8560027921910960783380) (lf 13221666949)) (node (lf 1026919682631049378) (lf 783709902542848024) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4094074909) (lf 7527046284777389129752) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1098959680723705876) (lf 1827019) (lf 1827019))) (node (node (lf 43432789794827) (lf 3211535) (lf 1098968476816801824) (lf 43432789794827)) (node (lf 130303739125901) (lf 1135014320024813612) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 7822338307344378200092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942115) (lf 1107976778201088038) (lf 942115) (lf 942115))) (node (node (lf 47830836371475) (lf 3506491) (lf 7305739405685070168100) (lf 47830836371475)) (node (lf 132503030849709) (lf 1135030262339436640) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806791) (lf 7527091332868290822190) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 3244399) (lf 8781695110963702595632) (lf 237595)) (node (lf 135802102669463) (lf 138550143057966) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 698139315229851656) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129454063665) (lf 9076536751577721241612) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11208302727) (lf 8389566573) (lf 891795194289324054) (lf 11208302727)) (node (lf 3288653861) (lf 878296495806578716) (lf 3288653861) (lf 3288653861)) (node (lf 1564735) (lf 8264961083723387158552) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885))) (node (node (lf 1543675923) (lf 3473693) (lf 1071953475719790624) (lf 1543675923)) (node (lf 1433647) (lf 963869287243235380) (lf 1433647) (lf 1433647)) (node (lf 14027382921) (lf 810734799580200990) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 972878684984377400) (lf 1876069) (lf 1876069))) (node (node (lf 118208171532435) (lf 3342663) (lf 7674737337554715590692) (lf 118208171532435)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076940) (lf 7527136372163099492404) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 85837127663780156267462668) (lf 3539325) (lf 9076843020541638803512) (lf 85837127663780156267462668)) (node (lf 4362543159) (lf 131953610063926) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 698136016963354636) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367650955440) (lf 9002677718788222386190) (lf 1085498367650955440) (lf 1085498367650955440))))) (node (node (node (node (lf 1138823) (lf 139104664461525) (lf 8560027918612425900046) (lf 1138823)) (node (lf 8191210140077751713934) (lf 13087719478) (lf 9076897092324469669996) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 117661971955796) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691792317210438565912) (lf 78073580224526) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 13624254603) (lf 925793) (lf 7969741119849947774998) (lf 13624254603)) (node (lf 10920940896786177097736) (lf 864777994370547742) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 4362543137) (lf 9298122867041077215256) (lf 4362543137) (lf 4362543137)) (node (lf 15101321375) (lf 130852286480416) (lf 15101321375) (lf 15101321375))) (node (node (lf 83417800140907063963435012) (lf 3391789) (lf 1044953867785797664) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 1080969471201927232) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772262603) (lf 8855401012569777553438) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1098987171132375110) (lf 7047274567) (lf 7047274567))) (node (node (lf 48929945346057) (lf 3408215) (lf 9076843009546522525732) (lf 48929945346057)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666995246) (lf 9003056017858387312648) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 2483134469) (lf 16577781975) (lf 828743699054985236) (lf 2483134469)) (node (lf 319523) (lf 15033172035) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 8855139800492854706200) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 738675560972320788) (lf 778323) (lf 778323))) (node (node (lf 95118293049477) (lf 3178761) (lf 9076770944255903072278) (lf 95118293049477)) (node (lf 59926672416805) (lf 94568939372588) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663171) (lf 9297942725255005323292) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 1098968479434702884) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136283269) (lf 3506485) (lf 9002758795676143108132) (lf 117110136283269)) (node (lf 3288719405) (lf 117653516173379) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 9298077842039919706156) (lf 130305886871693) (lf 130305886871693)) (node (lf 15503777959) (lf 1099008061853302892) (lf 15503777959) (lf 15503777959))) (node (node (lf 101715094462601) (lf 3440993) (lf 7674728336952530599984) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 123156845821996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 9298239989218691383372) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913489) (lf 1062926485121400844) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1006706695) (lf 958553) (lf 7969876226739257507860) (lf 1006706695)) (node (lf 1368103) (lf 878307490654584856) (lf 1368103) (lf 1368103)) (node (lf 8389107741) (lf 6715398552731947221016) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 82471626735638) (lf 1663131) (lf 1663131))) (node (node (lf 9961593097067773902854) (lf 3195157) (lf 972868784883023904) (lf 9961593097067773902854)) (node (lf 103915728511117) (lf 918841538044854318) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504854511682) (lf 1134992876326469660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990885) (lf 936845489918836784) (lf 1990885) (lf 1990885))) (node (node (lf 84023517546404981246148614) (lf 3547567) (lf 8707691955289546227748) (lf 84023517546404981246148614)) (node (lf 1080969475564880044) (lf 1135039060579942512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 7969669054559328321544) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1269907) (lf 3252619) (lf 9076861030542101807152) (lf 1269907)) (node (lf 135801968320663) (lf 12080234548) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107185) (lf 8781397853597086302220) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13355835527) (lf 139104597409980) (lf 1062931982679539734) (lf 13355835527)) (node (lf 3825606695) (lf 864776894858919964) (lf 3825606695) (lf 3825606695)) (node (lf 4228309039) (lf 7822284261949826400280) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 90170355646496) (lf 15101304989) (lf 15101304989))) (node (node (lf 5570224147) (lf 3408159) (lf 972878680487821344) (lf 5570224147)) (node (lf 61026184060967) (lf 1080962874132160564) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564335813) (lf 7527091324072197799966) (lf 14564335813) (lf 14564335813)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637))) (node (node (lf 118209782210711) (lf 3457357) (lf 8781541981979301953572) (lf 118209782210711)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513271053890756684) (lf 9298023803242437673012) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104396091597) (lf 8707601867903835865096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 990895282651873428) (lf 13087473688) (lf 9076861042636729712710) (lf 990895282651873428)) (node (lf 466999) (lf 116561118134336) (lf 466999) (lf 466999)) (node (lf 8191327264458147414166) (lf 738675560435449868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852679251) (lf 7969669057857863204878) (lf 7852679251) (lf 7852679251)))))) (node (node (node (node (node (lf 155653) (lf 16577880243) (lf 891790796242812942) (lf 155653)) (node (lf 86440483642843358226989070) (lf 10940039198) (lf 8781695132953935151192) (lf 86440483642843358226989070)) (node (lf 3825639449) (lf 13690847308) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 882790748511567884) (lf 1777753) (lf 1777753))) (node (node (lf 1122313) (lf 16577847487) (lf 6789140491931134230550) (lf 1122313)) (node (lf 7046750217) (lf 85767142006812) (lf 7046750217) (lf 7046750217)) (node (lf 12953575583) (lf 918817892102406168) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 107756703186971) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161207443) (lf 3244321) (lf 1062957271447273504) (lf 14161207443)) (node (lf 91276186993368266130636814) (lf 963870381587324982) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15637979273) (lf 7896071241543333707806) (lf 15637979273) (lf 15637979273)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026202252887867526) (lf 3539279) (lf 8707800041680603316260) (lf 7896026202252887867526)) (node (lf 93091568025198314593222676) (lf 112160655638556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131956429430988) (lf 1135006070466002996) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127393965) (lf 8560036922513145774088) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1335435) (lf 1135041812513980596) (lf 6789149494732342476814) (lf 1335435)) (node (lf 53328528793625) (lf 13691543628) (lf 53328528793625) (lf 53328528793625)) (node (lf 499755) (lf 131955757547606) (lf 499755) (lf 499755)) (node (lf 123709622509721) (lf 792718756098211854) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 24740957888523) (lf 3195139) (lf 7231952421693516349462) (lf 24740957888523)) (node (lf 7181033515) (lf 954849988058832926) (lf 7181033515) (lf 7181033515)) (node (lf 869299194305118384) (lf 711654508266242076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338081) (lf 792723704772952100) (lf 6510338081) (lf 6510338081))) (node (node (lf 99516071190675) (lf 3359023) (lf 1108016358136594464) (lf 99516071190675)) (node (lf 131403384971407) (lf 112155421147203) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 6715425585324827770924) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 1071971070926241872) (lf 7986798663) (lf 7986798663))) (node (node (lf 48929945329673) (lf 3178841) (lf 8560081975002093977638) (lf 48929945329673)) (node (lf 9002857885867424759972) (lf 123155906297886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1135012667535769664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194343) (lf 6124985642184786214924) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 10000343173) (lf 974965) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 711652309242986520) (lf 1466523) (lf 1466523)) (node (lf 679963) (lf 882786899080019988) (lf 679963) (lf 679963))) (node (node (lf 918820095354028164) (lf 3326217) (lf 882795691481792544) (lf 918820095354028164)) (node (lf 90673421184014633310388236) (lf 963864884029186092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953940561512599404548) (lf 7527136358968959959068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877))) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 7969786163542802956324) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 963886874261880899) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 9298239971626505338924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957033582820) (lf 8559928836122088685576) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 119309428007061) (lf 3309923) (lf 7969930285327948841008) (lf 119309428007061)) (node (lf 101717107957911) (lf 105564793733166) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 9298239994716249522262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 7231862344203410636812) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 2617368583) (lf 860249) (lf 9003056024455457079316) (lf 2617368583)) (node (lf 100617059360903) (lf 963877532842246168) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 8264925054926368129048) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 792718756635082774) (lf 8389402717) (lf 8389402717))) (node (node (lf 783713206178758790) (lf 3375385) (lf 1107976775717404704) (lf 783713206178758790)) (node (lf 130303739076749) (lf 1135002774548742190) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 7527046288075924013086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 1098975076504469552) (lf 1892547) (lf 1892547))) (node (node (lf 87421443301511) (lf 3293509) (lf 7674728330355460833316) (lf 87421443301511)) (node (lf 1466419) (lf 98966247473176) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 8855355985369596788782) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 828737101985218568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 51129505521677) (lf 3187075) (lf 8560226100085774745656) (lf 51129505521677)) (node (lf 9076653869361651826838) (lf 138550545711156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 936833943771676680) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 8560117989505461846028) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 286739) (lf 68727329415253) (lf 6125057700878335901710) (lf 286739)) (node (lf 86441664369572064459407374) (lf 13087637548) (lf 9076861052532334362712) (lf 86441664369572064459407374)) (node (lf 4362543129) (lf 131955086458956) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 1044920335097200652) (lf 6510288983) (lf 6510288983))) (node (node (lf 83572078723204) (lf 15973728446) (lf 7969732112650693017622) (lf 83572078723204)) (node (lf 3825508361) (lf 1080949679992627228) (lf 3825508361) (lf 3825508361)) (node (lf 1564855) (lf 963853888912998424) (lf 1564855) (lf 1564855)) (node (lf 6510338127) (lf 108862053597216) (lf 6510338127) (lf 6510338127))) (node (node (lf 29139004465171) (lf 3211559) (lf 1044943972181000224) (lf 29139004465171)) (node (lf 91277957943850287122137102) (lf 918839882200670272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638143113) (lf 8855355976573503766558) (lf 15638143113) (lf 15638143113)) (node (lf 15906676901) (lf 1107993270875504708) (lf 15906676901) (lf 15906676901))) (node (node (lf 18143619768341) (lf 3342673) (lf 8560262117887677497380) (lf 18143619768341)) (node (lf 99517816152213) (lf 123155772080156) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 8265006136212335362102) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368015970476) (lf 8560081958509419560968) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 7158066364012550996100) (lf 2023543) (lf 9076861011850404134926) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 639043) (lf 53330676293661) (lf 53330676293661)) (node (lf 1007679) (lf 138554572243056) (lf 1007679) (lf 1007679)) (node (lf 14564368537) (lf 936833944174329870) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887652997285959254020) (lf 3293443) (lf 8707691947592964833302) (lf 9887652997285959254020)) (node (lf 11745452171) (lf 1134993975838007326) (lf 11745452171) (lf 11745452171)) (node (lf 106115490054320) (lf 774704903049543708) (lf 106115490054320) (lf 106115490054320)) (node (lf 53332287299617) (lf 891802896575283236) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 99516339658901) (lf 3522863) (lf 7231871364596804927524) (lf 99516339658901)) (node (lf 7010555477762724118670) (lf 963882476215304259) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 7896017206044386557996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 1062968269717995608) (lf 15638257863) (lf 15638257863))) (node (node (lf 48932092911641) (lf 3440987) (lf 8560262118987189125158) (lf 48932092911641)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 8855401031261475225664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 6051207673089068548108) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 11074117765) (lf 974953) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 125906229502117) (lf 711652308504789016) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 8855148807692109463576) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1044920335634071572) (lf 1810635) (lf 1810635))) (node (node (lf 918828892453707908) (lf 3260685) (lf 1044925280483049504) (lf 918828892453707908)) (node (lf 97318390292621) (lf 1080958476085649452) (lf 97318390292621) (lf 97318390292621)) (node (lf 15369609413) (lf 8855301932278463594524) (lf 15369609413) (lf 15369609413)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427))) (node (node (lf 30238650343447) (lf 3391803) (lf 9002803831672416895012) (lf 30238650343447)) (node (lf 7583834161) (lf 1135023662652096579) (lf 7583834161) (lf 7583834161)) (node (lf 8707854107422429315212) (lf 8855247898978539700270) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 6124985639985762959368) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850667656) (lf 3309933) (lf 9002983982254581809200) (lf 972878684850667656)) (node (lf 135802505339063) (lf 117659421818926) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 130852286586990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722499121) (lf 8560027917512914272268) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 4765048839) (lf 13872483031964266987576) (lf 747680004065984534) (lf 4765048839)) (node (lf 1035923583015338118) (lf 711654507528044572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16980091053) (lf 7084360455804573614104) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 936833944711200790) (lf 6241820701) (lf 6241820701))) (node (node (lf 95668115988614) (lf 3375389) (lf 936845484885409824) (lf 95668115988614)) (node (lf 8707709976289488486540) (lf 918833285130903604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13356277897) (lf 783713201815928862) (lf 13356277897) (lf 13356277897)) (node (lf 1990851) (lf 936849882931986459) (lf 1990851) (lf 1990851))) (node (node (lf 118207768879239) (lf 3227975) (lf 8781532974780047196196) (lf 118207768879239)) (node (lf 12282405043) (lf 10201186328) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 8855392014166615818286) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623227781164) (lf 1107960283042938888) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 85837127537679366701088780) (lf 3441021) (lf 9076770962947600744504) (lf 85837127537679366701088780)) (node (lf 3825655861) (lf 116560447045686) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 1071941932593037320) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 9003074034455920082956) (lf 1085498367919587504) (lf 1085498367919587504))))) (node (node (node (node (lf 1204357) (lf 68727329169461) (lf 7305649321597894688782) (lf 1204357)) (node (lf 999886538786652302) (lf 13087703092) (lf 9076861061328427384936) (lf 999886538786652302)) (node (lf 106115288719513) (lf 15033172046) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 698139315632504846) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 5033271307) (lf 1024065) (lf 9002749780780306956310) (lf 5033271307)) (node (lf 7046897713) (lf 774708756708950046) (lf 7046897713) (lf 7046897713)) (node (lf 1581121) (lf 9298113859841822457880) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 118757658394656) (lf 6375989279) (lf 6375989279))) (node (node (lf 46732801155093) (lf 3375401) (lf 1062963868517138464) (lf 46732801155093)) (node (lf 105015240155303) (lf 963875879145463872) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044953874094915720) (lf 1134993975838097438) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9003074085041038983332) (lf 1044943973456347206) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31338296188951) (lf 3490133) (lf 8707908128071660404772) (lf 31338296188951)) (node (lf 103916265447573) (lf 95668115193886) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 62129856700463) (lf 7969876220142187741192) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 2483101701) (lf 13798700558169410289718) (lf 8707538824106122330132) (lf 2483101701)) (node (lf 10625756967207516225560) (lf 14362001475) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564861) (lf 7526974227183351070744) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939))) (node (node (lf 95118293049483) (lf 3514795) (lf 7969885235038023893014) (lf 95118293049483)) (node (lf 26941055131685) (lf 864785690951942188) (lf 26941055131685) (lf 26941055131685)) (node (lf 680003) (lf 7527055294175667142684) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 1044925283906158628) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 99516339626117) (lf 3391797) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 8781505959783715618958) (lf 1135019269370642508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 7527136367765052981292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 1099005862830047336) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122774184073) (lf 3318163) (lf 7969822198936891752496) (lf 84122774184073)) (node (lf 65424633159703) (lf 11543363628) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 9298239982621621616704) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946257) (lf 882782497342226444) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13221798021) (lf 7986815033) (lf 7674638249566820237332) (lf 13221798021)) (node (lf 1026915284114751620) (lf 810737553325326360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389107765) (lf 7895981166252251250712) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1098959681194197012) (lf 1826971) (lf 1826971))) (node (node (lf 43433863536651) (lf 3244303) (lf 1107975676205760544) (lf 43433863536651)) (node (lf 103915728511141) (lf 810743601377476654) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 828759098861748272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832447049751) (lf 3350935) (lf 7674674287159932289060) (lf 47832447049751)) (node (lf 132504104607919) (lf 1135030259721961539) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523106831) (lf 7822239238048180518958) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469458493610) (lf 9002677715489687502856) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253979) (lf 3285391) (lf 9076843016143592292400) (lf 253979)) (node (lf 135801968418983) (lf 100067638165556) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232775721031) (lf 698140414741495816) (lf 52232775721031) (lf 52232775721031)) (node (lf 7583965233) (lf 6789149493632830849036) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 13355786375) (lf 114852565098911132447113276) (lf 936831191234117654) (lf 13355786375)) (node (lf 3825524773) (lf 878297595318222876) (lf 3825524773) (lf 3825524773)) (node (lf 4362592311) (lf 9297978751853001097240) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1071941933532561430) (lf 15101305045) (lf 15101305045))) (node (node (lf 3422724115) (lf 3490077) (lf 1098975073886666784) (lf 3422724115)) (node (lf 26941189349415) (lf 1008905283517022260) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638143175) (lf 8855247890182446678046) (lf 15638143175) (lf 15638143175)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437))) (node (node (lf 118209782145171) (lf 3375437) (lf 7969885242734605287460) (lf 118209782145171)) (node (lf 16308953267) (lf 131951596797976) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884099148) (lf 864790089736650804) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 139104127639725) (lf 7674584199774221926408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121506572181645) (lf 3383707) (lf 9076861034940148318264) (lf 121506572181645)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164759) (lf 698139315498287116) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085497268139327664) (lf 675618011578810382) (lf 1085497268139327664) (lf 1085497268139327664))))) (node (node (node (node (lf 1204359) (lf 139104664461493) (lf 8707601871202370748430) (lf 1204359)) (node (lf 18144022470681) (lf 12886237248) (lf 18144022470681) (lf 18144022470681)) (node (lf 101717040857240) (lf 123159530176596) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509781) (lf 738675560569667598) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 11476787339) (lf 925761) (lf 6789194535126662774806) (lf 11476787339)) (node (lf 10920940896786848186376) (lf 878307491057238046) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 96716463925156082222497824) (lf 8855446045267516456984) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1827031) (lf 134150821412896) (lf 1827031) (lf 1827031))) (node (node (lf 83418980732527781374738436) (lf 3440941) (lf 1071975465952673824) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 1080971125838446656) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980235) (lf 9298239963929923944478) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1107994368239648838) (lf 7047274535) (lf 7047274535))) (node (node (lf 18143619751945) (lf 3424599) (lf 9076861023945032040484) (lf 18143619751945)) (node (lf 134702591025301) (lf 112160789856286) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 9298077853035035983936) (lf 46734814781461) (lf 46734814781461)) (node (lf 110620845065368920025317422) (lf 9076861008551869251592) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 4630618117) (lf 16577781943) (lf 972858889278324756) (lf 4630618117)) (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 6346391613663047041048) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 747682760227078164) (lf 778315) (lf 778315))) (node (node (lf 112710479093893) (lf 3211529) (lf 9076861016248450646038) (lf 112710479093893)) (node (lf 59926672416781) (lf 94563235029036) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 7084360458003596869660) (lf 1728707) (lf 1728707)) (node (lf 123709958095064) (lf 1107975678689460260) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 6641530511650192507012) (lf 3522869) (lf 6789194542823244169252) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 123151745400899) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 7896161321232462676012) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841))) (node (node (lf 119307280507017) (lf 3490145) (lf 7969876242132420296752) (lf 119307280507017)) (node (lf 93696104703966975552176150) (lf 131952938975276) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 963886874261880910) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 1098955282677235724) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1543577607) (lf 958521) (lf 8707800032884510294036) (lf 1543577607)) (node (lf 3691372583) (lf 918841536568459288) (lf 3691372583) (lf 3691372583)) (node (lf 12953559221) (lf 7084333434206809341976) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 738672804676984854) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9961593105863866925062) (lf 3277077) (lf 1044926379994693664) (lf 9961593105863866925062)) (node (lf 130304812916909) (lf 107214061289518) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027664488512300269574) (lf 8855401011470265925660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876163) (lf 972874286937866288) (lf 1876163) (lf 1876163))) (node (node (lf 84023517546408279848181766) (lf 3178821) (lf 8781478931584518651940) (lf 84023517546408279848181766)) (node (lf 131953275027628) (lf 85772107743256) (lf 131953275027628) (lf 131953275027628)) (node (lf 100949364644900102929465414) (lf 7896071250339426730030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 8707538817509052563464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269899) (lf 3309943) (lf 7674728341350577111096) (lf 1269899)) (node (lf 7010591510958326464662) (lf 116560312827956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 792718755695558664) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 7969786150348663422988) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 11208417415) (lf 139104597278908) (lf 1071939182068498454) (lf 11208417415)) (node (lf 3288653833) (lf 878307490923020316) (lf 3288653833) (lf 3288653833)) (node (lf 4228309023) (lf 7896071238244798824472) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 91269867290656) (lf 14832804045) (lf 14832804045))) (node (node (lf 10134659219) (lf 3440927) (lf 1044936275599491104) (lf 10134659219)) (node (lf 61026184060943) (lf 1135006070465912884) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638077637) (lf 8855256897381701435422) (lf 15638077637) (lf 15638077637)) (node (lf 7852564549) (lf 936856480001851419) (lf 7852564549) (lf 7852564549))) (node (node (lf 118209782145159) (lf 3359055) (lf 9002902910864219226148) (lf 118209782145159)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 7822338320538517733428) (lf 15101206733) (lf 15101206733)) (node (lf 139104396091565) (lf 9002749773083725561864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 990895282651873420) (lf 10940022812) (lf 8560262142076933308496) (lf 990895282651873420)) (node (lf 3825655833) (lf 117660629778496) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 747682759690207244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896691) (lf 738668406630514702) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 286725) (lf 1108019665060905138) (lf 936826793187606542) (lf 286725)) (node (lf 86441664234464075638292494) (lf 10603749406) (lf 9003056061838852423768) (lf 86441664234464075638292494)) (node (lf 466997) (lf 116561923440716) (lf 466997) (lf 466997)) (node (lf 53332287348821) (lf 891797947766325260) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1188963496369373188) (lf 16510730462) (lf 7231862349700968775702) (lf 1188963496369373188)) (node (lf 3825606693) (lf 954848888547205148) (lf 3825606693) (lf 3825606693)) (node (lf 1581247) (lf 8265060162915189489688) (lf 1581247) (lf 1581247)) (node (lf 16980353181) (lf 107762541953056) (lf 16980353181) (lf 16980353181))) (node (node (lf 7748434236364146507923) (lf 3277089) (lf 1107993268392067104) (lf 7748434236364146507923)) (node (lf 91277957943850287122169894) (lf 1008906378532118582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638143185) (lf 8855301933377975222302) (lf 15638143185) (lf 15638143185)) (node (lf 15638241445) (lf 1044942873944719428) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900678) (lf 3178833) (lf 8781587017975575740452) (lf 7896026205551489900678)) (node (lf 101716973740197) (lf 10469621788) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 9298239976024551850036) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 8707610875103090622472) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1597579) (lf 1135041812513849524) (lf 8560036925811680657422) (lf 1597579)) (node (lf 53330676293663) (lf 13690830915) (lf 53330676293663) (lf 53330676293663)) (node (lf 1007677) (lf 138552827412566) (lf 1007677) (lf 1007677)) (node (lf 14564384921) (lf 828747553117241358) (lf 14564384921) (lf 14564384921))) (node (node (lf 42333143932939) (lf 3219847) (lf 7305739397988488773654) (lf 42333143932939)) (node (lf 11745468587) (lf 1008893184392585246) (lf 11745468587) (lf 11745468587)) (node (lf 106115624304824) (lf 8855148809891132719132) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321753) (lf 828752501791981604) (lf 6510321753) (lf 6510321753))) (node (node (lf 117108257235091) (lf 3440943) (lf 1108019656671526944) (lf 117108257235091)) (node (lf 105015105872015) (lf 112163272900684) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 7084360466799689891884) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 1098992668690514000) (lf 6912794663) (lf 6912794663))) (node (node (lf 48932092846101) (lf 3277145) (lf 9002803832771928522790) (lf 48932092846101)) (node (lf 9002857885867424759956) (lf 131951999451166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 7896161332227578953792) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 7969660049559096819724) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 11074084997) (lf 7986913385) (lf 6493992585651732906004) (lf 11074084997)) (node (lf 3557138469) (lf 16912449603) (lf 3557138469) (lf 3557138469)) (node (lf 1400987) (lf 7822131139562495524888) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 891797948303196180) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918828891447050372) (lf 3178765) (lf 891802890870751264) (lf 918828891447050372)) (node (lf 90673421238059478307651596) (lf 963877534184423468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11953940565910645915652) (lf 864776895597117468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876645) (lf 936839992360697894) (lf 876645) (lf 876645))) (node (node (lf 7822230220957885309060) (lf 3506487) (lf 8560081973902582349860) (lf 7822230220957885309060)) (node (lf 4362477613) (lf 1008922871206674499) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 7084360467899201519662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 5534689829625983565832) (lf 1925227) (lf 1925227))) (node (node (lf 119309428007049) (lf 3342691) (lf 9076734929752535203888) (lf 119309428007049)) (node (lf 135802102669491) (lf 112161863598126) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 9298240000213807661152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 7305649320498383061004) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4764852231) (lf 860217) (lf 9003074038853966594068) (lf 4764852231)) (node (lf 127005875364007) (lf 1080947480969371672) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 8855220865286147522584) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 828747553654112278) (lf 6510321693) (lf 6510321693))) (node (node (lf 86871016292486) (lf 3408153) (lf 828759092217905184) (lf 86871016292486)) (node (lf 6936768500368374268044) (lf 1135002771931029550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382981) (lf 9297933719155262193694) (lf 14027382981) (lf 14027382981)) (node (lf 1892515) (lf 1107982275759226928) (lf 1892515) (lf 1892515))) (node (node (lf 100615985504407) (lf 3342661) (lf 7969876235535350530084) (lf 100615985504407)) (node (lf 3691421747) (lf 100065759117336) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 9298077843139431333934) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 972852292208558088) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 33537050976269) (lf 3219847) (lf 8707800052675719594040) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 105565330604086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 972862740790706184) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057660081) (lf 8707691942095406694412) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566549) (lf 6493992582353198022670) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 11678277678) (lf 9076897081329353392216) (lf 105014031999119)) (node (lf 466969) (lf 138552156323916) (lf 466969) (lf 466969)) (node (lf 53332287348761) (lf 1062934733606715404) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1138699) (lf 135255903944894) (lf 8560027923010472411158) (lf 1138699)) (node (lf 7046897701) (lf 1080971123422527516) (lf 7046897701) (lf 7046897701)) (node (lf 12819226783) (lf 1008889885857792024) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 108859906113568) (lf 6510338079) (lf 6510338079))) (node (node (lf 46731190509587) (lf 3260711) (lf 1071965570347876384) (lf 46731190509587)) (node (lf 97318524510375) (lf 918841539252813888) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044953874766020804) (lf 963857187447881758) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443547845) (lf 1107993268728021060) (lf 16443547845) (lf 16443547845))) (node (node (lf 13745439023113) (lf 3375445) (lf 8707836070477622345764) (lf 13745439023113)) (node (lf 134702322573477) (lf 131951865233436) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 8855301946572114755638) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 9002803816279254106120) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1089541) (lf 7986896983) (lf 675621310113693716) (lf 1089541)) (node (lf 53330676293657) (lf 1597518) (lf 53330676293657) (lf 53330676293657)) (node (lf 417835) (lf 5829873772398985314328) (lf 417835) (lf 417835)) (node (lf 15101272217) (lf 972862741193359374) (lf 15101272217) (lf 15101272217))) (node (node (lf 9887797112474035109892) (lf 3326211) (lf 8781478923887937257494) (lf 9887797112474035109892)) (node (lf 15772016811) (lf 783720904101576748) (lf 15772016811) (lf 15772016811)) (node (lf 565315) (lf 7895981168451274506268) (lf 565315) (lf 565315)) (node (lf 6510288929) (lf 891802894427799588) (lf 6510288929) (lf 6510288929))) (node (node (lf 117108525703317) (lf 3244337) (lf 7305658340891777351716) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 1080976068271767587) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 8855247897879028072492) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 1108004263844298840) (lf 15638257831) (lf 15638257831))) (node (node (lf 48932092846089) (lf 3473755) (lf 9002983976757023670310) (lf 48932092846089)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 9298122889031309770816) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 738667307118886924) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13221601413) (lf 974937) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 125905692565637) (lf 878288798956634136) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575901) (lf 9297870665461944008728) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1062934734143586324) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3326221) (lf 1062939679260966944) (lf 1171471)) (node (lf 130304007577771) (lf 1080971124496269356) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758931077) (lf 9298023790048298139676) (lf 13758931077) (lf 13758931077)) (node (lf 843811) (lf 1071947981182058534) (lf 843811) (lf 843811))) (node (node (lf 47830836387863) (lf 3440955) (lf 9076590807967389319204) (lf 47830836387863)) (node (lf 11216124835161333678124) (lf 1080981565829988419) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898083468) (lf 9297969756748374245422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 7969660047360073564168) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850651272) (lf 3162479) (lf 9076770958549554233392) (lf 972878684850651272)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 698134917183275016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584161873) (lf 8781388846397831544844) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 9597689991) (lf 1024123) (lf 792716001010778134) (lf 9597689991)) (node (lf 1035927981061849222) (lf 878288799225069596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16980091037) (lf 7896017195049270280216) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 972862741730230294) (lf 8389369933) (lf 8389369933))) (node (node (lf 783713206178758790) (lf 3391773) (lf 972874282441244704) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 98961281540148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335815) (lf 9297942726354516951070) (lf 14564335815) (lf 14564335815)) (node (lf 1990819) (lf 936849887965347896) (lf 1990819) (lf 1990819))) (node (node (lf 118209782161559) (lf 3260743) (lf 9002893903664964468772) (lf 118209782161559)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 6125057697579801018376) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 8707908139066776682552) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1098963530357309448) (lf 119311441649815) (lf 119311441649815)) (node (lf 8892402629997261095088) (lf 9076861010750892507148) (lf 8892402629997261095088) (lf 8892402629997261095088))))) (node (node (node (node (lf 1335429) (lf 139104664576213) (lf 7674584203072756809742) (lf 1335429)) (node (lf 999903581552459926) (lf 12215148598) (lf 9076897090125446414440) (lf 999903581552459926)) (node (lf 106115288703129) (lf 16107044942) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385241) (lf 698140415144149006) (lf 5973385241) (lf 5973385241))) (node (node (lf 9597722763) (lf 8389533761) (lf 9076536757075279380502) (lf 9597722763)) (node (lf 7046832137) (lf 878296495940796446) (lf 7046832137) (lf 7046832137)) (node (lf 35737953509409) (lf 8265105198911463276568) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321431) (lf 127553751547936) (lf 15101321431) (lf 15101321431))) (node (node (lf 29139004465157) (lf 3457321) (lf 1071971067906097184) (lf 29139004465157)) (node (lf 97318524477583) (lf 1008911876090257472) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044953874766020744) (lf 7896161313535881281566) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1892455) (lf 1062958374113345606) (lf 1892455) (lf 1892455))) (node (node (lf 48930482233367) (lf 3539285) (lf 8781695104366632828964) (lf 48930482233367)) (node (lf 134702859493557) (lf 98966650126366) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 7822338327135587500096) (lf 16309182611) (lf 16309182611)) (node (lf 61030076637231) (lf 7969930263337716285448) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 4630585349) (lf 16577880279) (lf 9002686729286012026900) (lf 4630585349)) (node (lf 10625756967207516209176) (lf 15033172003) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1548467) (lf 702645109988229144) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931))) (node (node (lf 112710479093899) (lf 3547567) (lf 8781623039076013375510) (lf 112710479093899)) (node (lf 24741897609229) (lf 918828892922937388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1614019) (lf 783712102304301084) (lf 1614019) (lf 1614019)) (node (lf 123709890961617) (lf 1062939682415673380) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 117108525670533) (lf 3424565) (lf 8707610890496253411364) (lf 117108525670533)) (node (lf 8781505959233624260750) (lf 116553870327875) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 7822338316140471222316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 1108013062084804712) (lf 16577781959) (lf 16577781959))) (node (node (lf 101715094462613) (lf 3375457) (lf 8560118009296671146032) (lf 101715094462613)) (node (lf 93694038668630720082395158) (lf 116559775957036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530389) (lf 8855392030659290234956) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946225) (lf 936825693675978764) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 7231862348606289805445) (lf 7986683961) (lf 9002803822876323872788) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 864780748853870616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094009373) (lf 8855211858086892765208) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 1107970730417373204) (lf 1728715) (lf 1728715))) (node (node (lf 43433863667727) (lf 3260687) (lf 792724797103849504) (lf 43433863667727)) (node (lf 97318390243469) (lf 819750794189783086) (lf 97318390243469) (lf 97318390243469)) (node (lf 56630687948871) (lf 8855355975473992138780) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 882802294390292528) (lf 1892581) (lf 1892581))) (node (node (lf 84022336846697872777953286) (lf 3375425) (lf 7969822192339821985828) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 1135039058432458864) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232238784527) (lf 7527136368864564609070) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 675614713043927048) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 3309935) (lf 8781713125362212110384) (lf 1286299)) (node (lf 135801968418967) (lf 105565196386356) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 85221278220296) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 7305658327697637818380) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10134610055) (lf 139104664527037) (lf 972859988789952534) (lf 10134610055)) (node (lf 2617548809) (lf 810737553593761820) (lf 2617548809) (lf 2617548809)) (node (lf 4362592303) (lf 7527136356769936703512) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1098963531296833558) (lf 15101305037) (lf 15101305037))) (node (node (lf 5570207763) (lf 3522845) (lf 1107982273275625504) (lf 5570207763)) (node (lf 26941189349391) (lf 1008905279020490804) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564253833) (lf 9297969747952281223198) (lf 14564253833) (lf 14564253833)) (node (lf 7047258181) (lf 1062950677531951160) (lf 7047258181) (lf 7047258181))) (node (node (lf 100615985488007) (lf 3391821) (lf 8560181053094384680996) (lf 100615985488007)) (node (lf 8929043885775664726162) (lf 138548666662936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078771788) (lf 7896071253637961613364) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 139104396091621) (lf 7969732104954111623176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 846763051944411276) (lf 10200834072) (lf 9076897063737167347768) (lf 846763051944411276)) (node (lf 4362543159) (lf 112163071557696) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 698140415009931276) (lf 135804116066455) (lf 135804116066455)) (node (lf 1990771) (lf 6051207674188580175886) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335431) (lf 139104664330421) (lf 8781388847497343172622) (lf 1335431)) (node (lf 35736342749213) (lf 12885450816) (lf 35736342749213) (lf 35736342749213)) (node (lf 105565532897432) (lf 131955623329876) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564384981) (lf 738668412469018638) (lf 14564384981) (lf 14564384981))) (node (node (lf 13624270987) (lf 794689) (lf 7305703369191469744150) (lf 13624270987)) (node (lf 1400875) (lf 918821190502998046) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 9298239960631389061144) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 135250333057056) (lf 14967038111) (lf 14967038111))) (node (node (lf 83418980840614172431630340) (lf 3457325) (lf 1108004263508508704) (lf 83418980840614172431630340)) (node (lf 131403519221903) (lf 1135012667535679552) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 6715398563727063498796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986864231) (lf 972891879123910736) (lf 7986864231) (lf 7986864231))) (node (node (lf 31338296188949) (lf 3473751) (lf 9076870031144286797860) (lf 31338296188949)) (node (lf 134702859460773) (lf 10603839518) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 954868679756595264) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143398363182) (lf 6051171644292049518604) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 4630683653) (lf 16577650871) (lf 1062930883167911956) (lf 4630683653)) (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 6420178589958019465240) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 792718756500865044) (lf 1007711) (lf 1007711))) (node (node (lf 112711552835717) (lf 3227913) (lf 747687700647411744) (lf 112711552835717)) (node (lf 59926403915789) (lf 107213927071788) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 810733700068573212) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 792724804284579878) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7822122132367603810436) (lf 3359031) (lf 7231916400593078714404) (lf 7822122132367603810436)) (node (lf 62125695688749) (lf 131948912164931) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 8855392013067104190508) (lf 114912724033677) (lf 114912724033677)) (node (lf 925801) (lf 1099009161364930670) (lf 925801) (lf 925801))) (node (node (lf 119309428007063) (lf 3514795) (lf 7674737344151785357360) (lf 119309428007063)) (node (lf 93696104730989123407757334) (lf 138550008840236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1008923970718318670) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211025) (lf 1107962482066194444) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2617319431) (lf 7852597337) (lf 8560262109091584475156) (lf 2617319431)) (node (lf 3154436103) (lf 83568118751256) (lf 3154436103) (lf 3154436103)) (node (lf 12953559213) (lf 783709903281045528) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 738675561106538518) (lf 1810525) (lf 1810525))) (node (node (lf 9961593105864873598982) (lf 3162391) (lf 1062940778772611104) (lf 9961593105864873598982)) (node (lf 130304007577741) (lf 954858784151855150) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131))) (node (node (lf 87421443301523) (lf 3195205) (lf 9002839860469435924516) (lf 87421443301523)) (node (lf 1080969475564880044) (lf 86871619387416) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100948774286038799349235726) (lf 8855301942174068244526) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 738665108095631368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286173) (lf 3424633) (lf 8707746009480191049784) (lf 1286173)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 828747552714588168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 9002803818478277361676) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 13355901063) (lf 139104060407996) (lf 1107967979624333334) (lf 13355901063)) (node (lf 7046832167) (lf 918820090991370268) (lf 7046832167) (lf 7046832167)) (node (lf 4228243487) (lf 8265006119719660945432) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 96767425511456) (lf 16980353237) (lf 16980353237))) (node (node (lf 12013707411) (lf 3473695) (lf 1107986671322202144) (lf 12013707411)) (node (lf 25841409253391) (lf 864791188510081078) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027366537) (lf 9297978755151535980574) (lf 14027366537) (lf 14027366537)) (node (lf 6778560549) (lf 936856485035114564) (lf 6778560549) (lf 6778560549))) (node (node (lf 6715326495144419672198) (lf 3408207) (lf 9076689887159191650340) (lf 6715326495144419672198)) (node (lf 93091568025198314593337380) (lf 98966515908636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 8855355988668131672116) (lf 16174948557) (lf 16174948557)) (node (lf 132507057627309) (lf 6494001586253917896712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8117414155484147122316) (lf 10469531676) (lf 9003056057440805912656) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 123158187999296) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 792718755963994124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662547) (lf 747675606019473422) (lf 16443662547) (lf 16443662547)))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50a9cac84d23154e4e421873125b94e460c581c70382460482785d901e64dea9c7c2df0a86031a2f5c5ed0bd619729c6c55b230d4e2e1e9918aa71306ac864459f895e1bf42cf84c6a70f1ea43784601a3aa405a2ffc5ff0ca218029c2c7fd0e1e1bc29c1c5a1098d4e06257806b0bba4de61f2937902b54dfe0c990c8a6fb00d40188fc8a6f712c4270815926f30eb44b743e58e4a177427043e387c610f41f2537780864d129bac063040605629b9c9db11a94dc600a801102fd4dbe0088180875b275447143a9875a10dc1d45275810249d29b6c64926d7123444541878086023400d80c68307061c00e8182a1fb4dac9b690cd051a43f29b6c2910532430a9b5cf691eca0a3c7af5369847a01341285367881e102c636523381fa04f2415c6750c521aea413c82b0db6209a3c8c023016e48ca3c6c7910db21e329b2c6bd0a121afa9b1c6790b061afa9b0c43511194d7e2be86770a9d27be4f7891f93b2247a491c95b12454d76150830aa6b71c4c12c5359812e030a9abc7fd104909c6245848f04e14d5624483dca6a71bbc016535181fa06029a7c97713d625fa9a6c485094d4d2e385925ea6931d2c3c75347812e03a29a2c097018d4d0e3fe8828a6831214254524783b2491c32e52db89064b6a99fc0e90552025c17746c3896e19d433b84d28d831b0c32486c0928727844a1533d896e1c3c26986810b86487299dc2e905e20aa4062533983ae07f299bc09701894cd60ee81d701894cce2c88806a3ab025c07351b9a3724752998c241055200b2997cb5f16ba08845b94f27908e3c9a996c1e117194cae17c8bc4a653120c25153278e4e4c9625884dea3ef47dc430885f23d947de8fb886b241d4c8e258806d09c14c861b68448a3d30eac210484b909621248f4531f847e1cd4378531d8e6a01cc136531b85f22f2298cd31917ca203c5ee53199022204c610531793ce22f2497c9db125d4c569848986a62725a44f288baa6230a9c196530f93da264e4f08992a61b30045c7821f174d277e3948744916322c44ef530b895e131226dc4b109b54c264f28968a60f4c1c98490dd04e64332984c28b04fe42fa983d0c121e209e486b53058c9e196c2a3530396be087c5b4530196e22d9c0aa8b5ea5ff3a5c726819d031a37a40388e70a5fb4bec6ea818d1ba54bee0ce81931c6d4be674f8e9510a63a5a97bc4af0dee131297ac7ad054e1122979c2cf08914bc63ff865ca5df207c43e52ed81fa04fa066c6a109262232064c0c900260332917c48b245d4bae33e84cb0a8d4ba634e883f11154b9e44483d106694b960ea847d029a0822971c1d508fe035c10552e19036205c378421783b2085a96fc4870d32222c39884630cf221fc3a592d0a5bb1a6496c52db854e0d4419952d9890e223296bc5e325ab267447e52d38d0621fa968c87d10fe1ff438486f0828f0d543f64141828200540a352cf8016001429680ae895b08f402387110736095a255c4ad086a12aa453c00f114e2292966c7510a3d4b2e04d8539018d139603f84e4a4af0d4492b48e993c223a2272c4b90bee1cdc27251d5a39246dc42b91d4a37346e48da8855239d46e6435885323714b26248888ea58f08fc1e7826ea58b123444452c38b8218c2960c23f0e5e09b295fc7030e894af639b92bb8ffa4ae61e98842a56f0dd422452b586da0f7a959c05302854ac607e8184a55f12dc11e805500594ab62c7865ca557279c46d49cf93ca273a71ace350cb94aa64da8964a54f1fa41b052a58ffa210a951c0ff089102860ee80a0861f0c541878448934f27544d348f98e661cec1974133826623e2950c55f253f22cc47f529d8e1a1e2a94dc2710e6a4a6639c888ea52f1ce41375295847e09c2949c0fd02fd4a462be86ba91eb19ec47a497d92fa04ce4fa89b6824f049c099802c83f71a040fd528f8cfa171a946c737251712e4272528989721cec272526d83ae49b2943c23f0e7609c2942c46109514a0e33b857d0a8d4a0622f84a6a4ff2584465c9db119549f623184a8a4d7075c935527b93ea25f246ec9d511b9272e4ed89ca927b1ff441148b7916e24f293cc67908d221fa93bc9e712bd49d639d826ea4e7272c4ed8960a4e326dc4ccc9f51331260e47789b8916722cc4c1491b93d6246a4d0c9bf13412676458899ca4df26844df8946a4c7075c931526d8d0a49ae23081fc921325944da8908a4d3117c927521f8d0a487a933c93713c223c24e0c9c112b9498e3439262a4cb07640ee80e6a4c711bc0fe52618e7e091c8a3525f8e961e2292ec8b112860eea92dc2a7065d496645a89f0a4af117c2515255882e4882929c0bd03f9494612082430891493e15382eca49b10e4197524b88da1e14440524992b223be4f588eea48f041410b493593d624d2922c4bb097a1972921c367070149063fe8826a47f18242c485aca47b16242f1523b870e48da91cc36d246f0a9c2328448a46b119c096921c917322e44cc85e2a46707f40fc8467028548c61b383baa45f07640b382169217279448540eb81d6006c076492d916e24b2916c16b039924a64ec8928924b27d4492522b81fa00b2914c1d9043127a64f589e8a44f01bc073522592ae488e4fa88f8920326fc480522188ba128a4e0c9e51381487e0eb80c111eb11ac0fe48b5916a23d20fdc1d7025e07ea90ec1d703f5) (ReplayFast.packedGroup 6 0x4f462f883d303054ec61ce85c110514eae1c58311089127761ca83890891275e3a4876893870f1c1e6939e8f371ebc3ef91870e460c0c3a4879a8df3201422446d18e8a1c1428846cb862e4b02300c6e50dce00b216ed1830c021bcc9d8913104fa450c16e872d09d61d148b287e50df6461216ec6cb23164ec489891730df21b4437186e70dc21ca44ee918704fa450c14091550df21f948c5805f0d924ecc280916505ba275c8c5882f13850b7637e91890d9a1b243628eb1075e20bc84583c507960b74131890d1226279c4aa895f12e64eac99284490ab6405c1adc31127a10b7675882f30606405c9e8844905ba12841ad53d1859e027415846f9a316461437d86f922c94e260db841c8df314044ee46cba76244c413e91430502455402f86f30d961b1439593890e8a46143ef86f90df646248b2850109d646048b993e7254a174434e92d909c2106420f8969073a062c4f2904f117600cc04353b18de61b14363823f0e5e09b4137874505e60ebc3d793d123164ec48aa92c7211601749f091650df600dc8c286d10fae45cc8c384f523021e6c0cd89d3010e276c45f53e18a0213ac8c0879722e54ec69f0918109ea4ec29e8c72f047e09bc9c483d1230a455437d93d127614fbe37e9188a7b301849d353c9900211221ecc3d507b211229d5c6f30d9621dc412882308ca166c3c6852109854ea63f287448c0318048c152f3833601749e4479783361c949e246018c024e248c5879709ea27723cbc6012712462c8b986d10e5e1ca4898879713bb213c8c0479784fa450c140915523164b143cb89d7876a270e84581bf083e127c4444797a3161e5c0c593a892e3279c4e186d4906b1e1c3c5887725e520be39284b107ca17744b88835136a27723cbd3b30476461c8c5872500c220bc04388c5118625544da897312224c9c3cb82628da34e248c5872500c212c438087450f5e1f5c3f2918722860a4c13e915522624b1c11f826f04da422c1d782f307ca17744b889b513ae27743cd86d110694e26380872b0e8a1f948a1829304fa455489883d12769180630093ab23024f5c2759165006e46049ec913100be0a048aa93cd12be279c45e9389010d4f66396823f04de0f449e153c9806e167c98bd317010d4f0e9e49154a75713d4300537d92e21e744da89d68c0345cc8c293b122aa4f0c89886010dc61b5c394872b230e1d249be93ab27b14fa69c49180a7b3062c8c593a9883a43240ce904f073a4ea29d5c7290e564b129d4c84523114df68c5872704760184258882f23024e9c4b5896913ce27944e188bb0daa021c3fc8037006646248b2904f0b860e74414482fa3161c9c11d806109624ecc04388bd118a279c4aa89c312e620ba300d185278644c413e9143275246049c493c3226209f48a193d7278644c439393e70476018425893ab010e00cc9be904f27b213844b889b513ae180401b87450e0a4592300c7af0fbe461c3a480cd0f32156c30053ab896222f446289e712aa270c4b987f7275613829f3d389075e4f1484583d327ad4f1603084b10bb213844b4896f13ca275445d88e327cd4ea68c293a903164f1420e90c903260674845904f073a03f48c481850be24faa9e2d18527524fa49e2870323124fae422918aa78b46149e1913127524fa48c587270476018425887450fbe461c3a493c512ca25744da89e5138a25a4417c6d5105e13829e2d1850e8a1f7c8c38749278644c49d493e9231614048b283af27661c9c11d80610962131426385310b363f249f589e713861b543fc93c523120e7482793ed833a43229f5c7270476243413182f306064d1c80b53e987a64dfc84553a9a7664f0c8988727047601842588087117a231446188bb117e279c4aa89b513ca276c4e1895f114a25cc48888df120a4c9c27085d127d21fdc421918b07ca422c0df841f03064ee424a82010d4608d486447f78db61fdc3a286d50fbe4ea29f4c23b075e098c17993e921160f4c8c593eb0e8a1b6438187ad2312461c3fc87490da94fae8c587df230e1d2441786d4a7d317449db80f101e6054c82781c527764ee4351850122ca13142988fc9009604fc0ef823321914f0e03084b1047e1cbc963826f21160ebc1e8918b07ca17744b4896f13ca275445d88e3278646040cd93e7810e00140ad53c380c24ecc9bf8086a76345cc03084b105020a4c8989143047e1cbc13693a527860c5c1799187202e1c8426f896912da27944ed88bb11aa037400193b1010d4f963a59186a7c71c043a253e190ae462a9efc74b0f154f761e8826ea7b71d2c3d653d98ba2176484592b1836e4ac29e0c7fd27814f362578037098e167c2d093cd23120e7482753d7909e462a9eac8ef11f54f4e1578448a7a313ac8b25317a62e257a9e7c0370b3d4f3601b84c70b3e166c8c4870326854f2e27a93c990d246029e3c20321914f163fb87f923121c0c41453b98c62166c28093b8a7874e9418b91870ab6405a9e0c8290b3616f49dc53bf8f5e1d129dec72f258d4eee2cd85bf2773131c8b253b782ae003c100808f01a603bc80b53b5847e09ba9d9c0370a0245929d8c1a921914ebe3fe93ad90b646229d5c5d110854ea63a49186a74f12c439285d709c14e9618c92c0a747124c9d0c6a1042d4e7e16d82cd08914e7693b896aa73721648c45399802200749cbc5c1073a)) (q (ReplayFast.packedGroup 6 0x1bec9e6895f13ce27443cd421985ba1d120fed3cb22a9057608e8059230645cc258837b03fa01c4039806f211644c480b8727043214348c085d909c225bc4ea88e32192080c0cb937b02ba03cc1d787f7209d0c760cb94068467121c2544219a78e4e420fed183023a3dd418e93e9230604741bd8f750f2e44c48b989c1046609f48a1831d00ee016400f8011003a006c75890c9033a413c9cc918903fa107c24f821927d51b463708744843317c40c186a1043107f67ba93b30e4e08ec2588eb1075e0f2c1e983c523161fe436884110942050c09e84490b764f849dd81fd12ca4e7c4da89c512221b54131874705e60ac2368d0170e4e08ec7588421072a11243688263122625544b992f3230e1ca43ef83130ea61eb2368d01705e60c0c8c387df06c10c761198077202e27043cb91311eea0dec02c831d04fa450c368896913ca22ec8c08f75010e00cc82793d723020f4c3fbc41d073a4eb2368d18122e64e9c979918b230e1cac3ef86d0863b45cc9d9808727661c9c25888bd118a279c4aa895f12e64bcc27091870ba21ca413e91430fbe1d1437986db0db24ee43d68699063a4ae444542339eea422c9bf8797211644c41bd8059046645cc39384b123021764270896913ca269445d8f75278a021c1da80332316413c9c690c8846743247ba93b30f2e020c84589c122e644c4393823b09620164008801d010e22f446288c3117622fc4f38955136a27944ed895f12e6244446f890507ca13848c585d104fa450c3fb904f277604fc31881df0d4608cc100815501d60bcc13147f7a7661c9c11d84b1270e0ebc3fb49c1831645cc3cb91310e4e3dd41bd84b100b227040df816b036e46048278033010e23144aa897309c2502c9d649c1831645cc3cb91310e4e3dd41bd84b100b2422c04189c123021764270896913ca269486481c927ae4e368c086af0c36216c2cd91890e060e749a149c183164ecc9c680868fef1cac952884323121b6c3a285010fca45948c285a70dfa1fdc4e084c6a71b071482793b32116062c39384b1117a231446188bb13ce25544da89e512be25cc48888df07ca13848c585d10e564e1c1d792a523121404a069164a70f03cc393823b04c6055c179820101d51e5e7ba837b00b2007c010807d00f24e1c03e908b275e460403c901706f61cbc8b98059003e17640cd8eb1271a4fc4001904f0f2e107420f826b07120e5424182f308920c8c8c3940f8ab64ffc9794797875e0f443cb918aa75f01f4845937f06f64ecc03c901700fa422c397917300b2007c9c6c4b11d62021c462895512e60f94979918b230e0f4420e841f04d61174241832308920e241b8904f108617449f85387a2e6422c7ba9017271a46040c5872f05ba4324a0783af04d60bcca0387250e42462c8c393af270d503e84590172192080c758879723160f441358b99091e084a9f8c03301e6503c043538d83161cbc9d981c5209e03cc04388c5281e25542e885dd12e6462c97983d1230e210c13586db0f4e1d121bdd3f122e63dd49c693c322aa0dec03e828122610dee8aa8281226245548458199276612c402c8011003a01e480b90c90406021c45e88bf06f6279c4ed895f120a4eec09f81df093608c2a08c7010e961f5c3c553bba7c24eea9f2c3af02ad4bce390855b26490dee82780f300f2405c39791550962016400f8021117a23144f3895512be236c4b983e5231614048b2940f0ba24bcc2cd84c7023e0dec36286f30df6462499291850ffa156c9f286f0a81f22ec4f288df118a25544b988bd13ce229425884e102b2137436780d3001d4e369c6807d226245541408f74a7f31ba43d6538da2e6073402c91551eea422c140913100f2405c397818b003e4ecc04388bb13ca234446f90c904060a4c8a1938d00f2405c3978059075e09940ab800b01b6156c9fc538d84d60bcc18c938d01bd4bce82792f32312503637e85a7098d4bce38187fd1052208c421836d08d20e8a16ec7050e0645949799188823b0b747ba918309f20472a02c23f24e9173e022808c8b97172c32585cea717080c80b411d85ba3dd48c1811d031614348c0808d008a413c0d090c8a6f31a6c35f4c6fa80a25b214dd04f031a432208ed18305ba3dd49f891730a1a14148c09165023a06ec0468015008a413c2d08b6f05362dc42c785c70cfe19d45bb889316e50a6e2e885d72716061208ed18105ba3dd48b984b1211601ac2ec829b04761c9c270896b13ce257c45288db18de023401780450086413c7e480f30b42003c08e80a7098531be2ec84b100d613844b489e5134a25ac4f388db03824e4482790c901e600fc2d0811d0442186a14dd1732302422c2ec806b23060b747ba84b122620a6c11f872f04de07041d783d1209e462c0799378870700f407985a103c2047214dd1732302422c2ec806b23060b741f484b1226208fc397826f075e0f448c585ff07ca25bc14d884913aa245c8c488e313b2056c49c80f901e60e0c827839d18dd502e2e885d72316502639592a4a80f019c25885d9040613849bd896d001650164ed88d501b1500e1819401a64a4ffe06e93fda6e625b29fdc68103f14fe68c387df0e8a4fde36c87aca7eb1c0c9f9c72b0e891e8e3a286f1055e1e8c19953f18a1a4f0a9f7c03f0b4203cc263815b12ba4f9e4f288dea7c316fc2e093ef22c9) (q (ReplayFast.packedGroup 6 0x107c35087f925b10a6e069908b11820a6a46fd39d264923068c1918111be450c069818b11864554460918b023a216447185c12311238e08e885923121ff41ce93b1084249040a0870909421a1c43f48df823a236c13f913091b7057408e88c322aa13149ca48d5891248e2452c9bf12a50ca610180da84df01cc11f931d0e6a0c8c194826e81a7047406985ed90ca4602262c07311a1034e069811d11864554460918b098a4e6a26fc955122513160ae81c3008a17041ce87fd272e050492093b1005600a423786870dae1b6496843cd8c9617e21e3c51d0a9509be137839787861122069c11d10ca034a06ac1e1015d034e95c91810bda44c4827811d22e64dfc845939b01e605740e3811d0e363ac413f873f2286034c1d7825d083a107c1cb838b093e112486480d5078e4dec101901706222d8a1e3c155019a30fc1aa8c4c81ab0c4c5b140d382ba140c8b2803f01e6071c11d811d0e3612c49c0918b16ce0f1c1e680d504c62434489890f13ce25544ea88a512e6238c00784df02ae023c10080d3244e405a06ac15d038e08ec17980d5230e0c0c80b811b80de269206ac11d02ba140c8b280f32702462c01f86f7038e1c6c2588eb10e62046c21084a108921d4c06a932512d6279c4af84c527823f24384918482370474079938123161cc401f86f70e3612c40ae8eb106f20e5c224875301aa4c944b589e712be229446d84c5001e046c29080a711a90356179811d0dee05743d687db230a3f24262895d13ca228c46f800f276e035493a4fc982ba3ac4290853111ab23547e4537fa30204749c3815d038e04749c8937ea70f0f4c9ca537f82ba4a5e0388f74a4eb01bc80b45eda57204740ae807311a2462c9ee815d2572071c03988d1231608fc827811d22e61c6c75888472312140c8b285ed211603cc2ee937b27020ebc134841d083e11741c5848308924324190938a8bdb057403988d1038e08fc1e7826904de1cd493a85ed259149d60ae8f75830a00540464a6590d646024e8c7310e961bc24d2c08d12d3004c07448d5a73e061a1cac23f07b64a5a138c23f04e2084a1c4c8a712d5057608e8f75053245540ae806113a245ca0aecf75023a0a648aa828522620e2404088d123164f747ba811d05324554142913107122724845937f134a450c08e8f75050a44c41c480810e760a648aa8eb127a212840ae8395038a10820aed04f1eea047414c9155050a44c41c489c9211626948a1823f01021cec1368317202e49d41d790c901e600cc101815702ba021a1c4c389023a1cf428b4389a79a413c08e91730e3612c47ba83890ba213844b689db11aa0a14898823f053245544d29143038a25a484583cf00fa4b1c94982690e6a08041798317230e405c2ad80de92d33dd49bf811d22e61c6c2588f7507121744270896f13aa238c4b489e511760a14898938700f2405c043800514c94e1e08e91730e3612c47ba83890ba213844b789d511c625b44ed88d5050a44c411f89a522864e1c001800502b60ebc13782690e6a0bcc18b9187202e156c06e53cd9eea00cc9f69387a2e6047438d84b11eea0e242e893cb09c14ace4b489e51176063c0434a65a6ea43221c4c11d1eea45cc1429131047e0a648aa89a522860e241e7807d256209bc134904f0e6a0c5c9c38033230e405c4b4896d0ab627944ed88bb11aa29940c5808694cb26948a1811d1eea0a14898807d047e0a648aa83cf04d20c5c80b896585e6060c10080de871304747ba91730e3612c414291312116299403c9017071246040cd85d909c225a486489e5040622ec9bd8005010d0e2608e908b279a413c7ba829922aa29940e29399231200741429131134a450c75893e10b7e4acc1c48395061e25949f4c23f07a21ce413553e1823a1cf42894a65a11604747ba828522620a648aa88d1231629949eec853230129967ba937f14c94f4611f826f04da0f0c1874a659eea047414c9155279a413c0e2917309620a1489888d123160f944b789d511c6177411f873d1d62299428985bf00a64f4413682690dae0ebc269815b01e200b409f87918d0a1e429e8d173023a3dd41429131134a450c18b8319202e461c2ad8c8ca79b3dd48b98033031e4f349ee93d123154f7608e8f75050a44c403c9017031e17749f853d1823a3dd41429131047e0a648aa89a522860f4439c826b27964e1a9e6cf75031e00cc08e917309620a14898829922aa23448c583e5279725a44f293c79176021a468c23f11a14f164dc899193d626429c1c4af0dee4e0a9ddd24909394ee68c1918093a712c44e953b3862e4d1a9d7c08125114eb62d384c7895e131a9c8c5f127290d6e3a7835aa71b11a422447f9823a1cc43fc5387862e0c6480b92f3230d4ae608e886722a9460e432811c939308fc4e449d38bb213824e8c05f13a208fc89849d180be0174898908b13930f3c93a49c180f64a2a4d2cf75052e04724b2c8472315252e22e84a891a31ce49ee48c390ce0472460c84d02391fe6952939a8fef03cc0c8815a8b6f16dc32e479b93ce27223cbc20103011d1e4f288d08e5b276c4e9437b857a1bec29889d685bb06fc9e842198d321afa005c00b02ad07f64fa894b0865057647189d5118104768c1811d02ba07f403d901700ea3dd403f908b010244c439684f5230209f48a184eb22ca4f5c10c87e5230a) (ReplayFast.packedGroup 6 0x3c41d788ad1222098a8b2c06504763ebc04880db040206049a880f122ca40e29b0c07126a149064da9417225a3f049209360a8630f140c2542f8ab24a2c399919091b33f3494d90cd012214b435680db11b215caa16d1730a5a25844c586ab0ae550ae1ce85c4a84b50947e64797895e02448b9803d0f2e2572a14c08d002a06040c2848b2452304c5b6869b0c1e30524c6c2030429233e2b980af119e2632a12c52d007a024425794250f2e166c2d088c720a602bc02281df25d9509625780910a5a1e5ca1254278906129aa12c95d09851e5e3a388a301b603c43cb5423a02221a480c542190d2454aa0fc6750b8d50762819162a83718643068b7082a7054c453541985be0322a0bc6ad217d50569469154a827406c4339010a81b1484063540b8926501e3509228a7f713948aa53f18986131c290852b0de6465416f87db27bd4fbe290852b018e0b7c8c753ed8ab24a2c3999196a4a7024401e9252a7d74c542ba53e1a2b23f0c46f9150a2e700f48b953dd8dfa131a91cd04f24714f5e39f8578a79b0c0c67645778f9a15da9e1c71d0e4e45da9e0c19516d915de06f857711b323644c653bd891e084a9dcc2130916123c13453b788c248729d8c48504251c163828703210e42549cdc03f0b3d4e6684685d7212d4e4693a929b05064a1a10acb9f0426085498e8435090a192460a921d27214e5e5f9815518494e56039872f04e14e465fc822d170d27864f09159225609fc89e5253a4a645ca9c5c0631f8a45a4862916301221c6c1018555264a4ff406d53878d8a4c2a9c2c03d0e3645cc9ce84e091bf00f48b9871b11bd4dfe03989da9f5b3eb48479089210e1c6c2aa8067007a237c8b9537b8bb2176c8bf5361807a45cc2b9935b93162582993c855212d4c7634d8214a5e73f1c86381e120994ba67e5908d01220ca2973c065047640e47d7906b01e600e404888a6a5c745d435690c6a5bf455c8c6828322654b362ac855522f545568aa916110a64562963c51d01414ae6756865ca537423c10190cca50f420410190bea4eb421410190c2a4af14b498541e9a6161b1499240f7a25e454c13d914081eb15542a8855722ee3aac7578fc722c641348978091095e45cc11d806512ba25844518747119603dc07a92cf01b207a40f382ff06022292929c8a312b90bc617880daa49745dc897827f228149067e0852d2259461e3d79186a4732164810518ba3023ac28c4c71b2649461e4c58578a30b45f4423917ea3071c6c3e9932523034c542bc51738a5a4bda8b2c039114d455642b915493cb27948a2515590d6466a8a1c0fd26a2061424589f58d3648a24f5c67b03f1279e2aa8553203d27962eb914e93c327848a3827b2269278614182952251276e18c89d98e6a09b24eac3af030520d63848834938f06449f740ed80ee03b24e2c06b26f526fe24692e684e30764138438383420e0a417c06b105d26f611f929a936b010c04649b380de02323dbc1c5272d0dee3db837a93631c049d449af896e4e121f2c4b107c9212e423884a92b74b7c96e41ef83a607ba102c1d50409082e0ea820a90eb1a14929424990de21d211cc239049107c60e981f083e7074c0f941eb83a607aa0f6c1d303d9130625784c0898712bc26144c9895e1322106c1d5041908260ea8208840f075410342638476098a270c4b109c1137625884dc9293256c4a4490392b6240a47bc95b11ed23ae4ad88ea929f26fc4a74995937e26f24aac9bf132922be4aa88ae91b3255446c48cf92aa233a462c955118922b64da88ac92f727644bd491793b2245a49bc9e1126d25364f5894c915727ac455497793d625da4a8c9f512a124fe4fa893e920f2754483498b93b6262a482c9db120923264f388c886d727941b548a393ca228a36ac9c70da926b64e286d48c8f26cc32349ab935a191a4d4c9af0c8d25464d48646929f26c4323494d9356191a219c94f086524c64a8843291572534219436b92620daa007c8ab001d22a6454800e9147228c00748ad915a003a457c8af001d44c6393806d0aaa4c92864c1d727f5422e03392f2a09f07149cc5017847a4d6a7e4c23f26393ac6036932694cb1a649b0495f89764b324a9c69525c5244e2419256921f01f496348f583ae23d2083c1db020d0ac612082b084db08fc136426b847e09aa28fc4bb0a3d07de0eb81f683f3075c0fc41ff83ae07fa12cc23d04b1095e11e825684a708f41294255847a0952134c23f04d1134e25b84d286ef090c1bb4599897a1662128c23d04a108560ec82148437076410d421383b2084a1cac07d0729243603e93bc86b709041ad46cb80f21b2a471c48d25d1236e040928691871a0c925411d80ce01b480640d3823a45cc069806d11b644c2460c41d08ba107a3cec58f0bf103b611f80ed02ce09a20aec15f005904760ae811d09ee4602178c74712b90a6e363879c823b0a6c08e886b10a6217c8aa918b231217dc95e429b823a0a6c8aa815d21160bc4035917309ee29922f6c073047e0c5c13642f185362302175c2eb08720bc214dc29b02ba17b48c0908b00d613dc8b9429b82ba17b414d91808bdb05742f684c527ad17b684591310bda4ee2452c647086622944d845ed80d217b2460c5ed27851fe601f93828bdb057414dc4f701a704742f688c322aa0a6c069818b023a4e542f883d305ba)))) (q (q (ReplayFast.packedGroup 6 0x4212194c0d30aaa44c44b6898b1d5e141419481b511b13abe06987af289a15e246cc0d3226225ac93b8555119e236482491610b4200fc39584c70de61d1246cc0d30aaa23641fd8bea9d574354a0490d291b344c44b984df0e4e01941d7826305e60d841ae84812501233e2eb8c12865343148a886ad10c6215c2bc916f22e21ebc9fa430181a2141427c850d01a6458c18083288f6f4d4495883cb280d0ca686392e322ea233c194430189f214348ba886922a6034c86381bb038242241018215259a1f7c4ef870310b645f2178c96d131625ac93b84c10ae207962cd86a30c61078e03a93ec81f344d4a25913281a3034c46c80d101f21554033855103c644d489992870e36140c992912d12d625b4178927726e63f0406d800325ee1484295818705be44da0f1c06701a6155426a913112d625b493b937313163abc28181e322d24a6c06f80db1f9a0bcc1818003232e4fc40f2859b232a18c429586a30ae5078e069913112d649dc26a855500ce25b49b9898b0a060c0437b84b105063aac0f187b7008a0234827903904063f1281cc85921a51ede069898d24ee4b9c81c803f25ee1484295941883c73eb402189b5003a078c01f90310f6e216484a41e383c6461629592f69d5744c44b6937312d649dc033855527c249d406f80db05e60c0c001915d25ee0794295915a8603421c862938b0406037c17983031d560c02757c0d3231a432c28792e9009226d400d938f231e3aae3e385578d6215e22a8c555076244cc85f9287038608521d8c18b00ce1554898896f075a15440e181c70aae423c94d905322b203cc1d881568aaf0a0c9c88215218515468c690cb211a080c141942522ad03e606888d901a64fec3cb80651222461427b91771d563abc863908904064b7c2a8855701f23f1c02189b5003a4f04826828324a6454a9e0d089218e0634358931c81f3080c03280f8a5bf4224863820301a60bc47e38043136a4f045b6801d22a6063482692538f6e21648be5185a31a432c8ba908d040601d4a1789b505e23f2a488c91109ee071c8bb828322a5244604488d901a2034c8659175211a080ca17942522c9237e97b80f5a6b615d2068c8d901a601c492089b501ea1554033891101a244d446f8fc081a3135425f850f00ce034c2aa84b100e226d411d8727226225ac4b6897324ee4dcc4c584df286a034437b8fc581b6000c263859b0c621a8c9eb4911922244cc281912c9223019c2aa84b100e226d411d8727226225ac4b6897326e6137ca1a89110a063f140689456922350cc96f40f581ea1e5e89784f7226503d69fd84af097e4904038823b00ca507427b91771f8e4f0c048803d0f2e494c48880f1050603d40c29153008a0f4c3db9184a83b019411d918d1f9645d4a178796a7f74fec27b941ca7f745d42769166a48306f40dd9165a31a219c8ab48d981a618148b29445097e143c03a93fb27da505492080d30c0a12fc2878075136a4fb403288d901a6181425f850f00ea26d49f68853285a4a347e9541581a6181425f850f00ea4fb4a0a5425838208529f6c55927da4a2c42987372891505630284bf0a1e01d4432929b284a0704a0a5425842a43329fdc60522ca511425f850f00ea034c9fd9455284a49069209134a8ab15649f6928b09ca214ca24c733233d5096032823b136a2194a1253fb8c0a4594a2284bf0a1e06ec9fd516581a615548b2944928aa42fc84094598bb2065c6464fcda5363f34a2bc09101b55156069913112da262c2aa944d28a64334847929b032e4c72a24c0d30aaa51040c580d328a20704a2386ad2891514626a93c310ca5142a29c0d3289a4f5aa28d08f2536414c2ec80f3138951363068c12a2cb51348b2944f90ca44d28b2c0d300e226d40338555096208ec898896b12da25cc9b9898b286a459435693d6a89b034c0dd94470d5a512489a944b90d644aaa24c555226225b44c585790e7e21a48ac5447a19a21ac86154458c0a510c287916900ea214c9469170a88713b498ac86522ed15ce75893150ae551069799080a87f1f7c4ef543d8b42130aa1dd43b0036004403892e927de1ac42b9543b936a02347e5804501aa4142a1cc59b027d50de8a18c8ea833433c24dc2df030d08de0c59433036a455c82880d51f961ac424d8573046e148429581df2832463a06ac03f012214b406a54298e564f8a979c5d918254b3e862916d210e065c2ec8b70a2db01c4a1448cfa2da26d2194cfc70a5a02448ba90c725c6233c1948045011a45b60389089032e080c98e43299f8e024429688cf218e00f40328329259a1f7c0da9089040645ac4ae89610e8e232c06c80b105e60acc1ae516ba6161bcc4ef48cf9f8e00f482692f30b4202bc93f84c28653431c7e38091119e15cc9798987036a1d1c19490889f4712342244301a2d645b40f2c2df0fb60d720f1d08721224bdc16f8521030d034693b8065047608040c0818326a203c41d7826301a2229c0f18fc5007e3e8a0f1d1730072412a07cc09122e6494c4ae896101f603e43a388cb01b24b3c18082ff03c607944525253895e019411d925285e302441789172a86701c40dd89b51f96024406d820103024d44078943320a150d603889b51f9a024406d820103024d440789053286700e44575417931615ea98ecb73263a2d7a488c0650476080406b81810306) (ReplayFast.packedGroup 6 0x455c2628271909a464a068c065076a0c048bb80d128421cbc8638073121a131413840d180ca0ed4068830122ee14143028339031621a48a9890d03821752138d08904e2080c0cb937b1891137e031852881a3034426f87978f2e45dc28691748f2f13dc27c918c89bf03449fd806500e6034c26f88d92282276c4da92cd22f61e5c7e348d980e613dca17914513b626d48c887971f95137e39e80d127f612fc032807301a60c048a090c70a1e276c0de81c3259a263484440f981f24332068c06500e6137c06847b790d6214c89e84c5229d1e5e3dd91730a5a03d226fc06500e6034c4ed8605076a137c18092cd0aaf1b0460a44df8c0a4b8c35684f921990ed639e86050602510c287430180ca01cc94440f9a88e214c26290d481a34a248a0406580ca403406883012032403c28680f8865318643068c988603034c032900d01a2403c180901506521c9c08e8ffd0d5a462c4f38865203614148098705203a14ac37d857b1312261c93b93090982182427043298fa61f343e1901b203a1c1480f4301a01e13e407cc27f20350196032806701a6155407c80d1060244a485f8329226a14342829133225a1ab41da85791312261c93b9309264a422c26e86c52272182438284c10a5644da1dac0d30f9a1f0c89b870522710ca685f80670aaa1c6c3e9932512d625b493b9373131615e435186ad2266140c89686f70c62166c2638003007e036c822820126c24a1a180c0d301a20194033855501f21c9c898896d12e64dcc26f83290a1a14142ab82f901be0c042b983b52196080c84643b580ce44c44b984df0e4e0be413183af0aaa25b49b9830101be0374001898b12d649dc2cf85d30af21ab41da906a8ba71f343e185d30f2e1c1410190ce876b0ed475547978e0a42422e9d0d10406424a2b9d0c50406421a2abd13112e6137c4b6898b26e615548609145227e1ab42b985790a561ebc8a4855728b2420a2abc72700ce0c0417983032296154639493da86530194069913112e6137c4b693730e4e019c2aa80f906520be406f830104fe4a6a194c06501a603448609147226225b44c585550f9e155a180c30101bd08de9ad917281ef1bec048803d057a02c493f930a80cb0194897879709f2513a032c0f901a2034c032850d09f24b8c863917522820be407b9089032e080c360823681ef034407c80650a1a13e407b914122ea431c2828071065206843db904c8653458c8ba80d325c60ca4966870522f214ac3e686fb0af6262493b84c10c12168464b914320990ca606992e3286e458c8ba80d325c641342d08c8f191619d441586510b8d08de62593bd18c901960688065249613dc8a281e384fe4632032c06501a6034430282372886143c03a81e3260e1ab41949147211e4a6c17c819701be235c3a38907130e08d41a68578865309fc429928d229d08de11b931501a6034407c81e3260e1ab419485510306107c24292290d3636fc3088c8e8aa30f4c1d8c84f23350ca613f885310be453c95e914c860308044ea8262846f03444f040f981a608dc07c850d065103e611b80d3226a03e42aa80670e364c944b6898b28a649042a840f9846e44bc3cb84f709da03e489681bb282908de06980d10316019411b81c7037607041d884f90a0a17542aa913112da4dcc2e980d3226225b44c5896b24ee155418045d581a6422497191752282431c82691630406168401f8215259a1c148bc852b09864d6c2ea47058e521c043eb87448bab15ec261834d12c2241411a43b1846e07040dd818b01a62444a2883b0846f034c06889e10a1a13e428280f70aaa44c411b896d1316175438286ad228a09ec8ab4705a18209ec86145d581a615cc60985790a561ebc2ea827b0f86456c8ae861b8e02277a2eac9e5285245222e9d1452196423417c85298406037a11bd13f04f64542068c0d1201a034c7fe823720321434281901b202614a42ea89b50c360a0c80885d324723fc22e9c03f0ba64bda2b8c98b0ae1186e290852b030e0b7c80e45d59ffa3e7c8b9852d0ba725844c587cf0ae31ac42bd4529838e0a0c808423781a23ff480680d30c0a1ab411b9015023a21a480885290ae23fdc2ec81970d82325a2b8cffd0d5a01c44da8f9f10ca406c28290130a5a15cc4f387df13be1c0c42d90208a531c9c0c5808b037607047fb8ff10bb213844b6896f13160eb44d387f70c360ebc1da859b0b42168c81190132042141438792a52036134c3988521203e279c3dd8570846f13e403a901b10a64a3481140d18a52034c068850d046e44cc27c912f0aaa45b4a20452981a603442868237065344cc27c912f0aaa304c2ec9081037621a4895430181a651342bc87af182617649cc90310e561c143a2423780ca0344282850d01a60c042aa913112d625b44649373131608dc19490cb2876459a194c23701a60c042aa80d122da23648b685050e7a021429492ce846f034c180913112da262c482937312d6232493b89730aaa12c4032823b01a21414286808b0652432c8b38237211a4ba410180df01b60c0c047800323224fbc3ef916a8653062c0698301226225bc1d6855501a2141439e8085065206ec0e08eaf0a530fa419c944d01a615cc2948523053a245460985d90baa174c72e8e6112a13abe84390c520961764079937486530c04068832911b3034c2aa886925e6)) (q (ReplayFast.packedGroup 6 0x112424580ea8f3f01bc023808d097e143427c850b0e0e48348fd920104aa095c16b83791fde1524296879f20d206d485e85ff0bb230223cfc03d031616842b9879f12c523661478275242a1b2c8d9479f91ba1e7c09048cf90ca4832418c03f0b42130c26385210dfe4ddc16b919c8f6f1424900479f83c2448a2e9c097008601bc2e9808d233a0b5c9b480c701861cb609684670d0a48722e9c06f04f24ecc8d945bb90d607048fa45b7863e4d1a2cbd20d04f20a0c2bbd19d23ea12b442f921a8a9f25041dd45498a9219342a74573807e50f226dc32b0e6a4a521eac32b13b10c062cb8805020d0bc62dd85b680cb01ac4e94003800601940698301202a0bc41ea8ff700d6136c80c85d90ae6131481183e512de0eb42bb89e7191a065c7fe457780e61cd49da83af0fee173c7f845738006508c26dc0650006143480d84db20221314426902289b7000c286886720350f5600180d300ca0c0480a82f107aa4064286901b072a408c039885520220f3c7ba43d5872a408c7fe83d52036243442b901087ab0e5481185d70d5a1c9403983d50e6a4dfc9da900f079e0a5480843d5a03e279c3dd918109b50bc600182f1203214340e3941285e3000c1788ff71ffa0c0480a80d30c0a1ab42ec86c118450ec620a84a285e3000c03281bd03760e5480c901110ae408a138c44903d30b4c3a7852883cb14843c34195807a14b407cc5751312261c93b930903d103c6033908b05fa4ffa06fc36d0745034639c826c800b0dd4999400380ca034c0688005098a000c86a80df0a1a213c86540df8aaa019c26290d50e4a4c944b5927700e6433407c90cb0a06071c8629173136a3eba001c065000a1314068806701a6155403980030a1a1cbc486826d272a0bcc07893a5131a037c4b6932509ba20c49cc85d92325037e039872f04da0bcc486937313160ec406f86ad0ba615e2078c0d30aaa06548c982352119000e0698065000a131406880670aaa01cc0788503038e0bc413887351f924ed417983cf131a000c99284dd0e3620c48cd400380ce15544b5896d24ee4dcc26f80dd211e421c00191830dee0794263427181a6019c2aa83d5229e467c84582fd12da4dcc13884df212d0f5603385550e4a4c944b6937304e24ee411a908321260bf48478725264a25b439687d30f3d0bc600280f1038e140c03284c501a603442aa807313b626d41ea919b22e2467c7e986f70f76422c29682f087ab019c2aa84d50e4a4c944b6937304e24ee411a8fac84e30f3c4b2826881e3034c00280d100ce155403280f104e246348a2871b264a25b49b983b105e60bf47e491908763137c06f908d040206ec1e7818284e303c40698065000a131406880670aaa1ab43db83b081e3019400284c501e209c48c642358406177468740f180ca01cc00289db01a6131406885550d5a03c48cd919f0f762442078c0d101a615544674005800a430c078850d10d2432a078d0c310ce4332002c0d301a215540328073000a1434397850504da4ed4179848901e20f541ca93b9046a1c142b99167228a42348c784df0a561f343a389870ae915ce03385550d5a21a489e915122b649d42958576846b0bcc0698555066610e4251819522ae451484684970406340a0cac5550d5a08d40ca870112da461c3a243d580ca0344002850d0a0a03c406980670aaa0f54382857322ce464c8a2918f0e4a14ac3e688d7a7d64c922b9c7050d5a21a48b0913d22a2456c9d3852b0f9a505c4b643d580ca0344002850d01e201cc39793b504da122417980d300ce1554199843909460f548c891450e421f0c845896d0e5a1e7a1eac6ad07aa458489e915d274e1f0c8c043d590ae453c24b8bf881e301cc397826d05e6034c2aa89db136203c41ca93b9046a423436082030d62344211ac5550d5a06544b693731316137c2bc90930f6a42420cac067211613742ec909281e31cbc4d8807313b609b417980670aaa03c48ab916122ba456c9d387250f6a1d249be40f190a221a48c9400581a60344033855500ca01cc11a850307aa15cc8ac9169228e125c428919b0e720e5413693b5211e4a6c17983af032a037c46988d726e649dc1d6890712da055c118932501e2001407981df0d8a414c2638045038650e22b9c3d500ca01cc06880d311b2269c2b948d98aaa019c38d932512da4dcc39c839504da0bcc26f89a7210515ce89e8855229d0f56032807301a208d428180d30aaa0f548ac840f16da06f40e1929b04290f56033855509aa01cc38d932512d625b493b937311b21ce41ca826d276a0bcc24483d501ba037c26f808f000615cc7d68e5f25ee010c9cf940c91b3019c2aa88d9136a06f40e1821504064c9c93a48d98e364c944b5927727c221548b891731fa508d6069855511b245948aa86ad0e720e5413682f313aa45648a384970469236619c89db13ca455c8c6890510aa422c8c9896d0e720e549b988d893cb455439c839504da0bcc4ea9197211e1c8418e49d58e3621ac18e9084934f019c2aa86b123051ede8c187b6931b019c8a7908309be4ff41f24915a73a422a11ad08f2536065426f8235120e235a488d181211524168a289db23212366136908d05e6137a3cbc5c309a50ed6370878681a301940688797076a2364262884d22fd236643391528bab1d4c294c09905610ed603284f710ce) (q (ReplayFast.packedGroup 6 0x3641a082308017018c3a393e7001603621d6c6510d7501a62789200801f01a4007438383c22dea170c5a1098d01a603880ed23b63cf4034919d008e24448fa829504f62382034c28b04e60a1c90a91b3121a47d2007c06923f6003c27c921480730b84128400f80d247ec03a800f0ba2165c2e9400f801e165c8d9400f80d247ec03a90bd007240b4031800f1fde010c90684ed23f212bc37b808d280a0ebc4e3896520d105662b48b6c80d300e40078fef0086483407691db00d248540ac827f2365056685e85d9205a018c03492150e3613844b5927700e6056490084ff23f21fe483489650119056685e8383205901a685e902d0a160e0c9004039801e3fbc02190bd241a03b48ed806f011a05648d98069075a47ec2ec872709c225ac93b827b23ea070483482730072467490a84ad0a0a486c9cd91f8875b03b48ed84f904fe48520acc06f001e3fbc021808d012e483407691db047e0f5490c815923f612e427684f909e61ceca02802d23f248543f7826d09120dcc3de83e1038241a408385a10b26307a0acc06f07aa48640078fef0086025c85e920d01da3cf403585d90e4213844b592770072485428288cf0e5e47e48ce826d0dfe010498583210a42031c99b846b05d1003e007902d00de028c07691db02b247ec27684f909e647e490a92010a921f4c2968c0d0fde09fc1ea91b282b3483485e84d50bb217fc0ac80392429056605185050a1647e490085490a5a302201cc0ed23b60a541458576801f42f490680910af208040078159008a00e4046415980c603b48ed807500e647ec8d985d90e4e0be463784e08073033c07691db0112070489193b9042647d424b91b3091e1214995400f840203b48ed8091217a41a4079819100721bcc03189f713f2003c45483ad26e6055c0ac80d9075e176417982f923f6236c8d946f3a0d203b48ed80cf0146022489193b9042607848d98435091e0be40fb8b7c8af342f49068579011602244b2906901e600e4379496581da476c79e81c123ea0a1c14a827b233a238690a88cf23651bce044818b0122018c05186f320d2448c10181e11406281c5bc800f13d643241d68ba51742181c9ba48cf8e5e1c1c3cfd3b504da095c46a82548de7062c03180ed23b6070489191f50406280c503829504f6229c90a91b311c21cbc9f293b48af3024485e8063241a15e48fd85ff0bb22dc40cb91228b771c4c12b4579814613b427c84f323f248549008549095e00f4296917314462e745b5895d0296228a2abc5a103222dba076c6f323664dfc90c807301da40b446791fb00ce422c2ad896b12da49dc9b9898b0aae3fbc04885bb2402037417992c1242a1eec8b991f90a0615e490645bb8b76142490645bb8de646cc27f91f90b7641a42ab8fef007203b4816937f2432233c8fd908b12d649dc9c1879e8aaf03b481686f323664dfc90c88cf23f6422c4b592770b7641a42ab850b0a1213fc90a920d0ff247e22abc6f3236603b4816937f2432233c8fd908b12da262c2ad92010aae14142819215241a1eec2bcc5792245241638982548af31ab42bc4557919e03b437991b326fe480403989b5205a48648fd855b12ca241485e81bd241a448c3568556920b03b481686f323664dfc90c88cf23f6422c4b783ad0b7641a4079890492cb1bcc8d98073136a233c1d793b50e5e143c0e383fb23e924160c5806712ca055a467c6f323664dfc90c80730b7641a4076902d0e76501413682f309da13dc27c84f323f2483490a92010ff215644ae874710d647d41e790bd09bf137c89146f3920a48342dd906901da40b446792150a0a47e401f85a10a1613e490091fb226225ac93b84c709861bcc37f852d233a3fbc02382d704a925961019122871303cc04880390711244603881bb01190e26258838900c9233e467890581da40b42dd90690a0613dc284850d23f247ec9009215007e44c44b5927725ee45cc2908fef120a061c0e3828323e9241616b82792339173e43392148b7716ec90681c3008a23642e791b291b301cc04645cf8b76483428692150b9e0a0c8fa904f10b2486a2e7c5bb241a070c2e745bb808a16ec85e883180e206d404645bba24616ec90088650f3f142c90a45bb81da40b42dd9215070613e48fd45bb8d5a03b48168203032e05242dd931c8ba74a248d943838292181426a85550bb217fc60940ed80de0e0c8fc80490a0a023490a8503241a03b42dd906881db0e0c8fc8505242a174c7f784ed23f613fc9008503241a03b485e85ff0bb2448c08486ad03c2308c4f58b8a81db01bc1c191f90a0a4854024808d037647d414191b3062e03b21c1c06f11b247d448291b3122202340e081c70376448c834920d217a20c44b5879f12c623741c18fef0ba6485427c91fb0e4e01923cfc8d923ea01bc488808d038241a40e3920d0b4200fc3fc84c7242a1bfc3cf919c906323648fa806f122202340dd90bd038e48340e09069224649dc955883107063fba488c905236601bc009802f008e01148ce90690dfe09e490a850d09f2142c90691fb24021684263895d26123ac42a980e9063e4862482c8d923ea01bc36585ed062e485439d82690dee47ec1d783cf217a269403584af0382071c834920d0bb2271a46cc06f1e7a23648ce80470f3e485414191b30bda0c5c36b826904aa095c1b682d50596) (ReplayFast.packedGroup 6 0x319638389de98971c0c4ef4a23801e3e741e1829723b5280e38980550f3d27de64885691939279e4cd85de8d9f1c4c02a84d28b9f1ebc81683c323b6002c39a86cf242a1f7490085cf0f4e09b24b2c2892339173e4f391f5121a42f42e7800f1f3a016c008808123f61554144919d12ca1c1c2b98257010e41a41bc839b117a22fc079921b2556262c08f85750b36169c29084d323f1279e00782931f391b3e00782971f390f0e0058735001e3e7479e831904da09ac00d80110d9e1f7c90a8299052247d48ce83c9078625bc22482cb119b1d4c15846cf80160c6439a93f700160c6439a826d002209ac0078f9d1e7a1b3c90a8299052247d48ce83c907862332367c9df0015054e99284dd01b61b3c0a949e58dd21b6441449d9894211224eac31706b9274e02883a10ba5269e1cd8256931b0ebca02490b80aa233a483c53712f626a23dbc15b0ba24a2a2e7c00f1f3a00bc01a8033233a41a42b9c7070a370e6412b44198dfe4c2a18dc6ff24ad098e28d8754815b0db41f040698cf221fa005d219001e3e74005802f015a48540348fef009e013402591f9233a41a413b8289051a1bfc8d991db23ea1b2c486902d217a016c3db808701da22f48fd927705c2173a034c0ad242a00bc008800f1f3a01a48ed827d05260a248d991f5233a1cbc486805500a24ed485e91f920d20ebc02e818f01e6021c45e88bb24ee4f9c0ad8263240213c48fd85d90a0e4832131c00f1f3a136c18d91fa80d302b490a802f0022004c0078f9d00d246cc13b8281233a47d402a805123f241a42b991fb04c6480426d819d2245098e03491b30e0e15cc8fd8723001e3e7402f8507241a069426f8087205a22f445d92771216167c90d839b01d2094c179835104c60ebc20c4573920e003c7ce805f0ae6021a483c00f1f3a06942e7c4f5241915ce45e9277063713c490084f50a5a15cc9064069801e3e7436592c1205a0bcc02d8091281e47ec18d808711761d1c034431b801e3e742e7800f1f3a243427a91f5035e4832056c02f0022004c0078f9d050a0a6414b8291236647d48ed919d00aa014402691f920d23fbc05691fb00c20c6c85e83cf04d20bcc18b902d0122503a18dc00f1f3a063c26f902d062e03a2056c6f7001e3e74148919d052e476c14c91f5050a46cc79e890713921cec81690bd27a2016c0c782d50726021c12988bd0e2249dc9d6921a801748640058fef001e3e7418d80ad242a25948ce8277051a46cc8fa890d0b9f173c85e4965801e3e7479e870704ae09542328965217a26948d9828104fa47d48ed82cb1319269603e88ce931b259485e818b1e7a0e1c224849f0796107a4b2c00f1f3a06640c791f5073241a2056c00f1f3a0c6c0c580311e7a0a1414c8297052246cc8fa91db233a1ef400e808100fa01e48fd90bd205a063c048908b20d225ac1cc88c904a204f415981df01591ef64b793d10dae095c12a838705960c3c22483c904d10c6e0078f9d00623cf418d91fb0f7a40b402d8087117a22ec464874712ca48541428299052e0a448d991f523b64674040873b27a225be16a839304a125960078f9d0122016c4b2919d04ee46cc04092c105e601a606e855900d125960078f9d00621c1c12a82b3016213ac8fc852d00d11ef60078f9d0062241c90a87bd23b61b2c8d9827700be0a048ce808723ea1c1c45e825724ee0e6c90d84eb09ea47e42cf920c920f01ec0078f9d050a0a5c8d991db062e238639d826c8637003c7ce8f3d09b6480426f902d063648541428299052e0a448d991f523b6467403c831704d209b41e183c90dae233612b82550726231e16584488637003c7ce8f3d0f7a476c36591b304ee0a048ce91f50e0e095c12a82d505960e1c224831b093e4a9a3dec00f1f3a3cf413e82892366467403c88ce89bf00c407644db8e420184018855327964c92005d219001e3e7479e84db233a0a4413b8289051a00d490a91b323b647d4365890d0e5e40b485e800b05b64f4404091fb0f6e03b602d80ec8017003c7ce84db233a09dc8d9828923b60a4490a828d23ea00d40078f9d0d9640b402d890d217a1cbc90c91230326080c3de82f309be4ed41d7800b278d1ef648690bd001e3e740c986cb0e5e4b04135808123f640b42ad8359082a2db23dbc00f1f3a173e0c9912289bf4864365902d010247ec2ad890d217a0bcc845896d26e6137a26dc00f1f3a1edc8fa84db23660a1413e85ce8f6f003c7ce82930532173e8ed921505ae15da26dd2191e7a173c26d91da8b9f00e416b825526d21b5c36c838727a20c3c00d826b05620f2422444db801e3e7479e8297242a1c1c467890d04ae01640408079217a0e648fd902d20d200cc0c780eda796422a01cc3930071003e00784db0086173c8fa81c701da476c286921504fe23648d944db801e1edc00785031fde136c85e91f9007a14b400780ed23b613dc28691fb242a01ac3e9827f01f21ef48d944db9fde173c8fa800f01da476c038850323f213dc284850d23f6480490a852d22e61f4c4b0898b04fe15d48d985530aaa0f3c90c84db205922a623381f68b9f003c28685ce8fdf011c12a47bd80e6154c2aa921907aa40b2379c9931355174e38882568b2f19242fe459388ca493a2bcc04700e6233a2bbc70704a908c61018091057200ec03181e1015a231c4668747120e))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc6ee4abf9bfe3b8432d81db0c9e077411e92af005a153476b853114512ade0ed81dd156d2ac66fe827304fe37ec2bb8e0c952b4e6c21d844705da2ac40ed81dd152a0aec15e8dfb047a2afc0164ae98aaa4e5255fc2bd03ba076c15d8dfb255e193c32d854d1bfa111c2209265065a37cc55f82f90eca2b6a55fcdfd088e10ec220864f065a37cc17c887f15d12ade12a823d0dba00b254ac43b088e0bb4558939b2766193c32d854d24ca2a52557c1db03ba2adc55c802c952f2a5c297852b1c092a5e70485311dfd2a5622381db088207740ec832d155e2a5c0168abb152a4ee455b4a9783b22afc55c8a972773035c71485311be54ece21d844705da076c0ee84b7141600b29d6d39d0a0a4e9e9d382730512376a9d3cea104fa37629ced39d051609fc750539d9d6a09cc765539b83b60774707939b005a08f475b82b90876111c1768a0aa73710ec22382ed15623b349cd82731d6d4e6e36e82549563076c0ee823f005a1b745588e0f2736095475b539b85722832558cab105762832558c6dd15620af45064ab184aa37ea557c1db03ba2ac4557802ca7330aec6fd5395a4ca37ca103c14f040d4bbe33f846925dd280e39d808114054e461cd8252a71f02ac0f84ffd8ad2198c05581f11ffa4dd29c6c70b0e1217129c5c7510cb94e0e333904ea6fb498c025927ea6f708b41178b5c82f305cc0bc802ca5270e849495377896e12ec2a253758cc645c29b0c7770ede1bc29aac819103a1bc29a8c48b0d3e05ec10b532b8dc61b5c41453278916059c109531d9166267a98ac69f02d2085a164c48b02ee084a162c2c9084a0b12953c621254d4c3e5c1822117354bde335881504924c3c97445e98bd21972974c5890c1616b293fc68724fd4b7e226833d25bd4b9e343846f10f945de3439176a5271c4412c46418d0e4a4a291c6410a4616aa19ac69d11150cc619a843f0661432609790c8a5c70cec96fc2a1058d4b3e3d3929aa59b19ec35f52bd8cf60862955c82d11154a9e09785c6a537124444652958cf648d2949c12d24fd4a1e33c8218a4ff11bc90e527588de498c2a092d2a4d71a5c31286baa4c3121c90c5259927e24ca92bc4150955494e39c826aa497121c25152418eae486a91cc48306b9431e231867910fa44e49158625218d48ae2318f9ca44311847ce521b88c621fa8aec67b08c24874243869922ba129a90cc45d082e129a90ac07904d148363159150a40324dc1bf51fb890e129a8fcc69d25b1404e3868254a01f11fc3ca86950a32035c80945638616403c2b149f388ae407c40a88f713e645e28fac39d1049325e1508c96a3b70d249304101820246ce4018598856b0ad41be519f879e01f4949519d900a39828cdc45d094d24660fe89190585465e480830aa32b11441b383ed048e0df448e82c8a25b1c34129493184ba11f40ea84331262250c494912c925722ac4a083b692032404495519384ba0c128c8d17924b207ca8c3c5810cee086280ac6752029460e217837ea3030d9c1f8837e9243248445a81f2a2ff1c443868880a2fb120c1aa84a892ab24741c24645870224cc49d81fd12aa19142d6517b85420cfc16351798eca19bc124517788de21fa8bac46f03f5247649b891ca2e3146429b516f8b1218242f1516d8e124f7a4f1c8b713c545ae13293548ee31de43b886f0876312041d85169882e12aa8b3c357046545961ab84aaa29719e42368699091a21fc445888d0eea452a843c46d210d27c6329854a929f253c4f85163916e265a8b0c5190a6545760e286bca2af250c47e51558c4a1b028a9c73504d5454634c9018a29f01e4199514b8e624b428a4c6990d75450e13b91a4a2831a5c35e513f932e22dc1c251398d321af2897c8f7132d44b61db82030609448e34a80d704194346173870d04ad431e96e84870d32222c39892a4a18b121c22f84a9217b498c34382df10fd425e22f83512059424e2c785fa877309741dc50918d2e189435e508f8a32158a846c07900593fbe36d8feea11324a44a250878cf242163be887ea1070e744135081a53e158a835c69b245d41a61b3825d126224a41835013a026158a827c11103dd413622182e8a097128c21f82e8a093121c34c888b27261cc49fc503982724872818c9930b5140b624184a88b6b16d432e50238cf64eda810c1510775405634b9014a03f114433480ab203b04640f950198cea1af280ac61d0d79404e94f820ca01f24b44c24ffd92f623ca7fbc71104a53fc647788e69fdf1ba43c34fd3890210449104fcd81561d947f34fc580a209427e0c70704a53ebe33d926a9f5b19ec99c4f9d890210542534f7596da2d8c06b8b5e83eb012c0a281d703ea1972757c07724553aae414882306da4e32730c0ff06ed397646684489b7f012c0634c9d89261a844454c9988a20d9c23d82a10866250c1f883ba94471a64445400f8b4e4f72005ca230016003c7ce83d5236609dc64c919c87ab01e41ea4c998016003c7ce828504fa48548ed8707287d325e0fe8919058d324637193f8991f00cc1704c8ba73a3ac2511ca23242a0f0c8d9800f050a3e72632d26f0bc5288e0078f9d078646cc51182772339288e0058707144650fc8ed4a23801e3e741e1827d2365259602885728b9f1a7c91443c3944648542e7800f1f3a0f0c8ed800b18ca2592637c80106ed) (ReplayFast.packedGroup 6 0x4ff2a0bd2651c3950569578512a82715549328e2881e302442ad80f0a81b019ca0053fd898a09fc14a884d1bb6377c4688df0a6a70a2c6ec44e180c21382959c1db03ae014409f519f87420512772c74b263d34f60eb81d91496293c10f8a5a9a7709e47524d2183b6075c3278659027e50ac09e44c5898a312c4328ede995f17f494544c598963b7c6ff81d91dba32bc6908ed90e3634ec6ee8049008e3b5c752828f04f2142476a8ebf1db6071c262917327723b9c4ae8e65261201ac2ee84e09a7700bc1488299050a01847528ed51d7e01444688e3f1dce34ec0c581bf1cca4f2c1f24d3b80c200bc0ec93b91cca4acc1f24d21995e00bc76e8c4b1dbe37fc69d8ddd0522348475280511c7d34ee27b8edc9a43076c0ee829105320a147528ed51d7e4abc4e48ce51dae39940c784ef1db64c5c8b945ef83b607642f7818099cb018402f805d1db23afc4e48e64995f076c0ee8ce5005a1b7476e8caf18963b7c27d85091bba193c32c8d2105320a446968ed51d4a269c2e64d2d85320a4476a851b1d49348676e8caf18963b7c2848ddd1a5a34ec7728299050a3b5475f88d11a4133966258ce49a773b7c41485091bba34ec4338ed49a770e6c69bc2911d4934b60ed81dd0dda4d4a690c8471dcd32be62581dd03b632bc0168ce59dbe08f4752823f04f23afa657cedb18963b7c6ff865b03ae193c0ec84b71dae151c2968a8115421f3c8b98961131614b473f82210af532ae2a3852d145131563f187448c03076c0ee8600989704ec54ac7050f4719541c1c441111904ee223843b05da2a541c18ee11bfe04ec76b805500923a946ee87a30522140476f47a3809237740298e3f1dba069402a8ea5057e075c32a865905220a3413b84d11dbe3b5475f88d1121a1cbc77385fd1cca4ed42ed8caf18aa34f408c84131a5904ee1c18dff1dc22a5437d853102760afc75280511c7e011c6ee802f261625844b388cb118a312c04380090f4602ba625c0511c7e011c6ee819d1cfd04ee327865b097e15341c18dff1dc214c437d8a95005e10ec22382ed0276011c0288ddd1c7e312c76a81a305323b7c9858967118a32ac27a8ed900c2021a655ce3f097e193c32c8d211db9312e6258c538e224e42625ce3f097e193c32c8ee50b9a4ff209dc64f0cb612fc2a683831bfe3b842988a95005e10ec22382ed1d4a312c6ee80571956314c09d839d1a6e220469d8ee499573774752828d1da9314e29886fb18a6062c0db8e6500ba4c5c9854c538a62076467281d718a6050413b8ebf233e39940a7819b1a72187c76e4c4b83ae32ac0228e3f0f47078473f4383952a10ec22382ed1896383c3d18deb008e4e641c153fb8a5a2eca1c1c0451c9e075c1c18e988463063411847a3989610ec22382ed152a006400b87a327bb0a5c79847a385123adc383865b088e110413e82931d9a3bdc397826d27ca1bc43aa83d50f45382e04880b09897312c21d844705da2a549ee8e0b057a196c32793fb097e14c42a681d919ca075c655843b0882375c10f84a91a694fee21d844705da2a5462593dd1c160af40eb8de100a6374c1c18dd6a7d70a2c2838de8a7bb382c15e81d7009201149ee8e4307063a1a9eec64f0cb601242a682bd27b9382e32d864f1b9e012402380450a9a4e646fd828b1c1a142c54b850d1bea381432786591c1634862e385a11a6d312e6258d2124ca0a5c70687291c1a2a5400b80190876111c176844104fa0a241498dfd1bf64fac136870727f5312e54a8c4b281a0a5c9328e30a81b0a5c07b8f0500aa50261448eb4a7df14c49854c4b8512312a69dc80f1a75312e6258085274e0af454a843b088e0bb432d81db0c9e19640ee92af00a21c1c2a6829327de4e442e6827d1d8638f4768853127fb169c69b53ef84fa3b02625c2931a421ca415e8a95002e006421d844705da11041ea826d18961c1c9f793fb8dd21e8a625cea711a23af49fc87dd0a0e312c75988491d754fe621d844705da196c327854b01a64fc62978bb2a7df0f5400c81db03ba4abc383931f27ca389c77480f78a6203da9f2c4450cb223449f253eb888a19646fd8e0d1c061c1c39788d127d54fb60f08e96939b2734954930aa7d71bc49f2d391100d4f860738332a7bf4f7c02a80491bb14f7e6f080471d514f762988bb29a43111c2208d2127af499419953b9879e4dc294cc1db03b2062c0d1818f1d4e397c1e7817e9a434ee4690929927794f0e0298e3aa77b37649d3829704da1cbc75a52999a424ee49d38289051609b43978de89a434ee46908dfb051609cc70692c11bf93486327865b152a01242a6843b088e0bb49dc93bd273201249e18ea90a62348417d92991d414f0e024828b04e62ecc2988f0525823b0a9deceb9051609cc9de53c181de38d29dececf25823cca9dcc64f0cb607740ed92af0a9a2a54023843b088e0bb49dc8dcf04fa37f4136872f052e38329dcc1dd03b20af49dc85311a424a640778abea5331954220929904d94ee66f0827d1d8609b439793b3852e3c129ccd39b2732383a9cdc2b9057a3ada55fcabf05fa0be47674abf8cb6195432786591c420bec71a4aaf83ba07640774a958876111c176865b03b6193c0ee8a951dc237fc55f8ea5155e152c9cd854c955f3a9415f81db03ba2abc29785311db63b5c9cdc4b7005a08fc75f84ff272b)) (q (ReplayFast.packedGroup 6 0x378c2968de1255e0b9c6ec94110572056a049c13b098a4ff406c809502ae076c0ee80931b9e03e46ec92af1bc21c140f34009807a15d40ca89890012232405841e79bc600f40ee81d91bda1f0c2a9872101e214446e88989130e03bc93b89cf05e60a6c98540f9812610ec223824505ce373c26282b9012a378c07c815b9bda154c5da40f98876111c12282e71b9e131415c813b27fa036404a815703b607743eb9411260a12dc267802d0faa2b2a049c4c501b204ec9fe809502ae1c040ed81dd0126381c030827d051237f46fd92af0c36508470287af0fae03e4085c5531c21024e2628289021600c426280d927fa02540ab865b088e076c21d86550c9e19640ee809305ce4ae40308293274e4a4c0f3823f121a23444b98e5f0c063af446285dd010e2b1c69c9299005a4f0c98240938216131406c813b27fa02540ab870102b607740ed92af1df6372401881d104fa0a4c7628eeb0e5e09b49da890d12ca186c17983af1cd6391c3d7809282b703640ee81db255e042c01884c527fa02540ab806105ba25ac4b6897324ee23244c588c51c1602cc043827d0526062c2d28553069e130c2cd81132566056a1a7cf0b069e38a20adc15b1c7a0f5470a45a58faa15d216ec0d9021613149fe809502ae04ec14982dc869f0f5476142dd80c207740ed92af00620d3c16e85a50d8a3ac499293871d851b162a985550e0a196c22386550882193c32c81dd03b20cbc9e045a592ca01840ee81db255e00c438081d10e5e09b49da890d0c360bcc1d787af0fae0dac0ca855302b639d46e6809286d73c2c7218e69031e136a16ec96500c207740ed92af12ce2314043827d05ba2434468836b1cd20f9478642dd8316076c0ec8e3d031e06947318ec905ba060476985d10e4a13821b5c06112ce231404387010e5e24341b585530c361f5c417815a86d74efc07c434f80c207740ed92af00623ba413e8ec1069e22f44c4808706d625844658e0b1c4e0f5477c85118f86154c2ba436b831607740ed92af1dd2076498584c30d8a166c27092b30ba239040c0818f1ccd0d3e93b88c92616382c3628e27264a0f542a98ef8821700c426280d902764ff404a81570e02196c0ed864f03ba0acc15c810b117a22ec45f92772612262c1a781e7255e151ca0881dd03b64abc55b805106d61f0c2ba85531dd63bec7239391001e3c6a1b5cf0b02b63be400793911e7d079e32d86550c9e196495c8ea700c2079c48688d11cbe0f9475e434f852613120f3cea12262505a085c4c501b24ff404a81570216018402f805d1d8a39ac48682931dd5042e26282b9006203649fe809502ae021c13e829302163b147568eeb121a2594735818f1c8d042e2628349068e0cec14982b901b24ff404a81570276076c0ee84b103ce15d44c39309264a1c8408592af0e0a3ae20f3c4b1098a0d241a3833b052609f415c81db03ba154c2aa810b255e3a8475c93bd06563872085c4c505720acc9fe80d9012a055c09d865b0c9e151ca088f0b0216056e75c8ef912ca3942085c031088e10ec0eb8441031e14440858cb5198a335c3eb84a5065e243473a410b8316076c0ec80a50226042c261895d11462ca4597861f0fae060473a410fa4ee229c08784c282af37a40ed81dd0512505475a4095898a4ff46258de903ba076c25c86d3047e00b4017873b05123ad40288e4d02ae39c44c6809482af2724a15409580ba03cc0c7808711764f9c3db409380ba03cc0c78087117a22ec45f927711924f9c497930b098602c4059815b02ae0d3c36486cd0b4a167408c80950126079c349847906d62292369d4231bb603646f28dcf0da604ec262865b088e076c220864f0cb2077413d93a71bbe4abc4b284f50a8e37846e985c71bce14b42d08705065e37b417d8d62a8471b4c06c84c50cb6076c327865903ba09f414993a71bfa3b1c76092af12ca13d42a38ec30b8e38f4764852d0b42301a417c18f1ce91b4e9fe84c50da637a206cc0d927fa20bca118de8a8530ae45d55423898a195432c84ef04fa0a4ca118ecb1dea1cec4e48cae81b34ff441780d9088e110478993d7285150b60ed81d700a20e640e2813ca8570a4c77a5429a7fa20bc06c8f33098a38340ee81d901e203bc7185421806200dc702482f81b220bc27e865b25064994a1053e5a7ca50945d8833f1801509619e834517794f965d593e517a15086262844708820ccc09d87e328424b0455f5421979e507644d8bd0a7cb0d2c5e2529385120a4c753482f8a0e195409d87e30c9e1af42c2461b8e5e1d1206cc13b0fb2186c06c459f806a00c46fd40d9827603649fe84c50b3e37a23fbc0512525167e3a5827d05120a4c7658eb51dea08fc39a870d156e4f9400c86f081b34ff4262844703b610ec0ee82e7255e5074a108e0d1e0a00c406c8f2b04fa0a4ca118ecb1dea3cdc39a83d5276a243c71883af1ce2016c0cd85db010e22f445d927727ce167c3fb8f3513a6393206cc1dd03b64abc78280d90e6a1b4e13e8eca81b313bc7898061095e00c4a118f3704fa0a4c7658ef507aa09b49da890f1c620bcc1d78e7101220f944b5896d12e64dcc46280d9010e052c41786d3114d508e13e82931d96234477a54218e5204ec3ec843b088e0b9c3868744a83b4ff409d843b088e0b9c6f487290e1a1f643a2541981562eaa9fec4c5052e) (q (ReplayFast.packedGroup 6 0x375c1018b7927d607846ec8dd3285a128c6ef84971735133e04982fb00fa37540ec8de50aaa2e7c1018dd6898b07646eb820317290d3638d940085f708c46f384d5019e377404984470882376c196808305f2373c0eb81d91bae2df45ca81e1043a374c0dc8b628463033c6e78ddd0126004422381d70882375c118807d1bb60cb417c8b7d274e09fc13d81e11bd2377c2b98dd28463181426a86550cb207646ea85fb040617645d141e783ae07645008a09043e28820abc1d703b22ec45c9821f16f502569878bfe8127312c26281570126079c0228047012a13141458dfb1c7639ec21d84470126011c17381e1098a10ec0eb844116f60d1c2548b8283cf02546258093098a076c0ee802d052a0a2c13f808d0dba079c0ec8a0903ae280436e821f1442180421d844124aa0ec412b93b52739079e3008e7b1cfa3a0412b84132769025604981e7023a02520f3cc4b098a055e11e823f273902566258e0d012a024c262813b088e076c21d81d703ba055c3ec92651c623a5c0f382fb05ce3ad411882b91c9a29cc022802c85f7111c0ed81d708820774386804704ae18040168a8f06860d3453a8a7d065a3f4c9da4231a73a3ad439a828704623bd44878e7083cf1f640ed843b088207740f08e4d008a00b4521808d069a07042518a2082af312c04984c50276055c9328c4b1e6613142238441066638c417e8c4b1e66383404984c5088e10ec55788e104da38c478986010ab6011c1738eb50572348a0abcf331e0a111c0ed84410c9e19640ee8ecb065e0bec9ce827b0e1a011c12b8ef5005a12b41cc8f350b9a39342d38ae081ab078472640958276055c06a80950e0a3c8204ac093012a035426281e7052a3bbc46884ad1e4e3ca21a7c59b02264acc72441e781aa144426240d581aa167c04a81570e6a09b417984cf0f26024c11f811d04b6079c77d834f0e36019c2d2c0910aaa50020f3c1dd03b6025411f81e7005a133c32d864f0126047465541e781aa13142cf87d302760254049823f023a055c38283d5099e011c0f3852d22e625844c58575051638742aa8eac81ab13142cf813b012a024c11f811d02ae1c141ea84cf03b6077425c802d008e01140f3917312c2232c1458e1d1c76035473d41e7808e079a2cfc13b012a196c3278093047e04742a381570e0a0f5426284cf088e076c21d81dd1e0a14b42cf84b9005a011c1738eb505722eca2cfce311e26155460244cf82ae04ec26787051c19133e262809502ae0f546f98093047e076c0ee84cf008e00b425c8e070aaa28ba267c28b1bf5055e2d28093012a08fc26281db03ba055c79084cf097200b402385118516034a267c1571e4a382426281dd03b23c4407880e71c59055e0498095088e11040ee81d902ae011c300859e82af131404980950b4a055c32d864f047e04742a3844708760b9c28893fb03cf3c141458ea882af0acc06c84cf047e195432c81e702ae1cec28882b91d6a0a5475389c911a24a2c11bc4f70bf9079e08e81e7046e14466fd828b1c1908de15c852d1d6a3ae411b85108b4b0254223844103ba0764397859fa7c209b2267ce090572034a0f3c1e71c0900262a9852d00110a6e08a92f682b739ec1438e8082af196c32a864f0cb2381c15c92b8823b076c0ee84b7009200b204ac4c5012a055c049865b0caa193c32c939d09f23b1413992b8812b0254262844708824994196811d1bfa37cc2aa931a823b11042239265065a196c0ad843b02ae0b9c04a8093098a193c26785470536047415c93fa823b3a8408e8e1d0e4e155404882f92801133e2208447065a076c0ee8049005a283c21d8a0b067a08cc50e429b9d5238a476182b90aaa0be4691415ba4ca056a0f3c2b91d51056e21d844702ae0b9c09d865b0c9e12dc2a38095098a1104196815b03ce2afca08939c82af025404984c50276196c22381db0882193c0ee823d255e011c2a38601005a055c932832d02b6079c55f93db0f5e1f5c14d8e211d860dae2aa82dd80ce065214dc2f904fe38c20f3cadb15ba14b42aa8e2882b737f46f9855505f22b720abc4b9012610ec0eb844103b2381c77d852d15022a8474681e1043a087c7238a5d161e070425140f9847a011c01640d9808e2ada04ad2651d8e382404984c5088e076c21d844103ba0cb471682f91422283c016804705ce50a40694093898a111c22081dd03b2036404a80931e2203e47928157065e3b1c07782fb1c5a156c5e44157898a03649fe809502ae1cbc07c844708824f5c13640f9827613149fe80d9012a1c140ab409381f20a6c049809503ce056c16e852d15d2381a16ed4131df5042e0858e068537076c0ee859f255e50820f3c0f9012a079c70384c501b2024c290813b27fa055c380843b0c9e0a6c38b87210e4e1c947088dfd1c261d2c3eb823f0f0e28bc968429b80c24c9413e8289052625cc6fe8dfb1c0623144b2890d010e37d40c78df683cf03e40498521098a4ff406c809502ae04ec296815b1df6079ca08827d05120a4c761829b1d51079e26293fd01b202540ab80930a5a056c0f380f91df604ec223843b05ce305c3eb827d05263b0c14dcee912ca24341b541e78faa13120adc4c501b2024c9fe809502ae04ec22381db0876077495782e70a4250443d140f98126148426293fd01b202540ab813b088e076c21d81dd1b9e) (ReplayFast.packedGroup 6 0x3cc23a3c07902761c5e18b87168ae7036c71980a30ae63b343658079012515ce75b814b04ee37aa2a5c2771d99052e06d8a751c6503e60ed81dd01f1036e2b3865b0c9e028c2a581db03ba036c6f585731d9a052c2aa8f17097201d42768f0909f214b47988747144a00b23a3c047152d052e06d8deb0ace196c32780a30a96195432c814b00ea01c478b8e730d923c2428185fb25e63cb2364c52d1809052e06d8deb0ace196c32780a30a96076c0eb81dd0d923c242968b2302951b26051844703b610ec0eb81dd023a4abc5418b2305de02ac55d457381b637ac2b3865b0c9e028c2a581db03ae077411f8073023a04ec784937f0a5a3ce42ac814b964e33440168e99008a078472740db8ace196c32780a30a96111c21d81d70d92036c04982ed010215cc78b40db8d9200c402d80910ace196c32780a30a96036c77b814b1e72156446992771192054c14c8f310e8e3c24257852d16424c2c05780b10dfa043c1598f3b0fee393a3a3c1db03ba4abc275850100fa3c5c7968e73033603b20a9c28d1d6d052e06d8ef70d9200c4048831900b6276c497807d1e2e39cc25885550332021c45e88bb26121d1c0a940db8d9200c40488aa102963adc06d8319155e24bc2588f1681b71b2401880911e720a4479883c31e2e12c406d43c3921a1cbc32a86590102234494584f50bf9052e05180910d922a8493b80310ace196c327854b0caa19645478aaf1e72036c4e488d701021cec78488d1251645cc2fe84f51e61036e2ac805b019e3c5c076940f21160bcc4b693e926e60f0c06d814b1ce601f41e782688297195432c81490bba052c3018b39114d2abe02d80cf0caa19640ec87350632243c49793e91ce6180c78b83c30aaa0f942ee89731a1e2ce446288af0296021a550c05b019e25ac4698f390e6a0c64487892f27d239cc78b83e50785234e4b588d300b6156406e82f3125e422c78b4a8f896212bc78b8f0911af193c32c80550e261b3c27489a704ae0e642e446c99d9a033c2238441099e09f413b8ee11d6e1c1c36488d7287e0cdc5e448d786061442364c5590a2350fc79c44c583ae07642628cc7194a088c61b44c5898a340c10e8c78898b08a410f8c4482af076474c8f171ce6080c2aa8d108217024c00882150876111c176810b0cb6193c2a5844102ae13140398075065a235c55886c9151e14447194a8f8aaa3c5c762852f05f22f1a46bc1d71bfe2a3c71244c58126004421d844705da1ebc0ec8231098a37fc7128ee100622a842978bc717662e7415f80d71d4a235c4828ed69543389422381d708820cb40408a8f9db215ce2aa87dc898b08c404980110876111c1768573098a15dc9cc4157842a10ec22382ed1e46382476d82bd02ae3a42085c215088e10ec085809305da01bc03c8a8e8217042c32786550d7e0254748410b83ba0764085807b01cd2a5e13c8eb6899f3b341428f308217133c18b8353063e196c32782150a964994008805900de01dc0858ded1b9e378c6f5852f0aa63012547c093002201ec5478ab11bfd2a3e118809300222a3c54b939b0aee15ca54bcee1057e3a942bb89050a252a3e118809300222a3c75f82771d4a15dc2cf4a8f846213142b948d78df615d42b8d35b2615042e3d788d702163c8c7928ec71e2239b439181931c1200c404388bd117649dc98480651e3e0a1479085010aee2a5c77f841901a5042e3d785711bfa042c70386b1231515c62b88ecf1d8a398c0c984da8ae300c43d78a8f1e7215c473a4a8f80621ebc0eb8a8f1e2e39ac2b8c52f0326021c2b888be951f154c26d918b045608bc66348d79d3237e474d8e7d1d223a34391852f0aa6235a38bc1dd03b201e4077409583ae076438b81d703b20252540cba5043a2e3253ac06f24c9085610a87a294e7075c3ee85591ca21ac49964a5d83ae38646fc8e9b0ab21f724c6c7b7131315642aa8f18930f38646fc8e8d1d3639f404885530e42019ca0142dd9c323a3474d8e870aa60b72497c08111c122962ac8e109147195432c80810e76272494584e911a217f2417ceb905223cca3eecb87176a02ac60247d39c620a4470e47b78cb6195432786591c5a38d42a98e2a8d932f241a08bf88d8b38c413f8e20842b1b143db87d70fb21f6c04986550c9e076435f86c90462167c03e80810fa608547128e651db63b643eac2030aaa2e7a10ac297051238c47388f211e263ad41018555285a08523e9ce7f052e3a5a3dbc7db01261f5c3ec86550c9e1ae436482310b3e020428b46c983b2075c223844100e60cb436486d30e2f1c5c5bc822717191c5e116821f17491b4e73f8e9704fe39f2364c1d903ae2e6c5c18bc517fe2fe411080d71c311b163ed87d7012601e403782310b3f167c75f82971d95167e13e82851dbd15ce049801104fa0a2414b8eb51d963834798890500f24ecc07b8e30898b08c404980110cb6111c32a84410c9e1964144859f0aee37ec75b807901024fe470e92b90fba3ae419982fd0ab6348a118c093002237741188dd100f2131421d84470ae60bb42cfc577274d15ce54a84c48a230af49f844c5812608c426244cf83b203aa262cdd11bba37a403c827f1bb508c604982311bc601fc6ea8ddd0102376c17c8441019e111c19684c485f7149c4a8423181260bec03e8dd50462379c6e78ddd0876075c22081d9099e)))) (q (q (ReplayFast.packedGroup 6 0x63471f459d9eea2e540a78bcc8ae71b1471245278e621eb21a7c2e5012601bc03a8441088e01cc1968399095a075c32786590b9a13842938705157e2df45e58b63179226341a7452789c2024c0378441088e01cc19681d90d8a3dd4288c6d325fe063413f8e3c89c3196c3278547012601bc03a8edb1c4a37fc76b8ed90aaa1b221c4c4ff029219543278659011a142428584f300b201bc03985fb1a42171c0a984cf0e1a055c12a82e507123c147268f1302963caa1c4c23b0e3a09fc7128dff1dba3b641c48e3e899f196432785c70caa05242fd81d107860f940a58eb304f23caa1f2cf1304f23ab21e1cea904f23c120e8ce4d04f238ea0abc2d92025054e32c864f0b8e19540a485fb1d923b147618e3d029717642d08191192504ee0dd93b9122102ce0598f2302a637ac2798f170a163cc438d85091e5a076c0ec813b12ba4c2403288531ce63cf443580711dee0f4c0dd817e827702cc79181531bd6142c79885091e5a052c784813b1d6e1bfc02081db03ae131c170859b1c9e011409f81c102ad054e09d8eb701663c8c0a98f2d0a0e1fda0a9c1531e2e01840a58f0902763adc02081d11ce6066c043808502a6052c30285151e2e3c2409d8eb70dfe010421d864f117a22ec93b9309279e131c9ec8f3b0b363cf4381857283a302140a9814b0c0a145409d8eb704ee0a34766890d1ded054e1e1813b82963c240598f2302a60044017804d008e014409d8deb1c9e074478b84ef09e23cb479881a50ff2259c4628285010e3b3402d88e1062e38ca0e8c15300a2393c0238deb005e052c78480b31e4610ec32780610a223cb42838f310dee16f400784c71e76166c38884cf11764c240e883e50b4507466e581d102a60144727814b1e1202cc79185111e5a141c79886f7005e16f4263859d261619a40268e0f0a4e011c6f5871b099e22ec98484e100c24c94348894d1336174400881db03b239cc2f18181037e215477b44cf81663c8c2888f2d0a0e3cc40a980471bd601840288e4f005e076404384cf0532062c0c78ef7277239ca2dec0b31e46144479685071e621c6c0a980471bd601840288e4f005e00440ed81d912ba259c98488c509c21744043818b031e0604739451182a6011c6f5806100a2393c01781a5010e02cc79181530022013409d804709aa052c30285150fd21c1c6f588bb26124f649f98f3c82a714444e981531e6202cc79185071e5a14440a586590c9e171c383843b04ae0e6c77b88570b473cf42b9c7fd10fe208a288c0b31e46054c798850b1bd613c478b806102963c2401b85071e5a3cec9e78967118a144472781a5010d14460598f230a0e3cb479d896510c63bda0a9c0b31e46054c6f585091e5a14440598f2302a637ac2848f2d095a055a0a9c73d02a63c5c25c854b099d054e0a58f09006e021439e84d50a2a133c14b82991dc23bdca168e4f02a63ce429f8f3b001e2574984908b0e2e38ca29fc711134d054e0a58f0913b61cd418c807d04d64fa473983af001603cc0c79380829702cc791814b01663c8c2738f1709fe37ac03084fd1e621c6c27d8f2d03b61954327865903ba054c75b92af00aa1c4c29f8e4f099e0a6403c807d1dee38cc73985fb134e17641c48f3b0b92168c5a1453f82a63adc02a80b31e4613ec79684fd1e62076c0eb885f1e76170c8cf451190be3cea0abc86b1ded054e0598f2309fe37ac27e87f68297383c027853f2669036e2de8828816702cc0ab80db1d6e1414798814b023a01cc13c8ecc82971444719814b1e2e1554515414b82ae13b4059c0b30ae637aa059c0b30a2238cc6f5805b01b63adc01a81571e2e15540a58ef702a64c9413b829112e63b3479888c50e5e243c28080871ce6066c79641538e421c9c3928f391d9a3cf418c93e88297054c6f540b381b602cc7078567088e10ec0a5454b83b6077411f80810059055e2b3864f0cb615140598e0f03ae07740ab80430189055e06d8eb71bd60a44798815302ae3bda0a9c0db02a5055e74c85111c66152c32a856701b63adc32786bf0d62055c13b890d1d9915ce06d83c387863ada2a5c5670c9e196c2a280db1d6e02cc7079335008637ac1e1c27705220a347668f3107863bda288c0db1d6e49940378deb00f2152a0a5c2e90cb6075c32781dd0192030c027854481b702cc70785670cb6076c32781dd009a052c2888f1701b63b340598e0f088e11042b98e330aaa1d1c770832d26351d1e02681d703ba1d1a2b9c0b31c1e01340eb81dd0ae63b843a3c2d7018515ce0378deb01b609f4766451180ea37ac06d8ecd0166383c2b3857305ae09f477040db8166383c02685670a2201e4039808100fa38cc6f58f170aaa15cc16b8ee10e8e1c1c12b80db114e0a4c77b48a79ce63c5c32a864f0cb225941cd85011c9e3cec2e48f2d0bf617642d18dbc81b702cc70785670cb6013432780da8e8f4f746f54573809a196c0eb864f03ba032c48285448a2302cc70781dd009a159c327865b03b6052e95780db8a8a4cd2059c0a301b638cc05987471d9902ce0a58deb00be096c2b980db1c660a04267827d1dee1c1c77089651c9e02cc03d80771e2e39cc0c784db0a2102ce2b989651c9e1c1c0a58deb0062076c0ee92af1e1214b474c81e1033a021c45e92771192003c0598f3b05664e422b9c14b1bd63adc2b987f78522) (q (ReplayFast.packedGroup 6 0x24c06c815a81e701b4740827b04ea03ca0a9ce6304f609d473282dd1cbd052e75a82751d9504ee09d828f05063a8209dcea704f23b0207cc06d1d023a5c147829501e739ec16e8e7e80db01b40a580f301f208fc46881c703b607740458601005a4ed420a81e725f1042e2a0933481f3111c22081d90e021cbc9da826d082a1d1438289b10fc6042c8ea833281e703cc27c814b01e612e403681c7027613cc07c815303b6195432781dd0d76022c0168a390d5a13820a9c7211d6503ce0a59265029601b40798701011618049d486010e02075c0ee86c5012503ce0a5806d0376071c0e0818b0276022c0a984ff01e6055c06c809281e7196c32a864f0cb2074472f8e1d1d6a4ae471d8eb31d4203cc10185d90e3a27120e8c6590c9e171c32a85fb0e8e1c840e88ecb1cc63b1471e871b01e6080c2ec89c483a307641f281d104f20f0c73885a10406176468b41538caa19642fd81db03ba143c95780030e4a398c13c8e7082970224036413b8da616f416e8e7a80db111c220864f0cb2052c036813b00de01cc03a8071065a398c7328e171cd609fc13982f91ce2397c3828965095a39d42828e371cee17342ad8e690b4e35a209dc06d136a024a06cc2e501b101b60a581db03b20b741a7813b1cbe01c40c0817f07a60f3c4da8ebd1d4237ec11b81531d6a099c069806d0bde214c759406d8ba2196c32a864f0cb24ae42fc806d0a064e1475442678caa196427985090bf108de3f2884d1d6904ee1a7814b0cb610ec32a864f03ba07642d289b50b3a1f9c3ed87e5042a1afc133835722fa08dc09d808d0d9203942b98049008a1d1c2a38a73114a17222d2c14b088e075c22081d900de01cc03a80711c2e398c73582791ce21c1473a83370606156c6768c5f043a32da2cec34f05ba052c32a865902a6099c2ce823707a60f3c2d285f90a12188c2b992650d921d1c2e485550fed17260eb81d9170e08745cf45a582960d3c0a982670b3a08dc1e783d3136a0b742f787210b4a09e470687210cb6075c32a864f03b213cc27685470d7615cc1e1852d0d5a3354685821d190d169676588531da508de32a86591ce209e473188d1046e180a2cec1db0caa19640ec817f1ce209e473188d1280a180a133c9b503b607640c08e711bee09e4731937f11a239d473c871f251239ac133826905e60c5c1c48e1684cf4dfc73a8e6b04ce17b41368e1705e60e26048855b2819099e7358e7503ae07740ec860104ce01140728e371c2e07842ad8b8682a7076c0ec870127e6054c0c089b51bee196c32a864f0a16141428685471cda39a473786bb0a5a1abc605434f85ba052c0ed81d91cb201c40c0817f07a60f3c73d81530b790b76023815682a7195432c84f90a1a17e20a5c14b0e961e8a0a5c34f0022010c04980450092196c21d864f03ba07640a982dd0296151c1c487db042a45f42abce9101ca29721c4c65b0092193c021804505ba052c2a3838882971424279814a85bb1954327936505b9133e3f287010f150b76008804503b21b240c682dd09ee142472392651c921f5470a4153869e00440228047009219543278153099e425c9b2826d0aae1b240c682dd1c7a14340e845579cf6155c28685bc899f00440218093008a011c024821506c20bcc2678df90aae13dc28685091d1a3a5c9328e9100d61c6c2d28e188aaf38e4743864f0cb2171c2ab8e94899f085432d843b088a025494184ce89c74c0c5ae42dd832e06347254153869e011402180470092004416e821502a50b7632a864f03ba076484b936501ca0b7427984f909ee238427180030b7a1c840cb86c885bb07640ee80e50126193c32a93650b3a1434284872526fe23442e487b71d2237e43e782dc8f6f1b240c6884d1cad1b260ec81d7265d16760a581d90c9e19549b28659029217ec0ee80e50b3a065ca0d8b728b3b07647178e4b031a3dd20a9c6d7069e00440218093008a012432d836102a61e1c98292830a1213cc04a814b8caa19640a485fb0c9e171c7468e951d0e052c71c4153869e01140238049029210ec32a84410c9e1114210841f0756207c13383e726ca1cdc39588410c62054a267c59d0e1247a20a9c4cf02a5167621d84450f0e47a400b801926aa10821a7c34f011913862b980d2871310ec327878d0f161c2443e434f8caa13844d9838900ea01cc1a78149088e110432c81d90e4a1f9438285050a1a0cdc69085fb06ba054c16f86c91c5a167479246c980ea01cc4c3865b0c9e151c223844100e60cdc03a81d9114e1f543db8e290d9237ca453c1d91c563c642cec3030b391c9639281d90ae616f43a387d50fef0f9476247479c6209e471047258caa196c327865903b2034c95c8e1d0faa39ea390cf2b04f23b222dece7d04f23a5a2b9cec704f23c82270c34f071215cc046806f00e601d428884e10a1a052432a86590bf634840a9827300051386382870100ea01cc03781d703ba13842de872b0d8b1d1499a877f0185172632a81490cb2180c0ec8f211e2638c474b8f370aaa08d22b9c34f0b92047411f85728b9301cc2b945bd8caa052432c86030882111c1968edb1c4a3b6475f8ee31dce262418185a38bba35aa288d39d0a2115ce28293ad0a233b7c69d8ebe869f0e24223844103b21c3412b815704aa0e64172809300de01cc196834f0a0a15cc7ba86d30a22) (ReplayFast.packedGroup 6 0x1b406a82450e1a055c16c8051009a00bc129837902164f7c6ef8dd31b9e37a46f381a70ff216844b188dd024207846eb410b82160a644328ef282173cac4348ef481ab01b432d864f01aa042c09d870d02ae0b6402680550a8e08d408e87170359047608e8de91bb60a0c6ef41ad81aa04ec0ab8055009a00bc008805105b20914085806d13b606b416f834f069a3bbc14c8f20869f3be414c8f32869b0d3c2ac834c869f38c414c8e26869b196c327854703ae016c1a68ef51c1a3c1472680910a5a12bc0d18b2119a2021c08788bc869b196c327854703ae0a643ee8e0285bf00bc6f293df1ba2373c6f6852d0ab237a43dd88de835b1c340d6413b821601b409d82df1bbe03cc07c8de885bf01b4085813b05be03e40ad42df80da042c09d80f901b106b63f2861a827704ec6ec8ddb04ea377a085c0d500da195422081ad02161c043f28215a7e61c1444741ad80da196c0ed843b0caa193c0ee81d90e1a055c16c8051009a4e44008805504a6151c35f887d0f1a1f6c10a83550822105c0bf855725fa1b22085c14b0e2e042c0cfc9db11a206b2085c14b010201f40ec810b1bca378c6eb8dd10faa3752085c1d90fa6067c16f810b0faa079a16fc0d305223c82133c701046b1f9436884ce835b1954220888e829706b40a58de884071cd418c93da83cf39c41488e5e833f3c4c1488eac82a701b46ea8de30caa19640ec93e91be2180c11a855b1bda1cd49ed40d580da03546eb80d502a61c3416c819f0a0e4e4474b88591d39067e2838e8105323a5a08ec11d033d054e06a8507021504ee09d828d05023a8209dcec104ee3a9a085ce7b05223a5a06ac7e700da10ec0ec850709f613bc0a981e70276004403c807d0216055c06c815b01aa0a4470e82df1cbe0c648a9819304060d847ce8b5e81ab075c0ec8e311ce238340c9820316be2de40e280d48277079c0a984ef09f6141c11b89db02760b7c14880351e2638c41338f3285bf196c32a864f0cb24ae47548e1d1d7200dc133c0ed0ab617220adcef505223a9a06cc29901b104ee27d87e70876110416c815b0275079e0a984fb0a0e1f9c0d6815705b20d8c0f3801102b506b60d68ecb04ee3ad20d6c28505223a820cfcef5050a3b020adc2d906c61c341298157009a014432d81db0876193c0ec93910822105c0bf887d25f61e3494186c882a713ec28387e700da076c0eb864f0cb207646f48de102a6376c14182791bbe3764386815705b250b49c8804d0022094c1b18dd30b9a37bc6e78411082e07842d3817f25fa30e20a9c50700da37a42778de30fce07640a980f31bb2377c0ad807900fa37446ea82030e7e2e9a0adc4fb1bc201042778de303b6076411b89db11a237446f68df12116156c4b59277083214842c2862f0c46060411a8dd482a71f9c036815705b20134008835d13aa373c4ed82f31ba202446f680670ab60d320a5cddb04f2376209dc4a706c5047614c82811d9503ce14782991bb103666f4828d1d6901c60b781ca80db01c406c82dd01e601b40ed86550c9e077408e813b0296142c28686bb02b609d475980d30d5a06b40a9415b8c9e195435d8ec91d8e1ab40d681db03ba054e51c86c90112022c51e802c823b01c407986550c9e047425c84f709e6152c35d804501161b240d6819f1c95047606c937f00e608fc03882dd01e6054c0ad82370caa193c04a811d0a161aea11bc1dd03b20c5c072411d83b6077411b828f1c623c4c799811d1e5508de32d865503b6193c32c81dd1d664ae470e8eb9023b06b42ad8a2f023a2db20adc441087601b42534153a6fe01cc11f85090e2e054c284850d03b6076431786230302000c1478e311e423c4c3ea8e7082a7076c0ee8153005a011404586c90b92067c4c68e4882a7075c0ec8a091402088451e411d811600b2038c0d901e601b4038823f00e64dfc08e8ef902a6079c0ad8eeb046e143c7778553098a18bc04a423782a6079c0ad8eeb26fe3be477a87190fce0d841b182f3062e0b7c71383891c05056e32a864f09ee13cc0ad41e7888210ec2534153a6fe195432786cb1c4e142c27c850d1dde262435d8ef30d5a3052038c06d03ba076403892271c4d01c603680d905ba04ec77a8ec101e6111c0ed81d70882077406781e700e2054c16f8e03046e0cdc77c830314222df450781e1005a011472042378caa193c285850d046e1aec489809482a71f94223844102a60d7211bc7e50aa1079e079806d1cce080c222844107ba033c06c806d05ba04ec77a8ec1088e11040ec8b9904ba2e540a9c705066d0366079806d088e11040ec823701b201bc039832d02a6399c76a8e271d82080c17c8b9482a703640368445088208dc03983dd00de03cc21d84a302a6079c0ec820317360fcc5cc41e79c4209ec71241d18e1a0b9412a40d98126010c06c80f3088201b421d84a303b607740f3802d047e144428681d083cf03cc220806d0876128c0f3423781e61104036843b0946076c0ee80710126010c06c82670a2208fc1ca811d005a12e411b81bd0216143a11bc4b900e2076c32a865903b2060469e85f90c4608dc11282231631099e038809300860234079844100da10ec25181bd03a108de0eb81d9153a29bc1168aa883a31954327850b02b71aec04a40f98e5e26c2079c0f901e639f439789b101e639f4039806d1cfe))) (q (ReplayFast.packedGroup 6 0x1cac42186db0e89271649f88ec937b1f7c06649b187fa31fa0d6c24d0359269e8a99253111126364c888e681a301cc068498980e64ed21e0d1570781261e00d80c48fef12443fb49738c1648f24b8c14d0775236e92988db04d201f42ff48478d42124c423476d907e223a3b5c2a708d21df41a9888107360ba2363c76d0d8e1daa0b4c16903951fde3d587a90fed259e44a896692db49149684967913a371a487c77b25a5241632585fa91c306fc10b48df855a112246bc64b0cae1532469c2430ff11ede1a982a709221e9c0ad87b70e72496a3eec53123b90596155844882bb05940ae40c181821f72406c493019e501a1b7c1db06de48da071c0e3101923462f88630918f4b7c462c91f11e522fe067814a914f48a404b8720914b01f413648a38d4248ba43ac09d0e4104a609481350059215620683f718e5214e26585488a3b14743904847937a01e4a0348418dae4fda417c44308720e92406c0e10059201e10b924703090dc61b888068ff30dbc01647f788ca48dc92883710de11f964a9847f232d1f7634281fe8bdf20f42f747d5825200b23dbc32f0f6e0cca3e9d21d1b7e4ce23e7c04d0aed1ede03c93b48f2f1e9c066479184ba3ffa3a3c37108911c9636d86d710851c8610b922900ee03a238fc08d0a251c76912849c8e3711941c388c6809f013c269471780460612382c8030de11b4e2a085848da322446d846c580e609a235dc2a708ca00bc91d82e6885f10bc18346ad8996151232dc09d0561172e265862d0b9519661c384488c6f1a84249888e8c071eac3784601870e0bba2f7c8390de117b63d482628b93122c22444cf88ce133a2e3c1550d2608222dec4cd0e29169640689708b471d947dd459f88ce48721dfc3bd077d04de340813683cf120c0f345238c6e148a2cec4571ff915ce033940e8aaf004c3c841e58d16079214dc455053515462c792a68a9715a49ba453d84564e0a103c693040d144623690bc8637114c827403b80760c6a170c03f05c113fe081943089df115c1a741a788b6069a04ac6a301291066020841889c3118c8fd400f807e003a26fc45922f1133e3409038898b19e489c4039809a00e2251c48513e911168fb884710aa214c8f543f383ae21d21c8c46103f503fe1c880fe82171c3c085406988c601a21f2c055202d0f0e24392d913a2222a1dfc6a1019a3274917873110850ef624293148713460c160434f8ce24e3a1a6c67127764e3a18ec69b05bf18ac35e4245a6724df4063413781b21c3412b813703fd08de335811308b607ba11ac69926d508c633b85810d71085696b820884071a4c0a7820883cf0d5492684a483cb181c91e41d1865e0ccc04b908c835b119482683a4834f19cc0f8419f8f0a4b4a0adc4910f4e22220a9c6951116221c23987932102082a0a5c493042504ee1df8429077903fe07f8c6e82431c3417182548217014c3cb40f3843a08945c640dd80f2475206ac22d044e30ba036c221186500c60188b6502262dfa018c119022a2d72017c0b3005e2a54036859f01ba03640498081152a01b406e870d01b2024c0088255056603cc12b839b0732167c03c807d00b2111c32a84410cb2042c14b8f131c9a38347388e310066063c090803101aa0ccc79986031e6e0bf42d1412181223c4c386843b0c9e156c2aa8f3302423c82085ca9500da167c06e80d9012601e4386801104aa0acc079825707360e6403e80590876193c76c8e25021638fc6ff8e650122156c2aa8033031e3b8c76d8121810e1d2c3ec88bd119221f40f280b081bb037469b8ede81bb0a5ca04406d952a01b41188ddd1bd203649a940318e962a5422286590b3e1cd4079890f02160a5c1448f131c6239c475a80610e1a03640498e0d004200440188091263e095c1cc839b1c9a201c0c793e905e603749b988bf010d042e54a80f31cca3b6476f8ce505221c6c75293250e1a03644b980931bfe23140088031010e34b40c78e3e81e703cc14c82971da903cea158ede81b301340e840d5888e11049f4914f11a101969d38ebf272a3a92017c0b3005e1f94380865508820852017c0b301aa01b406c80650e1a055c16c8051009a4e44017805504a60de4079810b1bd2379c42f8dee8217042c09d8e4d1c1a3cd478281a50b421bf4647896311ba4fb4090413b850a37f471e8ed11d864f3c0d285a112c6237409081e11cf9042e79582851d9103ce059806501b2055c008819e80cb036406a806d029601946f480f30216379a079c0d900da052c0328de90e2e374406a8de701e637540408de30e36145c3f38dd7063a0bcc0a9410b91a2214c6f8406581aa0364036814b01e6079c0328f2b0216020478980790fa63ad401a819b01da20bc08ec7db0405042e06a80d900da052c07981e700ca3ad401a8f2b0336017432a865911a23cdc2fe93c726124f649448f1281e7076c32a865903b201f41ca83cf139217e40c4406581aa0a44759806d02960364079810b1c7606940328011009e276c6fd882f023a228c756411d89be08dc70e406580ba03541488eb300da052c06c80f3021638ec0d28033096e196c32a864f0cb2152c95c871b27960192085c70b096e3acc029854b0216134c29e85168217170c42f8eba81e7052c32a86590a2a020439d89c911a232ba06cc06d021603cc06c815a81e7377c0798de88217) (q (ReplayFast.packedGroup 6 0x1b2027c70b009d37d624688391be9324e30c8c929d7b04cc104488f8bde223a649c60d0c26324a32cc3930cb13ae61b68fa296533ae475f8ebd04f20a445944ebf9d720a641418b289d7b3dcc142912a9d733ae475e8275051a2ca275ed1a904ee3e4275cd159226a0a047bc4eb79d6e3ae413c82911f053ae67bb828522653ade8c68f9904ee46b275ad37b170608ac5b44eb38e1e208a756cead2342469414c8f7e9d5b3ab47c682831f153ab61428281236d369e30686131b4d2a8603b807915413aa6987822d044e2de274bcbc7067a2eca73ece971cf93a9e91192e48ff349443fc844885fb0bf417c90e09d4b184c60d4e7d9cfa2f12750c6e30dae208a74ecfdd057e451274dc6191d350ee623d83b89d333a64112822f17353a6e3098c7a9d332d7c1138b689d2f0d041a38baa9d1b0fdc5b34e878d16177a740c3fd17cd1c5e00d87169cfb0cec5d84e79803a00440a242ff88fe075417f4e778d2605541064e758dda1b744144cb7892632da1a7c0ab0ebe0d3a739d2590701397e088814f0c2211fc72f4e7188fe080a735c33b1cd539be0ec8c73043539b6973916d22ed39ae15083069cd3193c920802e9ccf19fc970887c9ccb1d7c05582c49c0b204c7024e638c22053c72fc7d5040539367268e1285ff488c49f81fd040a0bfc1db491da6d23f140fb437d923a0df272ec24722bd25b60eb896c9cb31184119496d8d0e25b270ec47d1c39395e3d588428aa31a042a84e5188c247ea639c3d7089103960728c729c9f008c1b98e5c99a3124c0eb846f24a2334271bc0bb025607da1ebc3d71c6d393664e8461269a124c350821707a6502c06681d71c6e1124457939f271207da725c25d1c930c24844813a9c8f174c12b870d10f533960098ce49c87004c00880e681cb008c00e80e48e0b4914382865c9c834d0c4454e3f88be47ea65bc1d924a232da71ed14510ca451a71cc48708c628ac381870110f538de081880506ed38d61b38dd788fa375a719c4531c65389693f81231c4a4c9a719c66d203910be12e83fb085e0ee205ec685025602f2718d0890611030623580c09c5f144470946579fee44b49b483e51f8a195a716d239094d38ae7fb912d10f538a605192629c4f0d9c70242b788960e020fcc2b706f902f605e81f89c4b4df407142f585ea0eda28ec6530a39388608a92e89c3b23f44a189709c2f23ec70ac2a108a222aa709c461268125c61b383ef12e1384622a82489c1f24d41c04e0d8026008c0a14e0988da1122703c09f0cfa132c2a64e0588a637446ef4e038eea1e0c2f74adb892607649288adb10fd37fe011801d01d137e61f783ba95b71dd456d4def890e37ba6fbd267063537363be8dcd10f537d61ba83de9be7008c0624de39002378a0cfc46d033d37c69248dde9ba304646e84def88be12a26f6c77b10f137ae0a781b09bd348042194de7819a0c7ca05476d891a1db26f2c1191873204c1c048c5891630e21a7d17b118a0d3a6f1c67f1051233623184a6917f096c067832c8aaf155c47848af864a233208bc429029222fc185410d821a045c457430d8e1a0c326f0c265065910ae3838256861b011c12b4309861a10ac18448538afe214a6efc4530cda04640f745c788fa171a6eed25322a6223a6edc10306ed16ee02a85ba9bb323c449b837c9baf055434983bb22ae08226eac3552651374e00d82b09ba3499c1c04dcf802a00740464dcd85da0ba46e5c04d0ba53726026804b0745371e2348b19094d17ae2f590ee9b7f120c1aa927c9b7b11a448746038f52180a06ec33301ba0cba6d9c0270032030a6d8c469103e19fc4404d3da816123c69e84a89b1b11748be46578cfa153432b85cc9a7b0c7c066485590aa34f20bbc177008e0e8a6b5c4891ad311744d8c411094d215642a89b09a7b21546c64d3b8906486205bc2ad016e4b1a69cc475093934de37486e1108534b6265928e9a474a6c444869d1a431ce44214d17848208fc1974d11a2ae0eda0bbc3a3195609520b8c17702e200b24b3c73527691b464b386d09a1719f49564ced9ed23d8413c8f5e99cb00440744cd5890e252a466c09d1199334634381d722ee2b6c3a580cc996f1a0c969877315b532be41990208fab23f42abc8e903610fce267846703ae1a1439683f30aae1f542cf4cab87461c441d346d18da236ca643c459058e27be4f782488b930db42e44aaf8d26182c5574c7f8cde1d6c1244c7380ee05fa62fc2a10581312e295841898731a7c0bd821a986f20cc2c4860902aa178a5a1c8c505812ce614791a4965f1c2438187ea96533e047b7828f1f092c9e350924494e71ca45394b2390662c862c482158d2608520d9cff103652b763368adc963349fc1ce92e6930f26d40218986961f1a1c93f839d11012b1e563914722863e32563cac7050a0a448944ae991d206ca570c66d089e2b7608981ee82d705ac8b54adb993a0334350873112d92b2e3be904a952b11941c38a94958f3dc413c8f7e957f0064015813e9577119440e878310f52ade32980b501412ac6149829704fa46a2557c58904292aa634e929a95430db41ee4a978f4a033254ac2d108912a3e10b807724512a0e2328135017607da53ad0d720020c0c8794a738e56223a52ec74913961da2515c74513be1cac44449d593aa0a3414090be93ab3d8413a8f5e93a3) (ReplayFast.packedGroup 6 0x118437286dd097212dc3a285b50a26070c0fb45419ffe28f42c2926d0a8245dc537c89b11262d6a35dc6bb14de121c37586e50f5a0d449424a6f8d763ffc7c64a4fa5ce292e2e0927e8e3f292c5278a6e8b6b1b9436e84b90042006425b85b48d771c7c37586e50f5a009c00c80c50d763b627edc6790b4d1aee15384910dd61b7400c845f06a20bb417387570f0e3f5c35d82569f1b2c7451e4ed994422274521471f9486067c37586e50f5a425c7c645cda2023b6488a45b58e8a1c7a25ec4bb096e12f417885b50b993f6622b82bd03e10d3e22b834e9faf118c2524fa386a23e8a504ca01044228227e7ca4314fa226c51e4fa19f4228f258ec89f16393f1e33389829f4309b4521856d145d06ce56e811303653e7e24890bc84db227c1364b2783b22c9a4c1c22b130504ce0998952943710e49254a158ef645da508c6a109264b3c390426da29228844498a49211a009c00c8eeb018a28a45008463090e39a4136927c93071acc4c1853c84db28bc37586e50dba12e40108019004e0d5c1aa8255141a03a4508826d056202ac2248fa104ba286c1b68a15048e034c7e38f9f0fc2156c7e74fa19fae3e847ec855b0fc23f6a099c1330d6545268a79148a2b7075c3429244a2b312343508217193a455e1e984aaa29f28847758893149145265148569145d451e08881b0a287254c28c80d70ad2420289bca3d1136290a846d08d24c5413e917904f193944d63368813247d0916343846f22ee243c122512988da1df443d508588da4212122c77d048944166ef912f0b5943ce15087e581ae1f92870c56b22e1436633f90bf8efa486a85ec7a70665428608493b6a11b00640138eeb018e41ce3be9176a0d311bc0ff43a788ba0e9a827c6e50dda210c826c4932629173633f85cca0970d9c1f888331bad2a768a6913b04fa3df21d3c36d08220e9a527ca4b153a08a45274eff8fc203324eac9d51dfd40e65048a2f12a6284277ac22b02263bd258ec89b16392b3e074940a94fb2b3c52dc5830d81292e5258a5b043a29f2525c223043e292a810c6550d792cce33c84bb097a2cca80ec02100324cd404950178ad628a2809c67922913ffe0eb867b0b4d3ff61a892689f1b288444b8a48966707647c64acfa27219e47fe4ab995722ccc3b28ace95731d6c3ae8ab89ffb29244488a429fe3322c83b4feb851609cc8d643c9879247027e5c6970bf5173e24285ce9f47120c9884f999402087c5044f938d363e4633d86bc9f1b1a6c32e4f878c9248727c1c45f22cd3dfe15c8fea9ef71a7432e4f798c924b627bbc45d24953dc65218a490eba28327b7c67726ed3da633b80c48b270d4c2c94f65891e085a7b0c8f1132616aa7afc52f2209169e34c92448993169c2644f3f8e621f6c9ed43c9a39e1774850439787920e5a79ec6d70dc21e2a2b9c0910ae53cee230917c9e731a6c35e4f318df63cc279bd0770d5641d2645cc8b20e6176c8884c8b8bb2175c83f44c79916312a020c041098d3cd633c8f209e67019c2aa91889e6300f49f74f2d8b121bcc9744f2ba4e21aca794cdcf0285146e028851a950303cc5408b729e4f3a645b98bff04462e923cdceb516e62ffc1148b8c8ed31d243d887688b4b1e6c2d287669e4b4c4c26e4f2381fa06e40c2457b9d522e945ff821f171915c629586fb0ae215ea790c46310f93c7e15d8fca9e371c5c390413f827e48640a24f199e3230b43b28c0c9e331d7c3ae8c0e9e2f11840fb40018a561bec992800126153c4e38382d904a53c466768291050a42fa17fc47908960d9c24e82ff12ad3c36089855715b93c2e22f83570951223e244888e9e131a6c24282169e0b053497283ef0fa9372e1cd8dca939b119491b81650f5915d62aa85748f9f0b5c3e747278e4e4c8a1bdc531007a27341bd4effa186436413b8f648473010411c4efb9912315c0558c3a9df33be47bd8f9304ea3e1a77ccef9051a0a0489b4ef9a2b609dc8d54ef788ba3b6c2534ef583da3bce4c186b29ddf118c43d460188ca110c3004eeb88c6243a774c49111113b363338ecd1d9f226c5c74ecd8cce3b3c766877b0cbe486c44f8b8284c71dcc1314ee78f02206c4404ee388a607ba770c079258130de3498c369dbf088c76f4e7788fa39da68bc461269917b615785ec863b19d418e49c78e06186a29ec4530a79111e223802f0eae10ec176410f895e043a469c47b20d1074668b81d0871311441c443ab895e271a1a6c457069904a6233812911a60eaa0d6c703035934ce2778d329dbf11e41014ebf9d7e2e52027c543009d17e61ca85f89dbb11a44404edb887a10d41d24ed98a623eda174c23d05d13b5e34388809dab144c25b84cd0de13b4e22e93289da302742244ecf8cca199c5c840f38d4603ca766c6670cc62e12756c22b140117260ec85c884f709ec75642e984820ba2765c6630cc2365a764c6630cc2301a763c7030e0e0e92587c469161d3b1608981b099a7199c331866119a503ce0798b5f04562de2079c0f304422d721a3c457068e0d32558c46926aa220213dcab104f609fc14a8f8084f72ac47c2827b1f21151634285449d872e4c5bc84ef17393b061b6848d07b91fbe38687ee9d7f2f0c2e38bcc8fbb10f499945b98cca198c60745b58b7216d206ac7dd23cd01b606a806d01aa31041158ca281ab08bc06a406d844a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x433c86087d706760cbc56a4ead956608f411f9307002e09040148ead04e60ae419d90df1f622b543eb81d09d5b08f411f930721ae09dc7b1885b0a1a43ba73ac23d047e4c1c37386df04821bbc41287451cd220447018247219e43043eb833b065e2b92734c23f047a438c87a827321a52a464088a9096af005c00f802503ae030c0494af995f220445ab4b5395ea20445a94e67948a20445094e2d851209cc7c44ced829e40da0cbc19719da064c0ce903299db065c7a7818d1eb5065e0d081ab032e3d1a4f8cf1119da437413b90cc818f005c0129087121e031a118c679046216043bd89f09c4f15f43604e2583ae11bc9284e03956620445684a6994aa20445344df98d324b3a1eec43507b937d61b38df88eab1dbc6fa888d0c92194c43f84390ea937d621a843f10fe19343aa4de18bde4b1225bc83b15e50cce1f58e26816b1224153833303ae11ac224837306ea12dc05a80bb005937262b5908e9b673c645d98bbd0eb62efa642cb750ada2db24fbc6a3190a27dc6444c858ada15bc6424995932a251a6c0cb9f0ad22e72062c01b00220312698c4850d362a3c78484a303b2118c034927d094e0d6c27f4d2982aa0fc4419847d24612c8e3048b22855f21bc335894c84c70abc1314b5b9542222a59ac4610cf63eb459a921c967320ec41b86f0966b3c2400c84a29667181c2c486b3278a16b22a5c8fb12ee38a42a544b7854e0cb492784b705cd2c9e30b840d1e192c7634c848711152bce34e888695a719e435e47d58faa0822567c46910f92b0e34c867911162a844464abf8cf644e255cc66d02324412557c14f155d0f3e1e786c485c70b44171844895632b0c1238af28097022c044802c8033025c025801893eb19e434d846f243a3eb49be89f5042e025c00c4aa18e6221fc3a5871e80831bfc2d0804094fb1d2c39986f094eb162434585e094df1a3c75e86b28e6b1cd418c839704d5292e75c884294931d3404d851e80330064757488f8032223a094c0190251290e00c8ab08ff300643fc4a3d8032399a519c0191c0505c600c817082bb00640ae4a2f80323892301c0190c050fce00c83f281c7006407147f780321fda2f7c0190bdd074600c81d094530064772477180321dc21e1c019078505e600c8178824f00640934a2180324d82506c01926a9282600c914a9403006499849e180324c7a4bcc01925c1256e00c895a8e3f006496846f180321bc2016c01900591ade35b871f1a521d6c697471f8eca1d746bf46b79b0234c43af8d8683db044c0f645a79cd21122223c01909120a9c1b688d506de07742238dc9005a2a846f044b988b602ac8c842c5848e0b1225bc0190e1a3b921c1c01526dd09b600c8df50c0500862ee910a803327840108018804f264c4bc40218c5e29f200cc4b704da12dc01080191ffe1c7a00cc0190199008653e80190042009c34c83830d6e28bc25c80cd01cd12e600c84b8870700641c185a693f71a6444349e1896e09b2470d2ef0c6109b651e826d1639208e246888c85fb033c17e478991c24d3238ec6a125b11bb620892b48dd7121c7eb42fd85fa29d2372c4851e1512de25b8a3d04da12dc89b46dd882213822dac4631ef221fa2a3c45715b913fe27f84488a8b27842a28287051609cc8d445458b6a09d459c44bd9c5a12aa25dc487111112e625d84b9222e156c80344bb803212e42a9855520110dee37d837a8973006425c9109200a156488744b7a5ba006625e8a3d1ffe0062015c48b042d006625e8a3d003200ac2c08f6f0efe12dc25d86771b66151a00cc545003228a22a2c02b097a28f453e86b70d6a1f8480e9244803300ac2a28f8300311aee144827305163e1200cc4bd147a280437286750d761bac36e8019004e032c3c786dd0dda208c5248a0d146602ac3b2880f1fd91b9625e821914791aee01584bd147a151403484630fb608ca2a2c54514411856895913d04fa3dca2dad1a104f246da2a2c545005600840138f990f4e2b3a2a2c4bd147a29f40158a010f4e113c317862913f628cc56e889511da29249118b332071148e2c481130a4625422a0c71d1dbd12f6136802a8387185477a413f8a5a14ac7dd402b80563e84015856703863dbc943813e838700ac5219017145d04fe37586dd0eae1e1c33b802f0b4d00ae7e7802b097a04fc7c68fff0c5e1c7a09fc1c30d763f3c00c80270a823ffc2a280c3027d151633c8fdb087621fa2a0c02b1f1912f60158f8d097a2c9c35d8fcf0032009c7ff8b331ed204fa25ecb270d42070c01586bb1f9e00640138f8d1ffe19d4599904f0cee1adc0628abf0dc9070e35d86eb0dba1e243c5802b1f1a15f4943402b897a070c35d8fcf0dd61b7425d84b71b6600ac89b806925061e2a015cdb30056151409fc6eb0dba1e2434c813f0cee1adc2a09114827f1bac36e8789097612dc525402b8dd61b743c48db3090e00ac00c84bb096e04fc2da8a3d0d322824525d2450a9a15040594a098dd61b743c48db30cee1adc372c5411fd241740f08a008a832ae45ad8ad30ebe2cd225ec5411f9e1b9473484bc8dcb1aec37586dd0f1229bc51e86750b4e3dc405945b58dda282475683bf13f515165378a3c8a831a6489b41c38d763f3c37586dd097612dc7ff8541038615148ad87890d3a4b9c52586310e5a39d20e1c5410d763f3c00c8027018e) (ReplayFast.packedGroup 6 0x15201ac03300ce448401a90d512ca43fc74f8053016241fc4d280ed85024392058c03300ce4484280911f006a43544b290ff035e02140a481cd01dd00d6033912102ee00d403391210a02447c1448277051a43dc87290ff0d96243480584fd20fe44640cd839f0981019e01980b10216449c03384fb00a9019e05880670e7a02140198517052216fc36790d4816300cc266829121aa146c14c90fe810709dc86a406789d238f202ac85f223d00ce01990ff00ce219c89040338162020c87b90431d3e13ac87285031eda14fc01990d500aa1c4c4b78a030f7a0954888807900fa0b2c805907f0e6a063c076453f8162140c7b6806705224482275c4eb21aa019c13c912089d7015429f912700ce216489040b1a23e019c4329120810702c42818082841f03a41078ed08107019c89080b1223e13ac86a8083095a1692041c0832241169642f9126816302c47b644eb80ce0a2c89040b180ce0a5c89040839316447a033c1770b4a02c48058067010643dc821855509aa3a7c28285011eda447c019827d034a439404388bb26121374645807d121a242c87f828721a9020e280808281db03b489240838106136e2828f6c8107447c05890430066069404184fd201644640bb84c180b6021c45d9309226203b487293a52249020e821911f034a00cc058900b00b6020c83f807f00fa444487284fd22324f2c8984083a086447c0d2803301620524042911f073e13ac041439fa016016c04084fd2222322c16ad1190aaa3c9404340efa23e13ac2ff8c8b16e102c682180b100ee01bc03d807920fe3db488890e5031e00cc280911f12be202c98987268163130474f839f21aa13ac888890b21ca015482185051eda00cc0d2871921ee055c3e785770856002c7df82b305aa0b2c40588bd117623249848727191613f488c84db0a5e4494058831f011e03bc10787f89017017c0434719873e43542828f6d1d3e242c13e90e4873f0e7c87286cb21ee14141448f6c8deb0f5489245a589fa4462260c501223d0e7e13c91210a0a09dc7b6417789d64442006c50b2231001e0039043001a449c6298ff7073e0e3c87f8177023f0a647b6400d807e1c6437b84af101e202c42f881110c226b488f90ff04760034872811f139241fc0c784f71ed9001e4e98fc5224e0e6443090fe800314ac3a487bb0e321bdc25785530dea00048c28419098225ac003803f21aa1694821879993a6449a37ac5530e9225744e787988ba74dfc89290ff051e435402382dd001621ac2818509220e44642958861224e274c2e9839f071e410c0bb803f0566461493986f490d721ac88f4e3d90ca447a4c5c86b21fd15d62958f6d0512312c87b89610d96262c2ba900a92bf01dc03d8c8a8c8f19bc28c86468a73026c29c895e8b8349fc97385c1098938b62378ed69c4b18a42c186b89c0700540088184958f0ce456340298cfa00a253ac60714e9294623e8a5083db19b40f644b98ce212e23b4c1192269132601f84c88deb1bd43b44acb86ae2b2a418c045106127d671289f495c308a457046ed89021bb26f6c6831dcd08e637f823894931c0c9ab453b8a762922403ca8f100d10be23d842e821f00fc0874d2383b6393a657c4911a452d6e1fe8cae959711b456541ad8e0206b24b8c47d12e12b6e2368ada84c71a74964826316712d5e34e8b3911152d4e34e8b4b88c6121c591cb5b25b12be62678e4c95eb2a4450e454988da1522572c24104862b462438448959312442244ac7847e08f430a827305123e02560ca3f1582227450e4ac1947e2b0444d8a389583118c0348ab38eae121c017925095631d5c8bb42b787d60d9c15b45498efa0ba2118ceeb08c61a1c85f87d281b719e436f86ef0ef61604118854901b621e254ec699111905a6312816895330bbc3f382e68b4702ac2d14a91912a291253bc64f2041281610f8a0494e3188c3604a69867a1272528c15516451b9e3418dec8d5b0534065c6171e19024e3439068803f121c00f40298afe1ab200fc0170482007c12180250052118c7128449005e024c3ab92d3019500a636f86ef0052282c373845d08c2209400b823d004a29444398a4494ab005c00f808c94a3030c15d46e78482090c5ab84488d773f7c0f0905685770aec15f82bd22990aee7e882bb1fbd00a60179251153211740148a130d76380c123823f048220444098b4b0dce0d2419d8af915ca1e9c19746e7847a216c31691448d771b7c3778825047e08f414dca9d1c5a469c13b8f8e805311844fe8a711566117436f86ef104a12ac373823f047a00a43a285830d8218a43118a550536399c54e429b9562091c5688a5105362b02014c23f047a00a435d8ac68053117436f86ef104a00a42308017027a08fc11e8a77153a29a40888a5494e32acc25586ef0dbe1174412846114e2117457a8a55152208fc11e8ac8952329a41158a9095eb08fc11e8af516a62b261238a9c953300bc9288ab308ba38f42554a7194e22b241158a5083c7078c8994a77847e08f4823904504fe414a52ac45d08c229dc52a88c1043a456454c4e3d941639a450986df047e005c00f86ef047a023412381c7104a399c71e919904fe44ea734ca13047a1434123850b01a61b043588a38956711745594ad59f1609dc8d04ab38dce1b7c11f82410dde08f498388250e8a39d47348ab31d5a)) (q (ReplayFast.packedGroup 6 0x439414282791eda0b7486a400f800e43dc00491211d3e010401a937f21aa0a447b640078012448474f829704fe0a2c14a8f6d21ca435487f8047024209ba000c009224200cc883800721ee0a5c13f828b052a3db487290d521fe00047df80f706f61bd48054001895a449c00491211d3e00e413791250002444427b80548003002489080012232142402a4001801244840198001220d001e01991070012448437b800721ca0a1413c82831eda435487f8e3d008e12b40e384f70a1226cc89391112232402c3e3852b1e660dac4b58fbf24ee0b5c9b484c90732410a003c033220e0024890800721aa0a447b68e3d26fe13dc28491252222000488c4007808200cc883800922421bdc74f803f13b644943d887490f7a01347df8f310a6225744b0896325524c244e588dd13ae1d9c1598007001e4442020c009224243fc2e9811e807f00248908033220e3a7c00d801100f201cc040900b1eda444414c90ff12de00fc16b82cb1f7e1cd40218f30807f25bc1288255070e1b5c36c830f04d60ac41cb40358e1a0b640ab8253002600441c9838727a20c3c37082b1072e09a2007ce9f2116402c18b807912d21ef2004c00921ca003c86a827321ee00d47b6803f2086011402081c11366402c01991070a1613e488c9111226215544b584c724ee002c20c803b0a42126c7df4041801e4354004804121c900fe00490e5001e435401f804184ea43fa01fc00921ca003c86a827321ee00d47b68033220e00fc88f804112ba4c2428584f92232444489887271d62402c2e88c8b0aa601bc0dd91251222373c94b8181063e004c1e582110e41003e01a8f6d001e023a021c9152249003e01a8f6d09f24444023800921ca00cc883804312ca12b48219127001e257498487271222322a021c86921fd00fe01a850d1ed900d600490e5006a43fc01f8965010500fe00490e5007e00cc883804300161bec8218c8f00be00dc0d29316808700fc01a90ff0012439402f8033220e00dc13b827d21aa43dc4b28f1320860e6c0d29127262e003a01fd11f0012439427a91110086435401f87070012439402f8033220e1f3c2838fbf223250fc89285530f7e0652021c00904ee439201fc27d21ed00d600480ec801b01dc10780e48013010c00680091eda00cc8838035208600fc02c86cb0fd2402c02d8087117a49dc0774059801a00247b68033220e00d4821803f21ee0164805805b262e010c0048f6d00ba05dc005405d80123db40218035208600cc88386fb191e141c88f4059808600340048f6d0066441c01a9043007e3a7c03c83d509e244948888061010e22f493b800f224e0164005828906f643547df804d119d016638180430e5e3152021c0091eda446402190ff00b20a4c87b4059806a410c019910700123db488c804321fe0a3486a800d007e1b2c3e7900b1f7e016c048852d010e22f493b88c9261602bc366810e808700247b6890d20fe01740199107001a00d4821803f010e22f493b800f224e271c0218fbf1b964354625800b01f203d2021c033220e14b401d8f3109864354005859b0736314c3be8826801b00247b680352086068c0c790ff121a41fa004c033220e00d4821803f1d3e15e403990d525820bcc0218fbf0012402c285800d21ee4dfc89284f90ae64442006d00b1f7e446401991070a5a0ae470588cb12c200ea004c0431f7e3a7c2bc90d50d960f5487b9125001a0ae401991070f86002405840438066441c74f857921aa1bfc03992c10e5e262424483af006a410c02180590d960f5419081d109f20234888850d02c2447c83f806b00cd0166805805900c602c627c911080c741fc0318033220e3a7c2bc90d50dfe1cbc4c483af006a410c26a8067011f143488f406799160eaa02cc033220e3a7c2bc90d50dfe01cc01a9043121a43fc27c9111136a06f488f82e112ba0a1c98490f721164dfc8924035806a01647b6850d09f2447c4188c8a80b3016488c8033220e00dc033907f00ba023c86a896513a643fc89381990dfa021c45e9277261614ac296800b01b23efa047c033220e016488c8085051243dc365900b016224bc88880f900161f242ba4067921a43fc39780671149016601a872f0a163db428384f1223e322c486808f114900d601a896521aa01640d7850b1ed906be0d78507138e447c42d9126835f1fa407a40ef806603bc88341778066441c3f180ef8a0e271c88f93cf224d01660199107006a259486a911902ee3b84960892f2016016403991110aaa3db426e896b051249dc87b8c4b01dd05de01a81771eda01cc02281c1011905de01a896521aa05dc80586cb01e905de88c80b101eb0a2487b40b18066441c18c91250ab202c4077c0f9001502c62958c4b0f6a03d201ad0ff006a444427a8869223d00d60199107006a3db401b90ff0e5e135403080b11dc24b04452826b201641fc164819905aa141c0e685ff18c6312406b8c8c816300d47b6808fa1fe019e74f828d0526435487b80510aee10ac18a838d246d00d6418807325820bcc397898909123a7c2bc90d5008a43fc11f907f07c20dcc016808f0a1613e488c911100d600d480586cb050e43da01ac55527fe1372019c033224200d426d403380ce00cc872406780ce09e486a403380ce435401a8f6d051643dc019805311b207042e9406780661e6401a8f6d0a06) (q (ReplayFast.packedGroup 6 0x14ec28f8e0d01250a3e37985aa851b1a4c11e92d51dbd090e06b824284e7110421d812684c712440934241848209cc13142898cf611ac47a8019243909ce44e827284831b0413986050c5218bc14482408517204c55c4289895e12d451889f9050319b40898f6115c109061208a0700be27fa139c4b50962287c14582891e121a6c0df8149148e2c74416827310561b0451886050c460a0451a4273943e4b743c9828b051206fc52386730946033c25784b10966159c2be8263144e09cc516428783a2266c2f04281850e0a042f2428b943e0a2409089fe8513090450342878ce612bc25a880f0b510a064cc898e837f118c33c84851e121a6c25386bd037e188c698427f8c521af2139c75b0ac24d3c299426f88de049a121c4b109661a54950820a8483090c12084c484c7160c520424384c6160c2be8567148e09041378b2516621a5444b8b0d157e090a137c2630b0615f42b38a4704de1a54516426f84de09ca13ac69303aa12d4259860b055e09d209ccb4902722bea13ec1d5096a12cc3498611129a09d64cd823c84e721bc0ea84af096a12cc337895112ea14cc29a875b01462c6c7d7824284df225c520426d8cee4a42131c2410d81090e12186730cde29fa121c86f03aa12d425989a9116628b425884b30aba1e4c96e42418c5e27e431486230c0a09044c8824304c6018c349823d1346240c76f8a1e84c7188c31482411322090c302869304c6197c1368b4d0cde2cac2be821884db075425a84b3055e291a131c693047a268c4818edf1322075425784b503a221bc2168b4d163e080c2d5821d0212408c54942438c0a12bc25a8b4504862d4412ac80f0cd616a2121c2430cd219b45968a8908de018c58a890f113a2d3a120c6290c46181447d899b048218cc11e8b450cd619b45a88a8908de018c58a805904a22c12120c6290c46090434a8693167509064cd88fb0c0a075411e8b4504822d44121899711ee018c58a8ae100b22a24582846f04a3123409342438c0a12bc25a85ab0212044c93f8a88848312bc25a84b310de203c11fd031135508f625a84b1029e1782118c45d2641086e2d786350b65078e7f581e281f302c407c42118122086a107c61918f1078618d89c51be9074625984b5129901561fb83fd07e231b2021c04300a906f633f8178801f121c2318683001d06be2ed85d7214d068e028842a8333429c85985d72155003e0078b22832b003c5a54179801e2d4a0bbc00f16ad05c600782628033003c00c415d801e3782025c00f0095055e0078a7c827f003c59c4129801e2a82093c00f158502d600780b48243003c59a411f801e111a087c00f04d903e6007888e81ef003c09440f5801e290a078c00f1da903be007870481db003c51e40e5801e25b2071c00f1465036e0078170818f003c0ae40c3801e28ba058c00f0c0502be00783f28123003c071408f801e17ba046c00f0ee1021e00783c28107003c0bc4081801e049a03cc00f144101ce0078a0c80d7003c5044067801e26ba032c00f12f1018e007895a80c3003c38f4033801e1bc2016c00f0059007e9e4887c802f091c1c4400f801e2b04030400f80c2005c2a4801f143a003c030889f00c628e2007c017001e143411f823d0a8a071c52a400f8066018400b854900d60194205800e80cb018400b8549006608fc11e8065003e0904033406b847e08f400b8065003e01841208a57081e003c033c421083e11a475c403380c200cc31780638b06404a019c01700c2152400f803280c3005c57a801f08be2acc174405f8d364b3202ec67b24d5016e123838480b3088c9724055827e3ed2023c0ab118e13ba021c5cd027e3d7a020c6751c4900fe2328eb880771a6c6fc87208073160435f402589222a7200bc017147e00e44488a44802f00e401d83571416005c0128a13048e284c36f86ef047a2094733840722bd009601d845d23f6005e01d8357002e009401f80c313fa282c1aa8a0f007208fc24f84a10082091c5098411142e0974572802f057e37f2020ca450dbe1bbc11e9251005e39ec6fd887303c23aec8fa8e3a807f00ec23081d715c900ee50e8a91007300e400b823d004a2b0401d8a1d007e11b4234846f1416030c50989fd07fe091c8618fc3045a02ac51c80db144900fe020803f24a10106560865526c6010201fc03f008300ec019403f88e600ec50e8ac10672421c063890f06b2282c7d6840b144a123c4fe8a05069900ee5608039047e005c11e802506aa2b2c2318eeb0462283c50580c3094e28944fe84810156285c12e83fb1fa900e612082430072118c24f85a680732b0401990871bf20d6201ac48f1c1100ce51c889f1439003e11f823d0c2a2b1c56a400ba80a17e2004d15324a6221a003cf87042d000600491210002002c0039125001e3db401987bb2232142471e400f801e439400491211d3e0a5c14c829121ee43fc01a90d480670004005800f21ca001c8928009224200cc883807300724354145828f21ee43fc71e84f70a12071c8889119136a154c7df803b06d625748059309062e46241e7806b20fd00e6000800b001e43940398007224a00248908e9f05ba036438680470fde43dc7df82570f3e048416882950e7643fc8888a95072e03c436283272015003e0049121050a09e413f8f6d21aa0b7487b40078012448400390f7001e) (ReplayFast.packedGroup 6 0x9541c484990f421e4c1cf8b110d1a224c58f8027096212cc58983b3095a0884358849b153615740bb86a1042e260458a8149133a29d2256c2550d1a009c333844104122bac2b48469121e2c3224dc49904aa009c110822b1536296464e86a1209a48bc3924499913e0952239c67f00ca21e21cfc255113e10d412a838911262c7c249849115362b6412a890f161a0e7c01382550442090c5884447804e095433384b509623cac743407ba516139403d814a825f095434584b5096204ba027c95301ae013a220c027096a0a2a205c67f10fa21e421b87810ee6023c0ae933301610ffe10f8dd687e716541b843cf8f421d52120c58f0d42187c2fe41398222102492140278482009c51d404fa53e1592013c04f004e224c309860d113e2a4c5438a89037a29ea097c1550b8e4b542f3404f804e224c097813907560e9c82683c3009e184c59b404f8d1a1a1c0bc8027025e07540278227143d013e9319177009e1d5c9738809014649fc08484af096a12cc74486a70d5625444839101131e49d459584af096a19842d841398c262d32097c027112604e40979175079718345a8412f827218142a884d1025e05b40b1802d0b1e1a040eb869d0cba026c864412f8aa204bc34e909309da072209cc61914d6183409c8a62874f18641d343c38c262a921d9c61316250eae306861316890e9e3098a60873f15a45884399931a06c2013c02704a904e63408179072e0e22013c23f148e009c44f81390d0e05e450f4397a2ee4b9c3b78065071b1e9425b43858d3e173c242926324fe006410b4027804e28d214ccb3f096212cc10dc68d0ab904e61208a8b071a09045458a850d1a009c54484af096a12c4259869d25b204e424387931116224c44d883b106e2a4c546807908c6003c1b5887b14fe2a1c40485690b520a642ae413984822a2c32f8665032a2a4a013c9ff048228ec09c821b051e289c1c2927f021204bc5188e29004d0e4e4498a46870b15a4516428f948e08fe12088931475086e09c828f043608fc1c88a471132287a11fc21b047e291c503872d1132393450f423f843608fc52342d1896a12c4168423f83aa1a2c342886f0cca0a1c0aa872d10de226411f84611f3a4edc5818109047908fe589823f15d5086e120821b16a90dee24780910425086e120821b0d260e14553421b84821a1410d837a847f21bc25784b5096619ac40a823e8437090425784b5096211841c892351f3a48745a38af7160e042422a881506ce086c4c78997133222dc2f085df07660e02147c139048228ec50a868b051e0e2644f889b16350a3e50a9177095e0e4493f926324ea04242a1828f071208f444d8b4887133a243588f00851f3a143588efc847b12bc25a84b30cc20a3a117c90f155504e609c89f8841312c4259855d12fa1aca09cc1390292053c9d18a068273095411e8209071204e45038cd1071208245038af911262d3209cc23d04aa0e2411784af072649fc09c92e71626293c2e19102827312c425a868b0bc2268c475927f021206c49be917725ce11bc25788a10802126409c8a15267a3a2474290e9050e1f9c35491008727227c34584af09622c7c4378665050e3a2c74284e91d2508be1178a1e871308245438389071b227c53d438994da1a841b5889315250dae33f8194851b1a840074209896212d434585e1134623ac48181d5051a0894104842d050e197c331866506d629ec53f8a931dd6226c546436b844a287c9db810903620fa42708a4684ab090451d423d847a0954503427584822a9c2b48aa284ab09d412a93a3029212c425a8c9d105a17944cf88b3019a1e4c1c2940b019e12c4259868b045e15945884255a746052425884b5193a20b42f2899f1166266c4c880cd0f26502c067859b0ba2090425784b304aa1a2c33085650b5616a4084819d10122a14318940b274601dc7268f17015e0daa12ac2411516334412a8b5486d7025c03b83a71c0603dc36789b51f2909d611e827504822a2c330868b047a29b425784b5096232744168e87133626744c889bb0b561acc08a8a7904aa2a4c2348cb714fe15a4542427584ea0dac503889307090e1e24986a1114e3c5a1c2c0cd0f2632744168241096a12c42598b3d0d22177c4cf88b3101a15921bdc895162d0dae556824116aa198425784b5096232744168e871336267c4d18991125225242d585a9021204544048afd06d6227c58f413b84ba04ea1b5c467019a1e4c64e882d1c260e9c69e8339161610bc573427584ea198434584af096a4b9c66888090b5226444dc86b3154615b42b48aab142a2a7a13ac24119a22a9a11ec241096a12cc0ea8693029e08f413a899b134626744c8890306d6082421689ab0cc228ea1b5c241095e08945458b5524fe042497388090435009e25784b50966009a193cb411dd62c92190c4b5096212cc348855d263a177a0e8c4b50962074218ac6b50cf64edc7d781d725ba14e4178430f843a080a174c4811ad10b8640784b885bb12044d840278cd214d401385aa84ab12bc25a8254848711fc12142d58d2e09b2143c4b509620a1a164c2c904110b460aa85c705934b542f042b98b0608620e8c1d113cd0a6693d898e852b19ec10c81d70d324b9c8bb926326561c243b787d90a7603bc4fd42938cf6075c34b92e722ee1c243b7813f13f61e9403c807325e2)))) (q (q (ReplayFast.packedGroup 6 0x18c1ab87931e7e309c6098bb921e62e8c117823f1716229c2d18c08851f0744448889d184e08260318bfc838b07145dc828d04122ff2146c1d1112a22746139087184908260e28def177107160e881c5171639645fe889508ee113419e8c2719a211bc5d1825117de0fdc24e820912ad07160e88457051a2ff444a889d08ee0cf46138c25008e11a45328bdf0f4a1e84201834d093a30244ac877b11de11cc0e2404783a222546138679113a3094487887f18121d5c023428d85e6074434c848725ba2c7403187930e62309c4488c25182633545ef8811051a2e8c784823f0956229c95d8c0901563ef2146c6730542254c3f288fb11de27a47ec8e10850f23ec47e88ab12860bd213ec46d024d0746611827d04ea309c143819f1812308c0e88ecd1716121c44d8c25217e0d5c8948c130c9219fc375868d0ad2222c4468c1b0e621e843098073254a2f7c20a898316e10a1e6118bb904fa308c0e88ecd171609d4613889b184a3bac6048c1309de16742b4868d11de1d5c4dc921b0d6619fc75241d19846074413ec89f17f907466118275184e33445d191770eae304c44d8c251dd630242a581d084eb224c61142559c3a4b92121c69b090a118c698878915a508fe33b858126f108be230940b0d42124c0ec8f8325b2345c7268d3d115e27741c3421b95761fdc3988527139a0db469b4209a446254c60941d192a636fc5e641c59bbe306a0abc0ef112a309a077c6a1245e124c547940b03b2018c33c812717fa299464e81570e6234dc39280e9013e03ba0abc797025f2274612407b8e6e01ea043c69d010d038e34e858f0cfe21e443f881b010f10d421d817727162232027c2a111a5009e12a889b14820c841478463004e121c25480e3038a1e943d0823f0fb600cc64e87fd1ddd009e12a889b01c60a3c0e28321096a12c4243804f0d4232741b5882d0e6204bc043815702ee00cc3fe8b3b1d0e266c4778b3f051e21c4190802722522af4277832682af1e8459f4087851e0c84350836b025e038c3c9802704aa199c3468087041104be190825507560ef41d34087851e0c8414682550ad2289a027c04f0642121c12a889b01c61e4c1478463038a009c3338aab045e1e943d08a9f047a05dc551827507561a34104404f8642121c12a889b01c61e4c0e2808702ee1e843d48b3f009e2b8a043c2550d1e226c0718793051e0c840138667010e2d3c77587a50f422cb411e8b3b0ad20eac104408784aa1a3c44d80e30f2618341688087105a21340978b0916021e9c0278ad6825f038c1478321090e222c324921b0e963c8432a82550c1a1a3c23181c5004e199c0e9812f04fa0a1c0a481d1003e2784058815707c50746071832108860f9c1f0832302af10540e8412f851e0c8490d82550c1a038c23181c5096210b4097801f1002055c0a483e707c20c8c20a814f03a3038c3c98a53009e297a0abc2550d1e12d425882c8825f1d2c01981570e523c52043c2550d1e18341688321090e038c1478463038a009c33381d303a228640978883011e20e4094836b010e1d4c3278eab1ddd04be25784b11e5e3c3c2748f1c81c707141908255004e038c10d84870e3a12ec0bb815d105a226c5558b4f16120884097421b86421c7410d823f84aa009c1108a0684370c8425d80e3051e118c96c864900c21cdc90d8757217e20b434481c5090e05dc775802704aa199c0e984b10436183474781d0843709540138ac5165a167459d40e3804e0954071822b04420a3c19092d90e3a12ec270869d149a105469b40e3851e0c8412a821b25b212ec324869d1a6e486c07187570ee6226c12a802716622cfc2ce8acc84371d54147404f84aa009c11082550d1a12c4259804e838b0c8412a86db0dae1b640e286af0d56224c30c821b047a0ecc1e58a6b047e1a741df92cf155a090c573423d88c603b210dc255038a184c44d86ab0d5e0c841d583a716920ef434e92cf07862cdc1218ade838b1b6c1c981c50436095411f868d004e199c25a84b1112608f4556822104861acc57389b702b64b3c4cc882d0d3a3a1c5a8423d84aa224c3468321004e199c1df80cd14d61e4c1158208843707141c986d90dae1b6c190802704aa199c2318777071203b490d880900e61c0c387864904362bc496c8b370f261a341048983044229841df8aa48437095419080270cce12bc25a84b1096616a44c7927b047a4b645778793043508f601382550cce12d425785a9132e22dc0e9845308820464352823d08623c1c4338380838b0ecc1908393004e095433384af0966226c1cf81c51e423bbc324875725b214cc3c9897524f60a620e2c6d907661b5c190846301da095444d8b49004e074c25780730e1e2bec220811904561a9411e8e4509c2299c0e28f0287670954449889b16b10e4e1c98a2c847f08fc5a0439384aa1ac42b68569073e0e4c36c86d70642009c25a84631dd60e24076880900e62cac55c8aec873f0c8412a8b3111262d6423186830f0221fa1c4c7771ddd0c8612a802707120e7c24c8893163e2c443468321111a033444487550d3a2a6c4168b1504421834223812f0ace15a457f8b0d011e2cbc373432189320e7c12a83891622224c58f80270f261e943d083b30cfe03b40328473210a10dc37387570eee01e455a8b0d02ee4ccc2b4859d162a20b435783208767) (q (ReplayFast.packedGroup 6 0x2d2195c32b07c5158633381c28abb192c32485fa82ff4dc4062817e83c7078c8a291a304f24722141d1b523920a0c8d1417f9be605fa2aac1cf021614521c7c38f0891154e1a882a708be43447fe43b58dae0ed22a8c1db2545152e041851111c615243be907301c613ac44f8b8317ce2fec1c38bd68a93227c1ec45439126367229fc8931a1114d61e7813f00661e9457945339126369228fc8931ac1146e4498d7a8a23227c287c89b1801142628c80d702a513de44f889b112636d227ac0d717f113b634e92ce89d744a4274c3cf071a01ca26ec69f0926222c0668abb0f4204fa07ac68301e9136e0588170806b0a9c01a44d5896617c49d144d1998a35cc1c38d888093012402981c8806300c45c48b6f02222f72264c4c90ada15a460644c9982e15bc60244c78d1e1a345cf44c3978a254c5fc44c1854e2b2225bce8d16d112d62068e80896320dc258837702ca04fa259c41b00aa43ea258c6d70db61b641bb92f482fb1d4404f851e80ab05f402a84b082fb0154259417582fa05d401644b3881a100c63543d587aa0842258cc71081235c2257cc070ad230420acc15916d512b632585968937184c5d043e78c2618645b7421186da0f9a0fbc48f042105b600981430125058e0b6816281071a8c04181f70af63e0c24cc3c304423b3a1dcc3fb0771111e1f6836704ba0eda220c89b194d058e0b1802c83ef07dc7c190c50863224c44d8c2c8787226c5d342ef9126226c68e42e7972a08945b1429996d608945ce41f7913e224c44d8c0320e6300205dc56917f1020e0ec869f26a20f0c235921f0862123c1539229042e038414c808301762a0c0fb805105ce0bbc22483531fde3982218c3c308d610c424284a71c9a1a7c242821702e62a3c0ec8a831402229c4ee8f1688630f0c44f83e199a20f664498c028797224c64143c38786123c98a86a3212e1e6a1e1c3c3209a3ad21e1d3510d3e0ef42e78485019e085c0a48f831d9e08ac5b38b6316ea0fec12e8343193a033441687931c910efe047815a87670114794411d9136346a087c15d023a043a1d5c44918de4b9a19bc71105dd0c5618a8336874f200c0828598873f48cc81d43938f2a37221c3c36707e2381218ac3d9100a3482048c48f054e11ac18a800706f602440638ab72451001e0af8123000d0c9e22981f0862b11ac71b41578d1e055a168c2d106290c8e3d3849106a60a9c06e859286431b8c37487ad0c6d043630089cc804f009c0864315804e26b217ac0270da90b4601388ac8087010c2e642c98cd6205470842c586ae492a15dc9531b410a3e265850e851b19cc18d4275829209a623d8df4816f024405b425386ce0ee2104c7471495055e3468d0e81df324c31890ee809f05345374047808e013c0ab93a328160a645c5820916e203bc6118253045a2ff2104c04702ae013c9d1940b05322e2c11582290412308a129c26904a60d5c44d8c2484d309d45b88047009e502c0ab828917fa08b4134428989260764231871d077e22bc37c8c9c84eb055c0278047045609a66688b8a847f25541624157809e011c11f826917fa09d461181572746502c5b8828904522e2a13ac26917fa22646134269847e094c1a88bcd08be013c2428339094e0fa49d1940b019a32740a480cf0f2620b41e98e4b17dd08fe61382bb184e0a3c613804f1772094c19c8355179a0a84146869b024208fc5c58c090ce61d940558c87101e010460d412fa42a09a403e93b0809f09d45fe812f009e011c1648ba304ea2ff410f8b8b22ea19041138295184509d60278ba304a6011c13a82d1184608842888b8a85a3013c86382c884eb013c1648275218e308a13ac04f08c60b245d180470442226c5c58c2503ae19048ba92630d0e4b9c8bb84871b7e1ddc3b78529003e20a2027cc27112a2ff4243804f1e160a3a027cbb905920b445f7804f1716457413a404f8592011c243921917be11644378ba303aa094c19c822118464b743c98891184a0d540278bcc85a30b24023848724322f7c5dc8ba304a610547288b8b0442308c96e8891184a461c3ed8c090192101c7e642c99746011c5b88223043a08945fe8b8b184604068118faf0cf6075c34c92dd163a086455f8539062a040432e428f91223092129c25317fa0a3c164812e851f0b44147825302ae2ff2164c2c9051e094c5fe804705a20bd45d1821f171645d414a42f584a62ff4147804705a24a545c5821f02ae2e8a168c2c9051e094c5fe804716e2088c1148ba31716124c4fa42c9984e094c15dc89517f9094e147823325ba2c740318def08ba1cc46138bb909562f7c15d84150e4a4a944088891048e094c612914d1bf20cec5e642bb808e0a3c119845d17be12ac6f78bb91cb22e2c0318c2725ba2c7439884870d322dc410e8111174620442518f09151e12e495d83d318121c9470192b1047e497c12c93590576419a147c04718460a3c5fe8227045a2e8c5c593a3281622646138299a4fe0064931428f83a20a3613a8c2683a3121c93e41c58d0e42fa023c1d1051e30946fc8bcd038a0a645fe8895184e011c5c591770fce4a1a023c29917fa0a345dc844d112a309c0e8828f184a37e45e68477038a0ce434c8047086a11a4532888b17be3cfc3d287a1080611cc24e8df118350a660e8828f184a37e45e681c506721a6424392dd163a) (ReplayFast.packedGroup 6 0x11ec2b04577844a08ac4498ca88ac30974735434f96c608ac5be41c3809e070c34e848711c6222c96c883b069e354c44d88931aca359c3d0815306d603946a48d63070e32d21a7c69d009e070c331856102f20dac34385770b72020c30c85810c2a18ec1a7889b1ad918ee44d8cb88c2b15bc5e845b99136319a2bbc561009e05e4343869d090e222c41d883725b21e842bb80790712020c064806703a21f8402145618b5e070e0e185b9009d070e02781c30ac116b644d8d7e8ac31a74243888b10764b644718be91136224c6068c0f0f42054c1b580e517b214de60383871709070e0e1804e87cf226c69f434f822615840f6863d0c7623cc478897b132614da13ac89319b5070e34e92d90f26121c445883b105a238c04180bb02f20dac34383e70de209d476784c901560d3c2778c1f16ea23cc47881c3022625ec4c9863d0c7614de29b86150b5909d634e836b07ce05e4343808302a6169434685690d4e1acc4db89b924f624fc47784eb1d8613bc0678b5d17022dfc13a814a8de3238c0418baf176e2dec44d8387177a054c5d640bb88621ba42df86a70b4e08bc377859d0eca15a405d8b768ddf224c5c840bb815613bc47988ef12f626e405d86eb8c321aca05dc63d0d1a14dc05d8c188dd3224c5df46df9136335a36ac14d07fa1f52368c5690ade336230ac7570c291b36449889b1b751b2e449889b1a891b164498c4e8d6b15a477946ab912633fa354c5691f8d1a9e34791428ccb224c661464787f204ea30fc68702f116e632f81790b7118564048eee8c2717544ee46039a9a14f465c45ff99e6329429e8c448bdf10248a345cd971e13bc5de425984b22df22c0d41916f915b62b78b748ab326dc93d880d09d514ce44f85328a7f21bc323403b892600ea1b8c68b06e113ae2b485808273114c09c4231890208c2274c4f70da11346041804689670d4476942ff87d60bfa1b8c6611665047e232811e81cb11bc0724153879e11a410780730c9621ec3bb8079027e0dc2027c89f009e054c2598542860f0c1c2ac8304896715a4299420f88d201cc43e4153809e1a7410784b302a601b40eb868724c64b9c8bb87770a6a14ec978415382a633441158cc50ad2331a259c53f045608942598cd11a0215bc68344b3999a15b4663420f809e134427588e30bfe054c1078d011b12185430c814d07fa23f447481b109d212cc6cb44e98226045466284e91ae5083e2ff88e30ad2340c1078d8b25ca05341fe88fd11d206c42e68d9f09674bbc30f84b28b9b044c08a8cc71aea13a627492e68a7f31dc2b78c8089a3013c24984eb19a20f3c0bb88e30eee038c2f384d11b2e15a46cf44d18a7e15a4268453f998e17bc6c544eb809e0f861f08d9b0ad2368a1f0c56d0ade36520a9cc770ad231e2027c89f02a60f842e68d5718ba33ac33188e31aa211f40274153913e054c1f0853f0a861734301415391c613ac23f85cd07c2054c332854b1b1218640a6861314dd199627585cd07c2180e3018152809f186402746038c32198c471847f0d1e29bc359814d136e488c30144eb87c234042e6815311c633e423d86630c32226c1fe8d07079e13ac973917720e61c246718535027e0a842ff881915e61acc678841b0fb226dc1b384511dda3bc40fe44eb8c32198c65185ff0d66260c4dc8cf111de13ac2778ce282a70f2c63b8c410d3a1a3c331889b19020f3c63c895301ae14649118153136e20ec41b86b300f211cc74d461598ee4b946c446138cce3b2c1cb8cc48c0733e44a98d8a8bff1a343478d028bfb0cf462b41c38cc6070a2f0c5e1186517ee277831b1a4d17e66998cc087c3227c1f083d889bb224c6d544d5855605da1f0c3e116d2173426a8cc51b2a17e434686670c321acc4c189b91ae623bc26e8d3525de151c6cb45f989aa152a0e1c0ab0385179644d8d5e89ab173424985e5079e238c64e817710761ddc2398e9b0bce13522f7c3871ae9179e234881d10f517965b485cd193a033441d93db01c6179444d8da28bcb3a6c066879311c6198c34686b3136e26ec93d88e90b02033c0a58149113633346c78da907fa3b122f0c89b11c632740668c8118e220ec41b87a100f211cc63d838718da11a4039887a8b9b227c2e645df9126333a2e9c89b1a0d173674c83e11d69152e44d8d9a84b313bc5d540bb980a1d945da405181762fda026c25900a2013404941438286026404940838a96425c041432b8d3a1db441f832a848305ec41f82408b87035c2dfc893183116ce4498bf48b5f224c5e945a9888a481a041c54b1f06020a2d3c8931751020e2a5808308be1a742438def1116223490c88371e7e159436c843106d620a443d45a598222fac5c3838717b5020e041843080131a7447180088107152c22f80830d46067c2c284c91d221a7424388e31bde222c44684e10aca3cfc20e8165071621ea2d1c45f090e37bc38d84a68b2f4cac0304595913630322bbc7a10aed164e4498dc28963222c258888c871f19fc32e42d999ca4cda127c45f05b20b2c1c7921b10f61124127824b1bc50e3e16c82cb071e391a2c0c68d211d043624281d908be129c453810c871f0e3c43d45799136224c64f4577890e05da2bac481256d15ce449889b1add015e0dd81b700ae058a2b2c52706690f8e43f887b0cfe4caa132c47b03c102d61a88fa304ca))) (q (ReplayFast.packedGroup 6 0x327406687a50f421a843518839011e080c1b5807907121bfc31885e70e061c440fb4259845e0d5c162933b07a633940a541f7828200c40fb905f20a226ec433829115d1080e0668c9d10721e943cb81d90b2a080c22e87991495080e073860f0cc61a2c2ea86b3136e49ec11780cd0f261e5c64e827509d6033c0a583d322ca02ee33180bb0b5d039e2ca804680df198c2ca86a300de011c74c868b0c1e039c02882030d6609649678649210a26e447783bf08de109a12cc1830f8641dc47080548407165403780470c1e1a2c74c866300a21acc4db922309862e6a073c54900df1a8c243806f15023cec23084a706ca371c0a1841c80df121c2ca86a30406118412c9073079e1a1c97382990f4e056c1aa80610e561cdc39c832f06620ab4721934501ce024c037810b2586145214cc2030d0e0f3c83986a30b2a011c30780eb05320c3c4708755041e060c5cc87a502a212ec85b8ffb0e6e1ce485a909b0ab64f32187c29904061654023866302862e64307868b172e2e546c0836708f61acc4ca8b5a8533080c8398595008e198c0a7829925de1d541878569095e29445f54299829e198c0a1830f0ad22f6c11ed04b17d5050e8bb8777079e41cc23081d7090e05743d28d23047a01e42ba82b10026050a12cc2031e76169c12c85950532011a187c60f0d161acc53789b708fe488c75f42998c1e198c2ea8a6f08fe16ba12cc595008e053c2d342038d461654023860f1f060a642708dbf07d2080c470841103061d9c83b42038c1e1a2c18782590ad2080c5e44259829e183c34586630d6629bc4dc847f11de0962187c60f0d16198c1878d810d650c3e4dc88ef1d850a667c180c90b2a011c243829908ba08cc8be84a70baa03ac2088183134e0c3c7d590751fea41b42c087e1060641f2187c151029e1aaa14cc595008e3e0c307868b0cc6169c0a785d50d660c3c537835508fa15dc14c86648bab15a42df416d82ba1e9469180ed00f24adc2ea816d0561015602a841b20e11f0e0a8814f19f109960a88264826715a409947bf912636ba354cccb1aee1aa46d04203829e11fc10187d511f623bc48d87bf195a32fc123833b05421144161852f05811efe08884ef1a551eee19d8c5e8bff118c9678649077d15de2bb860f0d160c3c35987a7136e26e491188ef0bfe081c0678f9f137e286a13ac2751f8e1eea3ded17d095610e41e8832e8f77224c6c2430f8c1e1a2c35989b71372488c477830f0bfe254c4498cbb1f8e353a2ffc89319ee0c6c654430f8c1e1a2c13a85ff1f8e0c3c23f8d4a8a47264c0e985228c7718ec35947b5902a38820fbc66320c2416c29586b281b7036c0fb43bf879e0efc3bb887e8f6334dc77441ed994e07b468c47a988ca17223cfc71702951e66350849310ea502a3c4c7710e4109a60a882688ee30aa401f87168e7715a439d476d8d16198c6d4858912a214646d1476b971213bc5db476782a2053c5cc4755a5ce20748bb81d708ba3ae47e9874f0de61f6c0ae47518d42124c54793a328160764231871d09c222bc27f473da2520f3c64e80cd0e6201ca39dc56f1b811cd689490bf079e01cc32487a525b11cb60a888330a7a37d423d8cb28c6f0fa427043d59b0e14f466f416588ca1724154848d06da07640b2824d0496023c06d863707aa052a393c40917ad0bee29e86ee83db074c2c48add03da044c17d471b9026388237bc731041116ae15686f6823f235408f864f0ed5109e5d884ef17050bee2d5842705f51be630782251bd518ee2b48da0853326e431d82988d3f0c6c6b9454b913e152a2cac6f9009e16522f0c89b1a1912ce1158b84809f013c37c84c8809f12cc37c804f0af21c6c6688eb5113e1782027c6f90d461614259871b09d21a7c027848f193a334410b879b0be21864889471f8cfe4e34071471b8df2013c25984310e33118c69e4713a4821672387c3fd08a20d9c08a8c3880b71024228805a8adb227c62044b38ada12cc02784ed0c2915b6259856d044e1be4387889b19011c3e35185790c3e2a022b6c4b3009e1a8c34e84910df2020c2b68aa9111615e43d487ab0b0a03940648fb711363bea382c89b113e320237fc70b0e1e3bba37cc4ed009d1bc662b84ef187512ce02784b3044a3a640798f3b078512ce02786a30d3a12442768aa911161ea43d586f109d2039425946f1809e13b435185850992020c37884310c3e03247db80ab1d9d1bc602784ed15521eac34e80830d96187c1b586f08def122499046f596f202ac5c941598ad20562379c68722ee3cf410744b3913612cc375c89f1a0d12ce03688e309661a3c331889f00da0f8437544b38d1e226c259463b936e26e491188ef25ca0c6c2778d24853323bc14c44b3936e488c9728bf285330c6c2778ce08387104425941598ade344a027c04f0386056414c80830c760d3e4498c0e82b3070c027834f0c3e0564117843082b3013c0e1834f0c3e1184041869d06ca2d845bb87650af24b6411980eb02b21f6c3f08f7520510d9611285a6869f020c3518a810c760d3c3518a8106ca18f64498b768c77121c34e82170b9e076423181d125b2222c457883b08920f5c0a9835c86cb173c06784870d3a085c0a4935103b2020c1158b8116f611ec1fe86ef08c6074496c888b06721e4c457882d26ba1124493836524b9185644d8c4c8ac3) (q (ReplayFast.packedGroup 6 0x654668816d03060b3c3078365042609664709076842701bc09e819502da33442ca8143059e0d940c1805482db45dc3bb90730d0e0f3c23781d7091a0cbc1df816c832b09640a1c13d00de1654243822f008e0d3c7c181431b8e2e745f4904b17b1050e3aa8142827b01bc259806f032a152c0ca806f0b2a0e0c09e821305c7124c35087971e364e8a109c2590b2a011c307806f0d46060c1b2907711c20c6a09ec595032a01bc1c180470c1e1a8c12c83cf0426033464e879728160ca43d288391bfe339403c813d08e618c417d4213832a165403783830d4609641e780470c1e199c171814f0712084c23492ef11c20cbc1b6830f20ed0e26307868b11da23bc91189b91dbe01443594383913e331218dc667059e183c18d8151074a227c6b9431b913e362217dc2fb20790c3e9b6838307a6023c9768caa8427227c10942e3913e3402167c89f1b310966037889f0a85065603782590dbe039c307859500de0d3c12c83e7032a1a8464e871d0e620dac0ec8463090e1a8c31887251a6e210c3fe88051dde11243c582a7059e0b8c4d38a2b03c5065635081950cbe0dac18783e10b5a0c6c478899311361c6c6db42bf829e02ea12cc59500de0f9c1a7871d0f4a1a841b584630d4618c430c829904b22e1214cc2991939096638e87a50d420dac3cb8c9d079e1ebc2318871061e20e4047814105f601e437f838920c2416c388825920a2032420c8fa712c20afc4e586c687cf0d3c03785950d46011c270860f07d22e141f388e10822060c1b2907687cf183c3338b9d029e02ec5ec43e1913636e21ead0890ac10d3e037834e878b101405d43a587de02ee05d831a871f18d445c436582a2053c67d432f879e083c162c6d70589050e343846f077e050a194c3cf019a32743d283159072023c03c85e6861f11a42e4871d082232743a9883d011e01cc2f3870d105d0bee08881131af90b163d2815c84eb135c26c82d084cb0f4c9d1421b9b62207c3a783a505c64a7210ac47d10660852109c69f198901be44f806e840f48940fbc44d08ee29a208ec7930d4d01be44d811d00de300208ec0b503b201bc242811d08c607dc68b8e2f22ee4b9c93f926326fa1c249a2878b04261d3c22483c501fd07de03781f704563b3a0fbc595023a02d4037875111363b3c268860f0d420dac26880cd193a12140ec8c1f0b120a2c10d8be283cb23b429188f0823b02d42ca811d01ef03dc230848503b2033464e940b1c9a1cc4457820881ef345c24281d90d42033464e93a31c9a2a3c39883d30ee2380c95d85a301ed0476037811d0456226c13a411d913601bc2ca811d03ca1a2c30786630d9609d427788ef137207dc35941e59b8a33746a187650b3a370208ec06f09921654023860f0d16198c35989b90b2a02d422f80cd193a1cc424281d900de07941048443139902d644d806f023a0bec60080b5044a0f0a05ac3c30b2a011c30786630d0e065434484c90d6626dc911814f14de11fc23e82071136033c243917725ce1c2423781d717e62f4405a878b0e9e1d2c9e98315097507de2b4859283db0fe40acc8fd128604ea08ec06f05f6047403685d300de165444d8ccd1b5a0f840a7860f0d1e075433186b31f8e29bc4db8d79085a4bbc3b6411d823a08ac1128440823b165408e889b0b2a05640f682c50ad21a3c368826525de1b740fb88fb11de2fcc2778a5107cd099631b8264858b053c307868f0cc629bc2118b8f0cc61acc4dc88ef058a2b7427792ef07cd07b62ca815911361a3c3318cdd1a860ca427788ef13721cec3594159861e047608e889b02b2329c307868b0cc61acc7e389b7137233d4477899125de07b2187c89b0cc61a8c27084d1061e159c0a783e90da2099497784110c62060c79b42658ad2099447888e90df204446c1430f829e183c34786b314de26e423f847d11de2fcc20890970c050bee0378430858b198c35989b911de3f1c2778d2e84eb224c66f42658ade15a433186d10636360a0fbd2e51b210796477889307a902ee088855680df165403781d90d42033464e8793105a02ec0fb8cd104ca08ac35286af28164e8c6658cc7019e05f40a484eb130226740f285e31992161c1c7426583ee01bc06687a50f421e5c64e86a1092609943be912908da1cf423987fd00ce20a43cc88a70e222a6402142658b2a01bc05d861903ee334464e882d019a1e943d087970cc60bec421827508d20b1434582650ad21acc4db89b9127e23bc2fd85f90e5a32f2132cd59198e35d41328d8a85f718643318839011e01e423985e7058a1a2c17d85690d6626e447789910bf632f438d8cc885f7331c6ba8d9f0b120a2a162cda10d1a1aa20fbc06f0176327441680cd0f261a840ec859503ee08ac35286af28164e8c067817d029214cc3df84eb130226740f285e30b0e19742ef868109b907de03780bb019a1e4c33186190a661a342b485590d6502ee2ca822f017608ac7c187510ddd02ee06687a5193a16540fb80bb08c60a664218275819a1e843cb8c9d092607643fe880522520a6422440bb83ee039c307868b045e198c2ea86b3136e49ec49f80bb04e90a66158865b0f3d02ee22e8c9d105a03343c987970b7e16bc05d84eb058a033c1f4814b029204ec2d942758c1e198c34585d50d6626e447782fb0407224c5f241f781ce183c345822f0b2a) (ReplayFast.packedGroup 6 0x3bac2d340b5913e0b3c33182fb04c208b40578d050d1e02d44498daf0c824bbc6658da704420aec91189b70c7502d605a8c7c859f0bec13082ce85f714440a9854884c3098428842f79b7a0f62155c2a10676464a130cdbd0a9108c606b8c18807b035c01e422d9782224c1189261046202bc155822d044e08846b08641196508b66758cef045a0982155c2f7015e143c17d82ab25de227c6ae8d5b14a203ec6a8450f85ee054c15542fb913e33aa10ac155042909863208ca0846309841188c59015e33a411288931136353c6a682e79dd6050a130c231113e351a118c0af04c20b9c11882fb187e224c63492ef01f6054c6308c5b14a2318a17dc23105ce050c77585ae846316e424a8231016a0bea118c573033e121c118426184c20bde44f85e484c309846de82ab913e147a130c89f18ba01bc6ab40af815e227c1308bd71f060a2644d8be284c30984057889f17ae0a2410142618d4202bc44f826116ca2f5c09e800f04050986057889f1c9a334428d40af815e124c90c8261015e0bdc155416588ca104c0b242aba09a119415542f7913e098439e83d884c302bc2499219113e143c44f826107b108c622e80f186ba12a2057c0af0d42124c0ec80f101060bda078c6a12816124c39093a303b21e6411887170b2a11743a38ce5019a3274254873109ca16b41ae87a11dfe26f407841858de23222057c6a10926227c0ec85bf1d6a502c9d18a8f0f32119c0578dff1d7216540c245bf8b921a8424981d90d46502c9d18a8f0f321c846ff85bf013e0d7c9f284e908d23ae40c285951a161a0c74d85ea8557124c0ec80cd193a149c39882ab0411172614c85488b7f020c3b845ad9366502a2d1c469196d00a601488530ca6229a238c4710ac505960b280de8b270aa4963426188d20f3c130458d8c1a011a17cccd102790bde3c493a2850f1ad4277420583aa0534143820505f20bdc495454188f215022b1c1d90926033464e940b0ac64e8a0f3c7a703cd153e1b3847b1c2a153a2c5c47f2245161e52493570e121fb22c0d12d1f821fb22bbc9ef058514fe9b4853e8adf101c8084565a7b61b5c92f4285850a40322afc36704ba171c0aa8d108a83088c2a041078abe3df48cc82852275005621b81068023005400881888ac722bc63945618fb603322afc55f04f20a447c4455fa36209dc7cd419ba07a40bc0cd8f4889ab10fc26a455b8e6200ca168c64f0caa0b443d1407d80fa07322acc2eb05da1c4421f8e40853303ec23480cd02a61e9414c43dd886e0f721dcc8ab12820ee2239c3cf193a03343988472856b114449a82b5115500161e782c500090e3e08881b1071e02ea2abcf3d27c5154e208836d1d8e1d1430d872b0dd9150e08c8813227e1da2144c2892815102e9d183d319390e3e1c788e4878305541e085c684ab4b9412a8f0511f62124205444d829a0ff406544339a46374c0c0440b926a04e20fcc14f0c2202ea0f5c1d308ea11341b38111193a20b46fa81e11282250c31c88ef126a10cc0fc81ea87e70fcc20587730f02205c058815c8a7f0f94896854c8a6b11a4094887f14524ad226dc76922c6148a1f9c5ed081611cc40d87ab02b903d607a87730f02136c09f881907e503d63418edd0bda03d440e87ab02e10e3606b87951cee0cbe480935c811f1dcc3c0808e862b1e0407a43098c163c32168c12911150136237868722fe013215bcc3725aa39da152c3cf02b64b3c3248060810302040e442a3856e0a8419e8939123e2ac41634065879e0192130c15304190196258853502ee04fc40b87dc800b0f3c23980650eee001403c4207840e254a106c1d92816124c64e80cd0cb61bda0a9c38d02a503ee1e7832f26da20f418a403d86861e542b585190eb619bc43781d50d2a11fc6e4856312fe261421282a3054a25dc4f4894d120624b4870916118fe0834184803d0dfa1fec07d825f04c20b42299c83307f6055461b926f0275148e2298de489d7114c71988131ba11376719912f0ed1136699592be89af135c9338e3289af046426b4131824a04c401644d790260ada258c62108b3163c38f43e78c421e72002c08f00090e0e53983830e890a2e2c4860905150d3e5b9834f07cd043624285650e964d440ec845f021a12c21a7c34f0636160c538434f86360d3c15cc67505710d3e5b5831b09ae0404023834f0dca3c2425181d916de2d745b092dd007627cc457871704622d921a7cb6f1f0637e45ae81d308b20d3c2c48b5f16da2d8c5b086930a7e1d9449192e289af018c5bb431b96ea018c18d44c186ce046432244b38ed244bc80f445988b6116461843e787ce2da2125c24b00590f9e2598b73112a0f9a259cb75113a2da21a2c3450bfa32021a2c345067e3142235c469024d110e24087a70f7a056a220c4ab118208ca216c9030a7d108e047823487f310e415687d280bf160c02f43e796ee0a4e2c1928684eb160c95e40dd872e0a4a054d2db01ba390c2a940a791f623fc47789e9129a22cc1938e110b16163405480a70a5e1d843ac82750abd0f860558b4309dd0e968258046871300c481d438388da1e0c381888086cb101c9b3434f96ba02ac5b0432996ea0c6e4488b7682032c7434c92dd03ae19ec7d781011f22086429c85e8861f075c23584c085f7226c6b24213832a01bc3664195827a01bc2ca86a30286))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc2e380c6802300440244331867e0e32151c44b24c649fc051810905450c9623f84468267198c099432387064792040c62d0101047e209811e8337065c0cd431988a6150a18ac79709d10c1e22e855285fb115c1f040dd942a0372173c18b05cd0aae23d82aa85f70d5422141438316050a17cc66b0f690b4621d82d0858b1b84162403583b200d2036c37900d9003e1bc800e817302e42c9406f8a4201ba09ec18b02790bde2368dcc852b170414a42dd85ba2e4a061c62d09963b8c193810901460bdc2e5870901850bde31685cb1a5a1644412402d809648b401642ef848e0d248a242dd84422dea167c2cf1d3a0af478f42cfa31e3dfc8e542618aa2051212ccb9704422dfa10bc2a10676048a109c451048e4602108cbb1044e2e4a107cf7b008d048e1b383ed126100560ea81550029031e2fc8d888187235c94740bd8ef611ca05bc1d3002b11ec1b3868b07e21834419854f0776190c6324007800e123c0ec927f0d0e030c23781230fa60ab41d54007817a001c0af80b7018d001e247837b042e048c003865100290826055836707e213aa0e1c2470f7506561b383f109b506163fe8e568303121c27084171b8e03ca0a3c15517d504a623484171ba9047e1b6816b026203be0ee85aa81cf032405040938ed6301a027c42717ed006e049804f06f2006c07381c30e0a0d4c08f820e81cf0de400d804f0126425c3db87048127039c027837900360604049819504c1024e351819f012613a2073c04f06f2425c00d40938efe0c8a027c3790036013c0ad92cf0c9219443d380ef032a16540c08093041e1b141aa82091a6e1c943c781470fe21cac95284fd0a0e17140c2409386f2006c02792cf0c92056c0778195030211a497782a510fe21f439c87571012024c0738dbf113e04a2049c7a7032a16546218c3d188e3124622889f0b3a15a46208c2f06e20d5408483310126390c9a2420f913e0f2a104c3551fa506164498211193503be0278dbd0a92013c1bc8d8d0035013e02780ef042615e2077c04f06f2006c23480ef06da35ac24882d127a61c14379813c81df013c2ca92ef192606041bc801b01de1bcc73687b081df04f410486150d1e27dc35989b911de226c0c2404f886206041bc801b0d4611a497792d30d060b743b9820f05de03bc382804f01ea1eac318911d02ba3ba40c1872b20ee446c0a6814f0f72364a077c68308d221f440c837900360bbc16e92ef01de1a8c24184a71ad20e6c07a8a2b04b218c488d90db04f2432a077c18106f2006c35182f7059e1c14274804f08d24bbc969868305ba1dcc10780f50f5618c4077911d02ba1f040c19077029e05346c942f785de18642bc42efa5de03d464941578d16055a16ec6d70db20c52167c4831295096618c8cae84371d9c98042098cce198c61a418186f2006c3cb8209030217441bc801b04b2117424781d9019a3274189821a8563159c97542598d461c1427485a305f108260c085d106f2006c24781d90d4609640668c9d0f56502c192820908d213a212cc3790036123c4a5421b8f5608220c0c3790036060422e917d01ce011c218818108ba0de400d86830b9e21f422e848f03b2129c9d584a8830306041bc87970035060602386a309d2168c2ca406d801e08b4057806d003502d6216858a80db02d4036845d090e129c20880f31b8e17440c186a301e6506c9808b6716ee133c419863116de42ec4078725127a42e2036c181044e02d403684cf18f61c144498c8301f631c463c80d7056d060605a856d090e03cc6e386c4816b3a6422e860f044a17443518487094e10440798b990306269c267815104ba18c484d401b801e02bc00d80b50301084664a8a5118e90606243845d0ba203ac253841103063dd49808ff4816b006c22e82dd001e08b4057801b030210c405a8f83090e269c2e88183029e03ac8368ff506060b3a0c0c0af001e17440c1822d003602d40a7860f0d46096205ac2e9042217440c1818105de121c4d38f830afe224c67f8d15016a339c23d8151128a0974150833b12520c1c84c418184224bbc0c04211832a01bc2f041818ba21a8c31881830c1e3bac83b8151113633f205accff02a220cc323401b913e02d400d800f015e3104094c89319064bbc07d8c7b14a231c205ac01b113e0bdc0ca401b89ee1c1400d819f04c1006e27b80af016a003c116812906be4bbc351821100360d1409e86830c1e123423485d10c62060474a8eb910fe023c3b984331111084697785d103061a8c649863120ee053c0aa889f18e106062e886a3192618c40779077029e0d12094c0af009d006e246836d08d2174435180ef1cfe19fc6d88eb90e9e196c15890010036008c0c082110252023c17e83d10435084683780010422177449790ea816b11a400780af03ae1a1c02792e722ee207440c80b5091a3ae40f4874f012605741ce8534816b174435192ef0c62324c0c19077029e02d2130c06f0a9502d60aa8bf3114231c2027c89b0dd5003e023800f016a1484930804e801f02d4930800f04c10aee4a993d5046d003e2ca80b508ba02bc3518083001e0bec1128a8124da1b2434282bb24390bee11685951dd6020c34e92d90f260b3e4498c19177e0cec879400f8b2a1a74007843084c302d40578b9d04c2178434e800f05dd0aee22e84870d3a4b6430984a684c3) (ReplayFast.packedGroup 6 0x2eb2079d0d925de2eb2069ceeb018200540a984ed23f22f6c5cb8bd9023a08b2063c09b1dd6031c15980c1098e005406980fb025208b430680f316f22e7c1438b9c81e711fc26380f3095e1624087821517d5043e528837081e73b34537833f028d034e00a8b7f17b618341438bd8818f0304263801525de01945bf8bdb17b20e0c023409b8182026c079801b0129030600a8797015d026e9308095802a080a03acf0b06ae10fc17b405187d60f62013c23117a5005600a8511002a0de4243802703b2327406687312746502c1eb843108c613840e8856308920d6c04192bb1ddd009e00a802700a201d4862849880eb014484b801507860144013889b09a21a2c0cf801517a230343068133182d0146243802705a2118c00a837900a213840e8807509321a1c9739177243a498c38480ff08921d3c2948313097610743fe8391105101d635886af08c61a8c4718f9d150238e4715868725ce45dc90e926325861b4c1e589b500ea0ecc147818680a3009c00a83c300a23b3c30f8047012a026c30f80472442506c00a889b16ea01bc0a78409181a0fcc60f86610e3604541cc409588c6121c00a80f080a300541e1802706f2199c02884e107d21074471941b008e0afc6428094814b307c1c38bf280a3118c00a83790d4638ac028804702f21a0c264858501a6226c1238bbc80a3118c0288015012a132496987810ee6026c20a810f07610256028868f002a025404dc89b20962fca04ac6670136077c00a8ddf1136173460f83f31819014600a941d0cce077c347801500a223ec91188ef136e377c19380a31136173460f8c0d0cfe0dac32982b102f21634359405192a6226c60b402788620056013801506f2014423185630d420dac7758463019a32743988797045e020c1ab916522521df495d855905b2052a028c027019a1e4c64e882d0f2e005411780511f064e8c37785af0dd208ac31e816701290146013801500a21b943744051804e1e5c2d780cd0f2632744168051012b16cc1ea825280a3009c3cb85af002a08bc3778ecd019a1e4c45188e30c7a506c29e88ed124a04441508453080a0cec12383c5022e0e6a013c015004e3e0c358848706f2014404a846324fa38ac05280d3048e2e4a052c7e70fc216d204ac5a700a300540138f83090e0de4028846324fa13846df83391c56025405b816d08390256075822101e60b745c38b7d1f3a091c22880d705422e0470f812280a3009c1108225002a3e0c24386e90c7a1bbc7288f3b082a16bc0758095134e16cc12e8e23042d009e0288015004e0b9c77580a516ce2d7c2ca83a4814b00542638051004e3bac1bc80b7014a2e7c5cc8b9d16f20e1c5d090d90cfe1c4c5c940a586f2005405b80a5018e011c6df80c0818f13b40328bc316fa0e1c5e540c1a0962f0a05bc3cf08c6121c34392e722ee0e44942932b0fb6018425d40a5802a3bac05b80a5008d02de00a8eeb06f247e403287930b4a1a9c29b8be8814b08f44a988fd12861834694813317d1026e47789b90c1a1aca028c01511c6055c01385ff05ce3bac028941b01362d7a028c01511c6011c0ab802708c617fc0028eeb082a39441d89165067202940288b9f1726126c5ce828716f102965e5828b16f901460288b87018e2e12028c051014a0a2c5db40a58542091c17e40518516301a013c01500a20bec2d381d5002a01444718047098e16bc075809508fe082c47d88fd11de246c47480270c7a050c29e86ef08c21a1420286f9021207fc06080a30dd211440e1402791fe24a447d8015082a394400a91650dd21bbc22988ef1d9a07c405282a109de3b8c48d833b048e0c2c18282c30f261c8c11d825f0e924b6401386490ca602dc43787631c2a0da417a40b786f2303c29f856e81372dac5b1813316d9014600a85b30b4e026c0ad84ed105a011c71a805107d2096c0f3409b8b4e16cc26385af08f6025410588ff1252026c15586e88137169c1a284d0812b170c2d7405186ce11f41e0401586f2152444f801503b21e5c64e849319a2014475a93a30f32228c98a814907ae011c7048bc517062f9c05b8bb080a3152400a8cd1113e2fe45c1805117f619fc05e8473210a2fdc3ab859d176101461458387008e238c5f340158a920f3c1bc8015091a0b1416880511d52089c931846f22ee41cc1798529256e01e2028c01511c6227c2a480051b4e011c1628b9b17f619841458b8308de2854152805107c1005644f854906f22e6c5f3842d1d320254754822724c609148ba868725ce45dc839809b265601e410887ff002a083a216c89f17362f9c23e83672096011c26884ed17622f145cd81d517f2130c07580d711f6386c70a4227879e3a641138ea922ea056c343846f0b2e4b9a1b8cb9917da0dc45f443e3a2521df43fe83e31085109e5e284f51735094e1f6825287c31a2c35989b72446130a1ecc44b1a710f2e8fe80d305223e5a113cb95044e2f121ddc17d0cb90eae3c08773027d0e6e6ec8ee2871b0d9c150824704ba0fb47518de8842f114410b43838c1a0a1e3338286866311f4198437b8676091c150886f08f60d9c1f6891910e637a21b8c60702650d161f6834486a710241c7434588fe157a19fccd30d161acc53789b71372055491188ef12a6354c1168cb11aaa407c68f407b80f63272063c60d026501264db89b92446)) (q (ReplayFast.packedGroup 6 0x245c48f829d1cca0b0c04281b9053e4b4c3418781003e11244148377004600740818080844b0d441aa84a1044a020c0b381c311221cfc05b887b10fa19fc34181870372155c2c288130ad647fa112c355038608541aa81c30e7e105c1a8817909422c6443d887d02ee1a0c0dc80c904ce02ac7dc82219a7a2a0210ac891016d08464ea92c121f9083e242851d25ba159433b8699090e229c10c86bd09f615320fec405010501a66d98069037205e43af81c283f718bc35e4121812a088c0ab409f813e02dc041927f24c604240518121016a36fc0e181fb02f200ec20e891283f7079c1a48ab12329048604f80b724c6028c93f810903ce020c1b383ed015e43140bc40af88a20a8419d824706fa0b0204fc0a9013e055c23081fb007603dc0c081e708fa0754041848722fa269c48e80ae813f020c0f380f70302118409081870d02121c850881107de11541b38381013e24cc023893f0d3a4aac4b8412187de11544378367022a20541c08933015211f40ea81fd22fa02d41508f8302f103de117812101ee0e14096c0a9016d03de023800701ed00f6096820f007a03ec07f420f8182025203cc8a30af601c403c412d812a0fdc0f34071800e04b4023862700e1082e88d85d9221903b6716846f04e2498a043c58f0cf21a5c13980e3096219743a68087027e03b44fd873307cd003e007834e8407003c2b841f1801e21520f4c00f146d079e0078bf08387003c61441b9801e302a0c3c00f183906060078ba482f3003c5dd4177801e2e320b3c00f1829055e0078b728297225460041478cf648d405c41438c460b5209ec6170da904ce22793bb15c104a61a183411801048e2488a22823f1e5c672411d82820e2208bc67b0b3d029e28c80d70d2619cc43781d3014e254a048c155244624fc0484021867a325a000cc8b00420002087c10f0b5211148f88857242d043e404884b088a482443191f28173001c02380b900f303fc003804722ea4b9c8bb87090d0e4cac23789e500c2498c03c817715e612449ed40798d3a0e5c03c4017801e24d448d8be1002e2eea079c00f17fe2eec19e8bce807b003c5f0840317fd00ee01d9097000e011c05c800f0076487c0038047077a187c7c18c0b146e2f3c6158ba5182a00f4614403b800e011c01d80b98c4a1a5c7c8403b81fe003c343908501720252003c007007634ec0798007252a03fe06380b681e7190400340ef8c5e389a072c8592411037e3178a5a800f001c06dc62f157d027e1b383f11ce634a2003c00f17c200ec0038f3b001e036c04f800708c20e4425e83e917e230a460e8bbb06ce091c22888331026182439f837f13c621b206dc03b212e001a04fd221000d024673b88bf076d001e04a8895000d01e634381d725ce45dc995853b00f1001e01d809f0122001c18a409f801e2e946158bff013e2fc46948947134245d461b8c1c813f003c237868700760efc05c403b813e040404f9295013600ec5f2889517ad031e44a8094813f00ec041809f112a498404a409f801e00ec04186411855025e0078ba514a22fc2041c00f17c100ee2e88083012e00ec04f4097812e22540634097801e025c041822f17fd025e05480c680774e8c01d940a80f34bc403c403b957e00ec0dc809713d5027e9d1815f0926502c33d869b03ae229c39090c9013e19748d983210b31031e06380830c5e3e4a063c00f0106334461540838106225406d8275018d036e06d8094815f003c5e78c1d102a02ba06dc00f174a0e44230800f179e307460a8f9d01ae0adc5f840d38cd620544c889e9055e16c429282c8818f031c080808311223002063c0830153003c4488c288107003c04180a906f22f3c14a8bd28107020c13a80a88107003c61580a9010641cc1e7800f25ce45dc3848809177611bc343837903ae45d493182a3105214a45f8848d003d02a604180a9113a30b2054c0a90106030600780b9913a30a205bc00f185502d60078bce815f003c5dd8bf108a20e32041c0af010602bc2308f9d03ae4b9c8bb926324fe03fc0f48ad0815f300c04a80a986f2026e931917525ce45dc384868703ae1a64943932b13ca20a407292f10a7227ea04ac00f17fd020e0078101185501d603a841722c901be232841301de047c1b680df02d6092a036c0b9012e381a024c37301b5006e15383510151003e024889f0182003c00d8b9a801f003c024c01b0a2100560ea80b4801f0054037800f210a1924967822d08fe197c100801b20e63aa404180470efa44a41e780950b1a03ec039809b0f4a05544438a6f0e56159c3f5400f801e13b4023815b105a01bc04a8dbd25de03ec2c6809b08fa055402486b1164212ba024c09b02aa11f404a92ef1d92080400d80491d3229ba007c06f003602546de92ef02a603ec007806d0b1a026c02486b1113e29445fd4049812a4bbc76486410091026e00d889f17cd0126347820100363aa4359889f0091025600d8015113e2f5a037c549003701bc04a809b0302498400d409b812a117400a809a80df01bc218409b9a7a02ba04ac06f002a0a22037c09b018e025477580b7002a2d940378bd8818f026c9308f3b00d9026e060801501363bac09e80d3018e006c5b240c78136030406380d3802a060412c40c78136030400a80d3008e031c079810f01f61cd45d78b9314a22eda087c0151f06) (q (ReplayFast.packedGroup 6 0x3d2a071c1970336038c0c781a520ed038e7b381911ead021e448801880fb035c840858a80571024731401980fa30b400c8ba7038633445c7849308d62f8c04385d1048630040158c1f051606541148102810f070c03e8c2d00322e9c04381bf1801021e023807d185a00645d3808716ea038c227810d0056307c00c8ba70452032c0a493a2810f070c3128086821b00645d381c307ee1034081cbf320d62dd2015c02b010f070c03e8c2d0cf2006479c8ba68057070c00c8ba70d3618ac30e8b75008e040c043814902a200ac5f94103838600645d3807d185a18741218c010c562dd41148a4f171d021e0e1862b16ea00645d3807d185a18741218c01081a011c302869b010e2fcc24589f5171e222c235882d17c60e3c31980ba810f01f46168019174e021c071ccd1171d021e0e1862b16ea00645d3807d185a18741218c01081a19e456d92ef177a07ac5f1407d8296021c5f1881100fa2dd400c8ba701ee2e3c088845b0ce6070c78484a300ee0524438869b01c62fcc09c8933127624dc49f88b513da4b6458e828d03e60924398882d014637d423d8bd11bce425c5de8db3057a19dc35e85f11e464a9435d40e3810e2f8c408807d16ea00645d380f7171e044424281c31e1221c458e83d30956129c6f3845f177a12e41078c0c81a740540234087803204345d3407d80322e9c242807d24322f8a03ec1c300322e9c8358bf3077a011c07b8b8f032a0c7460f40198386021c08e807d16ea070c043801903aa038c0238693020630b408b86770cea303460f81190b1227cc0698bbd1282117c84b8f9d17a22fcc9cb83248207040c043411780fa2dd40e1869903f5038e03e8b7503861a5c31286bd00320de40e18675010e01f45ba8059104e30b460f8677181a27cc5de845f102a189484b8f9d11b62f445f983ed04ba0d9c8d78523109e0296499893f04a5021e0718047180201f45ba801906f208040e180b9171e4c3444a8c2d11c6021c05240e383861a64600807d16ea00641008007171e4c3444a828b185a307c33c82de80fb01f4616814b01c6011c0a786930032070c0808b1d171e20b410e861106a5038e0e180e31802045c08ec101171d045e4718bf3029a11f40718c0100fa30b400c81c3043a19cc0f08115905a2c72071c22500fb062c00c83790386040c60082230802045408b80e30836187403e811c822f04545f9814d00320d9c0b881031802100411184790896062c0ea8201008e060c76f854102e6396c47d846d056a2ef208ac01902e2040c6008401044611e44718e63008d038e0e18679228101f6237801902063004200822308f2112c0e1807d183e045430b826304a2045c5e88bf30faa00bc1b3863f040901f62378173008e070c30e81031802088c00c826304a21164071901317a22fcc2b3802f00fa50920b9c103180200640e18edf11fa250c694825117e505c6084811124fe2e3a081c0630385016634b862515a500665f182010386089c02c81030032300458e82e90ffa4e4a00cc1c3092a006202ccbe300b22dd49308c01044a070c5f1805916ea498460082270d3219e4234826310fe207c40e825117a2307c5f98a5107ee011c31286b90ace01f45de8207182d01f60e18699033e1dd4606813f0a12305a02cc22717c6070c0c5807d171e19ec08084671802103408b8895185a11ac1319177103e094421e8bd1183e2fcc30b805911fa488c4748957036207dc0848bbd03fe0b9420f83a2822f070c0a68bf304a2089203ec11700fa05344718bf280fb045c11381c30d322f8c0b98bf307fa01f4600806325b22c740b88c2d0ffa2f4422d80b10d5a208460f407d838601f480a8c1e822f089c5f1804702e62fcc5288117183e300440f822482e705cc5f1422797c6089c60081c324c22dd40808b8f043a045a113c1c317c60884112c8951859006600c930d252a2dd2110c679159d05ce0e1848d08d630b408b814a82e304345d381c3163a20b49308b75029a07b40b84117821a2e9c0e18063185a04045c7845b24c22dd4243869908ba0ba42538bf307d205340658051183d04360e18b1d105a1a6496c879324c22dd422e8f09094634f40a4823305d2033c5e8833917e6097471886468207070c34b810318021174080926125b22c741198b8f16ea1cc410e8ba71e1234f40b9810d06b9040e0e1849500322dd494a904d261900660e1822904462e3c5d384671f5a045ca058019274501660b88c0103864a545ba810300b105c69308b7525ca040e34a8c16810b044c1704081a0924b7203ec229089e2c9a028c67504fd00be0a6822300a20bfc4ab863f1d4d008e4c4807d2769007e05a801d86aa070c00e846304290076a13835506a212840e18179003a1d5c034875d25a602da00ec35106aa05e40e184a109060ce401782251012007420b838b073a055c9e9801f02ee04b4977881d0892061c189866d0226008c41a808111e208842a34081932648fc0b8804680b7115c49082c6804705dc0bc92d3037203240558fa8803f371c10a401d9012070c1f48083048e114444880b7003a05dc931927f0146042411f401d8106070c2418891016e11441238809005e00740f3841502ae044402d8939123e399416181b9053e4b4c3c0857507e63aaa00ec0830386224405b873f08a2091c404802f07d20ebc109841d1272) (ReplayFast.packedGroup 6 0xbc041802908ba00740108181006a079c2e3883302aa23f44a1813b007d00d61748028805f011c014801d004206040bb802f016e19cc44880191f0600d40fc8156806b05e40c080472096079c05b881106f2105401a80b5003e056c3d385810b0e397201ac167016e204433980470516061c1bc818103d2254c05388fb037223bc061402f803a05dc01081810052118c82581e71f3a00fc72f8156805300740bb80950052011c44e889501fe006402d80fb000a020c14581868053025447180ff10e22274017401d804215ec0148035016e016c3d7873f003900fe05a801f205900760b381e70302121c0e88e39003e007412e80d7134e03ac81340358042060401481e708fa2a042bd817710de116c1fd8035082e020c4088487007e02d400f909702f222441238019012213b4023403f90de085c0bc8f83015100d60f3803524c2020a01ac4ab003e21bc10b8e3f02f100a60108a810af6105405f80210af612045408415030205dc05a802902f2115c15088cd016e19cc01a845d010620442558339080e091c2bb876511c606e4023816701d60c6406b81870cae404201ac0210af63e745404029804215ec2408a81082a4a02010c0970206008401480790f3500a601481790042122c0818097007a07640bb806d054e1a84a058049025a00fc0708797008e059c041803500320a2c0dc85850e7e061c2b5867f064501b604b8191012e025405a8477005205e4010848b02ee113c01e849d12ae256493d88ef0d42502c07f80f3019e006409081870482011c0b38691072606e43c2806c8243113c3368ae11bbe07bc0ab808302120592079c0ff0e7a00140418ddf030d00a6010848b0206025c01e809502ee0acc09081570f364d44023861121f618c409780b501e611dc873834d06be158401481b8825f025c090803d0f36040c04a82b30f2e00641a5836321cd0486451802080ab225405b4021812e025401080c102ae015407f4021812e025444e802101fd040e04b840b012a225405ec89d00b5025e0bb8097017a327413281031122006422d81d303ce020c3cb80b506f61b940bc41039122006406687a1193a1e5c24281d908ba105c2088157108e08cc7c193a328161e644de820d0be2046c4ee86590205047e22d880f046e185c47688f10366249449f88b1085e0a5c43640bd812e02dc05e92ef082e10440c3815703ce016c30b87af0e7e38e464e8463090a12a438c812f2746007c12e88d1235902f605b81d1019a32743508463090a07646f385632452019479f824f267d025e2428097119a02da04bc485233605dc448801922ca05e464e882d0f2e02d4350886f03a6020c04b922f2746079c0a48c98812f020c4088177112200648b281790d421e5c438848502ae044420484b9033606e433e84ab0e42229c2b08eff078d01b6036872080eb18940e440738d2a059a032d3a300ee502a02dc0b7005f00bc00c815700b601d40ab8065082e1382032c1791dd606e423181e70106027c2288177035e091c10481870cfe486c43e87571012460449c891f25c636fc05a405b805e055c010c19700320084842867f030e44a44048177012a079c02d857b012e0ccc041405b88da327439e904d07c5008601e81e70032016c0c392ef01060d9c0bc809502ee113c0e9847500ca011c41983ff03021e5c05e8473016a03cc06481af0eae1584700802080b705dc04a81e70032047c40483cf00b60ccc0418073152e025a02dc3cf02ee15ec82686a1008e016c0ca8082823f05e404a8177007a079c23a86e7037206bc26b808308d221ec43e876f0c920d1c2bd805b88d2054c967820c805f0064017805b016e060402ac09519a205dc0c5879b03ce0fd414c940b2746047c041841b00a9016e05b802f0316006402d8299030102be6fb813880b70064017805b1dd6118c0f381b9013e020c0bb836707de044422986711dc623c449b8381101244a443e81790cfe1c3c0c3405b9dd6118c0c5917d0242016c0f380b502f2027c04181af02ee0d9c1f78111015d04860e286e51501016e977846322fa3bac0f381b9016a06040c380f7090a1b9433481770192252c2538179022602ac19c812f0542016c12e87571f4a0e74777402f803200bc05b8dbf024105d6100818b150249fc973809f073a1382090c1210402062c24380eb134e079c1fe80b502ce097406b90251ff210740a98182824305340f3402f83ce02dc017801880ab062c0ef8111073d00be0a6847d00aa02540c581f108fa080409080b5012e020c20d8367089600bc7418204812f4bbc0a98187012e011a02ac18b04020484276815b008e060c4168055155e4bbc0c3409183aa0d9c6f48213053e0244499412d82f60cac46240ad82ea02b207cc40917c502fe179801f095501263cb812c806b0a9c01a846d0f0a230c1ba80490bda03e405f8337105101c620980708327064c7a941c382820bc480c41b1843a0afa0d7c1b9015605da0d2c89517ed06861e686bc8337209c0a08031263241620cbc6410171064604a8341016903e66f6881701f1063e8f791e50a5e3f920b9c1731e8a409c13b901a82e705cc7a182791e8105ce148828482e32104a1f414b8c960eb2081c9f102063ada08ec41f007e108208cc1af23c5045e83d8f6b031e40fa086d1df23ce14b47f34103834206ac7a68f5104f2)))) (q (q (ReplayFast.packedGroup 6 0x52042cba117522e745bc8085172502e600b848509463c243908a8f02363394976809d0e2e0ba498c8031104e3d540d4819b094213fa049c047002e1afc33d86c10c0a003c04980b9090a128c784872119ca4bb438b82e9263200c44139040817303245d08ba9173a2e7c5bc8ec300da21bc34880b91f6d024e00b86931ce2053c47d88fd11de2674049811512e500e601c801680df122403740bd8d32005a051ca5b002d023e3fe855a80cf005c05e804701ee2fdc0cf8bb100ce32dc1318251121e2e6c5e28be700320cc45fc406781ee2fdc00b80bd008e023c2cd8699086a11bc234887711162e0c5eb89e52656137403380a326bd03de05e804701ee11bc234846d17062f5c2598bb081ef005c05e8047024e098c1288493178a2f9c5cd84f5056d02f600b86790d32008435e408f802e19e434c8879017a4b9c43e8bd7170610d4236888b1762023c02388e307562f9c1048bf6811f005c33c887d08da2ec434c843511164b9c5c180bd17ae21e426e819501562f9c0478bf681db117c7ce40a7a746033464e940b017e0eea025c01701da03dc00b80f101be03fc044808b082e10540dd81c70382042424392dd00c62c7407a8967008e4e4c39289d10602201464882570096029c15684490942078c8ed88910c12350207bc0f1082e005c06f8be30e7e03c420b8017038e1ebc0848bdd021604a43608417082a071c2be80f71a6e1c94023806301021e1c30490970d6e480a094c0f102432c7400b410b8a161b02084c017038e4542081c0df002d03fe0ee81db009503ee37b888c81e3005c06f8017038e1314078801881ef06ec0e380f58d2e1b049b284f3120903c644e80f081e7225460740f198062244076c0df003102de05b8ba081cb1b0400b40e3802e12b484840498c9a0122070c129178903761059078809b23e402640978452025a03cc22900f103563ef817080d31d5c034407d8d2a01f2063c21d0899005634a8014818700dc10140c181ba026e94a809a817f17d41d340bd8442005a05dc46b002d02e633481e4804f009c5d440af843a044423e814d015e18cc12a40af881202bc05d884903c102de5c4821f17f502d61e485d90bae428a000c0011fe102b62be80168153427c1e485db2385029e153845f0906112204cc5150a2e15f408540958d2e0682041c40d0e4d01ce0eb81d9005f00bc5cd821d1705016e0e4805a80e314bc06a40558cf2005a026d3af13820cb201fc6110bdd00e633b8038807b1a6c00b40218c46005a00fc4a3003d007625a84b6803704347f0852b1fc5005e00d80170042055c00f803d012a005c00d836d003a119c0eb8eb9091a00fc0268109073a01540c08f2708f2398c44a8047016e1a1c9318b0f01da0b4c07a83f880ab0074668801f01fd013600f8095009a007201fc01f012a007401f804da4fe015201fc01d007e02dc668803f016e007400b81350212006c24681d708ce3ae40ab801f007a02540c08f2708f2398c9318047013220fc056403f803e031a010c0710039007e00d8481002e104400e8467094d006e00d81e7003e20b407f8833090e0cd4023401f803602dc0f38017003a03fc44880f700320604930816702ae053400f84ed016a07b42c5401f83ce007407b8181008e007400b8467099e00fc29981868037007434381e7002e006c07b923525de187c0c08157030e011c0ba8a508037005c00e8687003648d40ab401b803a079c343801b19a2060200dc09508ea005c00e8223099e167c0c3810900e604f200bc017012a006c43880bd002e0254060801b002e007405c816c803703fc00bc01b00323e0c04180a7003a006c00c802102da02dc408815701ee06044718047029e11842408179048e013400b801f016a12943d383d30b02161c84a401780360064010801d014e055c07b818111c6011c0a781790106091c0b680b7102211540b381fd0542162c19d88fb002e246c4c889e901460b0c17c84df0eae061c42981b8809b059c00e80f7030212ec0ad8793016a11fc2c580d706760cba00dc021003a118404181d70f5e006c0c38891014e02dc0ab86871e4245dc471861713ca1c24995863102ba20a43d688010aea0c3c1898179009a0bba00dc21502ce02a40dc856b003a0e440ab87af0042120407b818108c2020c8bb92e711c61c2440b8047029e403c00f80b5016238e409b801b23b605e2054c7af0042120400e8461112202dc0cf83f301e1029e00e9221004101be1b7806e80570444015409f91c6011a04bc40d0265024644e8018811b023442d884501c902360469217109e481a046c84d10ca483a03cc15107ea0c22036c6f51739016e071800e8093194c35e4035843e2e42017c22304522de2014c86f0a32253c26f4021813e007601a81e7005e00a400e80210302121c34e8049016a059c0758ddd01ae1e42024c02900921174179803e809300d40f3802f005200740bb8083070e061c02481bd016d01260bb8021003a00a401780350302079c041804906ce114c23e81d310de121c34e888b105a20ec41b805b034e028c054845f09da0d5c04680b505da0a7c1dc405b91da24fc1298891016a13b400c404982f2079c0418387030e0d9c0c0847d03a606f405b886f112200642768167016a385c4a9403591c600be0178035080e020a01ac3e90052121c8cd402f808e) (q (ReplayFast.packedGroup 6 0x1f2c3e291d282c7062c0918c9081eb10345fd402f805e138a073c3bd01d6022e08080df0302012c045819d01ea47ec03c864d02c610e422f80e6837f037c28580e4837b46b49028303205506ee08080df030106e60a988268367037c07a41b18a6200120d7c5a1016d06b619c81ad00b100fe00c8897007d06a6384893c80db163c0cf404f815601b444a804e834f17dc0874035806a2ea20d2c185032213c42ae4157833e4cac04641198e6e046200bc157002d034e069801680bf017c00b41a1a4f2005a03ac075002d01c60388016826f04dc00b4025804a005a06dc0db002d042e0858016833f507c00b40f581ea005a0ced139002d01de03b80168133026400b41438286005a024c049002d066653b8016812b025400b405d80ba005a0cbc1c3002d06560df8016832709bc00b414b8296005a028c051002d064684880168103020400b40ef81de005a091c123002d063613e8016831727ec00b418795a6005a0c2ca71002d060613680168083010400b416982d2005a0bdcf39002d05e6784801682ef0c7400b4175846a005a0b8d287002d05b610c801682cf421c00b415d9f5e005a035c06b002d05668c3801682a7131400b414d8d86005a09dd35f002d04be9b28016823f4b7400b41018d2e005a07bc62b002d03ce314801681bf189400b40d78d7e005a065c6b9002d031e33b8016816b299400b40af808e209c0c19319043642c2053d0fb20e2176487c409f9446005a04dc3b527c5025e2a2830d04f5018e2c4860b050101660528349003100e68aa80168057021c0ef80050052040c0a3802b090a1b944a580a500624c6425c402b8206051c00781df005608747c180848057005c96e8b1d1bf21e4c41680eb00562e645d08b9507fa047a015c0171bf2116c01c802b029a2fb45f582bb178500e60ef80312632209c0a08ff3007202bc06b403997aa031c5ee402b802e2c744168df900523ddc1f480cb17da30445e5815912a5001600b802b17ee018c607800517b222440978019012e2fa2015c00517b200ac24680bb01e500ae5f480970121001601c8b9d002e00ac5fb8005043e03da002c02b17ee00e45ce8017000a2e1404d8be9091a09bc0794005800a301c1458387008e238c5f4400580562fdc44a8c0f00b2006404b800517d10166015889d17ed00ae02c800f00f22e1401c8b9d015e2fa4229802b013d01e6080801680b3005c02c920d180d016602c8be9245610540a98c0e80b301646078079010d016600b805901b6011c0ca8b848073005c0538bf7037e303c01c8086814f00e4048409b81e6005c137809b0922003c5e380a7016a011a053c3f51dbe488c4ab81f70275025e08d8017012e4a1c6074097834a01e624380791e162eca03cc01702022e140148063090e37e45e38039173a11fc08d8699054204a41f48c0f0ce6116c43780170d7e1b044a586750c0a2f646039319098100e600b8df9178e124c64e805f105a2e140e980df17d200e45fb81bf00521b947848c0f0956252c5d9814910de0fa42a78bd88073005c6fc8bc701be2fa423d805f170a029c0078079008e025c01c4079802e017c5c2844f01be2fa4053800f028e01e460340df802e017c5c280a7001e32746fc8bc702ae2fdc0a38477180e025e04b80df1d2d055e01491571e11051e15c8016814f005c053801709264c5408a8b8520d62fa4023814717ee498418e8bd9032a301a0a3cc0f0206225c00c40a78cf21a6c0ec80a681a73cfc58e8360814b02940a38bb08183016400b40b581820242052c01702ae02d40238487002e034c5db8891003204044718b1d005237e45bd8baf105a2eac094894b07d22eb41b380a50a45034e00b80b501a5055680a8016816b051c5d88017016a00640318891177d02d60a38bb102aa02d45d6414782ba051a0b2c4930175057600b889d052600620aac01702aa055e0318bbe82ab05545b0800716f6005c4488019241a04a45db8415032a2eba0aac157002e056c5df88910032040458e8df916f620b45d58155175e04e492c826882b7018c00b4157802e20244088f35177d05562048611002e018c58e8bbf0ce606c45c98f0907a6054e094808681af2fac06b8bc28157303c5c880ab177d05466fc8016809f130c9ea804e828f22545df413d879e018209dc0df176501f60a6807c826f18bc8c3800e816b121c014894a815302d40544135862e2ca2099c675002d0446043803f807e0062086c891183100fe44e8c02805708740a786930c2200ac0888409007e0d4c21488e7108a383a038c697280a002c7e5401b821a01c400d4117822e04cc0ce818d1eb904ce0c9903481f703ec445412f91223f4c0148018825b19ec00b4129805212aa093c00f002e461c18d80168237160c00b40c38f9a030a08ccea1021d045600380468217108c3d08822804b048c0c280248213404c00b40e98c5e005a03bc0eb01d201dc78440ff8ad6006207bc495170a051c00782231739037e00b889d0032421c07940b9884a1f92053c31d014d00ae10e802a8127066404991e10bba47b2049c5d9023100e680a8c068053005c34c8039002e010406f858306ae0d5435f8a7126c6197c33d804701262f2c5be8bc9178e2f4c5d5858903a61a4440780288127011c00b86bf0cf6193c0078093017202140a7821d17222e1c5c28b890b12) (ReplayFast.packedGroup 6 0x846f38ce48043004c00b8517015a1454005811509a6051436d81cf1bb62762008c0490026005c28b80ad0a2a002c08a8011082a03b47ce81cf039a03241f2843900a6058401680a1026a03aa008c013002e145400581210e4a0674008814c802f002c08a80e501de139c0108033002e048420b800b251a02f40288e788067127c2508415082e06640058013036e01fc272928b0dc6376c2248029003e062408281568053027418880768043002c9d78013039e073407e807f09ca4a2c0108189032a05dc08c402189020f7c21b8f9c8027048400581030026495c4e8401380260394056802101a9009e0349319004707549054021882a07341ed81cf2456040c48983070136068c01340138016040c4e8400b802a002c08180df0046105c009842b01b600a4250849f0332069401081d3006e0f5c46f835c8053002c08181bf0046105c20a8033002610ac060802880671cbc48693b51cf201d2009c00b0046105c00980331f8200de0a180df01b603940d280c909fa015a014c4d9005100ce0e9800a80534c6414d40238016037c01c84f100461cac04a40238016040c3a2870701be06fc0e6816f004603040a1809b03a6009e0348ef88017002c02584ab0016047c045831f01cd002e06080df0016105c20a80270b7606440aa864b104e4c640388106804f00a40138075001603040dd81552106040c0198def00321e3403491d90fa2484a019c029004e01d400580c101be145420a81bb082e055484194050206128424f819901c6467422480330f1a01a49098865241500ce16581068053002c20b815501824c62013c00b01be145420b80c1036e17dc03688270119002e0dd800b01be009c00a81cf013214543678ef68017037c01381cd0bee17cc0b781cf0202043c1d0800b1651009e0aa80df039a073c07e80c10202209c013815d00ba00ec09592cb03ea02fc0874027904e03f40a28053034e1452010c0e509e2025200bc05b0096072a00ac13301ee0672004c055013e21fa001c103002a005c21080170006054405e811b00421f6c3d287d7012e00249d78fc904d6144c385810a8043040c00b801506ca008405e804102a2208c014835902ce009c0574029817a223421a88230316040c00b801506ca0084020811b0fe61d0401380af00aa04f2010c00300be005c00a80210eee1de42384021817a32749d18103019a1e84085813f03b9005e00180bd0082046c08180a3004200a40668c9d09260a6403d87d70352005c085870b0e1a144c01983a907a64e82019c49300be040c02292ed2741005e01980030052327406687a10146008408d8725002d00ce05e80290146008424981d908ca03ec1548a108053046c051816d0042011c0a88015000602f408d8103005e05640b8813700521de40858183003a107c3b3803280530d6473e80c9009e3eca00bc15902e21e3a00ac0bd0082000c090815b035201e4243811f0052046c08180e5030a05647858129129604dc023934902821c941e98017263200c467680848007000c05e8743021600540668c9d0f4204fc0ef4015817a000c3a1810b0206005400e801b881e049a00ac0bd00061d0c0858103004e060c0a8811b0f5e006c00a841f215a42a4019812d0196140428690a51eb2030c37d80370a56427498587df06b2258485782b314b900ce0179070802b02f400187430216040c00a40278236061200dc11b030a011c00180bd0e86042c081876702b2003a00ac0290881000e0ac80430236009c0018005031e213408d87f5000a040c0078033014600840238029017a01040a8801b17362fec03380148037000c021811b004e1fd4002801b097e040c007803301460084023860506721fac3c980bd008205440318ba11796051c2a082230171018e0318073029e088c23c8b2080e72de444a91771751010e019802702361fd40518021008e00a405e804102a2040c00e810b02ea04ec416800f000a020c0d080f5002a10345cd40158b12053c34989731346240c76f8c03178a00545fc403382361fd401480a30042000c019816700be02f402081510206077c3cc87a906ca066a019c15102361fd40148358804f009c021811b02d9009e08d816d02361fd416b8003005202f40a88103004e00bc06b81590386261c108402782361fd416682db05ae059c05180210fd61e943d080bd0082076464e8493273e071c40288271cde00cc2db85bd0189000e08d87f5005205440818003004e07641ac82cd0239009e001802702ce45dc0214027814604dc001811b004e1fd2021c1590191009e0a880eb0052040c20f835902ea270c03980271c31000e08d87f50146008401480bd008205440818421083e0d641bc81a1021605d41e883d3056609349d180eb004e05cc28180030e2a420c454802f2006010c0e4417381d605cc013c027112a109a0b6c12d02d9077e08182e283bb1c5c50841db8cde19a46104147828e3042052c2eb059e029204fc435013d075e0eb856702e103fe07f800483af001407f80871831017602e811483ab18240438c2083a7425c6f780d581aa047a0e8c0e901c9072620c89090471044e61081131721071e05e80fa838b031c06b413b899a04ea0e1c12d018e03120b1c7290e96058c01941c1838a07040e141c5838a07048e841c583821f0490841c38fa21ee48eb41c18f66))) (q (ReplayFast.packedGroup 5 0x4005801a8003000400e8001017a000c434885d10a2219c074800702464a6c012872513be481a003c0e9017a04440038887001248243808162800f03a402a817b1a6e1c9400392070ffa023c421873901d203ac0de8019113a2f12003c0550e5601843d680b48003000c434885d10ce005c00a80010222036c07480bd104605d4035810906be4f948e491cd09fa001c0c091bd239603240d88fdc800300540008023002e12340018867004201ac0c98153005e0d7c9f281710a0e43c200ac001002e0d9405e882302ea20e40588017091a000c434885d10ce00540c68110802b03a400a870300510056074836300b24722000c017017a208c0ba8839091a000c434885d10ce0fa405d836d004e03a400a802d006602c4037816b251a00d49038eb30a2a0d8c02c8000806b03a438181ad06c64732019c36101c247349fa91c8805b123405d803e802b0054013402986c601648e640278006005c24680bb004d008e00b80031146008c0b280278652103400c88911805008e4518017004610242018b688047005c0018be3113a2f5a010c0030652103420480f9112235ea00bc0030016049c0ad840905d22f8c4488be4800f1d2c0034013843a2e22008c0ad0389001e384808e80030044074800700960a0c07480070002012c1ca91b8802321a402580e9000e46d443291b6800f0044074804b000e011c0b4850500da004c28580e9001601748e291bb20aa06bc87640078ba213e4003801101d2002c08185050a16005c8e291bb20aa46fc2d085d721da052c8e3819f27e61c9445180b6802f040c07781d68027159c01c4011836a00060008011007a3d92008c00b0366036c08181d101d213cc285804b002200640a980131806040c0434013912e00d2008c0e9008e029c43380dc800303a400593a30206006400880c700aa19341b080f10366011c07281cb008a004c04484f30a1603ac00081c101a2025c3c68545024a04c450080d90141004e00580f10396011407280db002204cc0d980471f9213cc00087310206149c64888850ea6210c1ee8ec104c1004605e812e8003002c08183610002024c054849701c1002e074801300160044023804b0206047c090815b033a49848fd80810e4a04cc063845f004a497c0134013a456002c0238103033a49840768133018e209c98c878d00d2008a008c00b0206004400980bd030e005c03c811f033a37bc9a58133018e0f9402380c903aa029200bc01122d1004e00580130a2a004408184ab082a121c119808108720132008c013002e145c05685150022005420b92190d9e155476d4011833200444518179003e12140bb815f0052) (q (ReplayFast.packedGroup 4 0x121c005800f00320024006801308ba252c8fd8007002e4f6c420808106ba135400d875b175201f45e9401b8006003c05989dd139a1804062817f136a045a00bc0bd0006004400a815b001601e4009845d23f6121c4a592d9001e425c1898db30f1a0324059801b13ba044c0558fa88027000c00a807902b6002c00c93190062209c0a090411122005c5c8400d8022001400a815b0012076c000851900f20484005800f107e0ba40238691263200c441381411caa394c8208f2d00262e82004c0bd00a1000605e8015024201e40ad800b02f2002441f83d305d201440004009801a26044ce897f126a005403c815b0022002c0078009003a055498c801b000e2f9409c8b90803b02f40bc814925b2004400f817d024220b40ad84870016011c4038691026645bc00d8c20801b000c05e801525b2004400f817d019e05e40ec879300f204840ad800b001e001400c8dc90d22011c47181550be2039400481b9032e00c498c9063208206ac7aa850b10ca0072004c0bd000601940bc801f03b24b64243800b08ba252c69e91fb001a0d749a380090c0100560018111002a019c5fd80f302a50006000819a803b002c018800b2632209c0a090648037000c0434011817a004200bcba9043a2dda00ac003012100263ed80d2800f2e040158bf48003) (ReplayFast.packedGroup 1 0x180150032056c08680bd0006000400880050a3203fc00a92d90f260484398807902b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h60 h64 h72 h80 h84 h100 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),(R Z7070 u80 80),(R u1 Z3 1)⟩,⟨Z724,(R (R Z3980 u8 8) u72 72),Z7810,Z724⟩,⟨Z1425,(R (R Z4855 u8 8) u72 72),Z1425,Z1425⟩,⟨Z2240,Z6055,Z2240,Z2240⟩⟩,⟨⟨(R u65 Z130 65),(R Z3209 u125 125),Z7307,(R u65 Z130 65)⟩,⟨(R u20 Z997 20),Z4156,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1580 93),Z5008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R Z6306 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3465,(R Z7445 u80 80),(R u65 Z441 65)⟩,⟨Z1165,(R Z4483 u103 103),Z1165,Z1165⟩,⟨(R u100 Z1858 100),Z5259,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2549 113),Z6539,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z560,Z3683,Z7539,Z560⟩,⟨Z1330,(R (R Z4756 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2070,Z5623,Z2070,Z2070⟩,⟨Z2777,Z6807,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2992,Z7092,(R u65 Z27 65)⟩,⟨Z781,(R (R Z4008 u8 8) u72 72),Z781,Z781⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z4887 u8 8) u72 72),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2272,Z6118,Z2272,Z2272⟩⟩,⟨⟨Z244,(R u64 Z3284 64),Z7336,Z244⟩,⟨(R u29 Z1044 29),Z4220,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1643,Z5059,Z1643,Z1643⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6350,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z485,Z3533,(R Z7477 u80 80),Z485⟩,⟨Z1186,(R Z4589 u103 103),Z1186,Z1186⟩,⟨Z1924,Z5422,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6606,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z578,Z3722,Z7567,Z578⟩,⟨Z1353,(R (R Z4777 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2151,(R Z5726 u103 103),Z2151,Z2151⟩,⟨(R u127 Z2815 127),Z6888,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3045,(R Z7199 u80 80),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4035 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z4926,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6190,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z293,Z3355,(R Z7399 u80 80),Z293⟩,⟨Z1116,Z4342,Z1116,Z1116⟩,⟨(R Z1733 u36 36),Z5127,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6406,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z508,Z3574,Z7503,Z508⟩,⟨(R u20 Z1206 20),(R Z4643 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1966,Z5492,Z1966,Z1966⟩,⟨(R u100 Z2660 100),Z6734,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z605,Z3765,Z7653,Z605⟩,⟨Z1386,(R (R Z4813 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2178,(R Z5824 u103 103),Z2178,Z2178⟩,⟨(R u64 Z2849 64),Z6946,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u60 Z3067 60),Z7273,(R u1 Z92 1)⟩,⟨(R u20 Z943 20),Z4095,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1529 93),Z4972,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6239,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z340,Z3424,(R Z7419 u80 80),Z340⟩,⟨Z1138,Z4396,Z1138,Z1138⟩,⟨(R Z1789 u36 36),Z5209,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2511 113),Z6474,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z541,Z3635,Z7520,Z541⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4736 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2000,Z5540,Z2000,Z2000⟩,⟨Z2751,(R Z6780 u80 80),Z2751,Z2751⟩⟩,⟨⟨Z682,Z3861,Z7698,Z682⟩,⟨Z1409,(R (R Z4833 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨Z2876,Z6982,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2946,(R Z7078 u80 80),(R u1 Z8 1)⟩,⟨Z747,(R (R Z3984 u8 8) u72 72),Z7821,Z747⟩,⟨(R u60 Z1429 60),(R (R Z4870 u8 8) u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),Z6070,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u100 Z176 100),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7311,(R u100 Z176 100)⟩,⟨(R u20 Z1001 20),Z4167,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1590 93),Z5025,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,(R Z6311 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z459,Z3495,(R Z7453 u80 80),Z459⟩,⟨Z1171,Z4499,Z1171,Z1171⟩,⟨(R u100 Z1862 100),Z5266,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2553 113),Z6550,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z564,Z3690,Z7543,Z564⟩,⟨Z1336,(R (R Z4761 u8 8) u72 72),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z5654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z6815,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2996 u124 124),Z7147,(R u65 Z31 65)⟩,⟨Z789,(R (R Z4016 u8 8) u72 72),Z789,Z789⟩,⟨(R u29 Z1473 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u100 Z2279 100),Z6130,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z265,Z3321,Z7345,Z265⟩,⟨(R u93 Z1076 93),Z4236,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5071,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u64 Z2449 64),Z6362,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z491,Z3540,Z7489,Z491⟩,⟨Z1192,Z4593,Z1192,Z1192⟩,⟨Z1935,Z5434,Z1935,Z1935⟩,⟨(R u113 Z2602 113),Z6622,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z582,Z3733,Z7582,Z582⟩,⟨Z1357,(R (R Z4782 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2157,Z5734,Z2157,Z2157⟩,⟨(R u127 Z2828 127),Z6912,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z3055 60),Z7204,(R u65 Z65 65)⟩,⟨Z908,(R (R Z4044 u8 8) u72 72),Z908,Z908⟩,⟨(R (R u93 Z1499 93) u125 125),Z4931,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),Z6202,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3373,(R Z7403 u80 80),(R Z297 u72 72)⟩,⟨Z1121,Z4350,Z1121,Z1121⟩,⟨Z1737,Z5141,Z1737,Z1737⟩,⟨(R u49 Z2492 49),Z6422,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z512,Z3579,Z7507,Z512⟩,⟨(R u20 Z1214 20),Z4659,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1973,Z5512,Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z6749 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3811,Z7667,(R Z613 u80 80)⟩,⟨Z1391,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1391,Z1391⟩,⟨Z2185,Z5919,Z2185,Z2185⟩,⟨(R u64 Z2854 64),Z6951,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3071 60) 64),Z7285,(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z4114,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1533 93),Z4977,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6254,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3434,(R Z7424 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1143,Z4416,Z1143,Z1143⟩,⟨(R u100 Z1846 100),Z5222,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2515 113),Z6494,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z545,Z3642,Z7525,Z545⟩,⟨(R u29 Z1261 29),(R (R Z4740 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2032,(R Z5559 u103 103),Z2032,Z2032⟩,⟨Z2757,(R Z6787 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z689,Z3874,Z7712,Z689⟩,⟨Z1413,(R (R Z4840 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2218,Z6006,Z2218,Z2218⟩,⟨Z2885,Z7011,Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z2959 60),Z7084,(R u65 Z19 65)⟩,⟨Z768,(R (R Z3996 u8 8) u72 72),Z7833,Z768⟩,⟨Z1440,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1440,Z1440⟩,⟨(R u60 Z2252 60),Z6086,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 (R u60 Z3275 60) 64),Z7315,(R u1 Z195 1)⟩,⟨(R u20 Z1005 20),Z4182,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5032 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2393 45),(R Z6318 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z471,Z3505,(R Z7459 u80 80),Z471⟩,⟨Z1177,(R Z4523 u103 103),Z1177,Z1177⟩,⟨(R u100 Z1866 100),(R Z5287 u103 103),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z569,Z3708,Z7548,Z569⟩,⟨Z1343,(R (R Z4766 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z5683 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2786,Z6833,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3007 60),Z7174,(R u1 Z36 1)⟩,⟨(R Z798 u8 8),(R (R Z4023 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u29 Z1479 29),Z4906,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2291 u124 124),Z6146,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3333,Z7350,(R Z270 u8 8)⟩,⟨Z1091,Z4316,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5103,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 Z2455 64),Z6370,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z499,Z3553,Z7493,Z499⟩,⟨Z1197,Z4607,Z1197,Z1197⟩,⟨Z1943,Z5441,Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6654,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z588,Z3739,Z7620,Z588⟩,⟨Z1368,(R (R Z4802 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2161,Z5743,Z2161,Z2161⟩,⟨Z2841,(R Z6933 u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u60 Z3059 60) 64),Z7208,(R u65 Z69 65)⟩,⟨(R Z930 u84 84),Z4062,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1505 29),Z4955,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6218,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z314,Z3382,(R Z7407 u80 80),Z314⟩,⟨Z1128,Z4362,Z1128,Z1128⟩,⟨(R u100 Z1753 100),(R Z5157 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2499 49),Z6438,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z522,Z3594,Z7512,Z522⟩,⟨Z1229,Z4687,Z1229,Z1229⟩,⟨Z1981,Z5521,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z618,Z3820,Z7673,Z618⟩,⟨Z1395,(R (R Z4822 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨(R u64 Z2858 64),Z6956,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3158,(R Z7296 u80 80),(R u65 Z116 65)⟩,⟨Z988,Z4130,Z988,Z988⟩,⟨Z1552,Z4991,Z1552,Z1552⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z406,Z3454,(R Z7428 u80 80),Z406⟩,⟨Z1147,Z4443,Z1147,Z1147⟩,⟨(R u100 Z1850 100),Z5236,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2521 113),Z6503,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z550,Z3649,Z7529,Z550⟩,⟨(R u93 Z1287 93),(R (R Z4745 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u36 36),Z5587,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2764,Z6794,Z2764,Z2764⟩⟩,⟨⟨Z695,Z3878,Z7720,Z695⟩,⟨(R u60 Z1417 60),(R (R Z4844 u8 8) u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R Z2890 u128 128),Z7039,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2979,Z7088,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),(R (R Z4003 u8 8) u72 72),Z7844,(R Z774 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),(R Z6110 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3280 64),Z7324,(R u65 Z226 65)⟩,⟨(R u20 Z1009 20),Z4202,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u64 Z1624 64),Z5043,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6330 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z478,Z3527,(R Z7466 u80 80),Z478⟩,⟨Z1181,Z4536,Z1181,Z1181⟩,⟨(R u45 Z1873 45),Z5294,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z573,Z3716,Z7554,Z573⟩,⟨Z1347,(R (R Z4772 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨(R Z2808 u63 63),Z6863,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3038 127),(R Z7188 u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4030 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z4914,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),(R Z6174 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z283,Z3341,Z7380,Z283⟩,⟨Z1107,Z4336,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5111,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u128 128),Z6386,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z504,Z3568,Z7497,Z504⟩,⟨Z1201,(R Z4625 u103 103),Z1201,Z1201⟩,⟨Z1954,Z5475,Z1954,Z1954⟩,⟨(R u113 Z2616 113),Z6674,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z595,Z3759,Z7641,Z595⟩,⟨Z1382,(R (R Z4807 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2174,Z5803,Z2174,Z2174⟩,⟨(R u64 Z2845 64),(R Z6940 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3063 60) 64),Z7245,Z88⟩,⟨Z934,Z4079,Z934,Z934⟩,⟨(R u29 Z1509 29),Z4966,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),(R Z6234 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3390,(R Z7412 u80 80),(R Z321 u8 8)⟩,⟨Z1134,Z4379,Z1134,Z1134⟩,⟨Z1783,(R Z5168 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2507 113),Z6458,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z534,Z3615,Z7516,Z534⟩,⟨(R (R Z1248 u72 72) u84 84),Z4715,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1987,(R Z5534 u103 103),Z1987,Z1987⟩,⟨Z2742,Z6768,Z2742,Z2742⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3830,Z7679,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1404,(R (R Z4829 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨Z2869,Z6963,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3205 u125 125) u128 128),(R Z7301 u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z993 20),Z4139,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1556 29),(R Z5004 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6286,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3460,(R Z7435 u80 80),(R u1 Z420 1)⟩,⟨Z1154,Z4454,Z1154,Z1154⟩,⟨(R u100 Z1854 100),Z5247,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2527 49),Z6518,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z556,Z3674,Z7534,Z556⟩,⟨Z1307,(R (R Z4751 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2055 u8 8) u36 36),Z5604,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z3975 u8 8) u72 72),Z7761,(R Z719 u80 80)⟩,⟨(R u20 Z1421 20),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2236,(R Z6042 u80 80),Z2236,Z2236⟩,⟨(R u49 Z2895 49),Z7055,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2933 113),(R Z7072 u80 80),(R u1 Z4 1)⟩,⟨Z729,(R (R Z3981 u8 8) u72 72),Z7818,Z729⟩,⟨(R u60 Z1426 60),(R (R Z4857 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,Z6058,Z2241,Z2241⟩⟩,⟨⟨Z139,(R u127 Z3254 127),Z7308,Z139⟩,⟨(R u20 Z998 20),(R Z4158 u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1581 93),Z5010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z6307 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3467,(R Z7446 u80 80),(R u65 Z446 65)⟩,⟨Z1167,Z4487,Z1167,Z1167⟩,⟨(R u100 Z1859 100),(R Z5260 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2550 113),Z6543,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z561,Z3684,Z7540,Z561⟩,⟨Z1331,(R (R Z4757 u8 8) u72 72),Z1331,Z1331⟩,⟨(R u100 Z2073 100),(R Z5628 u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2778,Z6811,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2993 u124 124),Z7093,(R u65 Z28 65)⟩,⟨Z783,(R (R Z4013 u8 8) u72 72),Z783,Z783⟩,⟨(R u29 Z1468 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u100 Z2273 100),Z6119,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z247,Z3317,Z7341,Z247⟩,⟨(R u29 Z1056 29),(R Z4223 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1653 u80 80),Z5062,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z6351,Z2435,Z2435⟩⟩,⟨⟨Z486,Z3534,(R Z7481 u80 80),Z486⟩,⟨Z1187,(R Z4590 u103 103),Z1187,Z1187⟩,⟨Z1925,(R Z5423 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2588 49),Z6610,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z579,Z3724,Z7571,Z579⟩,⟨Z1354,(R (R Z4778 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2152,(R Z5728 u103 103),Z2152,Z2152⟩,⟨Z2817,Z6903,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3049 u124 124),(R Z7200 u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4036 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),Z4928,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),Z6194,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3357,(R Z7400 u80 80),(R Z294 u72 72)⟩,⟨Z1117,Z4346,Z1117,Z1117⟩,⟨(R Z1734 u36 36),Z5136,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6410,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z509,Z3575,Z7504,Z509⟩,⟨(R u20 Z1208 20),Z4649,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1969,Z5495,Z1969,Z1969⟩,⟨(R u100 Z2666 100),Z6735,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z606,Z3767,Z7658,Z606⟩,⟨Z1388,(R (R Z4814 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2182,(R Z5833 u103 103),Z2182,Z2182⟩,⟨Z2850,Z6948,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z3068 60),Z7275,(R u1 Z99 1)⟩,⟨Z962,Z4099,Z962,Z962⟩,⟨(R u93 Z1530 93),Z4973,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z343,Z3427,(R Z7420 u80 80),Z343⟩,⟨Z1139,Z4407,Z1139,Z1139⟩,⟨(R u100 Z1799 100),Z5211,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z542,Z3637,Z7522,Z542⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4737 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2001,Z5552,Z2001,Z2001⟩,⟨Z2752,(R Z6781 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z685,Z3864,Z7703,Z685⟩,⟨Z1410,(R (R Z4834 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2212,Z5994,Z2212,Z2212⟩,⟨Z2878,Z6984,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z2947 60),(R Z7080 u80 80),(R u1 Z12 1)⟩,⟨Z748,(R (R Z3990 u8 8) u72 72),Z7824,Z748⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z4871 u8 8) u72 72),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2246,Z6074,Z2246,Z2246⟩⟩,⟨⟨(R u100 Z182 100),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7312,(R u100 Z182 100)⟩,⟨(R u20 Z1002 20),Z4171,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1591 93),(R Z5029 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),(R Z6313 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z460,Z3498,(R Z7454 u80 80),Z460⟩,⟨Z1172,Z4507,Z1172,Z1172⟩,⟨(R u100 Z1863 100),Z5280,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z3691,Z7544,Z565⟩,⟨Z1337,(R (R Z4762 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u45 Z2095 45),(R Z5655 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2783,Z6818,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2998 u124 124),Z7152,(R u65 Z32 65)⟩,⟨Z790,(R (R (R Z4018 u8 8) u72 72) u103 103),Z790,Z790⟩,⟨(R u29 Z1474 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2281,Z6134,Z2281,Z2281⟩⟩,⟨⟨Z267,Z3323,Z7346,Z267⟩,⟨(R u93 Z1077 93),Z4239,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5093,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u64 Z2452 64),Z6365,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z496,Z3542,Z7490,Z496⟩,⟨Z1193,Z4595,Z1193,Z1193⟩,⟨Z1936,(R Z5435 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z583,Z3735,Z7583,Z583⟩,⟨Z1358,(R (R Z4799 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2158,Z5736,Z2158,Z2158⟩,⟨(R u127 Z2831 127),(R Z6917 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z3056 60),Z7205,(R u65 Z66 65)⟩,⟨Z926,Z4052,Z926,Z926⟩,⟨(R u29 Z1501 29),Z4932,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6206,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z298,Z3375,(R Z7404 u80 80),Z298⟩,⟨Z1122,Z4354,Z1122,Z1122⟩,⟨(R u100 Z1749 100),Z5142,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2493 49),Z6426,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z513,Z3589,Z7508,Z513⟩,⟨Z1216,Z4666,Z1216,Z1216⟩,⟨Z1974,(R Z5513 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6750,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3813,Z7668,(R Z614 u80 80)⟩,⟨Z1392,(R (R Z4819 u8 8) u72 72),Z1392,Z1392⟩,⟨Z2186,Z5935,Z2186,Z2186⟩,⟨(R u64 Z2855 64),Z6952,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3072 60),(R Z7293 u80 80),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z4115,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1534 93),Z4979,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3439,(R Z7425 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1144,Z4427,Z1144,Z1144⟩,⟨(R u100 Z1847 100),Z5224,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2516 113),Z6498,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z546,Z3644,Z7526,Z546⟩,⟨Z1278,(R (R Z4742 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2033,(R Z5560 u103 103),Z2033,Z2033⟩,⟨Z2758,(R Z6788 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z692,Z3875,Z7715,Z692⟩,⟨Z1414,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1414,Z1414⟩,⟨Z2219,Z6010,Z2219,Z2219⟩,⟨(R Z2887 u128 128),Z7017,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z2962 60),Z7085,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z3998 u8 8) u72 72),Z7834,(R Z771 u80 80)⟩,⟨Z1442,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1442,Z1442⟩,⟨(R u60 Z2254 60),Z6094,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u1 Z200 1),(R u64 (R u60 Z3276 60) 64),Z7316,(R u1 Z200 1)⟩,⟨(R u20 Z1006 20),Z4183,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5036,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2395 45),(R Z6321 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z472,Z3506,(R Z7461 u80 80),Z472⟩,⟨Z1178,Z4527,Z1178,Z1178⟩,⟨(R u100 Z1867 100),(R Z5288 u103 103),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z570,Z3710,Z7550,Z570⟩,⟨Z1344,(R (R Z4769 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z5694,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3009 60),Z7181,(R u1 Z37 1)⟩,⟨(R Z799 u8 8),(R (R Z4024 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1483 29),Z4910,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6150,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3335,Z7351,(R Z273 u8 8)⟩,⟨Z1095,Z4318,Z1095,Z1095⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5104,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2457,Z6374,Z2457,Z2457⟩⟩,⟨⟨Z500,Z3563,Z7494,Z500⟩,⟨Z1198,Z4608,Z1198,Z1198⟩,⟨Z1945,Z5443,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6658,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z591,Z3741,Z7625,Z591⟩,⟨Z1370,(R (R Z4804 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2162,Z5745,Z2162,Z2162⟩,⟨(R u64 Z2842 64),(R Z6934 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z3060 60),Z7209,(R u65 Z70 65)⟩,⟨(R Z931 u84 84),Z4067,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1506 29),Z4957,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6221,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z315,Z3384,(R Z7408 u80 80),Z315⟩,⟨Z1131,Z4364,Z1131,Z1131⟩,⟨Z1763,Z5158,Z1763,Z1763⟩,⟨(R u49 Z2503 49),Z6442,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z525,Z3595,Z7513,Z525⟩,⟨Z1231,Z4702,Z1231,Z1231⟩,⟨Z1983,Z5523,Z1983,Z1983⟩,⟨(R u113 Z2720 113),Z6759,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3821,Z7674,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,(R (R Z4824 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2191,Z5962,Z2191,Z2191⟩,⟨Z2859,Z6957,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3169 64),(R Z7298 u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z990 20),Z4132,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1553,Z4997,Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3455,(R Z7430 u80 80),(R u1 Z408 1)⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u100 Z1851 100),(R Z5239 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2522,Z6506,Z2522,Z2522⟩⟩,⟨⟨Z551,Z3651,Z7531,Z551⟩,⟨(R u93 Z1292 93),(R (R Z4746 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5599,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2768,Z6795,Z2768,Z2768⟩⟩,⟨⟨Z696,Z3879,Z7721,Z696⟩,⟨(R u20 Z1418 20),(R (R Z4845 u8 8) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨(R Z2891 u128 128),Z7050,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2989,Z7089,(R u65 Z24 65)⟩,⟨Z776,(R (R Z4004 u8 8) u72 72),Z7846,Z776⟩,⟨(R Z1462 u124 124),(R (R Z4883 u8 8) u72 72),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2264 u36 36),(R Z6111 u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u60 Z3281 60) 64),Z7325,(R u65 Z227 65)⟩,⟨(R u20 Z1013 20),Z4211,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u64 Z1625 64),Z5045,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2412 109),(R Z6334 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z480,Z3528,(R Z7468 u80 80),Z480⟩,⟨Z1182,Z4539,Z1182,Z1182⟩,⟨(R u109 Z1905 109),Z5299,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z6590,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z574,Z3718,Z7555,Z574⟩,⟨Z1348,(R (R Z4773 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2136,Z5721,Z2136,Z2136⟩,⟨(R Z2809 u63 63),Z6871,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3042 127),(R Z7191 u80 80),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4031 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z4917,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z6178,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z290,Z3351,Z7381,Z290⟩,⟨Z1108,(R Z4338 u103 103),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5113,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z6390,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z505,Z3569,Z7498,Z505⟩,⟨(R u20 Z1202 20),(R Z4627 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1960,Z5479,Z1960,Z1960⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z599,Z3760,Z7644,Z599⟩,⟨Z1383,(R (R Z4808 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2175,Z5812,Z2175,Z2175⟩,⟨Z2846,(R Z6941 u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u60 Z3064 60) 64),Z7250,(R u1 Z89 1)⟩,⟨Z936,Z4080,Z936,Z936⟩,⟨(R u29 Z1510 29),Z4967,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),(R Z6235 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z322 u8 8),Z3413,(R Z7416 u80 80),(R Z322 u8 8)⟩,⟨Z1135,Z4388,Z1135,Z1135⟩,⟨(R Z1786 u36 36),(R Z5170 u103 103),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2508 113),Z6462,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z536,Z3620,Z7517,Z536⟩,⟨(R Z1249 u84 84),Z4716,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2748,Z6772,Z2748,Z2748⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3854,Z7680,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1406,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨Z2870,Z6967,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3206 u125 125) u128 128),(R Z7302 u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z994 20),Z4147,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1564 29),Z5005,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R Z6294 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z421 1),Z3462,(R Z7437 u80 80),(R u1 Z421 1)⟩,⟨Z1155,Z4455,Z1155,Z1155⟩,⟨(R u100 Z1855 100),Z5249,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z557,Z3675,Z7535,Z557⟩,⟨Z1323,(R (R Z4753 u8 8) u72 72),Z1323,Z1323⟩,⟨(R (R Z2056 u8 8) u36 36),Z5606,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2774,Z6801,Z2774,Z2774⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z3976 u8 8) u72 72),Z7789,(R Z720 u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z4852 u8 8) u72 72),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2237,Z6046,Z2237,Z2237⟩,⟨(R u49 Z2901 49),Z7061,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2934 113),(R Z7073 u80 80),(R u1 Z5 1)⟩,⟨Z745,(R (R Z3982 u8 8) u72 72),Z7819,Z745⟩,⟨(R u20 Z1427 20),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2242,Z6062,Z2242,Z2242⟩⟩,⟨⟨Z141,(R u127 Z3255 127),Z7309,Z141⟩,⟨(R u20 Z999 20),(R Z4159 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1582 93),(R Z5021 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z6309 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3471,(R Z7448 u80 80),(R u65 Z447 65)⟩,⟨Z1169,Z4491,Z1169,Z1169⟩,⟨(R u100 Z1860 100),Z5262,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z562,Z3688,Z7541,Z562⟩,⟨Z1333,(R (R Z4759 u8 8) u72 72),Z1333,Z1333⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5630 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2780,Z6812,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2994 u124 124),Z7096,(R u65 Z29 65)⟩,⟨Z784,(R (R Z4014 u8 8) u72 72),Z784,Z784⟩,⟨(R u29 Z1470 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2275,Z6122,Z2275,Z2275⟩⟩,⟨⟨Z255,Z3319,Z7343,Z255⟩,⟨(R u29 Z1057 29),Z4227,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1654 u128 128),(R Z5065 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2445 64),Z6354,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z488,Z3536,(R Z7484 u80 80),Z488⟩,⟨Z1190,(R Z4591 u103 103),Z1190,Z1190⟩,⟨Z1930,Z5431,Z1930,Z1930⟩,⟨(R u49 Z2589 49),Z6614,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z580,Z3725,Z7572,Z580⟩,⟨Z1355,(R (R Z4779 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2154,(R Z5730 u103 103),Z2154,Z2154⟩,⟨(R u127 Z2818 127),Z6904,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u60 Z3053 60) 64),Z7202,(R u65 Z63 65)⟩,⟨Z883,(R (R Z4042 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1494 93),(R Z4929 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6195,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3359,(R Z7401 u80 80),(R Z295 u72 72)⟩,⟨Z1118,Z4347,Z1118,Z1118⟩,⟨(R Z1735 u36 36),Z5139,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z510,Z3577,Z7505,Z510⟩,⟨Z1210,Z4651,Z1210,Z1210⟩,⟨Z1971,Z5504,Z1971,Z1971⟩,⟨(R (R Z2676 u84 84) u124 124),Z6742,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z607,Z3773,Z7660,Z607⟩,⟨Z1389,(R (R Z4815 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2183,Z5858,Z2183,Z2183⟩,⟨(R u64 Z2851 64),Z6949,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3069 60) 64),Z7280,(R u1 Z100 1)⟩,⟨Z979,Z4100,Z979,Z979⟩,⟨(R u93 Z1531 93),Z4974,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6246,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3432,(R Z7421 u80 80),(R Z347 u72 72)⟩,⟨Z1140,Z4414,Z1140,Z1140⟩,⟨(R Z1817 u103 103),Z5213,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),Z6482,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z543,Z3639,Z7523,Z543⟩,⟨Z1254,(R (R Z4738 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2003,Z5555,Z2003,Z2003⟩,⟨Z2754,(R Z6782 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z686,Z3866,Z7706,Z686⟩,⟨Z1411,(R (R Z4836 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2213,Z5998,Z2213,Z2213⟩,⟨Z2879,Z6986,Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2952,Z7082,(R u1 Z15 1)⟩,⟨Z750,(R (R Z3992 u8 8) u72 72),Z7825,Z750⟩,⟨(R u60 Z1432 60),(R (R Z4872 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),Z6078,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7313,(R (R Z188 u72 72) u84 84)⟩,⟨(R u20 Z1003 20),Z4175,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5030 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2384 45),(R Z6314 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z465,Z3500,(R Z7455 u80 80),Z465⟩,⟨Z1173,Z4519,Z1173,Z1173⟩,⟨(R u100 Z1864 100),Z5281,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2555 113),Z6562,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z566,Z3696,Z7546,Z566⟩,⟨Z1341,(R (R Z4763 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u45 Z2096 45),Z5658,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2784,Z6823,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2999,Z7165,(R u65 Z34 65)⟩,⟨Z793,(R (R (R Z4019 u8 8) u72 72) u103 103),Z793,Z793⟩,⟨(R u29 Z1476 29),(R (R Z4899 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u100 Z2283 100),Z6138,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R Z268 u8 8),Z3325,Z7348,(R Z268 u8 8)⟩,⟨(R u93 Z1082 93),Z4247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5094 u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2453,Z6366,Z2453,Z2453⟩⟩,⟨⟨Z497,Z3543,Z7491,Z497⟩,⟨Z1195,Z4599,Z1195,Z1195⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z584,Z3737,Z7612,Z584⟩,⟨Z1359,(R (R Z4800 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2159,Z5739,Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z6918,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3057 60) 64),Z7206,(R u65 Z67 65)⟩,⟨Z927,Z4055,Z927,Z927⟩,⟨(R u29 Z1502 29),Z4933,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6210,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3376,(R Z7405 u80 80),(R Z299 u72 72)⟩,⟨Z1124,Z4355,Z1124,Z1124⟩,⟨(R u100 Z1750 100),Z5144,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z518,Z3591,Z7509,Z518⟩,⟨(R u20 Z1219 20),Z4667,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1975,Z5517,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6751,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3816,Z7670,(R Z616 u80 80)⟩,⟨Z1393,(R (R Z4820 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨Z2856,Z6953,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 Z3076 60),(R Z7294 u80 80),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z4123,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1535 93),Z4980,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6262,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3451,(R Z7426 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1145,Z4435,Z1145,Z1145⟩,⟨(R u100 Z1848 100),(R Z5227 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2518 113),Z6501,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z547,Z3645,Z7527,Z547⟩,⟨(R u93 Z1281 93),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨Z2760,(R Z6791 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z693,Z3876,Z7716,Z693⟩,⟨(R u20 Z1415 20),(R (R Z4842 u8 8) u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2222,Z6014,Z2222,Z2222⟩,⟨(R Z2888 u128 128),Z7028,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2965,Z7086,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z4000 u8 8) u72 72),Z7835,(R Z772 u80 80)⟩,⟨Z1445,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1445,Z1445⟩,⟨Z2255,Z6102,Z2255,Z2255⟩⟩,⟨⟨(R u1 Z201 1),(R u64 (R u60 Z3277 60) 64),Z7317,(R u1 Z201 1)⟩,⟨(R u20 Z1007 20),Z4194,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1606,Z5040,Z1606,Z1606⟩,⟨(R u45 Z2397 45),(R Z6322 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z475,Z3508,(R Z7463 u80 80),Z475⟩,⟨Z1179,Z4531,Z1179,Z1179⟩,⟨(R u100 Z1868 100),(R Z5290 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2574,Z6579,Z2574,Z2574⟩⟩,⟨⟨Z571,Z3713,Z7552,Z571⟩,⟨Z1345,(R (R Z4770 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2797,Z6841,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3025 u63 63),Z7183,(R u1 Z38 1)⟩,⟨(R Z802 u8 8),(R (R Z4027 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u93 Z1484 93),Z4912,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z281,Z3337,Z7363,Z281⟩,⟨Z1096,Z4327,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5106,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z6378,Z2466,Z2466⟩⟩,⟨⟨Z502,Z3564,Z7495,Z502⟩,⟨Z1199,Z4616,Z1199,Z1199⟩,⟨Z1946,Z5455,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6662,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z593,Z3756,Z7636,Z593⟩,⟨Z1380,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1380,Z1380⟩,⟨Z2165,Z5748,Z2165,Z2165⟩,⟨Z2843,(R Z6936 u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z3061 60),Z7230,(R u65 Z71 65)⟩,⟨(R Z932 u84 84),Z4070,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1507 29),Z4960,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z6223,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z316,Z3385,(R Z7409 u80 80),Z316⟩,⟨Z1132,Z4370,Z1132,Z1132⟩,⟨Z1765,Z5160,Z1765,Z1765⟩,⟨(R u49 Z2505 49),Z6450,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z531,Z3613,Z7514,Z531⟩,⟨Z1236,Z4703,Z1236,Z1236⟩,⟨Z1984,Z5525,Z1984,Z1984⟩,⟨(R Z2731 u125 125),Z6761,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3823,Z7676,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1401,(R (R Z4826 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,⟨(R u64 Z2860 64),Z6960,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3183,(R Z7299 u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z991 20),Z4136,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1554 29),Z5000,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6278,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3456,(R Z7431 u80 80),(R u1 Z414 1)⟩,⟨Z1149,Z4450,Z1149,Z1149⟩,⟨(R u100 Z1852 100),Z5243,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z554,Z3671,Z7532,Z554⟩,⟨(R u93 Z1293 93),(R (R Z4747 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5600 u103 103),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2769,Z6798,Z2769,Z2769⟩⟩,⟨⟨Z715,Z3881,Z7725,Z715⟩,⟨Z1419,(R (R Z4847 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2231,Z6034,Z2231,Z2231⟩,⟨(R Z2892 u128 128),(R Z7053 u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2990,Z7090,(R u65 Z25 65)⟩,⟨Z778,(R (R Z4006 u8 8) u72 72),Z778,Z778⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z4884 u8 8) u72 72),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2269,Z6114,Z2269,Z2269⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u60 Z3282 60) 64),Z7332,(R u65 Z232 65)⟩,⟨(R u20 Z1015 20),Z4212,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1627,Z5047,Z1627,Z1627⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6338 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z481,Z3530,(R Z7470 u80 80),Z481⟩,⟨Z1183,Z4540,Z1183,Z1183⟩,⟨(R u109 Z1906 109),Z5308,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z6595,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z576,Z3719,Z7559,Z576⟩,⟨Z1349,(R (R Z4775 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨Z2810,Z6876,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3043 127),(R Z7195 u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4032 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z4922,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6182,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z291,Z3352,Z7390,Z291⟩,⟨Z1111,(R Z4339 u103 103),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6394,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z506,Z3570,Z7501,Z506⟩,⟨Z1203,(R Z4631 u103 103),Z1203,Z1203⟩,⟨Z1962,Z5488,Z1962,Z1962⟩,⟨Z2628,Z6682,Z2628,Z2628⟩⟩,⟨⟨Z600,Z3762,Z7645,Z600⟩,⟨Z1384,(R (R Z4809 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2176,(R Z5817 u103 103),Z2176,Z2176⟩,⟨Z2847,(R Z6943 u80 80),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 (R u60 Z3065 60) 64),Z7267,(R u1 Z90 1)⟩,⟨(R u20 Z941 20),Z4088,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1527 93),Z4968,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6237,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z323 u8 8),Z3417,(R Z7417 u80 80),(R Z323 u8 8)⟩,⟨Z1136,(R Z4392 u103 103),Z1136,Z1136⟩,⟨(R Z1787 u36 36),Z5179,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2509 113),Z6466,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z537,Z3632,Z7518,Z537⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4733 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1998,Z5536,Z1998,Z1998⟩,⟨Z2749,Z6774,Z2749,Z2749⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3856,Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,(R (R Z4831 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2209,Z5982,Z2209,Z2209⟩,⟨Z2872,Z6975,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3207 u125 125) u128 128),(R Z7303 u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z995 20),Z4148,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1565 29),Z5006,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R Z6298 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3463,(R Z7438 u80 80),(R u65 Z434 65)⟩,⟨Z1158,Z4463,Z1158,Z1158⟩,⟨(R u100 Z1856 100),Z5254,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2530 49),Z6537,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z558,Z3680,Z7536,Z558⟩,⟨Z1328,(R (R Z4754 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u100 Z2067 100),Z5618,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2775,Z6803,Z2775,Z2775⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z3978 u8 8) u72 72),Z7797,(R Z721 u80 80)⟩,⟨(R u60 Z1423 60),(R (R Z4853 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u113 Z2921 113),(R Z7068 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2942 u125 125),(R Z7074 u80 80),(R u1 Z6 1)⟩,⟨Z746,(R (R Z3983 u8 8) u72 72),Z7820,Z746⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z4869 u8 8) u72 72),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2243,Z6066,Z2243,Z2243⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7310,(R (R Z163 u8 8) u36 36)⟩,⟨(R u20 Z1000 20),Z4163,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5024,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2365 109),(R Z6310 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z455,Z3472,(R Z7451 u80 80),Z455⟩,⟨Z1170,Z4495,Z1170,Z1170⟩,⟨(R u100 Z1861 100),Z5264,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2552 113),Z6547,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z563,Z3689,Z7542,Z563⟩,⟨Z1335,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨Z2083,Z5648,Z2083,Z2083⟩,⟨Z2781,Z6813,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2995 u124 124),Z7101,(R u65 Z30 65)⟩,⟨Z787,(R (R Z4015 u8 8) u72 72),Z787,Z787⟩,⟨(R u29 Z1472 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u100 Z2277 100),Z6126,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z256,Z3320,Z7344,Z256⟩,⟨(R u93 Z1070 93),Z4235,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5069,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2447 64),Z6358,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z489,Z3539,(R Z7486 u80 80),Z489⟩,⟨Z1191,(R Z4592 u103 103),Z1191,Z1191⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z6618,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z581,Z3729,Z7575,Z581⟩,⟨Z1356,(R (R Z4780 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2156,Z5732,Z2156,Z2156⟩,⟨(R u127 Z2822 127),Z6910,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3054 60),Z7203,(R u65 Z64 65)⟩,⟨(R u20 Z894 20),(R (R Z4043 u8 8) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1496 93),Z4930,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6198,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3372,(R Z7402 u80 80),(R Z296 u72 72)⟩,⟨Z1119,Z4348,Z1119,Z1119⟩,⟨(R Z1736 u36 36),(R Z5140 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2491 49),Z6418,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z511,Z3578,Z7506,Z511⟩,⟨(R u20 Z1212 20),Z4655,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1972,Z5510,Z1972,Z1972⟩,⟨Z2681,Z6748,Z2681,Z2681⟩⟩,⟨⟨Z611,Z3774,Z7665,Z611⟩,⟨Z1390,(R (R Z4817 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2184,Z5864,Z2184,Z2184⟩,⟨Z2852,Z6950,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 (R u60 Z3070 60) 64),Z7284,(R u1 Z101 1)⟩,⟨Z980,Z4107,Z980,Z980⟩,⟨(R u93 Z1532 93),Z4975,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6250,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3433,(R Z7423 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1142,Z4415,Z1142,Z1142⟩,⟨(R u100 Z1845 100),Z5220,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2514 113),Z6486,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z544,Z3641,Z7524,Z544⟩,⟨(R u29 Z1255 29),(R (R Z4739 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨Z2755,(R Z6786 u80 80),Z2755,Z2755⟩⟩,⟨⟨Z688,Z3868,Z7707,Z688⟩,⟨Z1412,(R (R Z4838 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2215,Z6002,Z2215,Z2215⟩,⟨Z2882,Z6987,Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z2958 60),Z7083,(R u1 Z18 1)⟩,⟨Z767,(R (R Z3994 u8 8) u72 72),Z7830,Z767⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z4874 u8 8) u72 72),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2249,Z6082,Z2249,Z2249⟩⟩,⟨⟨Z194,(R u127 (R Z3263 u125 125) 127),Z7314,Z194⟩,⟨(R u20 Z1004 20),Z4176,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1593 93),(R Z5031 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),(R Z6315 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z466,Z3503,(R Z7457 u80 80),Z466⟩,⟨Z1175,Z4520,Z1175,Z1175⟩,⟨(R u100 Z1865 100),(R Z5286 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2556 113),Z6563,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z567,Z3707,Z7547,Z567⟩,⟨Z1342,(R (R Z4764 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z5659,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,Z6826,Z2785,Z2785⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3002 60),(R Z7173 u80 80),Z35⟩,⟨Z796,(R (R (R Z4020 u8 8) u72 72) u103 103),Z796,Z796⟩,⟨(R u29 Z1477 29),Z4904,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u100 Z2286 100),Z6142,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R Z269 u8 8),Z3327,Z7349,(R Z269 u8 8)⟩,⟨(R u93 Z1083 93),Z4314,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5096,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 Z2454 64),Z6367,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z498,Z3547,Z7492,Z498⟩,⟨Z1196,Z4605,Z1196,Z1196⟩,⟨Z1940,Z5439,Z1940,Z1940⟩,⟨(R u113 Z2605 113),Z6647,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z585,Z3738,Z7615,Z585⟩,⟨Z1360,(R (R Z4801 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2160,Z5741,Z2160,Z2160⟩,⟨Z2840,(R Z6932 u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u60 Z3058 60) 64),Z7207,(R u65 Z68 65)⟩,⟨Z928,Z4056,Z928,Z928⟩,⟨(R u29 Z1503 29),Z4935,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6214,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3380,(R Z7406 u80 80),Z300⟩,⟨Z1125,Z4356,Z1125,Z1125⟩,⟨(R u100 Z1751 100),Z5146,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2498 49),Z6434,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z519,Z3593,Z7510,Z519⟩,⟨(R Z1225 u8 8),Z4679,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1976,Z5519,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6757,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3818,Z7671,(R Z617 u80 80)⟩,⟨Z1394,(R (R Z4821 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2188,Z5954,Z2188,Z2188⟩,⟨(R u64 Z2857 64),Z6955,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3115 29) 45),(R Z7295 u80 80),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z4124,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1536 93),Z4985,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6266,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3452,(R Z7427 u80 80),(R Z352 u103 103)⟩,⟨Z1146,(R Z4439 u103 103),Z1146,Z1146⟩,⟨(R u100 Z1849 100),Z5233,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2519 113),Z6502,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z548,Z3647,Z7528,Z548⟩,⟨(R u93 Z1286 93),(R (R Z4744 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z5582,Z2044,Z2044⟩,⟨Z2762,Z6793,Z2762,Z2762⟩⟩,⟨⟨Z694,Z3877,Z7718,Z694⟩,⟨Z1416,(R (R Z4843 u8 8) u72 72),Z1416,Z1416⟩,⟨Z2224,Z6018,Z2224,Z2224⟩,⟨Z2889,Z7029,Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2978,Z7087,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R Z4002 u8 8) u72 72),Z7840,(R Z773 u80 80)⟩,⟨Z1451,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1451,Z1451⟩,⟨(R u60 Z2258 60),Z6106,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3279 64),Z7318,(R u65 Z221 65)⟩,⟨(R u20 Z1008 20),Z4196,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1623,Z5042,Z1623,Z1623⟩,⟨(R u109 Z2409 109),(R Z6326 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z476,Z3512,(R Z7464 u80 80),Z476⟩,⟨Z1180,Z4535,Z1180,Z1180⟩,⟨(R u100 Z1869 100),Z5292,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2575,Z6582,Z2575,Z2575⟩⟩,⟨⟨Z572,Z3715,Z7553,Z572⟩,⟨Z1346,(R (R Z4771 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u109 Z2128 109),Z5718,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2803,Z6856,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3037 127),Z7185,(R u1 Z39 1)⟩,⟨(R Z803 u8 8),(R (R Z4029 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1485 93),(R Z4913 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z282,Z3339,Z7379,Z282⟩,⟨Z1101,Z4334,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2472,Z6382,Z2472,Z2472⟩⟩,⟨⟨Z503,Z3566,Z7496,Z503⟩,⟨Z1200,(R Z4623 u103 103),Z1200,Z1200⟩,⟨Z1948,Z5474,Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6666,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z594,Z3758,Z7637,Z594⟩,⟨Z1381,(R (R Z4806 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2166,Z5798,Z2166,Z2166⟩,⟨Z2844,(R Z6938 u80 80),Z2844,Z2844⟩⟩⟩,⟨⟨⟨Z87,(R u60 Z3062 60),Z7235,Z87⟩,⟨(R Z933 u84 84),Z4078,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1508 29),Z4962,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),Z6226,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z320,Z3386,(R Z7411 u80 80),Z320⟩,⟨Z1133,Z4375,Z1133,Z1133⟩,⟨Z1782,Z5161,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6454,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z533,Z3614,Z7515,Z533⟩,⟨Z1242,Z4714,Z1242,Z1242⟩,⟨Z1986,Z5533,Z1986,Z1986⟩,⟨Z2734,(R Z6764 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3824,Z7678,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1402,(R (R Z4827 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2197,(R Z5970 u80 80),Z2197,Z2197⟩,⟨Z2867,Z6962,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3202,(R Z7300 u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z992 20),Z4138,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1555 29),Z5003,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6282,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z415 1),Z3458,(R Z7432 u80 80),(R u1 Z415 1)⟩,⟨Z1151,Z4451,Z1151,Z1151⟩,⟨(R u100 Z1853 100),Z5245,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2525 49),Z6514,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z555,Z3672,Z7533,Z555⟩,⟨Z1304,(R (R Z4749 u8 8) u72 72),Z1304,Z1304⟩,⟨(R Z2054 u8 8),Z5602,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2771,Z6799,Z2771,Z2771⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z3973 u8 8) u72 72),Z7730,(R Z718 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z4850 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨Z2893,Z7054,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2991,Z7091,(R u65 Z26 65)⟩,⟨Z780,(R (R Z4007 u8 8) u72 72),Z780,Z780⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z4885 u8 8) u72 72),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u100 Z2270 100),Z6115,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 (R u60 Z3283 60) 64),Z7334,(R u65 Z233 65)⟩,⟨Z1042,Z4219,Z1042,Z1042⟩,⟨Z1637,Z5052,Z1637,Z1637⟩,⟨(R u109 Z2421 109),(R Z6342 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z483,Z3531,(R Z7472 u80 80),Z483⟩,⟨Z1184,Z4547,Z1184,Z1184⟩,⟨(R Z1920 u103 103),Z5419,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2586 49),Z6602,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z577,Z3721,Z7562,Z577⟩,⟨Z1351,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1351,Z1351⟩,⟨Z2150,(R Z5725 u103 103),Z2150,Z2150⟩,⟨(R Z2812 u63 63),Z6887,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3044 127),(R Z7197 u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4034 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z4923,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z6186,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z292,Z3353,(R Z7398 u80 80),Z292⟩,⟨Z1114,(R Z4340 u103 103),Z1114,Z1114⟩,⟨Z1712,(R Z5119 u103 103),Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u128 128),Z6402,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z507,Z3572,Z7502,Z507⟩,⟨Z1205,(R Z4635 u103 103),Z1205,Z1205⟩,⟨Z1963,Z5490,Z1963,Z1963⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6690,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z601,Z3763,Z7652,Z601⟩,⟨Z1385,(R (R Z4811 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2177,(R Z5823 u103 103),Z2177,Z2177⟩,⟨(R u64 Z2848 64),(R Z6944 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u60 Z3066 60),Z7272,(R u1 Z91 1)⟩,⟨(R u20 Z942 20),(R Z4091 u103 103),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1528 93),(R Z4971 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6238,Z2329,Z2329⟩⟩,⟨⟨(R Z325 u8 8),Z3422,(R Z7418 u80 80),(R Z325 u8 8)⟩,⟨Z1137,Z4395,Z1137,Z1137⟩,⟨(R Z1788 u36 36),Z5188,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z539,Z3633,Z7519,Z539⟩,⟨(R Z1251 u72 72),(R (R Z4734 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1999,Z5538,Z1999,Z1999⟩,⟨Z2750,(R Z6779 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z671,Z3860,Z7692,Z671⟩,⟨Z1408,(R (R Z4832 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2210,Z5986,Z2210,Z2210⟩,⟨Z2873,Z6979,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3208 u125 125) u128 128),(R Z7305 u80 80),(R u65 Z129 65)⟩,⟨(R u20 Z996 20),Z4155,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1567 29),Z5007,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),(R Z6302 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3464,(R Z7442 u80 80),(R u65 Z440 65)⟩,⟨Z1160,Z4471,Z1160,Z1160⟩,⟨(R u100 Z1857 100),Z5256,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2532 49),Z6538,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z559,Z3682,Z7537,Z559⟩,⟨Z1329,(R (R Z4755 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u100 Z2068 100),Z5621,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2776,Z6806,Z2776,Z2776⟩⟩,⟨⟨Z722,(R (R Z3979 u8 8) u72 72),Z7805,Z722⟩,⟨(R u20 Z1424 20),(R (R Z4854 u8 8) u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u113 Z2927 113),(R Z7069 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
