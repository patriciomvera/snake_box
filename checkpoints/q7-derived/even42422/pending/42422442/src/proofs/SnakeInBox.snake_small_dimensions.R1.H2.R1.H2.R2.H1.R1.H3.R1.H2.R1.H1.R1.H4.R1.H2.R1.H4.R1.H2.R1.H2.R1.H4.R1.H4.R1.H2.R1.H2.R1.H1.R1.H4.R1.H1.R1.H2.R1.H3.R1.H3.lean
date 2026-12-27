import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s36266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 114360215797796) (lf 57349)) (node (lf 999903581552427150) (lf 1144014371850010678) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564861) (lf 116558836432926) (lf 1564861) (lf 1564861)) (node (lf 1040479) (lf 16845488142) (lf 1040479) (lf 1040479))) (node (node (lf 9740205143286557491204) (lf 3440973) (lf 129754720993336) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 684626313297985552) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620096901296) (lf 7084360467899201519662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 954842291477512208) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710789) (lf 864791189114060854) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017630382) (lf 9445615746041636225032) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 7822284261949826400280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 1144030862041055308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2089211) (lf 9002947934765865107470) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3227943) (lf 9445615762534310641702) (lf 1335443)) (node (lf 1368227) (lf 1144019866924638272) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 1130534358420930582) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3424599) (lf 130855037943876) (lf 110511187435657)) (node (lf 24741897609229) (lf 6420241635954756255760) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026937276696404162) (lf 105564793733166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 16846225512) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430828) (lf 6641539518842936737816) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449698319) (lf 116560447045686) (lf 7449698319) (lf 7449698319)) (node (lf 13724936101522781798484) (lf 7674485122781442850828) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118208171532423) (lf 94568939356204) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505339063) (lf 8265096191712208519192) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 123159664394326) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 8707691946493453205524) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 9002839867066505691184) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 139646433067075) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 8264961094718503436332) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 16845684774) (lf 1925351) (lf 1925351))) (node (node (lf 11610988683) (lf 3539297) (lf 9445804931310846591046) (lf 11610988683)) (node (lf 103915728511141) (lf 95667175669776) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 123156980039726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 1130537662861443182) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 936845489248256136) (lf 711652308504789016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 8264916047727113371672) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 963875879145537600) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 7674737324360576057356) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 1008901980485607470) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 94568603549726) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1130500272620437512) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 7305658333195195957270) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 135251742343216) (lf 4765048839)) (node (lf 11879637129) (lf 1135030259721961539) (lf 11879637129) (lf 11879637129)) (node (lf 17114325151) (lf 954857684640301100) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1153018270220419099) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3277173) (lf 135255768875116) (lf 87420906365067)) (node (lf 26941189349415) (lf 8264961079325340647440) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 9298023803242437673012) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 7305586267904576503816) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12147925139) (lf 13087473688) (lf 12147925139) (lf 12147925139)) (node (lf 64324987297813) (lf 810731500911099928) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 138551351017536) (lf 1744981) (lf 1744981)) (node (lf 17249001657) (lf 7674638246268285353998) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832279693) (lf 12080144436) (lf 14832279693) (lf 14832279693)) (node (lf 12953526453) (lf 9371765731446508404766) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1130504670935449612) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 9445480653445977653284) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 134151425392676) (lf 1106053)) (node (lf 4362330129) (lf 105558217089088) (lf 4362330129) (lf 4362330129)) (node (lf 1564851) (lf 9371909846634584522782) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 16845537300) (lf 17114603743) (lf 17114603743))) (node (node (lf 9731907719) (lf 3359055) (lf 8781713129760258621496) (lf 9731907719)) (node (lf 1400875) (lf 9297843639466133225488) (lf 1400875) (lf 1400875)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 65427989127239) (lf 1130517868967493702) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 1143993478645645328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9298023804341949300790) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896979) (lf 8560226073697495678984) (lf 7986896979) (lf 7986896979))) (node (node (lf 87421443301523) (lf 10603749406) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772796967) (lf 9298023787849274884120) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1144037459110920268) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 130851414065166) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3375405) (lf 8707800042780114944038) (lf 872488965)) (node (lf 10773348927599370608674) (lf 1008916274136809539) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581245) (lf 7084360466799689891884) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 1130511269615927332) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1006739467) (lf 3391835) (lf 8781713136357328388164) (lf 1006739467)) (node (lf 59926672416805) (lf 774698305845559312) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276495052932) (lf 954858784151928878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 16846323828) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 79169938022416) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 8264852997332330070040) (lf 11879702701) (lf 11879702701)) (node (lf 12322920481182422974478) (lf 9298122883533751631926) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443662549) (lf 7674584201973245181964) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026205551489900690) (lf 11544059948) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418967) (lf 8265105198911463276568) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 138553498501216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 115457138711704186634616894) (lf 127553281785876) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3473717) (lf 8707746005082144538672) (lf 11074183301)) (node (lf 12282355879) (lf 14227767363) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 864785691555921964) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891))) (node (node (lf 11610988677) (lf 3178857) (lf 134154378182736) (lf 11610988677)) (node (lf 130304812916909) (lf 7084360451406527102992) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 5239505895649074839560) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570453523) (lf 783709902542848024) (lf 5570453523) (lf 5570453523)) (node (lf 12148170899) (lf 6641611576436974796824) (lf 12148170899) (lf 12148170899)) (node (lf 14027391120) (lf 1144019866924712000) (lf 14027391120) (lf 14027391120)) (node (lf 16577880279) (lf 127552744914956) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 1135002771931029550) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405158271937314840) (lf 95668115193886) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827027) (lf 1130517864806744072) (lf 1827027) (lf 1827027)) (node (lf 70926889394241) (lf 9076590800270807924758) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 9445804919216218685488) (lf 13355786375)) (node (lf 12416589989) (lf 16912449603) (lf 12416589989) (lf 12416589989)) (node (lf 70922862534705) (lf 1144008871808434220) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 1071957873766367259) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3342711) (lf 140753863966836) (lf 96217938927759)) (node (lf 61026184060967) (lf 7379562399781945344016) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595131529) (lf 1008905279020564532) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 9445471630853560107016) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 774706001822973982) (lf 14295441557) (lf 14295441557)) (node (lf 101716973740181) (lf 98966247473176) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 8265096218100487585864) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248886969) (lf 8781442890692871716878) (lf 17248886969) (lf 17248886969))) (node (node (lf 14765490324) (lf 1144013272338382900) (lf 14765490324) (lf 14765490324)) (node (lf 12953526425) (lf 7896071241543333707806) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 1130531059214909452) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 96768029491236) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 6789194543922755797030) (lf 1597573)) (node (lf 6509764625) (lf 1008911880586788928) (lf 6509764625) (lf 6509764625)) (node (lf 2056371) (lf 138549069316126) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1130494776001740822) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004103) (lf 3375445) (lf 7674737355146901635140) (lf 13490004103)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 8264961095818015064110) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957193) (lf 684626312694005776) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715618958) (lf 9371900831738748370960) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 9298059833138968330294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662515) (lf 129751499767816) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 1144001175226966046) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 8265042148516679974936) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 117661971955796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672121417788) (lf 9445804900524521013262) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483134469) (lf 3522861) (lf 134151559610406) (lf 2483134469)) (node (lf 15369347237) (lf 1144024269602144328) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 1130533259848810532) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3539291) (lf 8707800060372300988486) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 9297933711458680799248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023060679) (lf 1144009971320061998) (lf 127008023060679) (lf 127008023060679)) (node (lf 197919140266056) (lf 1130533264412213352) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 114910844559503) (lf 1008895936393117712) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 6420241640352802766872) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 138550679928886) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 7674638245168773726220) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 1135001672419401772) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 137998641618964) (lf 761939) (lf 761939)) (node (lf 141304358887647) (lf 9445831925420820168724) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 114361021104176) (lf 1006706695)) (node (lf 100617059360903) (lf 14362632278) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 105564659515436) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130504673351368752) (lf 1990819) (lf 1990819))) (node (node (lf 2080514063) (lf 3309929) (lf 8781713142954398154832) (lf 2080514063)) (node (lf 130304812884109) (lf 8264952072126085890064) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 8264961099116549947444) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564993069) (lf 8707493781512778776584) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12013723795) (lf 864780748853870616) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 7822203197156533583896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 9298113881832055013440) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 9445804899425009385484) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338640532) (lf 864790088998453300) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 98966650126366) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1130533257969762312) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 108861718052886) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 108863999754296) (lf 11208417415)) (node (lf 15637880997) (lf 1144052852273938499) (lf 15637880997) (lf 15637880997)) (node (lf 106115557171377) (lf 9371900847131911159852) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 1153022668266995739) (lf 16443613413) (lf 16443613413))) (node (node (lf 711647915559436422) (lf 3375485) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049777679) (lf 105562780467216) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 9298113875234985246772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438291503) (lf 7674638242969750470664) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 14295408773) (lf 14295408773)) (node (lf 101716973625493) (lf 819738700165857304) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 123158724870216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135256306679992) (lf 8707691943194918322190) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 2080563215) (lf 100060658950198) (lf 2080563215) (lf 2080563215)) (node (lf 499739) (lf 9371810767442782191646) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 1130538755796418572) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7305739405685070168100) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 9445525690541763067942) (lf 1597575)) (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 7084333445201925619756) (lf 4362575925) (lf 4362575925)) (node (lf 8657838161) (lf 1130512368188047382) (lf 8657838161) (lf 8657838161))) (node (node (lf 10268778629) (lf 3490133) (lf 8560226106682844512324) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 8264852992934283558928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 46734412128261) (lf 864786791067549742) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 16846028880) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957261) (lf 783705504496336912) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365777) (lf 9371954874934276915216) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436399631) (lf 12214435894) (lf 5436399631) (lf 5436399631)) (node (lf 9224480056519836713138) (lf 140746616209416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 819749694678155308) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 963853888912982040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 9371954912317672259668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131228) (lf 6789194534027151147028) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3522863) (lf 7231952435987167510576) (lf 4630814725)) (node (lf 99517413499013) (lf 1335372) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1153011673150554139) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3440993) (lf 134153707094086) (lf 42334217707533)) (node (lf 97318390292621) (lf 7084333429808762830864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 9298113871936450363438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241481) (lf 1130534364192292972) (lf 15638241481) (lf 15638241481))) (node (node (lf 114910844559497) (lf 13087408144) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 7379472332187444281368) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223433) (lf 8265042170506912530496) (lf 6510223433) (lf 6510223433)) (node (lf 9298262528114529304756) (lf 101164465455116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410071) (lf 864786790463569966) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1130484879457419272) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 7305649325995941199894) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 127555160834096) (lf 1543626759)) (node (lf 12416508069) (lf 15033172003) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 16845766704) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 3244397) (lf 130857453863016) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 7084369458605781860368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101424440460528091144) (lf 864790089602433076) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104127639725) (lf 8707502788712033533960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46732801155093) (lf 963853888912908312) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286613) (lf 9297942723055982067736) (lf 33538930286613) (lf 33538930286613)) (node (lf 16309215443) (lf 9371909865326282195008) (lf 16309215443) (lf 16309215443)) (node (lf 9372058511608756486326) (lf 90169483231246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 954862082686738484) (lf 253979) (lf 253979)) (node (lf 1515703) (lf 819741998700740638) (lf 1515703) (lf 1515703)) (node (lf 6510321749) (lf 1153059502443986952) (lf 6510321749) (lf 6510321749)) (node (lf 17249050849) (lf 9445795897723312766998) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 8707800052675719594040) (lf 40133852274697)) (node (lf 15637815433) (lf 6641512492847125954576) (lf 15637815433) (lf 15637815433)) (node (lf 9445602264933595545776) (lf 9371954890327439704108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443547813) (lf 13153894427) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3473789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943850287122137102) (lf 7822320286348798918672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7181279307) (lf 138550545711156) (lf 7181279307) (lf 7181279307)) (node (lf 139654017663206) (lf 8707691939896383438856) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 30238650343447) (lf 900806791725080606) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 9297978751853001097240) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9372081006510169096264) (lf 134705007206597) (lf 134705007206597)) (node (lf 1024123) (lf 114358739402766) (lf 1024123) (lf 1024123))) (node (node (lf 104464276177038) (lf 12215148598) (lf 104464276177038) (lf 104464276177038)) (node (lf 417835) (lf 1008893184392658974) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 882783600545136654) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 9445615761434799013924) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 127554355527716) (lf 155653)) (node (lf 2080579601) (lf 900825489529700416) (lf 2080579601) (lf 2080579601)) (node (lf 1548467) (lf 9371900839435329765406) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 1130531059349127182) (lf 778271) (lf 778271))) (node (node (lf 9740205143287027277830) (lf 3457357) (lf 130854232637496) (lf 9740205143287027277830)) (node (lf 1044936279761125512) (lf 7822104113566684741648) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 565315) (lf 810743595539005486) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458746023) (lf 1008885487811264528) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 7822284278442500816950) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 7674737322161552801800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546408279848181778) (lf 1008893184392585246) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857884217955877012) (lf 7896071238244798824472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 14362001484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 9076734911060837531662) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3260711) (lf 7674737338654227218470) (lf 1597587)) (node (lf 1400995) (lf 109962102145096) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 1130538756467507222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13490069641) (lf 3473751) (lf 134153572876356) (lf 13490069641)) (node (lf 59926403964965) (lf 6641602564839673528336) (lf 59926403964965) (lf 59926403964965)) (node (lf 954873085387358340) (lf 9298023799943902789678) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 15838576667) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219409) (lf 864770297789153296) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 7084261376612771282968) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449665551) (lf 9298113876334496874550) (lf 7449665551) (lf 7449665551)) (node (lf 13724936101522781798452) (lf 7674521151578461880332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118209782210711) (lf 94563100811308) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 116558433779736) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 138552827412566) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 9076626843361478115376) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 963886874261880899) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 100067101294636) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130531060959739942) (lf 1990887) (lf 1990887))) (node (node (lf 9731940485) (lf 3162467) (lf 127557308317776) (lf 9731940485)) (node (lf 97318390243469) (lf 9297942718657935556624) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1130538762373087342) (lf 16040960235) (lf 16040960235))) (node (node (lf 936845489248239752) (lf 774708756306296856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691405331) (lf 94568200896536) (lf 3691405331) (lf 3691405331)) (node (lf 53331750363153) (lf 1008911876090331200) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386390070) (lf 108861046964236) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825410057) (lf 11678277678) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331252) (lf 9371720695450234617886) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 1130504670667014152) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 9445480645749396258838) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 140749300564016) (lf 9597689991)) (node (lf 15637815463) (lf 1144037461594194016) (lf 15637815463) (lf 15637815463)) (node (lf 9371810785588483047582) (lf 1008900880974053420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 1130511270958104632) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387275) (lf 3162487) (lf 140753327095916) (lf 96216999387275)) (node (lf 61026184060971) (lf 100065222246416) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 9371810779537410097204) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554371817644) (lf 82472499068936) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 14295408787) (lf 1144003925751349272) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 7822230218754297856024) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 139650862661696) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577798329) (lf 96766553096206) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832607381) (lf 13087703092) (lf 14832607381) (lf 14832607381)) (node (lf 12416622745) (lf 7379562407478526738462) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 1130511268005314572) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 6789194542823244169252) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 135250937036836) (lf 1138821)) (node (lf 6509813777) (lf 954868685058244672) (lf 6509813777) (lf 6509813777)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130531059751780372) (lf 15101321375) (lf 15101321375))) (node (node (lf 110510650499207) (lf 3408207) (lf 9003074058645175894072) (lf 110510650499207)) (node (lf 3154485291) (lf 9371630615761105649680) (lf 3154485291) (lf 3154485291)) (node (lf 1614019) (lf 7379517380278345973806) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 13288128539) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473615) (lf 3539327) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 8265096187314162008080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 9371810780636921724982) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986896947) (lf 8707800026287440527368) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615582834835) (lf 13087522846) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796951) (lf 9371810764144247308312) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003799) (lf 16912449612) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419804) (lf 140747018862606) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 127554489745446) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 13423108168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980123837) (lf 7379508371979579588652) (lf 16980123837) (lf 16980123837)) (node (lf 140752589652176) (lf 1130512369127571492) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9597722763) (lf 3440987) (lf 9445831951809099235396) (lf 9597722763)) (node (lf 59926672416781) (lf 7822194185559232315408) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 1008901980485681198) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 16846340214) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697059469) (lf 954852740864573456) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783085) (lf 86871619387416) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407054862) (lf 9371909859828724056118) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662517) (lf 90169349013516) (lf 16443662517) (lf 16443662517))) (node (node (lf 7896026202252887867526) (lf 11543273516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 117657945423896) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 139653010145376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 115457138711704186097745982) (lf 129752305074196) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 9445615768031868780592) (lf 13221666949)) (node (lf 11745419399) (lf 14228676692) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 7822284272944942678060) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1153012772662198299) (lf 1925315) (lf 1925315))) (node (node (lf 774698310208405636) (lf 3211625) (lf 135253889826896) (lf 774698310208405636)) (node (lf 130304007577741) (lf 7379508356586416799760) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 9372080992216517935150) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 6493884492663606050824) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 6715398552731947221016) (lf 16308936883) (lf 16308936883)) (node (lf 15034097808) (lf 7896161332227578953792) (lf 15034097808) (lf 15034097808)) (node (lf 16577880247) (lf 129751768203276) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 1144009971319988270) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 9297942726354516951070) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 9127026696) (lf 1827019) (lf 1827019)) (node (lf 1729453183732547648) (lf 9445525681745670045718) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 9445840948013237714992) (lf 10134610055)) (node (lf 11879620745) (lf 16913031292) (lf 11879620745) (lf 11879620745)) (node (lf 8657575993) (lf 7896161321232462676012) (lf 8657575993) (lf 8657575993)) (node (lf 16443580645) (lf 1130534360702631992) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3449251) (lf 8781713156148537688168) (lf 96217938911371)) (node (lf 61026184060943) (lf 864770298393133072) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 12080218164) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735147) (lf 7305658325498614562824) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190661) (lf 783715955963707422) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 9297969744653746339864) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 116561655005256) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140753999134952) (lf 9002803819577788989454) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14765490316) (lf 864791188510081078) (lf 14765490316) (lf 14765490316)) (node (lf 1581241) (lf 8265006123018195828766) (lf 1581241) (lf 1581241)) (node (lf 16980353237) (lf 1130533258238197772) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 8707655926492527198244) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 7674638259462424887334) (lf 1138823)) (node (lf 6510092313) (lf 1008911876090257472) (lf 6510092313) (lf 6510092313)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 1144037465621446814) (lf 1130500273559961622) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 84122371432581) (lf 3391829) (lf 108864805060676) (lf 84122371432581)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1130534361642156102) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175837705) (lf 734173610343907344) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 117657408552976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 9371846809433940754486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 130851011411976) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 783720897659125804) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258023) (lf 109961363914776) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 9298122900026426048596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852565098911132447113276) (lf 82473304375316) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 140748629475366) (lf 4630618117)) (node (lf 12148056197) (lf 116553870311491) (lf 12148056197) (lf 12148056197)) (node (lf 1548461) (lf 98967589650476) (lf 1548461) (lf 1548461)) (node (lf 942187) (lf 1130534359360454692) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3318163) (lf 127556637229126) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 9371720687753653223440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118210990497927) (lf 7896161322331974303790) (lf 118210990497927) (lf 118210990497927)) (node (lf 197919140249672) (lf 1130534363923857512) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 97316510998665) (lf 1008885487811190800) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783057) (lf 6641602569237720039448) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436448841) (lf 139650191573046) (lf 5436448841) (lf 5436448841)) (node (lf 16443547861) (lf 96766418878476) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910037) (lf 1144008871808360492) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 9371954879332323426328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 138004682096667) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 6125057705276382412822) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 8560226095687728234544) (lf 1543577607)) (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1130511270421233712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154255887) (lf 3342697) (lf 9003074071839315427408) (lf 3154255887)) (node (lf 6936768500368374268044) (lf 98965710602256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 100067638165556) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 6493893499862860808200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 864774695835664408) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7895990173451506008088) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9371900858127027437632) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 81373390077966) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 878307492533633076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 9297969747952281223198) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130534357481406472) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 129752439291926) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 15637717129) (lf 5829855753602429288464) (lf 15637717129) (lf 15637717129)) (node (lf 141300197728433) (lf 117659287601196) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 891820486613844036) (lf 15906676933) (lf 15906676933))) (node (node (lf 783705509597364358) (lf 3391869) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91276186993368266130636814) (lf 9298023783451228373008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044949476249747592) (lf 117659824472116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8523735087) (lf 96766150443016) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295670933) (lf 819741998096760862) (lf 14295670933) (lf 14295670933)) (node (lf 134702591025317) (lf 7896026202248525037592) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509764628) (lf 9371954905720602493000) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 140753999036600) (lf 107761669537806) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 86441664369572064459407374) (lf 954863182198366262) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 109961766567966) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130493675953225742) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 101166076067876) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 101166210285606) (lf 1204363)) (node (lf 319523) (lf 1135012667535679552) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 7379481350381815316524) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695248) (lf 16845553686) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 110511187370117) (lf 3539285) (lf 8707800059272789360708) (lf 110511187370117)) (node (lf 1417261) (lf 86871082516496) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 7822284274044454305838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1130531063778312272) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398541) (lf 810737552788455440) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 138548129792016) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747471) (lf 1135007169977614390) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 9445804897225986129928) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 864785690951942188) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 10201169944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 138552693194836) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 96766955749396) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 101166881374256) (lf 9463472261)) (node (lf 125906229502117) (lf 622659) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7379517379178834346028) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 135253218738246) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 783705505100316688) (lf 95119232770189) (lf 95119232770189)) (node (lf 963880284776317062) (lf 9371900848231422787630) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908965) (lf 1130537662727225452) (lf 1908965) (lf 1908965))) (node (node (lf 792713258540826760) (lf 1134986279256612880) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 774702703892070424) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 109964048269376) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 95662612439086) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 6420241643651337650206) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130485978969063432) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 8560027923010472411158) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 129754184122416) (lf 2617368583)) (node (lf 11208532105) (lf 15033720928) (lf 11208532105) (lf 11208532105)) (node (lf 17114325175) (lf 109962706092076) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1130531061630828592) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239495) (lf 3285391) (lf 140753058660456) (lf 3154239495)) (node (lf 8707709974640019669132) (lf 7379517363785671557136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 7896071253637961613364) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 81372987424776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876947) (lf 1008895936929988632) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 9371729699350954491928) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419)) (node (lf 17249001717) (lf 8560027918612425900046) (lf 17249001717) (lf 17249001717))) (node (node (lf 221203) (lf 1008905283517022260) (lf 221203) (lf 221203)) (node (lf 12416639129) (lf 8264961087021922041886) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 1130493675819008012) (lf 6510321741) (lf 6510321741)) (node (lf 17249050817) (lf 7305658340891777351716) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 8781587028970692018232) (lf 9739988966106397196292)) (node (lf 15637880969) (lf 6715299469142098378768) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231151800) (lf 138550008840236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 16845930564) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 109960827043856) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 139650057355316) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 8781478916191355863048) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47830836387863) (lf 86866519416862) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 9371765728147973521432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 963886874261880908) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 8560226076996030562318) (lf 1040507) (lf 1040507))) (node (node (lf 122056462221454) (lf 13087719478) (lf 122056462221454) (lf 122056462221454)) (node (lf 417819) (lf 10603823134) (lf 417819) (lf 417819)) (node (lf 778327) (lf 1130511268139532302) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 129753378816036) (lf 155655)) (node (lf 4362330137) (lf 900827140743299136) (lf 4362330137) (lf 4362330137)) (node (lf 1548459) (lf 117658348077086) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130534357884059662) (lf 8523603999) (lf 8523603999))) (node (node (lf 9740205143287027277828) (lf 3490125) (lf 140749837434936) (lf 9740205143287027277828)) (node (lf 1044936280432230536) (lf 8264825971336519286800) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973577) (lf 3441023) (lf 1140973577) (lf 1140973577)) (node (lf 131403384938639) (lf 9664299024) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 10603487262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 8265006119719660945432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 15033172044) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 127552879132686) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 1466531) (lf 954873077803057219) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9371729710346070769708) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490135177) (lf 3490135) (lf 135253084520516) (lf 13490135177)) (node (lf 59926403964941) (lf 6715389541134645952528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1026930679425286276) (lf 9371810776238875213870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 16846258284) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429028706310520840) (lf 900809545336029200) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1369129474381430800) (lf 7379409281792660979736) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12322920488879407054918) (lf 9371900852629469298742) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13724904574675183108148) (lf 82472767504396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715326495144419672198) (lf 954857684640227372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 9298113859841822457880) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 139652339056726) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138711704186634747998) (lf 114359142055956) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 9445561724836340236336) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1008922871206674499) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 9297978762848117375020) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1130534359494672422) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743109) (lf 3195235) (lf 129756331606096) (lf 95117487743109)) (node (lf 130304007577765) (lf 9371729694952907980816) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 9371954891426951331886) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1153052355081388059) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 774702703288090648) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 9297933715856727310360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085524113) (lf 12885524544) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798700558169410289718) (lf 114358605185036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84122774184073) (lf 11677491246) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405154423445291032) (lf 7084333437505344225310) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 1130511267736879112) (lf 1810635) (lf 1810635)) (node (lf 70927023841345) (lf 6789194535126662774806) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 9003074054247129382960) (lf 10134560903)) (node (lf 12416508041) (lf 1144037459110920259) (lf 12416508041) (lf 12416508041)) (node (lf 1581121) (lf 11543347244) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1130512370469748792) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 3252619) (lf 135255903092846) (lf 87420906365063)) (node (lf 34637904994343) (lf 9297978747454954586128) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 8707538817509052563464) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268876933) (lf 1143997876692082712) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 7896017195049270280216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 9372081002112122585152) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985321) (lf 8560081961807954444302) (lf 17248985321) (lf 17248985321))) (node (node (lf 12617678988) (lf 1135006073083625524) (lf 12617678988) (lf 12617678988)) (node (lf 1515701) (lf 864777994974527518) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 1130512367516958732) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 140748495257636) (lf 1204357)) (node (lf 6510092319) (lf 954868679756505152) (lf 6510092319) (lf 6510092319)) (node (lf 2056383) (lf 9298167906335885885470) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 1130534358286712852) (lf 17114587351) (lf 17114587351))) (node (node (lf 10268778631) (lf 3457359) (lf 9445795916415010439224) (lf 10268778631)) (node (lf 11745468587) (lf 6346391609265000529936) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 819750794793762862) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 16845946950) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957263) (lf 3178881) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 116557896908816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 8265042165009354391606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577896691) (lf 8781587002582412951560) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 1134993975838007326) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 900803493458673688) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 17046683724) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419772) (lf 8781713106670514438158) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 129753513033766) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 13423370312) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 810742496027377708) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 16845668388) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3473755) (lf 114362497499206) (lf 11476770955)) (node (lf 59926403915789) (lf 8264916043329066860560) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 11677564974) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 17180917787) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 97316511015049) (lf 954842291477438480) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524526737) (lf 9297870665461944008728) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879407022094) (lf 123157516910646) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16980549861) (lf 7674593209172499939340) (lf 16980549861) (lf 16980549861))) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9372081019704308629600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457101795695841518534718) (lf 140747421515796) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 7674737344151785357360) (lf 13221798021)) (node (lf 15503646887) (lf 1135023662652096579) (lf 15503646887) (lf 15503646887)) (node (lf 8523341855) (lf 7896071249239915102252) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 828759092217905179) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3228009) (lf 140751448047696) (lf 1171471)) (node (lf 130304812884133) (lf 810727102864588816) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 7084369478396991160372) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 7674476113383164837896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 7084333434206809341976) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 8265096213702441074752) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783975) (lf 134149814779916) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 7084360459103108497438) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 16845438984) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 101165136543766) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 107764488110136) (lf 11208351879)) (node (lf 15637815461) (lf 17046986878) (lf 15637815461) (lf 15637815461)) (node (lf 8657575985) (lf 8265096202707324796972) (lf 8657575985) (lf 8657575985)) (node (lf 15638241477) (lf 1130537659237564472) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911367) (lf 3187075) (lf 9445804952201567518828) (lf 96217938911367)) (node (lf 25841409253391) (lf 7822284257551779889168) (lf 25841409253391) (lf 25841409253391)) (node (lf 936859236700815496) (lf 1144013269854945332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324271) (lf 91268592222216) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136316053) (lf 810737553727979550) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 9371756720948718764056) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879316) (lf 8265105225299742343240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153056760913526968) (lf 9076590795872761413646) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 120958896734348) (lf 900827140072210486) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953526425) (lf 105563719991326) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 1130534357749841932) (lf 1810645) (lf 1810645)) (node (lf 3449251) (lf 9445525689442251440164) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 96768163708966) (lf 1204359)) (node (lf 6510092305) (lf 12886237248) (lf 6510092305) (lf 6510092305)) (node (lf 1126004373065187498) (lf 9372080983420424912926) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3424597) (lf 9445624786226239815748) (lf 9731907717)) (node (lf 15772016811) (lf 7379409277394614468624) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 9297978763947629002798) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361882121) (lf 711647910458277904) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 123154966773776) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 954863182198439990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880243) (lf 134149546344456) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 810742495423397932) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 9298059816646293913624) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419007622332438) (lf 123159530176596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719085) (lf 7305649324896429572116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 8781713119864653971494) (lf 2483200005)) (node (lf 15369412773) (lf 117653516156995) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 909820592747806859) (lf 3375457) (lf 129755660517446) (lf 909820592747806859)) (node (lf 90673421238057828838834188) (lf 6641611572038928285712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127007083520135) (lf 8265096203806836424750) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257865) (lf 1130537662458789992) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697043081) (lf 10939924496) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460909) (lf 6715389545532692463640) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 9372080996614564446262) (lf 6510223437) (lf 6510223437)) (node (lf 16443547829) (lf 9002803818478277361676) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 810743594935025710) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 138548666662936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 138005084799003) (lf 761883) (lf 761883)) (node (lf 140204310388959) (lf 6789140491931134230550) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 8707800048277673082928) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 9371810775139363586092) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3506539) (lf 9445795929609149972560) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 9297969740255699828752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 9297978767246163886132) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590572) (lf 7674485120582419595272) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 945853788350218387) (lf 83567984533528) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638579237) (lf 8264925054926368129048) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 117660629778496) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 6493992582353198022670) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165338640520) (lf 900818892459933748) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526455) (lf 9371756724247253647390) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967398977738) (lf 1130537656016338952) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17249067201) (lf 130851950936086) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8781541992974418231352) (lf 13356032135)) (node (lf 12416589961) (lf 6346364587667236257808) (lf 12416589961) (lf 12416589961)) (node (lf 141300197695665) (lf 123156845821996) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908618) (lf 3416479) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 91277957880799342247591950) (lf 9371810759746200797200) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249731208) (lf 123157382692916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 9445525674049088651272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230218758660702340) (lf 864780749256523806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 8264961083723387158552) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 138551887888456) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753864818872) (lf 9445615749340171108366) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 105014031999119) (lf 1008906383028650038) (lf 105014031999119) (lf 105014031999119)) (node (lf 516139) (lf 954849988058906654) (lf 516139) (lf 516139)) (node (lf 794719) (lf 1130494775464869902) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 9076626836764408348708) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 8707691956389057855526) (lf 1335435)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 783720898263105580) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 1130531059885998102) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490004101) (lf 3359063) (lf 127556503011396) (lf 13490004101)) (node (lf 26941055131685) (lf 9297870661063897497616) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 7896071250339426730030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1130533262801600592) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473609) (lf 810727102260609040) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 139647641436176) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449698375) (lf 1144014369366573110) (lf 7449698375) (lf 7449698375)) (node (lf 64329148440629) (lf 9445831918823750402056) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532435) (lf 900814494413422636) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 1134990677303197720) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 139652204838996) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 8707655917696434176020) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 8707691961886615994416) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1597516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 819749695282135084) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163))) (node (node (lf 9731940491) (lf 3490145) (lf 140750776959046) (lf 9731940491)) (node (lf 130303739125925) (lf 7822203192758487072784) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035937878814244998) (lf 117659421818926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908937) (lf 1153051255569743899) (lf 1908937) (lf 1908937))) (node (node (lf 936828446616682632) (lf 1143993478645571600) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 7822194189957278826520) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 8781478918390379118604) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1677893641) (lf 954858784151855150) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 6641602572536254922782) (lf 31339772813337) (lf 31339772813337)) (node (lf 679963) (lf 1130493675550572552) (lf 679963) (lf 679963)) (node (lf 9445881521099197104318) (lf 9076536757075279380502) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 130853695766576) (lf 2617434119)) (node (lf 15637733541) (lf 15033172035) (lf 15637733541) (lf 15637733541)) (node (lf 12819226783) (lf 9298059827641410191404) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1130533260654116912) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3482023) (lf 130857722298476) (lf 3154370575)) (node (lf 8707709976289488437388) (lf 819734302119346192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371817700) (lf 8707529810309797806088) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 99516071190675) (lf 10939990040) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 9298167925027583557696) (lf 16309182611) (lf 16309182611)) (node (lf 16577896681) (lf 91268994875406) (lf 16577896681) (lf 16577896681))) (node (node (lf 221195) (lf 1008905279020490804) (lf 221195) (lf 221195)) (node (lf 12953526453) (lf 100066161770526) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130494775330652172) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 91270471270436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 79791760533807327459983364) (lf 3375437) (lf 9445669815625443835960) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 7084234350616960499728) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620231151792) (lf 139649520484396) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 9298059812248247402512) (lf 131404458762415) (lf 131404458762415)) (node (lf 128656485138570) (lf 9372080995515052818484) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407344877742) (lf 7674728314962298044424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 7379562404179991855128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 14227767372) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007723) (lf 8707800029585975410702) (lf 1007723) (lf 1007723))) (node (node (lf 122058542669974) (lf 1135007172595253302) (lf 122058542669974) (lf 122058542669974)) (node (lf 352283) (lf 1134993975838081054) (lf 352283) (lf 352283)) (node (lf 8523604055) (lf 1130512367651176462) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 130852890460196) (lf 77978150488493595035746308)) (node (lf 6509813785) (lf 105564055633984) (lf 6509813785) (lf 6509813785)) (node (lf 2056381) (lf 9298122870339612098590) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1130494775867523092) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432583) (lf 3539277) (lf 8707908139066776682552) (lf 84122371432583)) (node (lf 1044936280432214152) (lf 83572547584016) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1153059506470518852) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3473791) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458745999) (lf 1134986279256686608) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 105565330604086) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 114358336749576) (lf 7852679219) (lf 7852679219))) (node (node (lf 84023517546408279848181766) (lf 10940039198) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1135030259721961548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326247) (lf 114360350015526) (lf 1089541)) (node (lf 1351717) (lf 963880284506996808) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 6715425585324827770924) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130500274499485732) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 140750642741316) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 7084324422609508073488) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 109962840309806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 16846274670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474381414416) (lf 711652309108768792) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12322848423588385046542) (lf 117659958689846) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16980549875) (lf 7305649320498383061004) (lf 16980549875) (lf 16980549875))) (node (node (lf 7895918115861830975622) (lf 1008900880973979692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 9371900836136794882072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 9372081014206750490710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138711704186634747966) (lf 8707800032884510294036) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 107763951239216) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 14228414548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 9371765739143089799212) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1130537658029604902) (lf 1892515) (lf 1892515))) (node (node (lf 11611021453) (lf 3309923) (lf 130855843250256) (lf 11611021453)) (node (lf 103915728511117) (lf 6715425569931664982032) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 1130538762775740532) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 783715955561054232) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 9371720692151699734552) (lf 12282405043) (lf 12282405043)) (node (lf 15034097864) (lf 1135012667535753280) (lf 15034097864) (lf 15034097864)) (node (lf 17114783987) (lf 8707800028486463782924) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 13087653934) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405158271937331224) (lf 783713201681711134) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 70927023611969) (lf 8707655918795945803798) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9445795912016963928112) (lf 11208302727)) (node (lf 15637733513) (lf 16912769148) (lf 15637733513) (lf 15637733513)) (node (lf 4362543153) (lf 1135001672419475500) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 16845832248) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 3277175) (lf 140753461313646) (lf 96216999387271)) (node (lf 26941189316623) (lf 9371765723749927010320) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 954862082686812212) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554371768492) (lf 90169080578056) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 12147957909) (lf 774708756708950046) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 8264952076524132401176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135043605) (lf 13422395464) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 8707655914397899292686) (lf 17248985273) (lf 17248985273))) (node (node (lf 14765162636) (lf 1135006070465912884) (lf 14765162636) (lf 14765162636)) (node (lf 12416622745) (lf 7822284265248361283614) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 16845471756) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7674638258362913259556) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 8781695104366632828964) (lf 1335429)) (node (lf 4362280977) (lf 963875884313002048) (lf 4362280977) (lf 4362280977)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130538756333289492) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3539279) (lf 9445804923614265196600) (lf 110511187370119)) (node (lf 11611234443) (lf 6420178585559972954128) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 7822239238048180518958) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1130531063107223622) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398543) (lf 734170311808974864) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 9298113855443775946768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 109963377180726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662547) (lf 127552476479496) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 1144003926154002462) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 7896107267041817853976) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 1144052852273938508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658288700) (lf 9003083042754686468110) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 130853024677926) (lf 4630585349)) (node (lf 12148121765) (lf 1144024264971190339) (lf 12148121765) (lf 12148121765)) (node (lf 1548469) (lf 7822230229749414133804) (lf 1548469) (lf 1548469)) (node (lf 942181) (lf 1130531060825522212) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3490139) (lf 8560226107782356140102) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 94567664025616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 1135002771931103278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 17181925504) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114908697059465) (lf 963849490866397200) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460911) (lf 9371657641756916432920) (lf 12953460911) (lf 12953460911)) (node (lf 12322920488879004368910) (lf 9371954895824997842998) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980549845) (lf 91268860657676) (lf 16980549845) (lf 16980549845))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 123155503644696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 139654889193596) (lf 778333) (lf 778333)) (node (lf 141304358953199) (lf 9003074038853966594068) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3359031) (lf 108863462883376) (lf 1105927)) (node (lf 15503515783) (lf 1144030862041055299) (lf 15503515783) (lf 15503515783)) (node (lf 12953575607) (lf 8265006130714777223212) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 828759096714264624) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3260777) (lf 8707908152260916215888) (lf 25840603766799)) (node (lf 130303739076749) (lf 7822230214356251344912) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 819738699561877528) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 783709903146827800) (lf 16308953267) (lf 16308953267)) (node (lf 123159329702032) (lf 116561118134336) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783959) (lf 140746884644876) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122707067016) (lf 819754092724666420) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416639157) (lf 810734799445983262) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 8707691947592964833302) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 8707746009480191049784) (lf 13355835527)) (node (lf 12416491657) (lf 17046683715) (lf 12416491657) (lf 12416491657)) (node (lf 96718788228421268288241712) (lf 116559775957036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 1130538758749208632) (lf 15638241445) (lf 15638241445))) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 116560312827956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735143) (lf 9445480638052814864392) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925125) (lf 810734798842003486) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 117661166649416) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753999134904) (lf 101164599672846) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1302559) (lf 100066497495094) (lf 1302559) (lf 1302559)) (node (lf 1515673) (lf 9298023791147809767454) (lf 1515673) (lf 1515673)) (node (lf 2072797) (lf 1130537656284774412) (lf 2072797) (lf 2072797)) (node (lf 3482023) (lf 7231952429390097743908) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 9076590809066900946982) (lf 1335431)) (node (lf 1297071879068254224) (lf 12885450816) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 8657838173) (lf 1130511268676403222) (lf 8657838173) (lf 8657838173))) (node (node (lf 110510650499205) (lf 3473749) (lf 114362363281476) (lf 110510650499205)) (node (lf 15771984011) (lf 711647911062257680) (lf 15771984011) (lf 15771984011)) (node (lf 55531042086981) (lf 9371765740242601426990) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 13959299099) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288473613) (lf 774698305241579536) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 9298167898639304491024) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1008906378532192310) (lf 7449747527) (lf 7449747527)) (node (lf 16309182643) (lf 135249057988616) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 819749701120606252) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 954846689524023320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248573974) (lf 9298167936022699835476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224653533) (lf 8707601874500905631764) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 9445804913718660546598) (lf 4630683653)) (node (lf 15369281669) (lf 123151745384515) (lf 15369281669) (lf 15369281669)) (node (lf 2072765) (lf 9371756731943835041836) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 1130538757407031332) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3408225) (lf 130855172161606) (lf 1155085)) (node (lf 97318390292645) (lf 6715398548333900709904) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 116559910174766) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908967) (lf 1130538761970434152) (lf 1908967) (lf 1908967))) (node (node (lf 114910844559501) (lf 9664225296) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 7084324427007554584600) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 900825483691229248) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 7674674273965792755724) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910025) (lf 864786796906020910) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651826838) (lf 139648178307096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130481580922486792) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 7231862349700968775702) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 8781587024572645507120) (lf 4764803079)) (node (lf 11879637157) (lf 1135024762163740739) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 900814488574951468) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130517867491098672) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239499) (lf 3195245) (lf 129757942218856) (lf 3154239499)) (node (lf 8707655931444491223180) (lf 9371756716550672252944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 9371765743541136310324) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 78074452492296) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 954846689523949592) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 95667712540696) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 9298122889031309770816) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7674584203072756809742) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338624136) (lf 98961147322420) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639129) (lf 7084369466302363254814) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 1130538755527983112) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 140747555733526) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3293509) (lf 114361557975096) (lf 1122313)) (node (lf 15637881009) (lf 6420151563962208682000) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 9298167914032467279916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 1130517868833275972) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122169870) (lf 900799095412162576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 630859) (lf 9371954894725486215220) (lf 630859) (lf 630859)) (node (lf 140203773452463) (lf 101164197019656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 139651399532616) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 108861181181966) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 1008906378532118582) (lf 122606218043535) (lf 122606218043535)) (node (lf 516123) (lf 963857187447865374) (lf 516123) (lf 516123)) (node (lf 8523620447) (lf 1130504671069667342) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 107763280150566) (lf 1597579)) (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 1130533258909286422) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268844169) (lf 3408215) (lf 129755526299716) (lf 10268844169)) (node (lf 26941055131661) (lf 9371657637358869921808) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111478853765) (lf 8265006131814288850990) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1153035862406725659) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957257) (lf 819744752043212816) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 9372080975723843518480) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5033746447) (lf 7896161326730020814902) (lf 5033746447) (lf 5033746447)) (node (lf 68727329169461) (lf 6493893502061884063756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 900814488306475052) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669491) (lf 1143997876692156440) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 9372081013107238862932) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 101165002326036) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8781478938181588418608) (lf 11074084997)) (node (lf 1368103) (lf 138546787221571) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 7822239236948668891180) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130517866820010022) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3514795) (lf 8781713137456840015942) (lf 95117487743115)) (node (lf 130303739125901) (lf 8264925050528321617936) (lf 130303739125901) (lf 130303739125901)) (node (lf 8486466154191170060422) (lf 9371909855430677545006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1153051255569866860) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256140) (lf 734173610880778264) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 7895981166252251250712) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 954868679756578880) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162455) (lf 107761535320076) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 7084324430306089467934) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1130494775062216712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 6494001593950499291158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 134152230699056) (lf 4764917767)) (node (lf 12416589991) (lf 15033983072) (lf 12416589991) (lf 12416589991)) (node (lf 17114325167) (lf 9371846803936382615596) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1071953475719790619) (lf 7315693637) (lf 7315693637))) (node (node (lf 81604190059559036492267526) (lf 3195253) (lf 134156257230956) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 7822239221555506102288) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 105565196386356) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 6124994647185017716744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235091) (lf 10201096216) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 9371954901322555981888) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001705) (lf 7305703364793423233038) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684796045) (lf 12080930868) (lf 12684796045) (lf 12684796045)) (node (lf 106115288703129) (lf 9297978755151535980574) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1130500272888872972) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 8781397866791225835556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740205138888510980100) (lf 3391821) (lf 127555697705016) (lf 9740205138888510980100)) (node (lf 1044936280432230564) (lf 7379382255796850196496) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620231119024) (lf 9372080991117006307372) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 9371846788543219826704) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 7379562420672666271798) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663150) (lf 107761266884616) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47830836371463) (lf 963857187447791646) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424759956) (lf 864774696439644184) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 1135023662652096588) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072827) (lf 8781587005880947834894) (lf 2072827) (lf 2072827))) (node (node (lf 122058542669966) (lf 1135007169977540662) (lf 122058542669966) (lf 122058542669966)) (node (lf 94905178124558540946620442) (lf 1144001175227039774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130517865209397262) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 8781541981979301953572) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc0fc462b886607ac06081e9004a481c0a584150b9a07f2314c62b0b8218a25d8c90b10cb0ffc439886497430e6c5c2c90510a723ac429455d891618ec2ae84a90bda058c2c14b29891619dc25485ed0afa07a2390c67b091612a459486898bda07a2164c2c90916024404e8689086607a40f580c10e422ca416a8329170a481c0128163095218dc8fd86fb0f0210525c2c64723f61bec3c091369653122c33d919d02c612a2390c43303d603040f4848b0826480c1468163029e12a431b87208f631ec4594821504162c8a594c7b1165208245c247b1840608441078bea8e431c843d887028e4313f42ea4689859213a4245809d0bda12a431b86770d12027424580a50bda12a433d863f0cee18dc2e085c309ba13a404880a308660b5416e840f24060a340f081550e421d842078155051a0a3c20585a307b206b43d9c0f303fd1e5e3cb87b3042a2ec45b3871f17411ece5bf854117091e5e108820f1a9a337438f8d5c8e4309fc12a83ad0ee11a2619482750df61ebc3b842d18b820b6c2059203238607f40a581e4859319cc16882cb059207ac3cb86dc860f0fac23b43038c16188a168c4c3013a024427384e909ba0b4433983030db903fe9048f79021603fc79843038f2e4532168c67309160b3c16882bf09521b743c3877f0f2a1e5c7ab87b30d121bec18383028d1315843238721015600940b181e88607122c25485610e421ecc37d830304fe1d847b5810d02463d547b28f6d0d123d7a7b5cf79021641427abd137240e1052390c67f0d363d54828810b1eae3dec7c187211f013d5608681231eaa3d947b68f6b0e43199438286af0e42232c46fc8ef11bd482e05580f0a413043408c81231e3d481e06081e9029a0092902c7af0df1480e111828f004948061c78246a3ff114423b51fd802e194a8fdc2fd0f661bea8fcc48500c212ba470c8db11c147de1a38414a3eb088434f8652a3e71bfc3f951f180fe47be40991ed91de1fd241fc8e5107d47ae37f88c8907723b441d51e9802a006c07851e789ae132c6e351e5851a0c228f1c56923c323dc44ac8eb1129477e02084a68e27194c3c187130ba947761ff886923b7240442e51d9887a11ba8ebc41d0f1947562ee878a8937120c24d51d391da21e28e8cd3b17e608145c951cf843208aa3c6c7790f19047e088811f023a3cc23c5c7790f1547363bc84210f191c3e3c1870ea397120c32d84d109351c3e38785d4a3930d6c32e80350459471e1e291c5903a23b442b51c3851a02c407751c183fa118422e80f6a37f13dc2ed850ca37b184423087bca21f116488751bb88461b4c3c8479f8f02115430487d70f761a6c21585e70f3e1b0c24051b78c1246da28ac28d06560c3a287c50f0b6614528dcc5d90c3546de3c087d708aa1ef2386cd5b1b561f146d444818efe1e743cf870d0ce2194a23fc481080211fa3f3c04b09451f9600387e70fc946d636484fca36702bc06544c180e613028d8c8ff116944f6195913c898312342d086a1098146be22f87bea35b19b425051ab8cba08aa2bcc45b0f7115d62ba85790ba946a634086b0a34f012c0ba51a5a32221628d1c8ed1191468614d833ca33f052c0d547bf8f021efa42dc8db10b54676245821f009a009226dc4db2319466e33984a8a333465435751979c0a17528cad1911195464e33d804d094946464778812a31f137c8c6c6972311206e0a684148fd7234c11587eb1035462e24684baa313123425e51878d3a1a94185517b891a45ea8c2c52723071fbc404510b8cea1b82446d10b1119460636186f8a2ff2224478517d8f02095434f86a30f7d45ee35284bca2f3088412a5177829606928bac5e921e545ce21990f0a2e305c48b7c163004943c62f690f0a2db0594012516b8d4245a624684c0a2cf0cd423b5165891a1a94260516384421a9412a5161885211f28afc42708f523663e987d50f9a35723fdc8e50ff522264808888909b239446c47f18fe221328aec77f0f3d456e4778874913b240444e47ef8fde2232415c8f51055456644e890111e1229645f88a48fdb1fb44504855914a22fc42a5157885207aa43bc877116620628aac6bd09e9454e2f7914ca2a30fac35e87728f731e043dc514f90ea23bc465514d886e07aa8a5c6c30dbd4526197913aa28f211c47588f6a28b0a3418551438c86192437c51418c6e18e437c513f91fe23c289ec42708ed44ee1f48476a1eb0f7c87a5139881e0c4a89bc223044a105289ac28d05b144ce57d831d18b5444e21d9112a2634474237512f845e10b41694c5d883a106c62e512d81da07fa895c15303f9211647a8844a253123c24885d4a24f154c2b651258aa6164a891c48d0d3a01cc25e5121868e447e146842d08294476479886aa23710bc88cc16703d1445e57d820917e544560f581e7085e05d2889c341073544461eb81d4a21f06440fe510d8cee129a380c8110dff23b440e40f78dfe190438040f581ea004c07b48c3921611bc438c7f110e120e63f888388fc71f8c4618634a20344043d5510b91ba241a884c3d7220f0234882c19503a9440e17b9101920e20de46e88369067240441950ff8296009287ec5550b0523ce47a88f29007240440150fb9212202e45f880a91ff240447f50f988ee100c1d850f787ba43d62128476a1e710cc0f550f182d207a2877c0a503ad) (ReplayFast.packedGroup 6 0x18d2471c8ed11c5488e10d805524031a3c90040858d861b82041c08300020212910c483005e127290fc6c30df9467e0e3919ea3db0a5420a4875a3da21d290ec21b0d22091a90dc2e70489486623092158c2207f2469c8d3104d0b1e16382b90829484e32b86aea413474c46451df85d209122d5c48d09ba477a2d4c5a90b9216aa8bdc07522f544362aa85a6830b122c886400380a60614001808089730e5425c48d390ce234c355458d8d1a163425751db9e5e015c3fbc8d101020ede45987f6876b0ed420483b6a39300ec09391fa91cb08648e444b9843612e23fec21b071e091c8f586b081bf086c173824501be208447287fc9f4b00240d34f57843609148f9808089731a1c02e8246836b123425c41478436051c0da838d048e0614411880191b620021c2c06f09790e061c2840307013d562f28f4d8c0e188a79cc1930c1e169a79ac16916cf17b42c14831883a106420d8c34835b171c2e0845b0f7506a60d68015035115e63a885788dcf179431146e38dce18e4371482d8ef2178c05c91bb0da60acc239c8f905a3237441642c983ce052c88a41f78122027405180a509ce13a426e82c905a23cd413a826b04c207dc31484731ea907de21481f68fd721cc41841f78802122c3d88f57086e07dc0fc81fd0c22484c3f08f5f0e1a433408c8f4e8f2f03ac19e41f7885e10dc7ab87b1080a100424584c316ce1e5c0a5802503ee02d42e581fe83ef07dc8ed47978916079c2f6919b0952195433b87eb02321e5c7a647eb9e8a430c85687eb1e5f1a143574b67885e1ec420081df24121ec40fb8f391e5e40045b38fa49ef71d6c2c14f39821a3ce27a9c28b05ed3ce67978f591ea62d9e0df835b16ce08545af4f3585a20b24273848b0122027405180a51ef610a43d88f35242a1ec47ab840103f2484c79c8f3302324142909c40303be484a90ac1f72429485e33d823ca42b139c90a812302163de290ad051021a3d8a909c5c903ee02ac907c15500493cd621784371eae1ec420081fd03fe476c8fd848b03ce17b425486771e72414408c87971e69476e245814b23b602cc0124f39822e3ce28edc42f080e078c0ba91018aee17527bdc4e70c521f7c7bd50238bd20c0a7bdc4e71ef53d0620083a18c1607fa168c4e7014a0b448a68f54873f0e841cf84149e73048c7a2425588b2117412a4f2f9ede043483b481388ae0eba183c14b034d0b4616484dd09d2139c048809d01460294183827504d60984409848b1f063cbc197845d1eae47ec1684f2f902648347974f378de614ac43f88f511150b460ff82d10b82476a797c33d08a607fc2e085cd23b53cb63c080f69e530bdc3bd91009027130c4094f2390ce234a409c48b03ca07ac2f6919b165212a432a881302323d247918f389e4b14dc6c24f2382323cac7978f4304321a1c03084850d662324476881d10f2091c2578387071a16248cf8f249027430c40986af119223b440e88790fd63ca47a08f371e5a08642428061048e12bc1c3838d0b12467c79147eb8fd64312409c6850d0e408a3f5c8cb11de204c3f5422b843200c4156822a8fd7432483b902720020d7410d82ad04510c1e26e84e909ce122c048809d014a130c1838f83241e07ac2f6919b0952195433d87eb022e3d12907c0ff0232048c24581e503d62ca42e085ed0bde3cd4254863f0cf63f9c3cb83e502c20df43b88025068e1dd4075920e9fcf114c87b81fd1edb052c0ba47eb9e624154829904d1fce1a143578219055a00c43f54307814a0c1c7b6921188a63e0a907d16f0ec209fa906c0ab01e5481e05580ee860f0b242748091013a028c05283071eae1ec490385c1241347ec0ff520789160b448ed91fb8156032a8edc1f903fe183c89b848b03d2052c01281ab015a0f64594841507521dc2168c5c70b9a07a40fe81ff029602ac01242c985a20cd421382c908a60c1a8e1c34122570ffc8ed88f08e4344ac2ea468982c61a22164c2d1084e0cd404e82c90e413e0e7c18baf04162caa7c1c2030422302a390c48b03ca07ac2bd919b095219ec16e42c9813a0b442138b29059213a40488721018247ec19a80910146470c7c180eea3f7109c19a851507d61dc423b827f089e4676110916f8d4609528a6c7df0c513e0e228913d04ca0c2a28ac4510a293dee0528f5485a3029427382d11eab18ac30587b38f662e1c1018bec8f67083c1048b2a8c5717a4311455d81e60a3c05582da85a31374274848b0122027405180a50f6210cc2ae85c10bda466c254867b0c560b6c168840b03fd18ae04e848b014a028c04884e909ba15742f684a90cf6466c2e084330f62030431582d508160a343d9462b891602947ab8091013a030401280a309d213742ae85ed095218dc31d85c10bde10cc59487b1065203cc0ff81fb08b211840ce8f7a8abb10cc5948f570f62122c0f581e9018200942ae81630296053c25486370ce618ac0fe85a5081a116423087a11ef518ae21981e91eae07ac060802502961ec4315840b051a3d52315c4330b9a1e843d8860f0c223d5c31584591ef71d643f0876a8593122c048809d0592193431c8433095217b40f581e9018245ba390c0c10e410b2627380a505923dec19a8f8187d611fa7bdc6291edb3d7c7b5cd5b1ecb083c5d74f5f842a08445c34f579eae085410889509eaf2844107895a9eab)) (q (ReplayFast.packedGroup 6 0x2394915d19111961aaa433c06910cd0b761c682dca45300e432e86ad119646448e7829b23912146428839aa3971bfc8e5921d00364a528e5c69100c21bfc9148244a2cb0c1434f91789fff052c93683069fe311641d9405980b23d627f2c3d308ed3f7e20a82bf857e3ee636391ca9f2b0d1c1bd4f27852a194a02cd29100b1236e2be84a8864b190436e4059a50a3f7c8b28fe511b6400402c82651c56043c03384c31fe218b423388cb119a233c8ad883f10b648e419283271e4e0b7c175829b1ffe1a7c8bc8387078e06e40df8fb91f2a0eac1d381df082a1b2c8e5c0ad0531236e800805900ce236a8b5c75f0c5145967fd84e32005403e27f88629fcb0164033826122ca3f927fec45308f93fd62bf81749fdf140c8e54fdf9ff613747fb4fdb88b610527dac5e70f313ece20281ea873b0e740d54f5b80ba48aa46dc51b22d21a7480346b18d3a45a202cd2850d7a4a1480088db00b24a1480084c31eb63d647ed86b10a323f927adc09109863d647ef8fe90d631ac49274059a50a400402c88db9eb614647fe8f5b0122403a02ccf5911b64a1480080591fb602447ef40599f6a016413a8fef0cb6024426192631fea14648b58ff080b301642618fb29f6b09d426184dd24ee01647d9c6b12455236e7ac92852002236c7da82750122130c26e916b1f654a66230927f8c2207fa46dd27f04ea4a1404884c309ba3fcc800900f11b63f7e28d91690d3a3f7a46dc05b1fee196c46d84c120154a5e468862c8d631bfc358500f8a3645a434e900ea52b0e1c0d552938cb21aba91cc03324714a4628c90008cc7198c24e528f80824a3633684a49fb714647ed528b88ba07e2944c42903d14a1e22981f8a50b3d6493e927fa4fe40027dec34902a93eee29e8bfa9f6f0d340aa4fb58a323ee27d9cfbb1f6a3edc7de8fb32507196c02d88da8d670f6c1da46b1919218b6359862d0d614a0630581faa4ff14647fd41858afa061293ec069231549ee03488eaa4f3184410049019202400293bc5191fe1493e02d924ea4af1a1c12252458d3a12fa91cc5052395476e33984a4a37f02f401251bb88b20e828d5c7df08fd45f62f4842f03d544b63e98628a22717a40f34f578b92160a480cffb098a3fda47ac6570d5523b63b2847e91d71a5c25f40df80b6037a3fec6870ff9239e02a8f5691bb133c8ed48db8d0e495a46ac055248920b6211882c918f08848be4827871e209a2c6c4850b1922fe0309238917b08648d548b38ef246ea3cfc79f236d22c629a91be8f271de43c94229843208a2116c219045922be1dd911283e707640f9424184360902257c485095d091610d82448487086c121487388ba44b23d3c77b0f4d1eb63bd87ac8f531dec3d447a58ef61e923c7c7790f1d1e463bc87908f571dec3d5480d90e62032430c8bf10c122b645f88bc913322fc44c4885917e2212003c8b3000d220e46e888290f7237443d47ff91ba1ffa423c8eb108d217e47a885e8fd323d43f4487f91ea21fa431c90110c5213e480884e9157236c473434591da0d12360c8d50d8118d646386348b7f22c42df48a9915616fa453c8ad0b7d218e45385be90c322bc2df485f915216fa1ffc86307fd210643083fe8fd3217c1ff434590820d12003c7e9000d49d634e81b4a43b018490e4385891a0e1212ac22104a9485e10f92168457198411551b5891e46d23f3c48b0fcd44f6228913ca337122c8cd51ad891646b238cc7830e310a6611182988f6f1e043db47bb8f021eea3dec7810f7913f624784fc847b087c11e44a38916128a254c48b09511b363c286cc8f3b1dfc3ce479b8efe1e6a3ccc77f0f3112fe24684be86a308941a8455f8922157a3d0c77f0f41129624584a48943122c25052478d42491a8dec7812379458e03a9162a327122c8c95273881e102c1d852718aaa168a937c189004949b6070802485bb196c123c687043647ac12342d785ae101416e526b8d0e1ab292fc5bf07fe497c45752698d42462225dc48d0b1212ea933c06924cb1a748c452638d0647ac25c51a38d861b7240ec685103a468c79752618ce60dba890c4572241497e45f8862a4bb1a7c37c48798b86168a40ec21b090a207443c8247095e0e1c2c481aaa4b718348d7525988ca0f2292bd20123d747ac3575255916e224e47a8892a4a70884141510180ea45922bdc57b22011276241849ca4a3086c123522b84361a1c915516f81fa01fa1d6c07104420eb48b751df8436477a450c5bf114223ac455524f8d0e486a926c0af0ba9492e0379168a493196c34086aca40b19647974f238d8648123fcc7f91e461ab22cfcf230ff1166e2cf859aa48f123403985a1097d051e02e814691df1a5c25ec48d00d212f2413c0550d1e209a46bc8ef11ad49161c791c72401490e41d8322a45f086c91746278c12189a42ec90110ba0ffa920c6bb0ca5486e10d921aa47f0474041523d8cd2021291dc6490df948e61c6921ca46f1af40534867891a1a5c27184bc904f4804382874510ce209a2c3c757076916162c285c30b0d48d63ab85a8894f122c25352338bda079a918c6390df948be1228325107720ec40e522d880a0c22915c38d048d0dbe245804709490da61b783690829480610d9200a4530b7c079459b8b361752913c1c3010548960cc81d491d31d1c329486790ce23a2462c8ef118a) (q (ReplayFast.packedGroup 6 0x4572313c5e925ea189a9dac71525b54ece212847aa76306043d690fb03e5189e3eb8626a75f2fcc9d787df1ae2081c5c953af97e62e4c10193ada5ee2bea9d5c3e108f54bde1f592f6a7531d443dd53a788524ce29d2c5e525fd4e8e0ab81e4a74310a423d48998cf219d43d0484b865e11f22dec3651086212c42e88990b7a15b287ac33321e94e7e36985e30f254e7621b915ca73718243e98624a733178c459538d886e43c21b1c82b108a4e3214ec3f9053a0d8a9cbc71f228d4e5633c8770a2db027c1f781d50276075c0a5806b01c645b29c9c1570ad54e4627b8510a71f0f8c0eb538d85660fe41b2538b8fb24c629c4c67101094e1e44a856ca70b09444095383800e18d29c0c4410f513f962278fe4a3570fb48d5537992124dde45693758a6a186a9b9c4210e3e1e3a493c92717e54dae4528592a39b109c9ac934e924f47344938d3a818b13dc43140bf818a02fa57ec22f06f502fe05f802495ef218c44a84ff89fe15a2574c673094d2a5643088fa924f08242198af926c617a454a81e92702059c57e892715b60d041dd8af726f1249e1048ae915f24d8c54a84330bd22494493910726d52bf638d937726e62bf257cc20d1ae12ba69ba820d1ae24dd4574936315292ba69ba820915d22be41a0938188664d8c2f481e902ce2b2a57cc3e715f14dfe2f49118a6fb11bc88e879095f34dd41048af8a6f721541cd4af995f24d8c9bccafd0fb24d2a57cc3b926f24d8c57bcacb086645cc2f481e915ee2be40ab85df228e1f043e286250c122bfa9bcd36326ef2b2c8b9871f15f14dd68e68d3aa6e710d43ec85e70f392e161cd8b850f514dc627b850aa6df17a49b5536d8c121f3c312536ba2ea07a402180c102b600928a3c421228e1e3a9b4c853100d33fe33b84a4972317a40f44ae9a39a2ba467f8b91152a08241ed8adaa6c710cc9b14cff99fe2df25c8c433239a2ba49b18b90a6cf182431153658aae05529b1c5e925d52e469b18b7d041a2e429b1d36307b634329b1c20d19ff0f6c67f53498c064d229b0c3e9011a07529aec3ed08f54d668a985ef059645729abc16706fd4d36117837ca613109c1959308a68715542d251cda69a4d0c9ac935726864d349ac84270f824d841f68afb1aea0ce423b840b089e43c406382d905a6343c6b581e50d9e089c0ab816719ca0d04210871f26ba47329b0cafb26bf031c8a9535d91ee211c1b3535b818e07929acc20b1ae14d5e1f6847f06722bea9aac5e725fd4d4e27b852aa6a301b401252e78c764b9a9a7c3ed08fd4d3696f80c70fbe4d2e2a48628a6872ba45c9534191f622b430d4ae983620814103934115d24d0c6b8534981ba07ca574cae90bd234e29a3c455268b1f5423e517780e645da9a1c0c725bd4d061018afaa67f0b9c1cb5183a30614aa592c44f07aa11da574c43325d62a545be8be304062ba254aca950412081453f4a95964a083c54a533d8c16443a99dc47305612ec63bd874106822ec299cc44f07aa11ea99bc42b26154bf622e92fca66b0374301877b0de614ac445888f0fde217c406890703e6162c3d65333911a1492998c60109ee4ca2997d15d265b1b3c288532b8de61eaa8c2c603030212b48c281f2a6434c842925147a28e0d92994c7ab111a14aa993c40f05a94c962aa857ea647102c16a5321911a1eb298fc17303d14c761f092f6a637221448453198e621e7298bc9030aa2217a98ac86112114c4e44a8568a6231254852530f8e5e1e725d8cbb10f594c363798ca6a6170ccc984c45108f94c1e2f49288a60b1d043d453038fbe4bea980c5e525f617242bf52ff8c0e189297ec0e907414bee2f28624a5f30fa497bc33b08fd4bd63eb84550bd210a40f5813708f94bce19d87df1f0120e641c888e914b229448452f18d4212f2977c88511f54bb647c88830a214bae06381eaa5d3012c8ed52e78c921b72972c44d03e61ea40bb873b07654b8e1248308a5c31fbc29352df8bd2455a7e0c5e903d53bae039918a9dc3113c1e9847a9dbf3f04770806100be3b7a770cfc11dd601747704fc180a6015402b8fc0a4f7199c9534307838a0c1a271c4e324f54696957835d23490146028810700f507860f085d4a1ff01ac87f52dd8d22091296dc14d06a145960369164a5b3044404152d785ee20dc42052d58c121eea331c06f24c9159e2b38662a5a700bc46e51c7917e0e348e352d18b1206d2967c85d10520aca91dc64324754ae633d92b8a59b19941b0807b23de08b2965c60f03fd1c463888350a59314d45d752c7913e163a962c04709454b0e32e92a6a58319ec02684a8a57f02bc8da529781060edc94b47f98d0a133c016865d0ff14af63658298a57700bc040516f805201448b752b9809a129a3fcc7f900fd4ade178925689cb19b4272836e830b012c0c252b58a22477e44188a68d171a2c8ef44db80ea136a957c35d255d4ace039918ca563199c24d44df8d2e137a957c66504594ab61a383b2a55708b48d2d1a50789137e26f8384a553132c35652a780620a9c8e752a5806e0d6c11652a380ba0e3492852a18ada4a7e44a88a8a52300e4263929104594a762e085a6a53706340aa529588ce48ba948d19111963cba942c58124ef1724311526d86b623948d283c8a45f016c1738687245d46668cc88bca4c7109c23b840b05b11e9e5d887a6a473) (ReplayFast.packedGroup 6 0x116420a547d85a24cbaa3dc2910d994c7e217931ea8f3194ca378253076151be3a587550ca5519605c82b2a8bb22144174ff1868e3fc2a2ac42f03d146162229184a59b00d496651f380aa47ca14ec41f05394a463339290a5531a1495441738e6e05caa27c45328c950ce2f99124a8531994a27540b863650a29fdc42128654f5e21593d698bb155462e53598a6a502a9abc60127f54ade2179356a43710d49ac477d80aa4ada1cec15107390d1602d921a843b08741a246c18efa1b029dfc60528dd4c162239304a73f10c4a2e52b180724ac296ec06125b94dce2f093728acf10ac9df4037806e159a183c065060d4db6211939ea5d710cc975531f8bda4c7a2c6c5e726d9017e02f858ca5eb114c1d0528f885243c2167c675059d0db61b6945491b719dc46d521788564bd2493c5ef124d13a6274928e809b013490b547788a64ff2a3ac60b0c4951ce0f59411019551c60f481eb015645c2a13c17103d905ce1a38173284d51be22687a89027092440953058bfa4c12a36c60908b61eea9b7c43326dd51ae06393baa8d3379c2ea5467885e43c2a32c33908f94b8e22b92e2a8c7184423087baa8c313dc2ef85bea8bf064422c83aea8bb1cc43cd545b8856114c9eb545983fe21029a8c40f080608bc16a534d86160c3c0559350a64f10b41f2822f264e4d32a2bc74f0edd23a63a688e8a4f3118493c42cf808a0b3c11e425584aa07f2a00c5fb0aa650042c85455829a1c4292bc05524ad236e02588da91df13a4477545380ca052c0e281aaa8a31a7437c544f86c208b2a26c009231147ae8f58244848f0e34123544b80d603e224dc667093551260d781d0893700e424d51fd8072199c8e74877803247f224dc49b10ee473a952c6672549511e16f8244a88b196c24d54438cd21b82a20c69b0df947ce17381bb071a01448f98240a3e347c48e7543f85fe03d2a1ec1bb010550ee02a807e86474b0c41e8322a8730ba4649524385d2490c34554358072199ca1a927a940b11a450244e78ce6010427384a4a86f1f6c23e543590ee126aa19c15917e550c6393879ca85f1c9c38c542d85a61b8aa15cac115e250a618b8aaea84f0f3c1bf540d80925032a12c7f500f5508e33980848ff3015c3fc4f238d363c8aa10c057095d47d636191f4a83f087c110827ea83b1904370407d822201f2372c6410dc902ee05481010175506e2638f2e90eb126c43a807e907b464441e54198eca1e82a0bd22b11795056248848d0b49504e2f680b30156175420381eaa823454c02193daa81f06740d08024a81b0de49fb540b8bb64e429fdc28b01a64feaa04c4590c1e068c0fe4d598be617dc6ac540789ea13b434b9168a80b11640c881f8a807183c0c981faa803149c9ffc7ef11454ff6307819303f94fee18c93f988961bcc79453ed88b2067c0fc50af8b9e172c2d350998bee17e45f84f09a1323c2426490aea5db17b43ec872f124d474621780b71f812fce2f0871f0f2647848934927886e1e72420c841124e474257cc5e325da4e7a493c84117e6249c57c539d8bde4e729edc5ef27b52be657c8d3a84970fbc198824aa65f106c18b93ec91674cbc45953f78cf208f29efc5ef27bd092e125827ca7eb1c6c2b653f388be0c463a7860d0f750c36188840b06194fc60b49232a77710bc9dd53ef8bb64d0445953ed85160aca2b2c1d90c0613dc43185650a25249e42089271a754cbe27b8a94a61b154c4314927924e445e2f4939b1aed31760b48580924f249c5f983ef18ba445a6b7c24924e60c2a62ed30d0c521f643718c5d0f8235bc302877b087e076462d8d671aea13dc36985e30f2223c440188ff10c61ea49e2858b8b16431428d81f2a61b316c2f493ed02d214c46b793e30c0a1dec0ec8d6b1ace154c2ef84f7114e220c99786e31aea1f14986532f8bd210dc8a987d9016e4cba6b7c5e927de1f6497f8d6ea7df35bc2f493e325fe3d343e086e327da05a462d8d6b1aea4c3698684671ace1b4c840530d8bc233946b393730da623c447f93c5261a0cc482d53ed83ae04d40f353eb952a4dca9f4c19703a94f9e30487d327cb117c3de53e38bd2446a9f0c9050f514f7e0b393daa7bb1f6431453db886e07a29ecc6f305ed4ebe4418808a5eb179c97a51038de6440c3d64841924e2fcc42093ae908702dc0f2484198b62104421482d85160c64416484390860fa46b88ce504162bec9bfc09f2387059c0eb484399ca10949bf4841a3861f7c8e1841f07d2076497c847f062a0cbc57d8ca7019e1124145842921e217a496f93c91dc235ac0f480b71aee343c0ab877b0c0a0d04967885d07fe21043678843101620dc9e581f305e635d41c693ad8e3e0d928e1cd710416470c3e092f915f5470e6b8842904160fa48e18afb1aee0cec22a8476a38735c4214820b03b21dec2269149083e2bec9d68ca706761f6c878828b1fca35d46b58d0f0bba470c9b953d787da4f563ed847aa29311448a453d388561f7477053d188a24f3e21493cd87da1f7c23d53a187da4e829e5c42b22b94d7621487c126b94ec6302844d0e824ec29e4c5e90fae4f0a9e3c42507be11ea9c3d38711ed4f1622686050f554f0e3048624a7830d5442e53bf88aa1f4423d53bd88a20ccc23b53bb82ce07929dcc7590ee520e617b88390a5543d622890f4a76f03747b452f58fba)))) (q (q (ReplayFast.packedGroup 6 0x17c488d8cf52b6e45cc6c28f250a9636542f184f71d3e4dcc2a98a94ab6f36a438695b598ea53246c2559b83020fd29d9c3dd2765553e0cb806303a952c630794b0aa3300ec0e65211aa32109c19a847f08fa0fa490855199b5231d4214959b07d24a3c8a48d95198254642f0828b2b6a33d49dd952f016e1c6caa78472ab6b0a2c38f951b1b09566e214959b1f05509e2f684330192509a17cd21b1ff9060e22381828543107c150835d06aa0be2ad9c0b722a556c6215930eab5f10641b255ada8225292ad5c19103a156a6165833caad355a467a55a7883a1e42389c6a10e25449e0ac9126ab4b0a2c18c9534ab470a2c20f87e89ffb10a47fe558b8de6562aad0c4210f2554b631b86752a59204e1ec8812ab3f184c2ea559d81ee1a9aa94d3db282205d27dcd39d124e10dc3bf84532a26454c9ed847d07a20db41abc32f066a3ee2158c82b0fd20d5c1584809900a20243f48837067e54a4179559b88a656661f5847aab2f36a4aa7d54f18e950c621a9430aa7310d420a43f987f20cfca9c82f2ab2b006c00a80f2ab271d443df439b877a0e6a9a3c427066a4d1a38bc7170ab60d42ac8c34f07612e8622381830e8205f45d0558f88ba191c32686f92a9148de91b827ca6231d0498855458c8e193437c5391a72236120c3c71f0bc205648a341838bfa5512002c187000a060aab2c73b2ac95636a568d5aa2bf114c8af530f8bd64c3aac5c4f70a6e14aaac4cdab0de6330289dc4532275561e0be83f4ab0b0d341d955838e8222baac0c3d90761559e13f9567050955fe8de82ff2531212e228884aaafb113cabdc3d108f15466a8c8cc0aaf31a5c329557788060ecaabac72f0f3155ce35e8284aae31f543dd556f847e0334184556d869a204aab5c2ff067955a61dd8d2c82130c0408450f984920cbc22990f8aacf00fc9fb43f5888e1d045d0930485f3219447e878c85eb0be41fa82f4aacb1c6c3b755638e661ca4a42556180c603caaafc7330ca54c662189318aabb0114021837a822b10c408a847aa7ab10c41f093d4a90b1bd4a4254f5aab253d4065555b86fe01241be55598026002406555578b8255560ff9553a392075aaa8c50f25de4e62aa7c6d31b0919ae337866b07015226a448d5aa70b067c9c2554d8ce21b7aaa5c07106195526111822106154da69b48396aa8f19d436f55458e821eb2aa1c3470e6a1caca3c51ed8f0a47b2aa0c19f03360092a9fc30704f9545e021804507014af623094bc9e6300240794115aa2e249a084c0b12579040e081811501fa042479851298bde4e7489486c3237954f639887cd124d54ee2ad85d4a9bf05bca6f5539847e0eba9d4c45b275154de03981aaaa6b112c06986f30c0214dc27b883888e7108c15984730f2551fe1a3947eaa671cc4493553182ae4f6a1ffc80b07fd4f669ec8828a2071804881552fa56e10249e3552d84fe0a1c0339178aa570a2ca8d4fb99f721052442c8850a2154a611f83b0aa4f1aec14153d990664f62a92c06b0349548e14582aeaa431f54a7645938bf6222444e852b0b76164a9ecc44b01a64f62a8fc45303fd54763e09356aa37108c9b6847328c9546618c8c74aa2f0dd49ed5515851a0ca416a53298c024ca2894c77f28c646f4308869b22514c8e9918478aa27114c23d55118d3e1beaa87c5cb018202d21a5c5590e921cac1a5550da37a1d84a434f03898e3c0aa85c1fd00d607faa84c42d02de03240f24f1f91e23b4e47f93048f4f48340fc41159da63c7c08a8f6082073b4c76581031de10e261c487a6aa0f00ec053550580c64832a81c36b08291e9e221838f05da1e9aa80d21f0ab953fe0dd8f18a9fb0d1c3a883b0a9f71af414154f980ca06aaa7bc45508f553d600681aaa9e70cd487b54f1866a11faa77c28704fe4676033919ca937117ca4d54ed8ea2518aa75c1a103f5231e3088461118d53a620e878ea9cf1024a5e54e5832607420b6c73702da0e02a71c5230b31526e37b86f52935538636782b2a25344a424054df84660deaa6ec6e90e76521a995c6012655536e0238580a983118430894c0a9b31af43ba54d7832e12cc2d454d5844a527288cc42d08ba4eec88c80c1019217042e38873223e0092a69c78505221052937c18f24dd5346113871b070149fe23080cd24fd08ee11d87350701533e0c49364a99b155479a54cb91e61e4288fc349223d529607694a4847308e40b58380a9934e64a63d2ef290553163e09398a987089c1bd54c1a97a4eeaa5fd207001247eaa5ec1ff0156523aa5dd03d208a1e2482054b98c22443aa5bc1ff296b02c4a4754b382c205bc01254838bc61b4ca4154b1a81e07f2a57c3ad03a9231e463806d24fd52b618d8cc0a46318dc91854ab85221bf2a54c40f080a3c9aa53c40f080a0df2a52c0eb0049528e0ae8024a94307f439081aa86970d2c38c549f94be296c329525b8e9e496aa4ec3490049526e216911f226e0d2c329482f86320a2c21185e30da602e4a32882f110a4e42a4cc04709e9525e0f4949703d53c9e89b8f270829524e21e9492a92f010c065549583d607a402191faa92710ec648484d909a2052a48c071118d523e0fe81ff00d603caa46c0470951522e00d81aaa9130c7463a54878c2211843df54858dee194aa38c5ed28e1520e05c93918a6e4e42a32c6d328c9520637491bca8ff) (ReplayFast.packedGroup 6 0x52c622994b0ac1f1f64493560d8fba1e72b05c5e521f9561e1a09586ac131174308929903fa0624a5256078fb64f2aafbc7312bed58161dd846eab631f6cad8560388be1ee2adfc69703694e1e9b9871f270d552622681f2a1f30f4487c5129886e44a2a7ec3cf29f954be1ef952ea9b30fbca6c5527886a56faa89c4452a4d3c961eb8f24a99f10a4a89415f82be533a995c44b265505ce2178172a8531794a3a4035806a50a2a27c427289d2076030881c8acb177c2b252e58c0a4b928e5c06b23954d36aa4934c86c7107c1b14bb1888e2ec299ac44d26693ffe0358ffeab5b111c6444c97888210f421d8c96a05f3bfc2688f0e9ebb40bc7ae8f8905d23d8a817d02f2b5a4052b00c4230f1d24fe109893e92a308344a85235833248d2affcbd7260a2fc2a65c41d299505b61f3816ca537057494d4c098bee17e42f98c08abfb17dc2fc8a9e9d9b4e6455341018206041c080810f1d993b2623184148237048408d8ec88d4b1a9432955bdab7a414214bc2970d9957ee435846eab7b56f47bc55e7abca3bfcaf38f0e897f18dc25f55f98b9e17142c155f788621e82afac40908020df2af9c0b915f157c600d800d019557a610f95e8abdf17bc3d051ff884a47faaf6c0b1082957ae26a9096909b52cc0f446d5909a1b52af2d5e5213a132485955e984460b52af3c4c71e09579626784d52125578e2ed85d91a7d545ea8b91faa537156c94d558b8bb617645804a8dab162a321c0d19309421f9c33b8380abc317bc8a980ab28e5577e2fb93eeabbb3b2c251550195662b1418b8af49d9710bc0b7804703c9047ea80811f0232048c76555db885e53541bf837d043e52ca929c21f24a5575610f95d488e71b4c1458472a5370d2494d46e58c6e1b92aecc5dd0bb62c1aaebd48708c2491c0fe54a38086528aaeac22104f9574e85690c3099e3c1aae8c67309415236339948ca41f072c0e4920e9fb71e041a38fdaab9f2aec18b8aa8ab9b17742ed8bfcab9714f49f755c78bba176c6a355c5885e527689b949d082956f6083810f1e0d40be17582e7205d56b6178905c92a3081c4a8558d9e660ab47f4558ba7322a72abad03b20360ba48414a738bba176c2ec8d7e8f6318543d8957514e555ee2e18154aaeb081c1098a9294e729cc1068a7c9563106c20e8ab0aad317cc2c7548b8026522a57cc6d308462be2aafc5ed25d54e461ed809f0d6e4e42a93c5ff030207ca394c7292abd54962f59574a713249c9c4939ca9ef19c437054bbaa4e3ff21ccc853073152de89f879094bf0d04ad142c7858e297a54ac19504a20ed2163ca95058e0fb47c154898cd219c43b64a5f858e297a9ecc4292af54e46126828498bb17b462e53518bda07aa54aca95251710a4a7b511987b2092493992e29ed701c48bc4a5fa232356a180d391082903be0779524858f2a54230861103fa4a6479882c71ffa46f4a31878114be5634a4486f5060210cc89b841527220544a8493512b7a18f436e4a5f952a1e0430891bd058e297c94c93d922ca11840fe8f6b296e4eec217928b015644dc93754b79ed60fbc1638a951e624f6430891bd2532459423081fd28c603ec9c894b7086656b435d875d229652ecab482c71ffa356aa5dca951e620b1ca5d8da8a96f4a642308611237a1e0420a8301296d3dae1638ffd1ed555fe14592d69e6311843c08437226e44a2163d5c5152a1184308878101f6571c887958b03fa55fc4638433058e297c79854d3819205940f24f31aafe118430881fd253246f4a318f3129a64e42ae3ca9508c218443c095c72a1607f416395c988c253b418881aa858f10cc0a8814b058e0792ae3d5c5152a03ecac5539187524e42ae2ca950852544c1ee9527a8c610a4a8984610c2207f41d2950b253246f43c09391082a042416381e50622467aa80c11f1d9a045c77854d3a8c646f434d861108c2542c94c842d045e5402798c3ef08c21e0489b94d3082a56f447482b70132549a005c00b1e61570e0e481fca883534ca2055c18016002407840ef8036005407755bf8db61cb43cd55bda94a5102adcc23d0092075aad6c3ef2ace1dd2ac5d57f06794f66a768a94a723054438a528b87c608cc04c827c8e2b1c541a84f65876605dc0f94a959b562a54adc82091eca4e7436793d922a6030405b93db02b610dc878941114b6297c6058d851b2a49bc2ef939110fa2224ab68cc12b5a4a2aab6c60101a6562a9ecca951eca4e7436789272b720824ab6948922a602dc9ed815b282210dc3bf8a5b14be302c63a93d9198256dc22e95ad06da07e420a829324dd4f6614593d9265d3d967b295b8ab770fbc0ea55b9aada356aadbd3db02b656b4a0254f187d253c2ab6ca9508561dec9088ee11a5a111c1f6842b1dc234b423f847b062a114c2288c0b19824e7490d915327be07643678c75016e33d4145841f06824b3a908cfb91f0544661048c0a952b2a549089118a95b0334a0251199ab6083c1f78baea0fb079438f8157228d3c960c5956c9187230c9824a95a4221c3407d8d5b14b6297c1078209175e302c54a8d2d2b6e52b488c8f250a9655a483e54ada2e636542198da91ab61c3407d94ad1982447467a81672776446c06085c115fa1024a47511d883a0eec9b98e9fa23a476254ad2111ab60824605820f175e36a4386877b01f650248878da10b82)) (q (ReplayFast.packedGroup 6 0x132c72090211eea018445f8e130d163882087d0ab006e09bc12d810f007e00dc26185cd0ba2169c93e403f85d600dc261803f248e1234855826f04d6096c13987850f06087c3b886790ca619fc34e8e411cb2399c7558ea71cf60e3c174865b11a6090a175c411081a096c1378037098600fc92383b104d6104c874869d0616390472c8e671d563a9c1c79438807f09ac12d826f006e42ac01f810e85c30b8426584d11ce90b8674484c71ced043e84a805d1d1a132c7208e671d5640840308f75240100fe02e90e9007e396202ece8d098e39ea01fc6370d363a34209840d0616130c20384c7099639047338e991d4e39ec17484e706de408423b82d91bce119c1558c18806f09cc75091ef0dfe09bc13587850f02396401b862f0d0e386c02e92a3097209143458e6b1cde0b7c8f5403784b618b4465915b007e19fc3438037212900fe135826f23de396431688cf10b61bfc3c18781021e18bc928838705d600fc35085a10eb100fe8e986ff0d1649441c385b3048a0b8416f924f0ba61e0c20385cd081a171c3c085d10dae514c3ac869b1d2636cc8cb8e0d23f217ec23b8467037e00fc1e480a506b22ec469e46d78f0a1e042c484af0dad16ce3c187811cd61a6c3ac85890b4212bc73242eb870e09bc73391ef0dfe1a2c8e984070b8e480476182eb1d2a47e42c4945303d100fe8e991f90b12472c0518b7c806f096c246803f0f0a1e0c2e385d1043e43a43298e3b0cf208d472380371fea381a087c10f098216cc31746d7a3d63a4a317c25b1c81043e12d810f1c8216ce0308e8c85cb35c429a8d66821f096c137810f05ca3902175c26f091a09cc3c28783043e1a749ca865285cb399c1c78eaa821f1044206825b04de0ec413591ef1cb21bfc3c284130f020b94184810f05d6493c17485b31c090bae3c287811bea0bac2d98e44821f090c6458df509c2028c71f810f156d0b9612d91ef0dfe0b941218e4085cb096c1358e590f0a1e0416f82e51c920ba476185b38d3a1c0a172c25b1c82096c135826f23de396417482df082210341d8806511c60b9405280a3091a1e143c18781043e03cca45858909621d1432987030e0a19e476042e584e6096c135826f23de396417082e505d2104420683b1019a12ac31688cb11ae238c3bb877f0f02198c6888d131b661dcc3b887c10e363bac300932b0b12240c483874511e61fbc319862f0e1614bc3f485b309ee108c36b878aa3df232431690aa9feb07140a58ff4a3d71a6c38150e98f0a1e0c10f848b0cf6194a855c2731d41425634286871c79408675284e71d313fe67208e59249e38027ebce8f1cfa13246e74e838cb619647414fad8d220d1438091fc9f1710acb06485980c221627bac65711a53d3e7a184c71e7d3cae085922e9e3b016c17388589e030aa4795483d907a0c9a12ac3a304a93bd63e393809ddf2c6c3698b049dd3196ca0d48ef8852079242cc68723d520ee3c0949a904307f442047fb8862179c9c544db88aa55c2120c60b08a607f2028c75f04820144133903280a3136c26196350ebe014485396131e3101463af84db0fea0904028826320651fd641d90bc80a31d7c3ae963509b6090441d963b0ff6137c02888591e3a3bd47748039104101460178f8b21d240cc831805104ba1fd48069191255d1fee85590211e02425412e826309be3fe48258f75005a01448f792ae84831d7c3ae963509b61fec11f84c3214e43a4866824110763c6485e802f2c26491c26f8fd71f160e348f991a504da4032120c27304f240348318039255e204437f8241248e42f4348834511bf3e2c42bc12f0a91090695788110dfe3f5c45f838d00ba42f412084df05ce3e2a3fdc4c30a6258ecb1c827304f2099c9239033214e43a480690631fae00e41c6805d255e204437f868b0482439c17386631f15136e3af87fb10ae136c819485984e6097477744db84ce136cb1f48578ebe1fec42b84e92c7d215e3af875d21d2215c26191932019215eb1a875f0986491c7eb838d0d760d7433288ef1e9e129c2b0885729fe0f1242bc85910ae237c37f96309e9f009c025963d23491fee261928d0ff6130c34a944c8ff713a43fd482186ba4abc40b885b2c81206640c83b72c851fee3fd875f0eba1aecb1a8fad1e9e20848195643822201eab20c4670791208687484c3094a464c013900d255e20641db802700aa01ec07d85488ff71d7c78c40bb868a02ec3fd88209f5b1d7c7d696349e9f1394261826704ba098c80690e91e9e4b3602584a49f5b070c78c4f4fac7a3c6485e90631f5a3d3c02b8113259958fe78c90bd099a4332b1ecf1903823eb2b1cd63921793ec61ad835d1f6147ce017903320c647cc7eb563b9e32429c26990cc90773c6426490a686430184174868b10760c82b1cd0a7098a4332b1bc02d00fd01f6014807ca3f31a448fc56358ec61d7c842563386ba0aa411456318e4a18c4951562fa00a420486f962d80724abab15c13902664004862822b1e8958a61ae90a2ac4f45ec18456258f8e33ea9a8c42926a1588e63786d31af9588623d933908aa1d62b0fc5c90c415876b0e8afb0a7a2c12b0ec5430a82359ab0dc4252bea11e2b0cc13908fd585e804878920195856819878920614c8e2139322ac2713240dd90bd248e3f5ab08d0a3214e1e2484f53258bca4c923cdc42b0f35) (q (ReplayFast.packedGroup 6 0xb140148e930376492203dc053000a000c12b8e55023a0b12029c2c50006095c029811d1cb1014e10f8003020e08d411b8679045e0b1412c825704ba171c2e880531cb63944123857f0101014e10f8003020e08d411b82310cf208cc11782c504b20974121807b048e3854029807f0c59091e31688d1076e50f470d42438b8e17442bf8ea10103399c94b81b11eda0202119c22f058a000c12c825704ba398c73e8e530c5a23441db811d244d08be0028003043e19ec0838e8c83832e545c686d3167106ee46883b7244d041e3c28783091a1a9201bc7810df1001601b80051b99020e28b8dd30d3e1e143c085190e060c146db4005800a01ee001825d1d4100a63c2878124b90016267862d0052000c00290e90d46093c12682571cb2133c34288c923a650842c488d1076e01ec08e8083036206ac0a5808080f7386c02f8eaa8053000c12c8e66800b133c02b800304b2095c002807b1ca2398c7368029046608bc774807f805e23441db807f01f6044c0838de123f637da03dc005099e1a143bb8e7b005e06ec6da8387038201ea0ddc65b005e00a41bc88dd005e133c3428777038236c403dcee9119623248ad91d304865114a1085df0aa615b427b85fb253d00a633c87830efe1ce42b08ee9229e090a002c4cf0d0a000c12c8257000a394c94988d1076e48fc0e18e62800b000c12c84cf00ae095c017920511a20edc123807f0386047472840039c820b1403d86ff1192207c8ad8029000606ec1348e83000909a63c1877f06e619e439c85611cf6090e32d84d5244106ee31684c32325051e27c88850d8101ee001826900f6396207ec6ad0b3e50ea03dc02900aa1a2c753925705be3cb2014c00304e23a82001c00300523a8201fd40d0ee100a635b821f0cde00a4136807b1cce00dc3c2878321d2194c746803f09921af4516403f807e3a147298407081a1d7c35e84791d0e043c502403f807e38ea03dc0031cce00dc10f8dcf04da19bc35b90e900521e143c1865300f6375c0878dc1080e10343af86bd08f228146ec407b9b7e00fe20684110e760e3c1d889fa80531e143c1848d2af1000e00182c4804f196c002c6870d55000e0018e7b09aa196c00283b711a249ac72040059cce390402a81c3048d000e73380370d520a1400282c501fa000c01f814b1c8201ec01486570cb2009c75d40298052133c93588dd11a206c41db881d22de01ac70040fd807e15f4960407b9cce00dc3548285058a03f40e1807a81fb43a43bf86570cb237bc75d82c30dc901ee73380370d520a1400282c51c82133c02b90e90cfe49ac46488d10dfe0edc122808305be03ec03d82c31bcd01ee93588cf10b601341a9807a807f020401f802b1c1100fe2678057007d02060e08e0880f7496419e403f8fee18b2002d0e90cfe19ec24580370d520a1473387850ba6173420685c70f02104410f80051b7e371c389869d0762375c6e9838f004e34cc6e888f511921bfc3798242800b001401b86a9050a009c75240059cce3a3487485cd0cf6087c24585c70f0a174c38986570cfe3aac72088d32445000e733803f04da00dc3c28783043e000c39d82c50792390c70e8055071e1a3c91181bb1046209440083b700f639f4017808109863f5c24688d506a603f40a38231000a194a0a3d3f7047a3ad431b92d1104d03f600480491c1612ec0a3407b84da390c9118825076e208c40081bb071e1cec8748005009a0d4c46a400584da390c02a878105860ca419b8de900524b6403d84c301fa380cace80f500de07bc8c5858900090f2601f80031c82009c34182c500aa488c41286ff076e232447a8e1f037623541a983c9048e39fa1e4c027009a0b0c6f580292c85009e3c2877f004d0b763c2878128a10b1601b8dcc804f0b14aa34003807e09b401b80031b9a390401386a11d55091e26a92ba804f12343c28783043e43a43298655004e3a8402a82471c35009e75084d51cf5000e01f826d082210341d78037004e43a40878edf095e000c6e78dbf05ba3712001c4af00060f22257c7830f0238747118e191c2e42543ac8589095e48247744003871a06ec00188bf1eb63a3a001c7830f02208c4128801076e000c0408589005e1d6474243c99c86384471e8e3b03760e1e32d92d2804f390433f80371dbe00fc13680270d363adc6eb8e231d2a133c7ad81bb104a1bfc1db88c925b202049498df100563b1c161940d1c1d009e01b8edf007e104420683af004e0e3470d40278cfe494437f88c91046216c31b826d006e1e143bf8e8d07920e1c16f83290dbe009c2d68dcf11ea3742013c67f006e009c6e792131ba1009e31b867f0376239c01383c4870f19fc92886ff119209b401b83868b5b00dc0dd84cf078a3f5c1a9804c804f0d4c013823c879336ec70e8e21099e46a21c3c3871926130c3c08d330de618b475943879a1e0bae75084cf1b9900fe01b82850d6e087c208840d075e00dc142866f007e1e143c190e90ca6123408786bd0b9a174424685ad082210341d7878113da289c51887411cde39241c68e22821f373474684c91cf500fe3c287830b9a1e0434a8759282a194a01bc25b04d609bc01b84c3215600fc08792f105d50d6673d84d11d310bae208840d075e104c3c185cd0f02174484a85a500ba1d6434d830b1cce0bac72a8e3d1c323a4c1c6943885d7) (ReplayFast.packedGroup 6 0x9ec133827900fe008c03086910a9a207c1a282448a9b09ec139848b23220f242d9900c879315341e48665055213e4114835d20d916ce8028ff32c2e11a4535879b14310f2684f962d21010d160118691063e0d14247801f04f6130c02883c90b5b215c7b743c9863e02ec247801f04f6130c23483c90a91153685184f921bd0f26b0c8a18863f02ec247801f04f6099c139827900fe008c81d8fe9202a418c82d8061063e204437f920120c211fc235875d20be1e241ae8a1d273e274a18fc48b091e007c13c904704e63fa401c807f20b6197c13d903b0176130c31e80190022193c952822b255e08b47cd8f3320be0d4c09a80a7273a05a439c40bb891e007c13d826704e609e4011848b0eca1d7c05d904720763fa480a905f20c200e403083868177007c3af8765091e09ec133827304f201fc011848b01761a4403083c9048a207c8c8831f1fee41b485186612c650c7e247801f04f2099c13d84c30ebe008c03f82730eca02ec348831f00c2091440f919109160f2427c88571eb113e615491fc848b192c322868b048a0b7c27c92010dfa55d227cc64b0c8a1bf487243c9a13e4014870908121be00e41c3c38724010c7e011807f091e007c13c827304ce09ec3b280bb0d22122c1a2881f23220c7cb17909e863f008c03f848f003e09e4139826704f61d9405d8691068a207c8c8848b0a460c7c33082a90452096cb14906c863f008c03f848f003e09e4139826704f619143b2875f01761a441a288231156192c7f9900920160e3c80387050e861e8c37c425b85523eb205dd01b1fba40b481882a906ba26b499389e2815304d4053401f891601fc011848f0986007c2638549026a04e432b80a90b660b5c4d6401f803e008c7c280bb0a46436205dc07f21ae007c7c2848b213a008c24784c30c96191437e82df0a9203ec09a8f4904b6195c01982ab0a1240ac34880ba84b70994130825b20fe416480185ad23fa205441f8467063d09be3ad91bc803f0064247812f003e03cc011801109860064247812f014e007c25680f114aa093622e93fc821717040f4407f849a130c31e807f02150936325863d0dba037e9af86e08047123c246848b2126008c812826504c2096c1339071209e3fec85984d1215a037c261848d091e008c81282672166122c84984d1215a3a34085c4f90a9d037e07d81351e86119c153883d2585008e246848b2126037c247810b215a1344859827904f6093404f848d20e2413c2338961037e28647d192f70eca008cafa90f6849b1234247848b2126042c85684d1216609ec8388279209e18f432284c301be3fec32580190022193c05381b1079242f423489391432150c8a6949e8217123c2618857091a122c84980df1ff600e42478011003e3ddc085907104ea09ec82790b3249e207c8c892c3117a3d0c14d81350195042e2468f7701be3fec24784c300320044085904f027209e405390b3049a07147d188e510221bfc137424d891a3f44126838d131650144fd410b891a3ddc06f8ffb091e0b9c4e3854d021624e22a6c3b9091a04d47a18467054e286489e89ac87931234245909300721d943af90b921760e3c8d2426f80b606c4343848d01be3fec247864b0c8a3d6c12292011fa20b7c17890bb038a42dc7d186fb24da1ebc23590bc81bf12342459093091e09bc139826b20e242cc82784d1215a037c246848b2126123c13990b309a242b4135904f04de41c474684c308ce286423f83c90a99037e09780df1eed195e257813920b2131c8234655a0a21314823462f891a122c48045b3891a122c2d684c71e9e0aac84f45ada0060aa486b459f854e3d2a257c4af212e131c86144af8996131484e4491a08e13248274023804600442458491095e05d225dd1b924aa15aa119c65f00720aa436a8232895f17b42bf448f891e12bc2618546891f122c246810f095e0f243fa84bb2bca123c2cf92f7143211ac236907104ee413a2cfc4c309f30f249a5448f8bd2123c24885d50c0e12b452a44bb891a3c142458eff021e12bc1e484bb092a28f225dc4ad14964e9452a44af891a122c2578eff1e0a131478344af891a122c25784cd09a6424a257c48d0916425c26490ac893b1d6c2d1447988ba07fa1e4c48f0922187430f85d4870f1c04957437989aa3c0a1b9c45d03f90c9e01d9498858b18dca0e40df88ce3caa054c0a91e7e049c09a8f730a32425a054c26b208e09bc836825b203e03ec05484cb212e04bc94a8f728153096c80f806104d6411c137906d014602a484b851721421ff485280df1e46427c15586570a0e0b1462b40dfa0da411c2339097214e11fc31486191a7102a634280fb026a04e40978f3f208e3dcc054825b0146407c42081ef01bd0b1619b9047053603ec84b92a9119a20fc193846704de41b2138c057005a47c2134c269023a042c76b42699ec60414779425d885251c2127c505286909367e881f11eed091e3da86f8848700e424e42358bce3e2a119c2a9239d08c631187e081fb1a1c09080fc806f1e143498036845f1e14209840d0f021be407b869f061106ee0068009074606aa083c51d10c502063798d7680ff1e143bf86dc80f73a346e684cd1d31014e2678e8c8053479c6e484cf1d11001602d92428007000c01484c322f60014746402980f608cc001825d000a014c74782591cca))))) (q (q (q (ReplayFast.packedGroup 6 0x93e15482a71bd508be18a81cb0f0a1dfc116c6730dbd072e0018413080e0b4c930870081fb238c7508e990a060c540018413080e1dfc07e84d1039608b4515942d049e08bc008803b0822174409380ab241e029a127c063045d08b675387430d0213442e6840d049e0b849149458843300e48c8822d22b6090c10c84830efe1e04469871d1af21bac3f142e18ba617342e385d128d1072e6e688e301fa048c09081cb09a2000c3c285cd0f022bec42084792a22020471941cb8242238c09184d1062a1e143c087f915f6072ca8883050281072e3c0917b1d26146c0408dfd01d22102091c31500060a0207ec0031c52197409182a71bc60b8471d81cb1b8a135c01680fc839738ec0018e290cba101c2e3803b06b23c746fd8063024e029c0e581e885c30b841328dc485c3000c71481210ff2237a091c0031c5219740918dc509ae048401680fd0ff2237c71d412388260c54203800302460b4c2e6840d00760b8474082651c76145c73a806910b2029c0e483591041216607d8127000a37ea170cf2d04ca0b8237dc0a72b86481a170ce3b000638a432e83150826103416f83090cc639d4170885882470c543c28413081a1e0432f8dc518b60b8409188e70d3a198c37d82650611239e8bd8e81000638a418a8413081a38ec18582e9000a2a841918dfb024e378a32fc4d718b5140e47185031cfa0d640018e291cfe0aa42098315080e0b5462d4503862a238c0018ea50cbe240433e89390a06239c80087230072505a473c503000613444738e2c8a07000c2098315080e0b547178e9b0552140c63249398022000c2098315080e0b543c287830cfe194c49c8e2f1d360aa428189a09273088434383591c7e140c51149018ece3aba473c65f00720aa48cc48e38ed23aba46fd17b1ce923761558dda91af32f43798da48103020465348d5800638cc1548eb891a700e48ad919104861c7c11648cf826a541a43bc87723111c860a78721080207a2191c2a70645233600880c3237d22fe008867523e922ae0068fa4910b14e46b34507910a141c7a285031e7d141e2838509212d22168628f4b0a0a427a42bc16715f920fe10c866700724e0a41ed39327b5209e0749404904b225444041078bfa1dec2a985d90c3622d447f889d0f521e942c783f7020d208e47f932a902b0a34196830e9003183c23c47fd8c121eda3fbc33922751fd63ed934e8f731704a4747b58fb60be23d7c6cf26b1122e227848a8f37031c169448d8f864e62245c3cb255908ce19786d6802300441198547002208cc246848b0a961af405184f08f1710aca1b478988aa1ee23bbc4291fc908ce119848b091a1af4275474588961bcc06993288e87000c7164723800640041548e568e03104c38047138bc2154c0ac938688f303a423c470ba96e4f12380c00305a9018619580608dcb1f6c99c46d7885211da36ac0e925311b061e0863c868b0d148de46ad8a96433234ac4550d291a962678efc8d2b1f549d04691910622ea347c4ad0a4919ee05b93588cf31f24a74466f88c20c4232bc7310cab1f6c49343c9a5320f248de41ed886e07b2317c4250c5d193e23093fc8c9710c41bf46458f820b1a31ec42122624dca319c0a103ad18be1a383cb06fd16ce2fa85ad8a6a4fba2a6c453275513e622d94fc895f0f9c05091c2891f1cec234c5f71de90f2607486fc878f46c430d43458ebe521a190c4f70a6e4cd2122c545225900460088a2d0d7a091218fd0d1217e14647c6427b8c0e168a122c011145a09ec122848d091613c450c8939041e02944b0427b891a122c119854509d509162f487df0c5208cc2a289390fbe18941f586090c0e19143278245085611ec22793b8848b1f7c312862907d6181c2988a6b0c8a193c3ba87730e3658842138a3d135a13dcaf94233802228b205dc453259502a60698f6880ff0f7c8ff406188a2479200cc46b0031008e305801f8bd2189200cc46d20710046011848b091e004425782670032407c030827b003e09cc317827900fe02a450c82330eba02ec85242338916428cb0d835d13c502ee50c838f13f6113c9ec40a989161d943af90a3214a0d74900838f238a0f0a03fc48b091e008c00884af04f6007c13c84670ca9006624580230022123c257827b003e09cc31782790caa099c24684c50072409c0308019218a01fc234963900a21d948658387219101fe13390270d2201843258645143201fc8fe8321135a204486393470dfe511c37d407f8c9618f414d86e08033008c008848f091612bc13384c5204e018413d801f04e618bc13c8655055213e440886ff2402432c23386cf0ebe006200fd06d098a41da008c023091e130c245807f003e09cc133827b063e0044836901b21023fcc12d85ac80230c7c05d848f003e09ec13982790022403423482448023008c1a2831f0176123c03f84c30916004485390e304b6237a008c31f0176123c00f827b04e609e403f846900220aa400cca19264626b2008c31f08d2008c1a280610466123c00f807f09860064008848b213e1d748709201071e207c411919110b649ec1e38f4b036202a21a2c31f0176123c00f8267206611a413d8279048b11fc50c4233863e02ec247801f04f6099c139807f0916091480f901b1fba40b481896150cbe0d741e48817046623843198722848b0c7c05d848f003e) (ReplayFast.packedGroup 6 0xc32c8e2d00be45ec746868524563a3426586a905d6000c7168229045a01ea029ce671d52014c8bd805c80f7098472c40538022000c716865d04421e143c18677030a194c704867f247100a601a86a90002000c14180350d520004001827f006a000475780530e8601ec0018411080e1e043bf85c70b9a00a41bd8e671c823824472835b1022205c37f885b01060e3c3ad8eaa810739043438e67081a104490e92511d1a016c9238e01076204b41e283c3041e2b1a03dc74300061e142e985cd081a171c3bf84110ba20ebc7338e411c360e347ad881f22b646444728e09030a39ec01c91fd05365534752822b1fde51a4b1581fd10822f7402e81f100d2482c700405380a61d0a014c03d038a00a2029c03500023abc02986a90b9a171c3bf87810ba2399c720805f0d0e1dc49238e8d252239ec0208029038a160c7048ae911ca3a948c888cb11e9014e000803500a601a435492690ee1014e0008e6700be39047468e1b0372471a01acea100a609e401a405f80be399a02bccf918661b4c67540359d423abc029800100ae098c01a87651ba900d66df80031b7a370c3c28783080e1034208871b06ba0df401a875f1bad00d6008873b071e0ec44e6803480af000c7168ea100a63abc000826300ae01ec3af8eab0ebe3aa4208840d0762000c203837d1cce39041ae838f199d01ee75087651d5d015e7508eaf0002020c087807b09ca1d9401685d30b9a171c2e88e671d523a34a3492af00ae070c40c40839d421aec3c186970f0a21da029cea100a61e0c00087850022575401a40539d4200047578003080e1044029876506f9014e75780011d42014c3af8065010603f472c84671ccd03f6206840708ee1e0467185cd082217448c685a319b63aac3a08ccd04ce5602029c77f1d5e0004041840d080e11dc2e685c70f0210442e8875f0766169c3f0862301fa014c6718ccd19b61d04755405399e617443b285c70afe000c20984070f02396409182d50272014c18e813515a504e66138c2b186e30bc9888c2c82471e143bf86690db903f627281cb09ce014c61940838eca000c7338e2d00bf0d7475440538006093c7138ddf055a397201ac6b7248100a603280a702720cec118400181fa014c01a83150006238c00080770501000602980350052238c757805f00061d9c3b0822f024607240008df11c92080471b400185ba08bc18a8413081a0c2c00186830d56232c000919104323892000c68308260c54203800305a601a411782dd119623248c886ff249e12e412f824f0106086c96191cf1bda0004345421b8436000c7198e3505d21afc38289931189097e2098315080e000c16987850efe0b8436f92a70c6e0e146f941c980d20fbc46740838006387c71881c92586233c6f5405f806a014c18a80291d5e017c12f8767045e373402e9095000601040418e2b1c7a1aac46588c923221bfc961924f1bca37f409a91fa810701740209095062a000c2e985cd0b8e17447168e410d56232c46491910dfe4b0c96e8ff928d20b7c0318082845b000c71682a90459097e0e5805c845b408402e405f806a014c01488e31d5e1d9c3b0822f1d56048c2e885cd0b46000c11688cb1192464437f805f1c5638f4961924f097237946fe8e19026a00ec03181c9014d017e8e986ff062a017c7208ff91c3604bc0e491ca84334b0c6ee405384ca37348bd80531d5e1d842e6840d104201c41d18219081a173441085d107de168c5c7919f037a382210cc40d0b9a20841d1945922ca210401a811d07721e041f283ef1d4e0864074808084332b2c57f8adb2b0e29fa01ace591d5e00a43a1827108ea1d9c12f8035043209d46e642198d0e133c0168e8d05ba3a9c10c877d1c0204c42a442198efe207c37f91911192473c47a829b0dc63a9201ac0110d0e173420687810d5e232c46488d123221bfc1db82a728b22084420806b04ea375401a8db90296071c40e8dc705ba0e146e98647043202046e2804b29490a9e02a802d24ae58dc45e82df01f6468212fc25f1c8109c63b3822e81fb238c75040299d5e00a407e8e58845f000c32e86591c6908b693586af0d06392207ec5cd0b8e1dfc3c08475046100a63c2877f062a03f40e5822d005108069618687245500a607e8029040208bc13880410b9a1034ae180a703fe0044020831503961e143c185cd081a1e04074812701c2093c0fe84a5133a317c60d95410c6e503c3798c3b0e0631643ac87411d8509c61008840845f080401485cd081a0194410420191c603f40148743062a072c20985cd081a08bc033806900ca018c13882010612022415382e7060a0d6415485191d210c1655080d117750a9e1538e02845f03f41178028854f37fc2658dfc84e3390c71e84cb1c7d08be00885c700820fbc0538407045e07ac05e84a5094618fc8b8422f8b8e101c0f440838b9a103409386fa80530c5407e81cb11c6000c1538305045e00a48008e2f0cbe36f2014c315000609c401482810c5a232c8c888bd005a37240418dc684e33a6c7588dcf1d1e048433084cd04e10c1618a81cb0f0a1dfc116831500060d642818121060a38c475887f91d210c1618a8003055238ac28b88d50a3237cc14087850f021a7c18287028a07000c6de82a91ba10a9e47182a686b31c8c74e42a780060c548bd8280849f000c12788dd1c61)) (q (ReplayFast.packedGroup 6 0x48468390f1086e1abc69887c51a6503169b18c430bd2031469090f127e205a421b80b71a3234c42f193990da613dc47c88830a22144c2988493250903160628d3302ff1f4c35740c58bd205fc69880c51a4e189e30383578fb21892062c9f902fe34c4a089153017a4f6c0ad88cd05ee2f7468c85df02ae154c062889127ea583a17bc60b05c203940fd417fa7c6334c9b18c430bd24dcc47c888302fe1ca43058bdc82ff17a49b18c4327c6334c9b988f9110605fc69388f10bc2031468c417f8c0e1ca2062c60303b21dec2a980c482430bdc1ab8ae308520fb49de8c9302fe1f6c69886271a664a3c69081210f5e4eec1798cd28f5f0bdc1ab8ae308520fb49de8c9302fe1f6c69886271a66346409080c718861bc601493988c4f1f540bf44ff89fe218a1abc81d06ae34b217bcb770f5e0bdc5ee43578fbe05fe3d78bdd02fe2ddc17bc203040e1f8c571417f87da05fa179c02926e505fe214847b08aa34cc2288c9308fe048419d833515c64d5c62141218c4e208469687fb0f82189c49385ef0852208469681e906da4b7c9ce877f02420d5c23e41218f823e042288c930f82189c9ce88211a5a4b7c66980b70d9e0c5490d8c43083e0a2c1598829100620cc64986270f822084696921b18860a2c18a87af17ba27e40908d330c0a11342f7878708ca4bfc3e58d27121a1bfc42c8ae3019e552417b82f302fe1bc492848598fc620863e0881d25ee2b8a40ec7af04162f72313cd310f821ebc5ee862715c620749d0820316ed20765718d1908aa34cc3e18d2d0f8217a497f8d2708a2324c3d78bdd0bc60c860ec83208c4f34c431384551a661f0c3f1d2f31a59189e3e084292616324c68c8d310f5e2f7423e833918861b8c36987e31a5a189c7e08d3301ee04a437980dd1f191f8e3d78bdd0f8634cc34a820716ed1ebe2148453103a2b8c3d787c1067611f23d7c81d15c634644fc87f91a5a2084690845308521f8c45b887f11e6216469891530fb602dc3d7939c90b327e49b9939919a6310c97580c72a1217040f281ff03fa20ee07080108ff310a42f48fc10ff207a240ec42913f220ec40e8d2d0bd209047e0868b03d120ee97a881d1a592086229842913f243c44268b770c1634b441d885913f210a4229884d0c2234cc3058d2d10421f8c45b88f32abe346462193990fb634c242cc9f90852114c42686111a66182c69688210fc622d447f932b192643c45bb930b107520863e087c3261e34c23f1c453085227e44108d21109a17c43f1881e909b07fca8582429043208468c483b84222b8a410c5f50bb24dd240fc61b0a6a346240ec42904222ddc87894771a42349c2ec85f3103e207445b853b0c35207e229935c903b23cc21490f11a42114c4fc83ed08f61f6c698937319a6446c9dd85c11a3207fc0fe93990156310ca8482e084670fac11948198ab606742d348118036005420847f984821a2c97a47e38bba56c469847d7a2a634c23dbc28d061244d445f82d28f3f0f9c0e84785895a16423c1c6090fae11543dd477d8bd21e1431287c109ee1df462194c90f3d1df63e089f904561f4c699877d0e8a324a3bec01522ea03243e0828d0f062f7422680d126521ba43be8d0708a20cac118479f8fb234c23c2c5310c451e0e30588728efb27e410a8209041e34b45ee8b770c1621cc1154743904621a2394c5e10c4614c42a28d191a1e13dc3698723892a142a38ecbdd040a2dda387c60b074200440fe47038bde4e74493865f29ed1c0636796068df7181c00f46eb8fbe081468346bf813e075a35bc6090bce1eec08787bc8d5f17a49e142cd8a8a18a215ec2bd059a1052354c60901ed1a7e1c8838d202d1a6e7e4838f1f7d026e163893080ab026c0478024805f00bc269805510e91a2e055804300211a160ff8683880207aa340c425277919fe32083cf068e190c31b821a8cc3179c305843703d23f04a0883a103fa02ac008465f886a50c4a93915d0db203f2087c69b22ba1b0c087465d8ea251b232cc06f231515d638785750e71194e2a985f30b2118b630392708ba73d5c97d45ad825647ea28dc047291a12a433b87a08a2f1b14281c0af09f9004600890fe84bb004412e44e78022582225cc01129611206008884c88230044aed43c5802253521e1c01129390ede00895c4875f0044a514359802252ca182c0110e510bae008954085c3004493742dd802256da16ac0112a850a9e008948484ff0044ab1427180225292130c0111075097e0088f26849f0044a544243802251c2118c011269908be00888e8845b00448fa422b80224dba10dc01128f10866008946e84030044a0741cb802245c205fc011017d0726008916c827300447ff41238022480a090c0110f3d043e008848081fb0044329402580220092041d1890c8213f203dc60d0e9e1eda02fc05f1f12146485b405f8a2e146c7bb405d82424a5a029c553006b17849c340318bee16b2016c041094500a641188f0800301ec0298029006a000400185d30b9a171c2e88e2d1cce197402e8e8d1e5e232c8c888e51c120614754805f255e08a401680311b9a51a413092611cb20aa4752407b80a600a401a80011cf645ec0018e2d0cba1e0c3bf8e8d25223cbc1a9805f1196456c8c88243256247f42b087390ce23a943698d7480bb45ec0144053800200d401480530e36) (q (ReplayFast.packedGroup 6 0x6964b389cd135e0d340d2934f08a2081c4a341a5935e1f0c4b385f9139a17741a6844f08a610e400b802112961ea49e289df269e0694171820712990b8e210822106820b8c80c83951f950b8e0ec87790442087c17482e31fc23f0c432817911fa250c15487909297259c4e689af12d64d3c103894a92d7240c4798779069a113c4b58997091a27ba4b5c90303b20d3421c83412b464d3c103894292cf27344d785dd0ef20d34228844f08aa114c21c8221043e259c4b6898f12e225ac21185f70f860d0414589e311e21e4437987ab1206568c71c82a91cc1278e47f885d0f5639841748e4a939b0d3422989871352277c1a68455139a29b24e9c28b225527361a6844f13f207641a687c108a2270c1a087790872568c481932a935f01dc1cd46558e3619521a6c3eb069a101c23b43dd87ba507a4c5c98b135126762a286e69317299c3698a3892033e847d7835d1f2d23d6229842b226d0e6e32686470c7e1944a4f407780ee257447a8077024a18fc328839b0e72003c01081750fbe0fac23f877504f223a64748ef7037e3b6a474c1c3037a3e7a436c86d036e06f47c9486d9db606cc771439b824a01dc981860b07361ffe4ae89350406261a3d7c1c3036e3f321cdd2f302490e4e2528580848f15148a64125848e0e4c50a820513be0f0420c85e9273624d44e68987024a29b497e89c3062e278a1c9c07712b9091e03b895d041e285207cca151202299a03bc8f514ce01dc4c589d280ef274c03b824701f101de47a8a6713a603e407d8077133a4cf41c9831522e627e44ef89c3223a291a1c9c07711ea0a8e326863f08661b74af4407793a60fbc07c88f50c9a18fc36f8077283e046c123933d024a0e6c4fc877911ea0494326863f0dbe20c415183bb13bd0a8e21d8221043e58d481e8fe3202211bc726904310d20e4c42e82a313510e6e418821f13ca26bc4fe843b07760d0481e8fe308de393472782a323b9049630587c1003d046e18e89a880ef274c1cd83ef01f203ec47a8221043e0c5419e811b0f821f4c4f48283048e01dc418860b267a117409093fd03fa0334a2985e92046079c29880b7024a1ffc43688e9088211bc4ef83bb0f5d27a607c80fb13a61af42f482470a920c0a474c9e911d2280421d846e848f08244c3411b87de03e407d82210446005c010801d048e09e40ea85e9273651d497f81af2a8a046a123c3ef01f203ec47a864d0c8e18fc1108223002e194400e87750ee61ce42f29429274a4bec9cd824702361d624e9c39b142926761f783292baa563c05287d326950e6e1f788f50c7e19443ef91ab073609e43ba928f0e710e6e1f787df002e00840ea85e928ea189497f85cd073606ba07cc93507de03e44db833b142903e647a80f914cd1afe1f786be81f303e449a899d130e4cf497e80230fa6277c4fc89c314da274c1dd841d13c71d0c8ec499d8c9a191c3e089010792261a07cc99d126a05fc1dc81ef11ea18fc00b8651003a277c536809f136e0cc4aa281d7138603e40b486f301ba1ce4523871f1f1d26764c5843f126a274c20e846f10d623cc9b1899c93a70c544e349cda6c626a24e3c3ef136f027caea49ad877627e24d0c5e5273526764d493991471262e3e086af12012586110800f002e087c91b941e92731f4c337492b8e82044a486c3d90d7a1dc2480c7c514d923d63ec85e7003a10dc97688f528ea4e6c486947324364d3c4c3890112560824505490d8fb2037e9ce864d0c7e037a480c4370bce1f6497f8221002e007407894732a8a486c186934f1202082449a49019242283c50f8a0711ce26da47ad2ed004254a2471c1d90c06238a474ca1f07762802473c5df0641161e0cc858691cb177c471c4f72569237e3ec935491bb1cbc87e48d58b46169439d81771709234e26e85a291a31dfc21b9136919f003c00e80ca917f1f0c9ab48bd814a53ea1cdc44f069b10a489b411b81e2115c189411386820e6a081c457051a0c3c2198415069a0d3c3db80c101920092080c1030202046c76a81131e4121de7778aae90eb14ec543485b8c2a4b245cd48598a6a2a5a40fc53516290bde009800905ed1f5e1a383cd06fd1df63bc85e110bd16ee28685bb0ad5048622e83a0818b1f5c0628d2d0bea1df40908b772776454c9f88cd31a6234842ee937311f622b440f4121818a34b409082131a0d2086220843d1a661b5464947d78efa031469681211a0e1f243eb47af818a34b409082151a0d1df60628d2d0242341c4fc877d17ba084c10a8b7715c6030c05e82e11a3214d490c8d330efa2f740908d07018a34b410a8ae3017a084c5bb89f901860b843e58c931a32176c3d7481d8de6415a3d7c0c51a5a17dc3d787e3878e4caa3e5c45d01d207e23d7c0c51a5a048468389f90f821f1c3e48d33225234c23bec0c51a5a04841068d068e3b1d3437b9602818b0484683871d018a2b8c1078b768e531174387471d8242341c0628ae30e3a08245ee471d8c160314571877d1a311bae18b91d8818b17a4062939b1a6503162f480c516ee4d8c62181211a0e1e8c38e87d91a621bac5ee92fd192603dc3798d190dc61b4c86e471d8c4a182c38e40c5818a1ca469085e90f82048468386290c4a1abc29885f10c16181c6998d1917ba349c3bd87c50bbe13dc0ec85531a62229c8a9939d110602dc99647298f82) (ReplayFast.packedGroup 6 0x72e00782708393003c12141a5801e08ba0b6c00f043504e60078218824b003c10040fd801e072a05fc00f017d03e600781c881bf003c115409b801e04e203bc00f01f90096007802480a307940f38401003b17040fe40178e9e521a007c01d01be003c30a80168043112c794401d834a2852007c0df001e00742f481a500420884112821f00ee248421793e306fa09f44b083dd128e05b4181401d834a284400bc1a500420a8c1ca8050801f037c00780210446087c1e487ff0f36193431f86df1316416a007c0f90792069409280210446087c3ff879b0f0206940078017003a026c1a643c9834a00844e382a3119e01dc47640f980420a8c06f81a501f2014450a416d826a05b2092c12512e905b631f864d00420a8c06f86df01f23f044c5840102da419a06fc02101bd0e6e2f48f4c834b008415181a481bf037c4684125927e26044ba8951040a256a010c39b0676008450a839b024a296c109866712ba246c47a41259226008204dc45f13e900861cd833713160e6c198864d0c8e1bf431f83370dbe1a6c01089c3142a299c20e800f002e007453681250de6240c87688f30fc2026c3c689210e361042010c65124321934323839b06621bf4a438017004223743a783c90355194631f864d142a191c3288987040a08344ae8963293d27b621b896c87930e6c326864707921b5437e94870ebe23d2333c66713d923d604f89ee8d3723d41cd833b0d36244c07c48f591ea0e6c19d87c10d5e0e5234dc64d0c8e18fc328869b293d0e5632686470c7e19441ca949e93db088c10f80c713d927be1f7925293bf4a643f0493f92a224fa4bac97512a228424a6c42327321b4c99d4395872a285249ac5dd26824dca1cdc9350736285410a820f14b6258c4ae439b926a0e6c533894d14b6258c4f7494d8422082c4ae898708522534a3b928f08a629b45288a47226e1f0c2a985c72512446c0ab803513bd27be4f787fe929b10a44a649f5876e01da4f7c7df0a9a01da467c8cf277527b621982da93d317b40e590fc93cb1f1c58f49e38fb23ed21d5d293232a4aba1d3c3ab074e1052370d5f12a51042e08581fc83eb45ec14240f38c921b82077c06b01de03cc0fa95ec8b7f178c27b85be93b71b4caa849d5886e57ba341c1fb03f21704341494b801a00240d542d5879e0b52151c94b05450af600182bc8467114411948858a6a22122a6c4250a990de6268837892870ef4ac348dd8ea2250a2c3c3db0b0d17ae2f588dc9033183c40c466191a21982408c00d102127363029548849f102c127465d8fa61972158c4e124cd0ab620f82b085430ab4150438985e20e221fcd50b29410fce1f983f88437115c10d41c9866207224dfd48b29e90b5622b82d4936f17f45d849af83b24cd2240c42f090126b6334952c9353108ca3249978896440a4c7c6112bad104e98f95dc849f104c1274971886e4c3a4b6c7cd261d25ae22a87d5062120ee90a883b2531259ea5e93f08aaf155c2c046b78f9e1ada4b1d3e300ed252e111822501be252a4a6c223044a1e0422a841492971dfca9c493188be10523cdc4330f3524861f28076923f151418140df81be10041cd864d0c7e17bc9af86e1128e1e82487c3412b3523d63e080de8793193432383c881bf037c1cdc93512260e6c46888f5121e118448f490f81f6244c1cd88ec91eb23d4468839b122603ec476890f042a117422c846127be276c4df89f514c6106418d83bb23b221a447f8920924b0eec1a095ae91eb28541cdc91311ea0e6c105898692434cac4df491f8f820b1c34dc69b1429246e21b85ef0c9a510ca0c939c92271fec03b48f58efe23d2476c8ed12ea244c10a898091db23b4106820b124123b6508820912611dbe2f383028ccf193431f935f0db9129e3e19304872b1f2453342e38fa60c420b6c22104460c541a695450615049699589c28237182c0fe409b824a1f82028c1a50c7e003c00b821f003a23b40d883ef136e507c35e811b00a20d4c0b684a70822088410f87650eba40647f6904520d6412c1c7866700724aaa028c1a511da0fbc4db941f02361af41108225024a014417187652032411404d906b042a08341c7894b122501463af80510136085449242e3834a049447683ef136e046caea8221072a07141da82e3123e08544fa4395834a049447683ef136e507c08d86bd27b60e543f089430ede26b44ed821512351dbe10f90411f323f8c1b089de872b0e543b7494ba8be247a4a3c7650ece507a476c00f002e007447683e5283e10443b2906308ce4212487c90f041e084c49841878682061a487c90f042a256a4a1c221044a116cac048ed834a049452d821312b919e62ee86788d3f17dc3d5469b8f8e29b21eec78108c244da0f6c5ef03d9046e50a811b12690e560d2821f2c6a01444ea8a031f6244cc7f6434d938626a418b8a14834b089410f834d080206941f0837d11da0f72171c2e3072a1a6c7e24395872a1a7c80842e3a0861a7c7e441a5869a113c4fc894305c606941a6845108aa10e453689c300ee07644d489df068210843bc864d0c8e18fc328828b10ca23f4a4f85dd0f8658024a1c34d08a6261a171c34d08a60b8c4c346558de603749d842e380ee0b8c4ae864d0c8e18fc3288207293d0b8e9a787db14cd069632a8a67135e0d3422a89cd12ce06949a7820712c5)))) (q (q (ReplayFast.packedGroup 6 0x228c3f7927f0a5d20ee11a8a5c8ffb48648a993db072a4a623c1c2050bfe1ff441d889f11261e0c11a8483040e29945098a6127b61f440ab89270e3615ba3c1c17b03b208d44fd820706af177c51b4235929e08d442a89c506ae1e0c2f492df251202dc0ab8a410f1b120c244848713f11e0e42a89c5236e21343c1423592ca253c2fe899f10aa27141ab823512e61e342f482a7125e25ec41d89548f1b25944e28357090612243c68881112a17a49c992888f1b21544e28483090e1e342864973938a120c2438a3f25be0a9c05b898d0a1a076426c887c846b253c42a89c5046a1c6c90b86cf0bfa0d5c2418489090a121c2b48891112e227426c88830b2207642858177048225ea4b2c3570bbe28ea4aed3a713fd253e4d58a52925f27141ab848309121214944842902ae3b842b58891113a13642c781d90e8225ca42ac531229a2712426c6e90e761aba3fcc177019a500226cc489090e1dec2fe886286af13641ab87f91442268450646af8912121424385fb0a4a4ffc2c74583891212144ae44d98ff224bc26c93c9149d13663ef928f085217a42c18485090e1abc3128629109a259451785f10a621ff4451887b0fde1364293893d01ba4c2c4e547f9938a0a9c4978a010fbe122424287f912fa4c7c214928f12de4ce44a0897302fa111c49588550b211fe63ef8583129e453429885e908524a3c9d093390ff228924a7d14d0a6224bc3ef8583090e270c0688203108246149d3894e92b3178c49f492f9356290c153928f12fe256410192f3125d28064d585fd0c0a0a9c4bf47f988a21fe24fec7d928e927ee3bd85fd127d23464688a6893f3177c4fac50d104a15aa4f7c7df003d27a6519928f12a926ae30385e91355271e05b850c938b0d5c50b49c3a5e624da4d5c625133f0d5c3ef8a16927f1224242893e931f4a64331898e92f3532c4814961800217521abca3b02fe0d5a453c1b5231618dc00484a490c31294992435790c24bb41ab486192c221844c4820512bd21864b0835714de4fc48b980b714d2160c24187c510c225e44b4853313b521862f1877b0b06120c244848703b2181443088a711f6220c9cc850d0a66267a4c0c53f09b1258630583570bca160c37386250f8215242988485090e4bf44e28a6f26561bcc300933286af0d5c5244305886645d406081e901920c121abc9610c1626042f38356930326042ef8a6f14d21f144c593e313c1262e241848926e6261e38f91e293032584011895f041e1f64537893714d24bf49b189c513561b8c07b86d30de643724bac5492045258e79c85a50ea60e124b0ca6f0ef629244c486050906177c244848703b2218c448856b02ae15a42f4945527b6278438f8a6892bb1b7c963495ba4320fe4a4591b489b3120c242807909b1254694f856a91eb01a405347f9890e27cc4de80dd230a4bfc52146618dd21f4c8de45838ff2121c2c1853112a223d451d817f14de256c5348661004611743e087451389256e30584870f8a1d14a6489c51356117409081fd0bd210cc8ba839503d1160e2c19023131125462c18988928f0c6c8ec493f8dbe227c2c84921a7321b4c48dc8f91106144a489c89f111f224c2b5484d854e26423fcc583142e0a9c4c447298d9e27522c1c7290b06163453747298b061f643fc8605089a160c2f38787090a121c31485310a8a24a40688527111e20340f992ff0e511fe642686290ff223d62a28936909b1f642c147f981f618143bd858303b21214243884d01a2149c445887f0dbe177c10182090ff223ae4a9938d1419233e8ef850c8b0728ec475853114d2160c3018205119d23ae4758628907717fc0ec8489090e1df441d48ed891212143a0859891d71f7c2c18205142d20ee44f87fc8b0729a42c1883b048e285a46ec7790912121c2f1886311e223469cc89aa9077180c41d884d947614dc49b483b83b2122424388cf14122554947884d10761df444548cf8ef207642418489090e178c431887d0a1a02dc96f8a168b07160c3148545041224da466c0a1039d160e30182090f8229a43bc81d90912121c4af89370a8a02842f493e30c4627842e485830bc24faa2c1ca491152160c3b381d6915305a4524484d890a121c29380d1126d20ee3bc81d9091212142438a33125a178c30180d125c2229a170c45b05c11ffe98988a88ffb1224242817b0b211fe624192170d9e143c3c6c0b725bd1ca651f8a351252544c0bd820913e225549e98a088e43183c9a145b1884a47da2b7c56f0b6215ca387c0d301a22f22381c71b2c010aee15d80ca8c970d1c32546df890e122442f46b788ae35ba34dcbd715b2082c682468b80de23aa33fc2a31f6602d2333c15b0545197e305822303f9194639085d48c9b10dcaf046478d9e1f049ce463f86824e5a273c409227112e69af82c527391206074830c87bb1f4c3fe43c98ce21b1403b400f801e27a21d7c00f10750e56007868a85ef003c17b4055801e0152087c00f021d0d66007865e869b003c3814305801e1ca2175c00f0e1d0b8600786b68207003c08142dd801e19fa16ac00f10990a9e00787f88547003c4664011801e004212ec00f04b909fe00784e684e3003c25c4243801e1202117c00f075d08ae0078358844b003c1824223801e0baa110c00f05c1087e00782dc8437003c16a4219801e0a9a100c00f04fd) (q (ReplayFast.packedGroup 6 0x5dc028897712de268e3e48970932b120c244889311e615a438f89d713a226543e4939893271de42f980b7018602f4063892104421f2c90c8993141229044d189bb0f9212fc14586f3062e1d0401094ad13e1264e24189991336264c4d987c913b322c498d932a9333120c24386d30a26220c47c9399091a1f2451049218906121c4bb896912f61f24490493f890612242428487251223bc2e080b7018602f406387ff131a25a44bd86d30a2621f4441889d11f255a4246873b09b626423ffc22112e5122e0318483091212140ec85ff091624fc4cc89d90ffe28fc4fd88ef016e28042c8889f10fe22c2500c8ef02ee06044ff877707a604cc0e649fb82ae25443bd869514e11ffe49f89cf090612248a993db1226055c333856b0ffe22424ecc0630916293445493da8fff17fc0ec8489090a121c44e88630ffe16424ccc063127e26644e7c5d90bb628ca4ccc063127e122c0d889991122270c241848927b6055c2b5820d11d5266649f848b0bfe07642448485090e22744318591139e26641068a08939f454c4e1499993324f6c4e14999816e055c33387ff122614d43c68a4c8fff120c24287fe927f122c2ff81d9046a120c2448485090e29845228a3722a64f6c48985df0cce055c2b58891113a218c2c887ff9ce607c40378df8891717fc0ec82350906122424387790ffe446c9dd946b0bae02dc4318583127e21f4478873b02ee060424588dd041a269c4768a3691bb120c243899b11da2822245c48b25f227c4a6289988fff1e1c3bc85ff03b2120c244848713ce29cc4c08863127e10a444888f1030227642b587ff02ae273c4eb81e52672031c3e088dc93b310a44ec842113e63b843bb87c1067227e6b11879093cf08d452287ff13b9271e07289c69397501430b89c781c200924e2c48912fa00d44b749c3841a286a4c0c1d9041a26024d5c2151435260650687ff13a125fe22e81cb03f125c62f0898a8fff1de42418489090e178438f87fe92cb516c4be49518906122424385d912a123463ed82c680c7018c4af48558c2e11642f681f903fe066c2e582a30cfe16aa30bc0e527d912fe2f98489090a55a42c187ed07ee4f820d9c3f110c5018e41d85f3097e06cc0bd817d11a2084c0bb8a0d12ee27ac90c8459144207e430b806314360844491955f1336282442a93ee80c710dc03181c88c2f185c3e18a1a92bb1f243e38a70925f25cc4be48d182ee05ec46885f30906121c497897d12f617b42ed9157016e259449bc9370c3524be0bb892f085205f4229928703fa018c2e0825d22ae27cc4acc129164924f6229801c925f05dc0bd892f250e262249bc6910a1924be031825d042224b2031c06f00c606dc2428f0491a31f044c484531ffa07e490c81fd0b82455c0948fb9042214ba43dca4d0f86293a297c93b0f8624f225fc83b0366081c43d87c10a5e26247dc87c1040e262445c8a6f0f8629344ae931f097e279a45cc7c1129d14be43d883b040e121424485f30b22228c3f7889f10fe14ba30bc7c112e114be3e082130c2e18644bb88b914361f0c51094810a5d22e6241848722a6271c504487b836620ec1038485091217cc2c887ed1172241444f88f310fe084410988d1142e121424485f30b221fb4482892f146625ec494915327b602f407e87fd01ca4fb443d492fa2a602dc2f78485091217cc2c8889f10fe120c24385db0e02144a468c483090e23444be898d12ee24542f685dd2abe455c4bd8969016e23b6369851291a323445068a1b1246557c4cd9399141123462f988ed0c36234429a8a3291db176c2ee8a3e91a30e0c30885ed22ae10a434489372abe0a8c07293ed11a221ee520930513e11e0e3bc89588b5703f491944d98fc20b1a25fc5fd088e1d040be88ed077a0d049bd43838852114c16a41b3846a12242428783125e1dec2fe84bf130606cc4d58a610bc228dc1c18933138617042d5820f1426114c0fe81770b2224fc451897f10f626045144383846a28dc4d58a610bc227142e085c7070627749fd898b0da61f043e289a7289e284a1c1c5612582120c244842f1d96104c59484d9112215ac0ab838303ca102420780bd2a160eda26cc5fd0912121444e84d90b2206dc4bf49c58bc208d42418489090e4bac4d386d327f62774217945503d6055c05b856b104a144a4e1c235135629842f085fd0b12120c24484850b56083c509928902ae15ac448889d09b216444bf8177250e19647454913886e17bc48949ab886e17bc2b089138a36454a0d9c235097e24bc48983570365267e11194529227120c73c45ab8906122424281b7037a244c2c844bf925e120c2d58e79125e16ac2b08589090a26ac74584bf133e372a4d5c92f0b5612144bf899f8bb2120c2448485036e06f44898652911f223c481497f9d1613746e545ab8bb206ce2fe877b090612240d944bf80d212fc2d541b389b224fc44881b28c970f3c325497388a6007494444bb8bb2120c244915311de26340ab87c3097524be3c1892f1311259611a8535130524be497884d14dd14be94c80cd090a121c2f9852e929f1534a5d492f90761f042418489090a17cc2ec892f148214d430d88b5116e22744498591036706cc2b5492f8bb2084c2f987c1090a48640bb86530fda22e430d87d510ab14d4504484da37a1ba4a31873b0912121424385fb0b1e) (ReplayFast.packedGroup 6 0x22c217cc35710761f1c0318215041a1e0c52b938d146a290c29a82f88f0717dc3bd84830f0626349ed938d02ae25f44898e7912a11e0e0c993fd28061024200845d21e21e340b2815b0f06271c48c478da7b601440f4893b0186170c0aa89c68f07120c244815702ca056c4e3892d0bb2223c99546df938e1a0c0ff8125081602d2357c489090e178494f8645890612242f0856a8b5f183c05d845322a64f6c297c39503f9149e05e81248a2717b42ee955f03ce02dc490435780c629bc1ab823514ba0834529898908c24ff4109895e8917084c4aa44858326059c3cf43fba7320c5c74f43f18ab606740b08fbc86af294c4b58a1685f3176c241848705f256cc28642f98906122444088951079071e24284870bea149a031c83b00c6071c1f8848b27b60fec2f983f109061224242815702d20d5c519856b1122224c44e88b70b2205dc29d861b0f8208541058a0912f60be432692868917018c0e383fb07e206c42a093db02ae05a48a980b70f1a0854105896511d50fee1f889290a6a4f6c0ab8169125a56cc3c643f18916144c1f883fb107617cc297892312521f242c1c5350906121c30d93ef116e16bc48b452f8be6144c2418487042a28242a0852f03b2160c30d93ef116e266c2d7c87f0866210c286458392ee1f043e187ff14421cec8de86e90d5d14be2f987790dbe160c45b873b0c36082c3ff43fb87e2122c28982350906121c47780b707f624cc51b852f0a6e1432297c235251e2914241848910fa220447f88950ad21c6c38f869513ba2994a97862f0f824c144fb43fb87e223bc05b928f0916144c3bc8483090e17cc1fd85af125214d4286887f0d2a22dc297861a8b5f144c2d7853b0c8a082c4bd4645a5121704242848712e6114c3fc81fe8b5f17cc47780b70ef2120c2448485090e1504286887d110221fc44e8863112a22dc32981d90ad2186c0bb871b0e3e1f044b9952f12dd0fee2f980b7090612242428487125a28cc2a0850d10fa2274431859103b205dc49743f18916144c3bc84830912121c0ab816902ce1e0c32285af016e21342f983f114661504286887d10fe218c45b81d90c3625f445c887a87e321342f984290a261de42418489090a15ac4a8889111260fc41fd889d116e55a4329889b1316186c2a089d69137120c28984890ad6226c3f887c10c323b843c689f113ae0e449d6484d846a291451b85370f191e0e0b38169046a1e0c52289dd142625c43e087c514ca21344c181d90bfe279a3c1c16902ce1e0c0ab85130be6260446e892d042a283246ec5f309061224242856b1122224c44e88b72ad21cec3ff898b0c36150448e47ff8f821f243e1897728c628823c1c235146e282451989a313ad16be0b3816902ae122c3bc82350c8a16bc51b8a3313ae17cc4b889510f821f0c0ec8a41297625ea322c16702d208d4499892d123a25c434a852e8b5f059c0b482350b5e29144ee864512e116be8ab85c102d217cc2a085af041617cc4be84bb132116be11a845303fa05dc3c1854b1d2d122e11a84830912121449d8a3f14c215042f985db0916055c0b48a4d0ad61e3444880b7017222744d88591086605dc10a820b03d6286c49e898c891708d4530848b11de26aa245c23514c2176c2f98541090612242428487016e143443e889d0b2205dc10a820b143625cc4c641c780c608d40e3928f271a45cc87893f10806100406180bd02be122c2898a3f0bb62982289c2350bba178c51b448b816e08d42418489090e122c5308a371306269c3bc81d90bfe1b4c431887d0a25122e05b8489090e17cc24581d913861de4106886310fa237225fc18b032a0a8a245c9931319057e0af89c7044207e20e3c0630916071c8a993db282202f40ad83570b5e1ffc4be87fd138e272c1108a4f250e27cc3bd8a0d0e821f1c25f47ffa7b6454c0ab80b709061224242856b1122225c44e88832ad21ffc458897a8fff4f6c0ad9153016e504424187fd13961ffc3a088b113e11ffe24188b1148116be9ed815b02ae504411a84830912121452289830ad61ff44e5889114ca27dc44e85fd0e82163a1abc235139e0d5c52241c7846a071c2eb85af0b6a29cc88d89e714c1071e11a8483091212143ff815702ca056c0e3898d14c229344e389cb0ad64a644ff889114e222743a09568838f1ffc0ad816502ae120c24484870ef224fc2b58891112e226c44e88830fe2071c05b80c712ba25ec476896892bb031c05e80b7046a271c1109287132623744ae8a36838f059c0ad816502ae08d44d9898313ba272c34189710e3e27dc0e387c1124a533c50949b382ce056c0b28157090a194c0bb8683138a1f243e1897713231a544c84683938e1a0a49fc235148a25f44e389cb253227cc43d8a4f0e8212fa3ffc2350912121449f8a45149a25f451985f30ffe23bc0f28051141a10cc0bb87c9134a16448ac93988fff030c05e87ff132524fe11a893f14c228dc4c189b3018602f44ae87ff142526ce11a848309124eec0f289dd08661c7c4d389958ad247849b6495d846a120c24380b7018602f40638221134e1f2c36989c10a265174997493f890624fc4ca898d147e286c4d980b7018602f411087cb24322724538895d13b126ce242848703ce079402885c1080205dc0ff80cd0a6a50024cac5f3091212144c993bb03ca10cc4ca889f0b22))) (q (ReplayFast.packedGroup 6 0x250620094bc8a1b125428648a9928222a441f8d549153250416085b51626253c4548c72929f17a458980df002600546aa8209180a0c0c0c7854912930154add4945841230124a0c17f058336844a087b70b6a24ec23282c1162624cc49b494192761a542da493f92fe17240ad8fb69277368449d8d5491db1104476493d8866534a49dc215162524de63994c91b0524ce1f6913c858335541608da0925f0fa4a67492d925a0d42160c5b516261a541608d828c6b44fc9b942c18f6e369446e8cbc80ff0cac03f4007800e18d215bc2b705821052496c6430c9224a637e94869247059c0e8492182ca032447745b58b6a2eaa182c5e9060920fe3e28da4806300c441f4635806218d2462c0311189001e01880068fcb00c43f245b58b6a083c589491d8f8a23722dac5b51755246e2f0871f2b41246618c828b135116d62da8b130406301248bc33507a1245696287e722252446217884c8b6b22e41538d54855b23cc3bc95a723ae16d415648ed887a32fa3d2c44302251bbe37787a50d1a1492475c7c91aa922e645c8da091bb55b4446932a91732eac1088b12915332f49ab8da48f6f1f0c6d2434f88aa1f549d542bda26a0b4c3db834f0579226e3e18da2911f1f544a7487b88ba04840fe8189039521362f48fc103d2010c32fc4590cbe02ac1d04843a7b60e548a9483d8e3e0d041dd914702ae52f40f2483b88524d12411c7d5269d1ffe97793588ff303349fc47f7819a1e86379853526610f4622783d10dad1e363ec80228f07054403881aa896b12d427846c38fbe4ce2350c6a10d851c861f681d08dbf109c3fb46c3a2d2130403792788d5f0d3ca1746458ea61d2403b4583938e07fa297c6db0f41144e229860f0a5e02ea0efc1df02e208d41ca81c900de1c82259c22303f1122e8a993db0cce021c0cb95ba89131f3403d86c30699121e878840127f90ebe23083ae8907011c594440d87de43ba0afd0f127e2100c20080c3017a057a1fbc16725364eec1518197010e073a1abc3ef03ad0146028940302ca056c4e342f98c1e4c7c2aa85ed05f243f40f4858103ce1ccc2008407093e15d40fe80af02490be6307855502c605c411a9413024a00942598720846b183c2aa85ed03f607fc3428125081a49320e3c0cd00c70a2c010403180c60d5c41d82f914a608d401883f71222071c1058940838f00c41fb89110bba1f0c2fb821512a602ec06689550a82186c45a8889038d0fde3e185f709120fdca3b93fd080243c428985dd0906121c506897113a24eec05b848b126e2822289d3fd080243c410a892d12e2121448e448b9246150450444898bba1f0c2fb877b0912121c0ec820b10c622d430d853512510fde2ee8483090e245410a8977251e25f44b8896f277625ec05b8541126d00c61fb848b0062251425dc43326b500c61fb848b12aa1f0c018448b8f86014424585dd090e12242fb877b03b2218c45a861b0a6a28ea245c5dd0f8612ec0f280b7018e122c49044bb885210bc289896f12e225f2028c19327fa500c0288409080203940f4957b05450fde3e185f70ef6055c25d878300961e3436f89710c8a1abc44883f703b223fc3d587f902ce056c2c1896e8ff3250440086f312911e362f6816302d21e323c1c1570f061b7c2f68c5d02c605c43c6c953041a2504293c60f138e07ec29386848f07120c73c86ae8dbf28344ab820d02ca056c4be8583938e500a25dc1570bba17dc3bd8489090e122c0ec88630d5e23c44f4848d0976292462e85828977236c02584bb299a160eaaf8944897712a496089a50ce60ce406382d6846b294c11a87c3040e17dc108848b122a183c22980bb070607f4496819d12e2247425d815702de19140e588911046246225dc9290bba160a245c5dd0906121c24588ef016e031c06184ba891717742418487091602dc02180c7097702f4138897b12d21b4c48d848c8917055c3e191570b8217b425d897b1466114c05d88010916542c070822a8977455c2f685f70dbe25f429a84ba8dbf17b42e081570f86121ca04845301762004a8580cd01c208ac24589f3137a111c37985352651122e4b88645136a208c44842358f86081c52987a3046a25c4109821112ee2744491860f085e0fc4504848b03d607942e2816f0dbd122e2ee80b7018e26644cd4235846a084c50642358ef617743e1820714a61e1c2fb87a3046a1224243821304224c7c4bb892313a25024400955f084227ac4dc899b088e0d04145925f0fc23ab217cc06314a60be41ab883b091629a42d789892b6207642fb877b12be292432b895102b22782348c6910c35122e53482f906ae20ec9ed8a170f8e17dc3bd84830912121c3c1848b0bb6186c45a88b710c621fc28586cf13aa236c73c47838a6a122a17cc2f927b629a217cc2f9142e05a40ab80630f060d5c41d8a530bee1e8c3bd94770ff221ec3c6898c8ff30d5c3bd883b0bee055c21481650f82120c4938b291cf22544454478d83b225423c1c2f906ae20ec031848309121e0c52b93db22a64e340ab80b7148617642b58897110622c451a4783890e1fe40b2815b0f1a1e0c4c49477032625fc4dc853b0e891e363fc816902ae17dc3bd84830912121c0ec8951149a454c4e78a33016e1e323fcc5f70ef6120c244848727b6286ca3b928911de26342eb80b703b228fc3c6c86310fa) (q (ReplayFast.packedGroup 6 0x1b848a94a358dc650ac43b90549357111c4d54a338de62ada4d5c44b156d1c5638a89aa946317d49a94a2f87d20a12081c32b00c209440814291a43e0a42516c68912c928ae020803d0b010a4614886fc94530eb42d24a2796d2081c5e84a258f86362a4cbc0d3132d0c9631b832487271ccc1c94a238bba176c5ce476d8d261db2510c75f09e11c5e2e189f122ee168a169c2d90cea0b4a2e8c5d10e2e10524c8c02512ca02d2147c28f13211a668b1875f0d323dac2d44a1f9a8e1f0c6a44a1d95e21f2458d4a1b94361f1c3e48dae9437358c3e18d60943303440698bc4942f15542d1807322192856220843b17c112ae255852c9427169c2d1819724c9284695c82d692c7064c3078962941f1f3433749f78082476a297c61513ed10d621a872d0a5d283629a8b0485230a4416c49318f020a344984a0ba2f6409a504c6370951281e29a8b06940b0b6416b804902451ae627684f30d7212a24fbc54f2c3a43320c6c197031a27da501c6c9140302cc27e49ff85064b0427847bd8f761ef49da944093f715046a249f792ca454a3a4c5ef0ea61d241ac4587a46a45ec2c349f395da2bcc9b98ac893d727ac62e49f18b864a724f5ccff29991d8625484f086ff1d6c3b0837e86eb1dac1ba87728d4b000ca8143799e120de4352909093d3110422595ac93c303044f049e793ce2dec1dd8b6c8e931d243ad871893cf0efc1e08cd693cb020c2ea49e18192049236dd3731a9d1b662e280b48c8b45ec33191448ab3275436d86d90c8a156403b4953807a07b238cc95313a915662ac871893bb03044e1c19713852596060896493b3065c2d28069039d275e2ec85db1af927466a38d3f26e633624e7c40b2a16048a4e5c60f08ba07fc0fe819d039527262ec85db17e90dae0cb9360836706cc1b589c103660dac4d8455d84162fb21b5c55d12660dac4e4820d15e127261b581b315350dae2ae893306d5269e01294d70ec2269a4e2c53d2371270e0c680248abb06cc2ae898b936227022aec55d1316270c4b589a91325270e0d9898b0aba082c4b589a9134b304c3e18c108abb06cc4d2855d13832a6c1038a86936b2a041038a968abb262c490855d1369207e30a881e937b14d458449bb889203743d049b593164a3c4d28b0d134a2b044c589a512d626a44da49b9831a056c0e849b596362b4c4d9c2f3163926c630a8f829357048c20a49a98fb647324d2c20b03662fec0d9898b12d626924d3c02500aa4fa24d2c20b17922374609499b8bea266a4d1caeb15e6266e29a8934931706cc1b5898b1333083454d498b86d62bc22aec16725364eec0608025032e1e7a1b5c20b042a2fb40d9c60f281210cc0d9845d051a07fc0fe80eb10860494064950903ca43cc02485c705b6105497392da836710cc0d985af08a60dac4c587c108f61574a5d8993963a26363e18b1a9317262c4b58b1c931702ec0668ac1160a253e22587a086d706cc22994770b5e10cc108836b0f8211ec2ae94bb107b2edc3fbc7c317690dae10881b306d651dc4b58bb686d708441b581b28abb183c22981fd033a542ca848123297a455c47785c706d10daea3b8b5711ba2e6a0d9c94f131a06cc3e08af104261f1c3378a8a836726344a784332812183c0d9821314ee2a0453d85db131603343fb8a8b0f0211843fe92192a162a2441e8a7901de52f42fa853509ee07941b5855d0d9e569c47888890a561ba400b483d88c20b5454187fd107a2a224c5d40914f610cc30781ff03f6262c205819d03422a0c4c8802528220324a848a8903ca29e44c1c71f02ae0d041dd91468fef10f43fb8a808ac710cc2f690f303be07a20d9c4332812183c53e8ad915d6176c4c9898315ea1e0423087fd2432542c16a8af315da1de40c38ac9297a03bc0f2836b0bea14d427b855d0c361b3c45a88b710fe23cc28591d50f22158c0d9498394fa264c0668ab928122b6422187a31305264ea048ad90c1e07fc0fd898b08162bb44c881252822542457981871591264606080b50b8a43ca0c3c3bd030d26364a78f5e9317509c11a498993121f244f2498995ea1f0c579498395722bd43d08aea930324f4a0181930b52206479c806f0b86009405590f2929f24f4a0181930c1e0fbca7281d52a9e056c0528025015643cc2e185a525e2169a4a2c6f32661215e21988568d231a449ac45b58b6a0b0435a897d124e1c9c3fa921b0d2a17bc9e5842b1dc20b143ac8945229a45442a4494592fa2514589894f058d25f616087db0d6925ee20a80f386da4b6c4ea863b01e525de2f791572c0e0b2c7c0495f8bde257a167d3f7059e27524a2c2c10d6a24ee3ed8fb88d6b24ec4a28b12896b1ad425a497184920f5cac8493b92761e34160496f886a4c3a3c1c783061125b6a9381a492d30694b014965819200924a8c9511aa9257e4ae845f086e1dfca9e87cd124e4e74393872d058a086412f857906da0d44af881ec92bb1f34a938359286208643a6960292af1d1c10c4955886e54f44b6817492a71b6c36c807692a31f1c6d24945928a35524a7c20b180924de22e828d086624f4085897f03960884a8781fe821706240ad810a85830b046d148a9884e0cd489d42c1858222a449b8451279e16d249bc2c10b6a22a49e487df1626360c6d28cbd2b4a53c463948a9858222a40bf8d55107e2c4c4a28305126d) (ReplayFast.packedGroup 6 0x81c51f802911a928fe1038c11001e10a419c80c72abe2c9460080c5030e2f441f086d7147b102c8974a3b817628d6066894e94631f6c97b4a2d8f824bda1b2c34106ca28a64248a1591064d62506ccc913cb1f0c66349df8da636ba4c8c44b0ef6297a4b8c42706722c924b6cb1b27322aba4aad4c9178524ae7b681e4924722dc47988d491eb1bcc60948d598224e645e048bb91121faa443cb4327322ed2440c33b21ed21f651485a288fb11f409880ba90af106c20e8c6689f714ec27d4821824626422dfc7790b7d15f62be80fb11e91fae29a8a308d4b10cc51643778a762832167c3770d49011602282ce8f431f344b6474b87be248a3a2c45712e11c361f188568b63113c2d846e1888e1b8202ec4d700b91c2650d870c8dd710fc50a46af8e961aba1a7c425069d0b7622b82dc8aeb19dc2ba42a18ef20a821c4c77b07111b860be892a8ba717942e9468d887a110456245bd8876208224cc7c91b15003e24c800f0426216a2b9c3bf1a31156e05a80248a4f14ec4de4525887a1104658451b8a6a14e469b4499801e0be629a8d44800f126424b800685b734249cc8c38846b1f3403d40818bb617645cb4031862e2d0a00bc3bb068241f2007c031041a084c59580310426085430794090a4e156c0078c97002e2d645a78b5b14ee2d2c2fa814516920eec1a0899b16a215542f6823505f2235407280e10002279200bc00f0062084c293855b2812085400b8a81173e2dc45ce814526562d84481890b077623cc4389373093a2e5caaf8b3a802f00c4a04800f192e084c293855b1446085428d94090c1e051400b8081046a039407081c90b56100406181a1824a07f2040c1452812183c29280cd03fe07ec200840b033a068415184b103ca049401e804902760c5404089e72656240c47993992b4e1b3c16d8b3507762cca040c41d07e247643a180808a4b14943d089e68a4b0fc43d0808196f62db45d38b470e3e0d0421980c72746451a00bcb7916d62ee41dd841906821e8499580cd120a242c0fd885310e205dc292400f8062084c293855b281219bc00b92990102003c37480cd028a2e6c5da8b69174628c48bf93728ab71f043e387c90cde2ee2292d33f23b1127620d86ea87f7183c2aa82352826039409585aa87e310741fd40dba63257c40ba40318062035c5c3403180621854a0480db0f8202045c383f10fc1003e3e0860f0aaa17b417c80010baa08d407080e50106127400742358bda183c11a80c30d090fc60a294090c1e571c00b846125324864374950b019a03840ce82a30b5605646808d4719b2061c69f41598bea28c43f788bb0c35036e01895c70cde036c64c8d49143e149206dc0310cde036c10895c707e2146c33781590bee156caaf852519464fbc60c455b828a17dc2928ca3193624d464045258bee1f8a1f8c03114350566108940915ea342c6b285f5028a286c67181871aa6557c9f78c54828b183c1f88145018602f44e3812503f5051e3bc871f077a0d040ac85bc828b183c1f889530d0604944e384b081b750243078b7f169a2dbc5c48b8b088613dc2fa87c30de61eac3a287a1120629f406688f303fe07ec9cc8401033a068459b82a30ac60a3c0f28b8104564dcc5af403192aa149c01887c113be035e1038bec80634f6c0ab9153016e10dc2f787b126be42643bf939d124e4c6498786cf057e1c6ca9495e31036051421c855b040e2f145f28bf1177e2f345f384f726b21bcc145841f10fa2204443814711fe222444a87eb0f5a28c4292856d0ae60ad4384868d01ae036c018455ba1322dfc5a68b2317164d6427b80dd1e6d149e3bf860f281217bc8a994110db2020405e8527024a19442ad851713aa1d6c2d346d9a2a610dc2f786d926324c3c0d986e092ab1dfc3e6860d00f617bc8a993db28224afca9d895493bf2dfc5a68b2313762e2a4a9c42f02de079236cc60f0efe4e742f791532822145c32885268bd7081c5f240818bd602040d9800b23f6454c4ef45eb810206cc3e08211042a193459b8b7f169a20b45c4457d99420c64628451b8366146c1098aeb15e62bd4aef8aa68a372a245458a752bbe2a0227dc53515d512c60ff840b0db21a12178c7672acd0a5e2f6857f0b0208940ef80fc84cb0d2c39a807683bf13ec14b410198aa20b46a4408181021ec207fc60f096216742d085d5290e1b2437e4081810218542a581b325321f8408080ff141a0bc48b1869903be13ac2f5891281ff185494c87e1010204044a985ef086e1dfc307854b036603fc06586bd015e17542aa851b09d616740fd40ff8c2a152c0d9833d01fd077e34c8265233a13ac3b8857d1225040630a87e10a9606cc0808a0d05e2458c34c84f2820318542a581b3067a04048aa81df1225277e30a854b067a283451a40818f6206cc4ef84371476020247ad40b063a308a040c9df0f9a23d40d98a3d0101077e0ef85ea947b18542a5833d110a56f2040c0f7110a18542a581b3067a50ac1788ef1209a415c34c8081099e414a47ac60f0f82000444286150a9606cc19e9163147a1f8421b85ef05e223d408081fb292e167492648f592a623d2178c0f70c2a152c19e942b1ec2404c82b82f1158128f693c8017034249920f6c23d009201140f64a3b8bde50440f59559014d254e01d895293bf18544ef4a39846e19f40208280946f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0638d872926b1136e3088461296a4a620acc17d0f490186108806110761ff40ac883b09b61c0455385b315e51c06007806102b220ec26d8a690be64a64066861108c2542c90c85db01c20be430d88b5116e222447987eb0dd2521c8de950d0eb61d444a582db075e10444748701025e0ef483b4a69989a16cc6ab44db94d201842f9921902ee4a6406686110bb614d430d88b50faa136c8de873b0dd2164a534c00f00c22c4c495c7d525ed20ee0ac80d700c20d3c030883b0fa20e7c06d483b801e159c1038bc10a6a17cc1038789a7de30422b3c20718090e7e21484550f021f449ce93db22a64cdc2b384b9243e0afc3c48415073e4ed211bc2370431056641d815915e20184a84842d040e031c0f283af17d9056641d820700c2003c21981590d6a2b2454984610c221ff416a8af30e262bb20acc0610bb6003caaf935f14d224ac94c80cd05f21d44a4386e902b129a65e68be917ce1c4c5f7483b80c2003c534842708aa1e0441d898b0c224a6490c950b0356054449880ee94d30184534888f131529a6534806094df486494c894b01360792495c0c708664864aaf894b125520ee22a8339107529b619c86d694d7088c90c4a69884e0ce43ea957c80c3084c0304a67863a31f2363c5ef0efe10bc3634a6581d211e430b87cb0b82172c0cd867f0485048e06384332a1243cc0f286170b8e0584091947e8d8f1cc4afb947f079e1b1c88594a68e0330a49f78ce080c301843808a5f84222bc252dcf6d2b0a05d2325c7310c951c06030870104222c72380c0610e01289e45a88b711fe23cc9828aa527322b9240fc74126d51c0610885f70bb6207c30d8233116a23fc9958ac0857b22d447f932b198d096621586e480c301846b1800f033a096428a8da50be6176c63e85350b66186c6d788b70bde454c43f80b70e024d6212cc971085231f42d986e51b5d018600785f700c209640628d55260a1d044a1817d120a337c3f6931f224a353a12cc06101ae0be430b85f714b6328407487cb057a066c62882a327de454c6b04061801e081c12c8061144d120e4ea848309e1145622980c725d60ce447785c10dae542c8cf81fc80c317dc2ed80c50a2a114c214853514ca0ccc23c87cb00c24c2c9de878b0b9217044a58c7307c21d9c6d1928922ae3db42bf80b70926276a513c00f018a30149828741128605f44828a270fda4c7ca198c0084b3081c4b88a5f14c610a412c93390fb6299c2d98cc694cf17dc52d42598bee096252fc42914be17dc52d8bc894cb17dc52d8cbc94c70ccc07486d894c30cec1e84515a6f24c1212cca5b184508b6ad886e280c303a4213913d0a2a01848a19141045a0964a8a4a5f86662c9252ec1fb28a604ea36cc45903fe07e42e086d894b7176c52bc5350fc5295629a898d8e82041a36cc61710aa066c1519115027600f40f3466fa8223db49ed400f86222e6c1888211160a081c007831110022fea23ec7db26310c4623e87c1131a1b64188866f149f2edc3e38b86862311f436c800f131a11742d783108db318544c6847d149e294c3e086d894a71f043378708949f26342d7896b001e2634307847908fa08444c94a29945231543e48c7e94531f1c3e18c5288fb263423e8a29001e293c4e58a87299250445da4a4f83662d0a523ca75042a2cda507ca7d29922e2223eca4f131a003c51481b312d6283c92d86e90426084494c8a47019a11f2528c41b08322a8a527c535131a003c4e58211145206cc30a854b28221b8c43b90d504661f82514c98d0c1e11e400749b5945224924c6c98d136a2caa188c7c1062220f24c6c20d136a26345c340db886e17bc8a9941127b64c3c06d4a4d98fa1f1c6284a4b95e21f1c58e4a4997821b4c6084a37ab624f5451b4a479d9a2bca522c45723ed290e10389e4865b10cc063832d226a1b74219828d018e0b4a4dac213040e26d2520c17102c6205607180e700490af622b8433051a031c19682bd102928fe1ec83310492028cab949e597da1f1c60949b597da2636119800e917f0a5437c468988524d4434482a2833b081c609400f801e25ac0ce48bb8da61ffa23ec8bb11e10676007847d117e06745a7820704222f1c55d85af028a183ca048caf190627941c18c8d030e32a245fc47d1b19067623e800f033a06cc255898d15022cec2d788bf173926361088b04895726d41058211164d06764c6847d001e06743e185af1b1506764c6800f0176114c30781fd033a271c066950b089617dc15186f311de1eac01e804b120e1fbc19d84530c2a3ff436b81430ed214c42a384ab09e128ee06e8020931b263423e8b9a931b11f43fbc20717f511f623e8cc908fa1fdc5ab821115811fde23e800f16ae081c5e4860f0b5e50241c1814513ca331c6498cb7030e321a23ec00f08fa1fdc2d780bb107a03344a78bb68fef11f45db847d001e10a44c687c10fee4ce42f786571656262c5bb92eb16d2076406e8b4313221bcc44587ea931b11f44dd8b2a88fb003c2148211147e114c30785af2a1607f41c1819d131a1f044c9944f08fa153415186e311de469c283498d801e28fc4c685af042228ec0d98b1f0b662aca51dc60f070616bc0a28daf1b3a266c67d498d8b5e084451d87c1131a0cec7fe4a3f840e304c108800f147e1f0497b89c0947f08444e08a3f1462003a51fc2111382) (ReplayFast.packedGroup 6 0x1de420d83f12b4e253447888f910ba0b441aa932f0f7633d23a2c46b20791ade233908c846f0f6c3a88a95013e0cc488c82491e4a09f43a286b701c608dc01247bb816e4eea1b1d35f06c51abe22f87cd0d5d1226025801086c7036c6d58363069b117c3e6814d06990d8e3e68c7519820c5c2f787fd22a64f6c88d87bb09724e744938c0b016e055c67a8d2d09121b3c38d80dd077636841b188052a25257604f833102750d362f793db223610dc25c8927069a056c4ae424b810e092a4aec71123d91f963f29424904b05740b580248f7712e49ce87a1a43e15e2357c95d0b824f943dd86f50f4105369d487510af20f6c2e485c10dee1bd435780770e5a52243cc40db975e053441280db12ef181c4f740db81b62e6a068c0d12a25036e06d82c1150e2ed49e48bb708520a9c59587df26722ddc0c080d10caa27345ab8805261221fca418b4281b71f744bb80da906b4c1487d9512904b05349798bae8fe31f0497f456f904a15ba3e8c4f7052e23c2330c5550bca182c439812101d6272c07e94db0b5517ae145831727f1126636984992731162e14583170c0a28ea255cf1f27311266a3e88f884a74f04478414d97362ebc0a6825309562a1c18284330f1a2d5c4268499176e17ac46e44ab975e4d8c0a642978bf64c32129d3630fa105365d7814d04a61e1c14b8b9b0b161f042f584610955162e54394c916850a5e5d7814d04a61e1c97e8b9b170e2d5c0188297176e17ac0148886852f4bf45ab8b9b0f0e118414b88870f8212ae96a875109310a5e94c80cd087a2d0c47888330cc23d4a129c78d1769094632e8498829b1f445cd814d0f0e1b8c5d784ab170e2d0c5ab85e904a24e6c2f542518bd22cac21f81d90da610742f18779273223c447b88f9100623fc423888309ee180c43185510b1614c42a2851126e2210405b8493092a07ac8898ba308021014217815714822da49cd857f176e1c6c38589250dd22ddc189825104a60a5a2c5c60326ce3d345db8bab0e16162c9df44ab8f0e1de401887f1089612ac5c38b431656221c20e86d3051625341f881d911e223e442e835505a22da48e8932e8fe305fc5db414d97362ebc0a680db14dd1f463d98a86829b2ed45d787d10ef620d43bf85e7170e2cac5ab81d90c0a10dc9ed81570fb21fec97f92ed2c1e12e45b4952917562e8c38d872d0e4e05342a9825f28c2115c3f88925018914362ef84f70a661432537cb89165a082454448358fa22ed40188b2b14de2d0c3fd87d908962e1c5b4846b0de603748a993db2c1e4e747a980b702ae1c6c3678363106900c60188b8694df2d0c535c605051628ee3798a3a8fa32edc2c68bb48d1f17ec27b85330d1d068630781a0822b1f4408a4a6396961d045a9480d8c164c0a09cc45704920f6409c95908b7f20342df4a43880a0a4ca4b4a37946e06d206dc7d901b528de32c8a0f8d3a45ec1864a0388660b5224cc7d3237a24e42f48498926310cc498495b8fa64fca4a9ca0f16fd22e63a783dc8bd72edc255cb870f8a2ed224cc61108c21e044ad43cb893235121e2c7c129d90e7e030839f0fee12aa1cfc39f07961044030800f0fee17ac1dbc42f0f02118430887292432542c94c948b12960f141db822b021246f41bf94868fef0e7c1d7c34f08210e7e1cf8061075e12ae109821115d50ebe208888f073e0184255439f88220ebc3fe83af082201841cf85ea875f0f2c208878100c2003c3fb84610c22486494c950b129606ac1d781530426223c4a985ed07f2280c8de8f7b290d0f2e208878100c21fdc1098211253222e4217834728fe1ed40588aeb14d60f2ca6f48b988221fdc3fe821104261844030800f0c2a28dc45c8acd15d62c1c3898383160128de20887f70ffa084c030800f039254844a9cd411a8e33643898d3e8f6b486430b929903360a8c4a989c68bd7084c2f5441180c23634030841104263512337c1c90cde1f2a208c4110fee114c9ed9153282256c43da86570f1628dc7b6812903f128963ed854c882301841098d4500c228942fb800f0822360c68c9305128605f43a0890519d61fb498f91251af91c0e48488ad06ee186a208c00f00c21fdc1088a251b06362c58285dd039225c430b8a631afa31946568713265633ac48183cb068e104447987028fef01843fb481fa60a05f440f4593920a1fb489242cf859e0a4c0124061842601820cec0cd1071018603087c1001e035c0ce85931e6210dc9ce892712a24c3c367871b27b6454c0ab80b711d7176c6a788978aa6224644b856c8b27018406b819d05f21f0430a870928c61cec8de86e9001e159ca76861108c21e042ed8d61018a05f410892992432542c50e80cd140603844a5872907f204242f68593076e353c4488a6f19bd067606b80610f820faca67411588aa04541cf40d7833a035c22a80610f82226e21495988dc310a4985456791d6355a0cec19d00c2290c030800f1136159c2ed87c1124e1c6c21b82070cae56c45e88c01224e224442793390dc22f72538c4252671226e030820713491ede44d87b71b4d1046217955b1022104415189c703d61704258485582fa1d0489241c98c2e215407081c90b5603f420180c30546088c9b24a1591e22bdc47b4897942a225a537c71f224d0186109806094d30c6c58d483b8252454a3d2c57d28551ca621980c714dd)) (q (ReplayFast.packedGroup 6 0x5c18a833714de565c75f8ebd025a0f046278d43193e357c6ae80ff083e4e64145844b04a504b609295970e1204b46318d871a86215c655852503f20a2c156886a825b0494acb87091b5210842f1879111fa21c40fc8d5a81ff313c53b8d42805f049455b9219025a078c07f833b066e29bc00b9597005e25e40d1819f024a005cacb83450d7a49146b88adb03863c42017cab7025a0cec092833714de0cc407f81e313224864180802e844b08944864301875a521c46381c9158e1dc213bcef9037a3e82017c017024a565c30880fb0506013401787bf0346067c35b86b109de35c41bc85331ab60f04674402f9df2421c79d9079203a41bc32d8505005d03fe19b8ae9156e078c096899124320c54180833104ee03fa0f1c131253103fe092950d002e0ee423883d928c61f04acb84610f0248ec53f84f30d3a01cc37e91690d9603fc40c85d706a2105420b81e324662364a49937d1b5111c6092959709822b2a180d21908c21e0423a84712532518c8de810906012ba60928a6e825b04b494c4ab786762adc00b4adb9df241e4266907295b340bc7834acb89e629fe53f8d7092f342043dfc9790f7e337246cc7c111b2337468281871a992b1e91d92310e712ade6ad8205181529fe86285331b0929de64f8d5d0516253253ac09701160092537c3370dc51e4e20e83c10f2528ee42a89ad914a060a4c8c129253125e61df83c119a125a60c588988feb0ce43fa496386723f92117d4032536271a0aac2210b8617040fe81fb081203944e3822f02a904969af812490ab17f442a495d86da3f7a498ca0f2311230e27a804d050d04960928a311ab5226604f9110911b501c03984ec90930f6c91247f98aa6207a259c45909651f9609c80768f7f0ef4682466f89821dc20fcc46f23b21104662402b80561f920e3c6410dee25a2092cc750836119400b81b10bde10dc3fc8c0b27b6454ca088157016e07e469683bf024a1f044939319261e1c6c67a8f6d124a1f2c1598cc0824b07e469687f918161ff46d58465002e04946d08741128605f42fe930519ea241498f87ed224a3652092d153017a504463a88010c1e049466081fb0c021bcc3df81c683f31fe46059153017a50443fe8dab08ca005c0d886c708b2088c33780f703f23304379883b0f7e41723fcc465040a005a0f6c4370bde22640f647bf862e31d2347c88d0d1d1c464b194028c8f13dc14b4565924a0ace145831710922114168886b0566191c24e438b81ee43b2022c41d07760ab4afd40179b0a356c00b87a3008a1c2406d8711071636a460585e3049a209c2b28da11a5a565c4bc930487171c4400b87a3008a1f8438480db181633041c58cc10f460cdc07b86f320d20fbc25fc467211d0e2e6d485e3083a11043bd86e32b2e31d475e95a707e20a2c18b88f1097e217447f8d2d07164c147ec81931b411ef606389c70d06063c4104711802e1e8c02287e10e12036c38887bb0dc6565c19883ef05c91eee219893d018e07944ae815b10291d160b281e68e23005c3d180450e12036c6d48cc10e22557ca358d9505e633d2388cda92b2e1eec63a4045808a356a288c77b0aa64c540c1440b8882230a16cc3db05b101169af8044865b0d041dd959a808b036c00b804526be102c19644bfa21e50142f887f8865b11043d1877b22a64e349ef832d07de302c6608c751b2a33d4696805108360a2c2ef83410776368430080f70aa613dc3798e6924bd102e3bf87a303de102c3e0915327b64f7c21b815b273a249c1b182bf0e223b22205c1d90882330463a841b062e4f7c67a83631a5a26441dd95fa808b454c9ed93df008a092c3334363a2a60cb61f7809f05b312fc0ea4017802e356a0a6d3f102d2017625f81d080331f340a6401781b60d8c02e80191b560cb436780170f82144419b92eb086651ac06385c105b2079420587bc803300646d545658f9603a40c4818f017e257200cc019065b08dc1964019866e005c3e083ef0a1a1d144d686dd0c920fbc3e083372abe51ac49e919b1b2a1ce400c94d9092a35c200bcda90bc61444696955f086651ac0638d95002e33d2288c33708b64e443a885110ac91e4e2f1937c865b10cca35832d1262031c32492db03c91d169c887a08d6f116cac94565866e4bac21980c70b820b64a5587be8a234bac2e0921f0f7d01766d580db06c61b8cacb879306620fbc02e850d88da1d1202ec3632b2e36a42f1805d2b4d0b9635b906680bb23e444180db06c61b8cacb8c750f261b5460583ef013e28ec696843f03b236a42f187790aca017467a94672776059c6ca80b7081a14346b8405d89ee23e444188f108360eec1a08ef910ba0a7c288853300ba0b9435e90868acb23e444188f107de0cc436a8c0b207a0eec67a94672776059c6ca80b70aca3e7251dc0db046e1e4e1b18da918ea036c660843d062e0a2c3c98c0b0c9e4a6490c94b91b42033407280e1044234b42fd809309ee28ec3e09463237a1a8437488390a6214cc17286bd09e528ee1f883b9077633d4404c82503ad1e4e66083631b52036cacb8c7508360c5c14587bb0f82202406281d9087a178c04f83ef0f26470c67a47938ef20d0442e92cf11e202dc3c993f10e3e3652404c3db08b6076421e8da90ef21d442bc93a90dd217c406e92d710120cfc7b247bb83b20a2c18b843d0bc6) (q (ReplayFast.packedGroup 6 0x2fb43e48c108dbf008436f8d55041a301236fc0210dbe083400783f70e0f085454d46df97da003c1fb86c784162bc232dc53b1535136e64382ed85da008436f946b0dbe136c1a7865b141a2f242fc86c707ce059c31988411846572c65646df9792082c56046c7998e196e32b84db87ce136c32d86c7041a082c6528ab928d60fdc02e8c19193232743658c888d8f1b1c32d44db89b61de42ee86df041a082c55c9467277651ac1fb8c9b016e306464c8c9d0aa61b4c2d9861911c51b7e26d86c7978a08543e48a8f28d62eec2d98bc689b7136c106953d194501760b3805d27750ade88d85c702ce0f7c212844f068e1ddc15b8f948cb7136c10693df1945136e9ef8bca8577557405682ba85db321c26d82ed0cae0d3c50644db85da1fdc5ab42ed85da2d5c2088ca12a7a196a176c39f16ad040629d8ab880430404176802102aa321a010c02102020bb4643867919410bb60108101190e136c1a782ec89b72d340308c9882031b1c0804389a8664ffc3f541c596d201846754101820233ec3838389038a040426d86df2656240c479945b0dfb30cc675939919f1136ea2d86a0838b040456981c50dfa040401084db0f82337c1f6915e89b7071437e810100421dd466f8427297248640c484610c22542c94c878109b6002c20a871512591ef630884610f021e9e49e84330216443ca8592bd139e1c540f28415290e48ec96d4775820233ec46e8cea838b040456986fd020207143e08021125e337a0e2c6c70dfa1dd4080945b08a6185421486e300ae1ef42e0928922ae525429d854b2ab21e9c7be81c5020a3c2a3dec45303fa185429d854b297a3d1c4778111038a3c2a3bac1010042338c9ab8c288e0f04040108cde8dfb0e24363c1010042223c66f46a199f61f0c67c438982020e2228fc99f045f5414943419388a61b5a036c06d27d904060808193045e147a341c6a10d62521a28fc193298204020c9c1010a3e05140c9451f8202184423092992432542c26d9595001e06ac2178fda8203147c0aa80210a3e040433cc3df2236059c9dd85250b82194eaa9951e820304041f393df0a4a262450f8a290ca620bc6b24653a7be28a4ad28a1e82030f9c9ef85250ca62bd40808d648ca712146ac83e727be149424282c102ce51542e0910f05b610bc87895e309f6186a16dc8b5116e23fc479930505b6340228fc0210a3e0abc2088b868a3f008428f87c10a9a008409e851f8b1e289428f458f94be2e1a28fc39f176e2a1c2fb8a230dfa1f8a157c453110105ae208883c8043008464382af004205ac28f921925320384110809319d6163c1db8c328b1f13dc29a85f5019a10f418b828b10721ba40b2950d03ad147e0108cfb2c4a17d49958909115a33ac2ed9374876f12ec975893d02b617143de43918f9233e21c4c41116d105ae010821316d1008601082af02aa05ac0c982ed88222d5a0b5c16b001d08be230861105d9008615780210c22118411782eda5324864a8580e1104a0884049938e845f003c0c9421d8f922ed20c9c7b5076d01f618b8c7a80430abc010935f00f905860ab8633110901f69ef807c8293106c18b952280fb119403e813d8822293a03ec07d073e2eda03ec731073e003c36389d522a61b3c05b8b43265e2eac0628ed3105100862328a1b055e05541098bb70426008415784650c2a064c3f0800f024612ec063950925d6058434185c1138e54dc0d594f914ba013c038813d062a10742ee85f70ef6084c21e861501ee151c261932b0de6240c48590c11e3640dc7a88f911d8a23cc438851f00fa0bb43f4885f0cf211bc1c487f302921c1c10e4021855e084c01087c70f9205545dc402182aa084c0108b47177216cc5cf4021842617dc0c985dd0042295c59d40218bba17dc109841b062e0a2c007931f26561bcc48189051212242c01088f30fda22b4438939923b22e645cb83b90aa6186c28c86530b1e05dc1c8873b1fe22dc20c9c5f7263e29cc52b8b9c82ab446c9dd80c3017a05520b5c22f02d608bc0c98093039d1bf62a08b9a8c93002c8fd42af882e0854157864927be2ad2324c2af042a105c9ef87fd271a2b5c56785f70f8e1764381932a8c871d0498288a528650abe10a8417055e2b0c55a87c907ce1494239cabb0b662a82157c215082e0abc56983e70a490abe21e8215082e11941578ad515461f2418b828b08e62b5ca5c9299019a2b341f89399129a0ee4478822710663d4c3749487068a0cf4a7745d5816617542af86430c921d1c494447395aa1f243788acc855f085420b846507ce0abc9dd911b2bb21704a5e93bb016e102423092b7163e2acca808b090e3611ca157c41707ce0854aec84850582059c9dd911b016e170488782af2236170488782c10f8e289c2fb93748d97123489f84a6855f2ac458395cf15522b7414584a7120620ac47982af29a219e232dc7c9198d14960b393bb28aa032406085c1044207ecab081cc8a0b2c449828ade88e3545c9dd44178426085454343f38426085453c43e996ea2ecc3a08ba886bf3e741ad835f1fd64fdc83243c1a912452a180c7c129da1c2213ec3e9145e09f435d95b8855b0d0422195a310a1094e224934883f3075ca06877483c705dc1f9418ba43e18dc8a5412d83024da4a8940ff83165612017c42117e5005e19d8cf5066200bc09287090fc2) (ReplayFast.packedGroup 6 0x1f8c481853511e64dcc63346ad98fe266c63446758bea0a54356841300424f6c8a98157016e19d2356cc4714ae30f233acc650a6a186c45b884510fe1c04492465b984a307452a8c1688630a54209802100a210c429c84810cb634ac1798d288cb70c5c1dd911d093a1d0c6d345398826014465e4431852a104c01085f50862120429c852b8bb2196c29a85b30a55196e68e82f31a3514e618b85d908320eec176911d093a363c9bb886e8a571f8c69a44818826008414a93db22a6055c05b80c505670a2c18b841907760acc24e892510d61c6c41594e113a910c614a8413018a332452a8cac882711e43e580e90b82172c0c78189054619fc3a28024881717cc57583798a6a13dc30d88b51112227429594dd28650d2e18b82ed8776102a16ec0d715a50b4649a8b1a852b064444c421b8682274a0e0c3bb0939035e06b85d90bb607041cf931f172d070606b85d72235035e10d82d101ae1ec41cf8a4710ea17d40e087fd12a6085454093ef1511070610d80d705a2003c35a8353075e0e7c523931f052a08540e082dd12a50a5610d80d705a2003c35a8353075e0e7c2fa8875148e4c7c5418a8115164fbc0838a890e820b7453d41c194fa2e2c5b7834b1701035e168839f01ae2cac1688353075e29941a982d1075e1f2c007948b129611e42e0839f10b61b5410d8615085e4c7c12181eb00ca01c403982950fc2070417681370d710bb6039807100ca1cac3c191410ec10b6e007839f116e23cc2188539176d070637184130a8e58e40e090d4852b0d4c1d784790b821b5421781eb263e03a422e89132bee0b148c0831309020a5409b944306f10b4616883e726fd0b4610d80d706a64f7c32d862f05b6099417683110be619d445b82d10c3519d641588f3151a08545f78919177d09969dd95592be2059c1f3866b04ca512232dd3bb223617041f383530042117433a81fe8c5f2f9410a8a9685b74f7c10d80d70c2a1f8432d86ac85a3216410a84fa84370d4c16d83af0c5e0d3c1a982db075e0b4400785f50b6a4c7c10d873104222c7458687f90189202645a87f391fe0b3e98280c484370f842288425068e47b410d8811059d1cc643a8bb70bea186c29cc8b511fe14e2168c35305b60ebc21282d107c24ef2168c2db01ae0b4216dc42506a60b6c8a480208ceb472433a434b8a76263216dc2db0f0e035c1a987f321ea0c442c485f306960d3c2578bc110821cc47dd861a8fe70b6c06b835304660bb4329c7f317f50b6e1ef8167223623bc2e0865301ae4f7c60840d781ae0b6c10688091a8a17e417c93ee90130b6c1068c5081af0b6c06b820d1ac10b6e1a782da8d97095c93942db81ae0834103880905b62cdc5bf85b317110b6e98f880901ae083440c882906960fdc16d8c4b1a7e354468186cb1a950b6e06b8809103220a41fb834b277602dc10685f910a2215c41282db0fca186c29a8d00904b20946a0485798721f9462648519a121f946ab4829a77602dc106820b15e62bac55388259176123240cc20d1aca31542d98d489013082c0f78353084a0f8440483af277a2702404c0d707c24c7c21281d906a6059c47780b7101243d41a582ed06221124412877b018a1f946cd8c6f103235f2412c0b718fa0a2c6d78779104a3632404c0d70dc6059c105861510ee1034b0e854f2189035ea9e820d040e07bc1a9865727be4c7c1d78b7f1716003c5c082dd01ae2dbc3f2c1810c851cc645a88b711fe23cc398939917b22fdc9828bfe8e632f7c60a9305180d1bde46a8bfa8cd7059c217834708ae20a43eb41d39386074a1a5c3cd00b9074e04681d284cb0f9c1a5874f24b61bdc37a821904ca19ac3b8472b80d6552a340d3bb2be255640d744ef8e5613ba33ac0eb01da2022218cb99175a4e6459f42dd8e6227542188457068e0f3c1be91ed0cea0b743f2462f87c21a02167c42508ba0d1c9c2862f06fa556c1674735873e003c5d544ef8e6a13ba29cd30516ed103e207841489df14e410c91bc86f30de42778b92907b13348594839a27e11a2414d1ed04351e0e074845d09020c2434988be8a731cd4395875b10510de629c8378881f103c3c148298432521a3f5c0e908ba440424083092286450434e824e8d0701cc34143af862200844148657075e1fac1a7883d173621442f98a23107121461a78657107a22d445b88ff11e62144982888712e22dda428c34f176d20e642d861a8fd71fac10589c090530ebc3fb87ea8b7f16fc12947f7841a2e1a3f5cb2b075f0ebc109820700c22f9205fc0bf14091ede35e8286843b08745c346df83020312188c3110dbe136c0108c05040e082c58987b728d62eaa3dbcc05040e11240ec842517560f7c3f587b718e6368c3bc81672776360c05b88188fd730141058a3116251ede3e093c708aa1eda188c6df09b600843f5831107be07343fb820b0892076418883df084a06cc4b593df02ce4eec4c980b7163a2c6c557877b10330a2c41247f786220f7c0e681b306224f7c40c87f6904b4e6421186d3056920663e083df27be4a2c4d247f795362f044168c108fe72a6c4168bc08fd71b7c3f5800f04160f7c58281cda536059c9dd80bd01860a8c4e1808703991fae0108bfa8fd30e540ea42d18c2a3e0c54d42b591e223e442e82d1067e530c15a40d781ae2e0a3e1c39f17311efe8b1887c8eeb)))) (q (q (ReplayFast.packedGroup 6 0x97c07993da83bb077401a8c0483bb001c0ee86e303b617cc01a89c901ae1e246088c0111aa2f443bc871f0da6154c47888f7112a3a8c27f4469887658120eec1db006a454c05b87cd273a1b3c2f989c90a6a1a420edc03517f5001e10a8007006a26620a6c55f2b3d013e1ed814c800f083401a800702d24e3491980c3017a304437b88f111fe02dc1068bfb1826301424c8469094e2f2439d826f17b9001e1068035000e1bdc47d88ad009d001e1068035000e013e4e4829317f5001e60088b710fe22d444488ff27b6454c333804f016e27246048bfb1826261460284f70a6a22c43bd846926b20a5c377873d0da2076c0ee8006891f0fbc05288c2891b54c42b64481806a3042239c20d0e0d102e226844919490fd604f95ba86bf00d45e042ed806a2fb2149c5f526e909be1ed8a9508ae03fc012420186be40f201ac2ed08c21844149803512ce0bb401a816904fe4fc4023858504de0804a43426f840209ba1abc34107760fd2179c1690bda3cd42c0873306dd0bb614980350c2a4e3494787e105da152c179821518a10bce37182f30a82435410a83558da63582179c2151a890bb601a93f1016e4e341498877160a1ffc4b642e7814a1af4141916309e10b462608a208527057c01a414987da027c19d94af04f9041e20c82ec806b00d414987fd020e223c6cd82d10292085458642d19602085469f41498b66312a083c107006a48640bb9299019a52e432787fd111e0a4c2da82d100420b9c2f985d90a760de40a442e78be600842ec853b06f224d465742d1806a193c14985b5111e4864a5c810702ee4a6406687fd0be600842ec840b05a20de45838add2b9e4472168c47315850a4e01a8093a432062494c89c702ca024c1ab41c1a23a03120a4c5d90c3624d44608c671a8e346c43881c0820f00d432786d50b6a1ff44478377020e48640bb85d90be6186c45b88f32532033406b8379042a2742083c3770be60b4432d40358292041c01a829305e60b9c60f8ca9299232e2179cd9f18e236044168cba85cf23749ab8c60852700d41738b0c82930524083803528b6367410a8c9b26ae312a0a4c107004200d41738b11157a4cac4858871120620ac379844b0ef62aac8a980b728b62bb407b87a5067a052424e8e5f06aa568a083c03505ce09342da80d7019629cc149848d05e610840838481042a123c2829305120623cc4fc4505a99230fa247c4311a7d1236173803501ae032c6cd448185ce00d406b80cb052609342da8aab16022c3c24688f111fe041c28242f3959e30bc67394c919e10a4e5888d9f18e253246c0403585ce0a4c17986ad006a16d4a0193fd080252542e180cd281251dc4f480210bee3ce439d87a9120623cc9b980d70902085465188dd13a11206561894f160d00d601a853b004217dc2ec861b126a22d447f93050902443c0c88459280a0f6c2e08649292a455c2018527091e0eca240cc950a56311201ac021006a120422c8a070c6a19d2356c6ad05ce1934a0185b527b6055c8a982f30526516c29d85530bee176430a861b116e224c2b6871b13aa56a42a587a520a11ab6173864d280616d4a0282f3052617dc2ec87030ceb26ac9828a330d3d0bce14982e7049a16d42fb85d9020e0ddc404861a820f443c0c883db05e617040b2951903cd00d62a9865b020e281c9b9803511e2055c47f93050a6a2b741ed95aa820f196c2fb85d90c3624d45838a27020e443c0c8940507b61cec2e095772929196e06b8aa3159a16cc56a45278bee176449a87e3194512062fb85d9126a1f8c56143998de62b02149c2e705260e64a3b9403049a352457a8c55194a19344168d6487330a4c17385b50be60e6401084810a4e24d46d74481852612021ccc5f301ae149c0658399126a3594218c42922910e6606b8c3719da16cc67e429385ce0a4c2da9403049a50243268021042a119432d8b1e85270b9c1498021073210c232dcac52a02447457344318be6149c49a8430873300849ed91530c9a055c05b9405042a196a149c5f301ae149c1cc89350862032e22e877f27b650448a9821f086e032c149897a8cb72acc56282b315cd14e60ab80348903516c6b14431842a2c7a1ccc0d7042a2b5a179d10f032224fa173c2f318de0bcc1cc84130042107c1738d9d005210c42468d9a886329cc4fc8d7e85cf0b9c179945b1a9d0e662098cb685e70b9c14a841300a217d41798c730bb2008432d839908a64f5c356439998aa295c62442f385ce104c0108051073214e42188da505e6368a218c05128b635521ccc5d905ce0a5420980210bea0e64218848108a64f5c29544819a16295c68044318bb2104c01085f5086212049828903121223cc45693730c3614d46c544819b1a16cc6d744318bb217d4a2d8d63260a242445682f90c350e661738295082600841cc8c89191a114c9eb899b19290e661738413073210a4229810b1992190c0bb8973250e05944e34399994a295464c42e7852a104c01080510832325c218848118e2307c6358c61187e4cac3a0894f06820eec176890505ce0e62240c2950826008402886751a3e32cc6bd83bb09020fc46c94675852a104c0108cb7090219d46928d150de2348a33ac31708320eec1768d9f07e23602218c051086231cc2ec8295082600842fa865b0cea1ab235cc63526091ab62ec86ad2656) (ReplayFast.packedGroup 6 0x2dc2ec872b00e201942a39141010a1e0c2418767072615fa2d6c345044e076c59581db044e1b543e58177263e07245b483f9801e076c5d58b87176e0d5c0624345844e076c595822703b6167c30a834508a6102caaf93510d123ff436b80b70bb203942a38135250e01ccad8876909e20e4e2498b9b176a276c5a14345844e003c31d878125324864308846101c20394341955f0bda07242d580fd12960fe42d68127257e0d1427983928c77089caaf81c90bf200c6022862f03b62edc0ed8031084f076c2138b4e8bf3089caaf862f0392003c0ed915327b602dc0ab85f916a62cfc1598b728bf3089caaf862f0392076c2fc8bb68c5f076c5c345f996ae00c6018810716ed1766072928700ca05022d9cb4516f22e2420d834a884f003c0ed8b4d16b22cc453188392731011600781db16a62e0c59f8bad084e23b45b9828b0da60c5c022459f85ce008459043c7878e1eaa2b4c8f51791069636681a48727173c2e283932bf1150e6508d63129e3512297c9e9194a110c68545258de632821afc74f142601ea113c0070c2a089c19c8525013e031c3dd81430a8e0ce404f80c702760d7c1f6926303aa0c9403591792ae5149600387f5044f001c04f935f018e51ac3dd843303ca45cc0ab852f19be14940ec8d4f1942358402984491aaa150c9b988f7108e23c421087790e3e0d041b3885d044e0a2419b879a8a4b14945f6852f800e031c21981e502ae45cca35935f013e1494106852f182230049b9871f00a623dc6028847124a150e42480c48a5f08345e84525876e001a096c44502591416a35852489ff055433c44db8bfa207a24bc5e10c7d12061db87288033004c00c4469883211a2213c00f0f8504e631d81388823182c501440b90b6036a1d7c43f0815020604080da873f10a49de435f884e258a1a8ca2301b50c4626d8c8485cf0d4c1d742dd86a60c4213ec1b10821076e0d8839e828f10840a3401b8b821c5a00cc01b0cfd001e003928f003100d602a91050049006601a801903b6082c55741db803200d4003869508520fb49de8c6518fa26ec611403586be006600c820b006900660ed80191619076e01a827d00320d4410580070d2a0fb42fc81d905ba4dcc47888ff163a4efc39d81db1626029435e8233081a21243b888db281a0b9a0edc5d90aa624d40ed8b0486a300d41a8801904162c6a01ac007003200d454d8695182608cc9ab8bc886a309f400380d705271f6c1f6842b03da454c9d0939d0dca1144a4682e684fb006413e80070d2a176401a80d710820a4c1a8820b0a86120438f9373126a23dc2db85f7112a15a424a8bfe8903006413e848086a3035c01a80070d2a0a4cafe8b1b2c3a24d2149cbd104162b4a13ec0070fb614ba0b0c161042f56341558f0082c340142cf905a82930d4412f403f8fd2075a00cc00709fe006406b83ed14c24be419d809f04fa1afc0a48699007e0a1a00cc0070d2a085c2fc829302c2176c00384ff00324e649f788f111fe14146c88d9d094e125a282d39911e21de40ec841f03b6154c6d28cbd089a0a2c42e834114c2349a00cc0070032085c6d78da31b361f9424bca610189085e149801902c2001c01a86950bb603ec23281b1181213fc608939911e2304c602898518022f2447f8553042e112c3d4869f0b66203c39e873f0dda125c4624293800e1a5406b803517a2001c1498cee89ff10a41f693bc8527035c6798cfb0fca298466941dba73223c43bc900f0b65058600c81db1b06035c6758d7d000e1a542fc800705260f4c6c5805302c224d2149c0c50fca36320e3c14b035d006651880078032001c62840198a0a00641498007006a16ec0e384ff0a1605a462e9233092602dc27d89da89ff00d400382930a0a00642dd80d709fe17e410589a3159113fea648a92838f0a4c01a8007003214142dd939911f2220c36980d709fe071c285caed04162f9a27fc50b0d6a4e6447b889511e21de42ed855327de15045498ac903b21c7c27f45bb97de082c579450b8be617e45f445058a0a149c003829300320d5401a80d717da337c6a78d6103b2107c3bc939911e223e447d8883115a142c42080a11092341c222834110ba0a2c1fa86bf1942065c33380f88a0b07740038d55000e353c2f98007052600642ed803501ae154c5f681d919be35842d9877927324fbc80788f089172f9c2828be280330064003803505db1b1c5f64019a2a6504405e801913860fd200cc01927b6454c3338087000e0b64683401985da454c05b938d01ae0a4c003848b1ac600643e6939d0d9e35540c08ca10a7b4d649d78252891735543f28d4e85db001c17642939a8a001e106835f041a001c01a8706800f0834003848b0bb614f414945b3930e4e6229ec035124514ae0b4855505e648ca285c53d0bb612544e285b90a1514162ed853d092a141445b861b0b7216dc4fa450590fe224c2dd448f938656ea003c48f01ae00d4003820d0c5e1414293c16918ba48cc02380bd13d6270c466450597fa2f3cae68bf507de027c91281d713062f62247c20d091d08d611a87cd2711123e01a862f0917122c003c20d000d03ce35e848e800f03cc0b49233016e08540ed800713da00d42828a9d11762a32282c0f303bb05a435f41c782d219ec91940f3841a077200cc5ef0f9a10dc3ce872d0e4e1e0400c845f038e)) (q (ReplayFast.packedGroup 6 0x1f04ad8945b043218649a7921b124e4e749ed915305261c6c3678157016e2104582849502a908660228b0c8427042c02287c113260fb4a67820b1349053632a8adc8217053410582150216021c3fe8bec829b042c09ec0450f8204f41068f31153504f6043804515e1042e043878106a601143e08a1d042a082c1088775043a1844a3191bd08c253b494c810b0e8e4594ab583cb0dc6086c1aa905b0afa09fc10c86bb14720fbcab3410b8866542c49e810b0e29021e44780870d2a26c2043c0450d2a2702030c54117f501165168061010e084c5278061010e0114106805113c9021e3e082b3010e54cc66f408780c204f40308d45008a0acc3e085ef124e4e74975941122a64f6c38d86cf149a02dc05e81570cce107c4e1808705b2075468383b906c9018602282b30bde4bac11a4045856601144a880612a7a33ca030c04512a20acc3e082db1b0605340308baa829b0d342f78927273a4bac65e84b90e361e84639814d1a4d0b6e0228d54856701143e086150e120acc9f982db05ba096216dc353008a0acc08a86150e121f0403d93f30a4e0fbc56394568567159c3e48da28543118c4ae425fac4a337a12cc39119bd086e62887c918f50786ad1880504a5067693e918b00fb01bc09d40458f824bdc0f0813d00fa27b402281e105ce1f049af84b90339078603e935f008a4e349ef87c109720674493939d0e4e0f249ed815b22a61dfc2c4855f03c2055c05b86cf0e3618543098021052a09643e38d330436363212cc8eb1a8906769ed81570f824e748a980b70d9e249c38d8f310f420674062820d17922f045e8814d877605320ced5e317da35140ce86df0a79086e9ed815722a602dc4da419d912e326a0aac56f0a1d053620c915327b602dc0ab856480fb01f40b5807d022a1f0422a833b22c104561e58061043901f63e0807d25f2286a03ec69500fa4c7c0aa946b095e0f9c1c08775041a1b8c1e586151a9e314428d8d3b06aa12542a3909a80fb07741e580450be604543e48cc7087a1f243e0853509ee08343ba83b718f601f414591bd25321ba40ce41158796337c6a7814d0eea07642a985db0be613dc08a80c7086607940ab8d610ef21c7c950414d8f824864a3191bd253205dc39d86e9019a0e2208ac1d90bb60452042c71f1329014e2e081ea808b014c02287c1273a249c338843708be1e04a9e871d0d5e1c9c12f93892c0615e49da93da808b1f0402286e1010a08343ba40858f8201143708bed010a081c10e408586621f0437087bb008a2fb404284af19be05346a781c582d210320a6d5c70796076408acd6109ee1de438f829718a223c49b6408585f21b8c1e585890c2a151c51b8085095a34ea042d0b106aa3142040c2f327e1014e3e086e114361f049ce8927086e17bc3bf827d008a1b842c48615149e43c439384b927b60f240ad814c808b1f0437084130daa04f2018c0451256089c00781db17560114214805306660e7c59283e1077200c40ed8227010a2eda029c22703b60b9c5b4822703b62e6c0ed822700a62edc040803103b2076c113877b089a2ed42108115038a2ddc5a1821b110d071659884ab16950456530804480a70204022803103b6089c4b8955f018e23bc0ab81151772014c5d3411583b60962040c045022a0202042c1db038a243c5bb4081808a00c411381db01020214ad88bb704b32ddc3f28ba2810b089c39a408184b2011601881db044e1fda018c031067600c4198822703b6167c02280811656089c0ed929924321ff42fa840b019a05dc2d6822703b61ff400782b30afe089c00781db0976055c5d5805317450206022822703b600c459592991322038407285aa808b089c0ed859f006201145958227001e076c19b808501022e645cb8b9d0be6102c49a4081844e076c5ab81db010217d4205839307f10216113862f0832076c04082e7062a454ca08883b017a12cc2fa840b16ae186c45a88c111fe21c499589e723b1011611381db0b3e00c459582272abe18bc18a81db0c2a07242fc8045010a0b6c1a28483192e1f84537828b0da60fc424c8ebd05422532159c00f03b617d404082b317590fe652b8bb8868b2d1c59b810716690b6e5cf8b7f020e2dc2042c1db084e2d6a018c0850062089c0ed8b2b111e089c229878b03b6102c00785f508520204592851505b6186a018c22703b62cac042822700621b5423c80e90f9617040bb86d925d6035c1fc800f03b62d8c5b28b6d0c862d72018c085044e003c0ed859f00624a6490c87fd019a03940bb83450aff2eac0ed840b0bea02042d6839305650d163fe84bb0902052c2bf83448b5b076c5cb8935173915fe15184bb08660a441928a04868b184435b42b386f22e92018c22703b6167c113800f03b62eac11381db05662e6c1a28031176e1b6451a8b56868b089c00781db0976031c97581570b820d1406686d914b9120e2d98bb8872724d49f78b3c868b0d140298ba7129e2d421a2cb59129e2ee2159c22705ce54a48a993db28224d7c05b81570726076c159862f081617d404083450c361b3c45b89d5108a1c6c4928b76872710dc3bf845910360afc9ce89d50ece1d6c52d434583b617d4040869085672d3c5bf8b7105662cea042c22703b60d142d68b2b044e003c0ed86150daa11e43e585c90b82102c3f5955f26a21a24214839f0dc2) (q (ReplayFast.packedGroup 6 0x4e343ec939d0d9e32dc2a98629195a05ae29885df11c505560018cc0827b10dc0038465027a3f040aa816b0f4606ac18d87d9273a56a400f86a901ea23d43878f688357055454d416b800e04f40aa817f1825055621b8fc1016e4e340ec85ff041205543bd87d9273a1b3c3148531161a2c142a988e482ab4f6c21b8fc10efe11940aa87d9124e4e740bf82a082ab10dc1708b1c827b000c00381159816041600182091629034e32a8aa4800f034c0828115198e034c0828115182204f400380d3020a04549478429019e05547708d9b0de64ec44738d1a82ab034c3ef8104827b034c0828b1b022b0d4c018c7dd251e00c2082c00301a6001c6d4800308522344082410b80063652082c003157e2a643ed8ee10caa2b82080c7a301ea03dc2928f6914322a4c3d180f715720e649db40d3800e01146b08bed22a64e349ed815b0fb24e7415f95a90d9e249c05b9411086e1dfc3d1835301a6007c393934b0d52008407a8a1907b600d406087a50a4a3da2069c77b15da2bac2a985df0c5214c44714021a5b63b22003c00701a600840034031935200c2010c9a90041034e34a8dae810f000c6d540078006001c022858d1ac501160018d5a80434a3c1a9869500421f74018c2932695008600188d11631003e1aa94bf1ecd001e6ae817f1ac9000e02280310006105c0018215008a089c003820d001e24dc54d400f801e01141138003042a021c346800703662c4c2f991732b160ddc1cc83c6801f000c10a81548007000c119808704fa0082001c003020a034c043827d05aa003c08581ab16ae21d43c382c10be6177402287e281a7076c0828ca1010e011407b86150f0e1f8437990e680432e1c001c003008a001c454802080c306441e9910f0b82455c11781d48043000c0828021041601841058045000e45cc60080450bba089c3c3800703660b042f9861b116a23fc0b5820b010e2f4415b8239182500860698003020a01141138b05008a001c0438227137a45cc3c381b3058217cc2ee8b0d1536154c0ec87e5004204f2069c105008a001c8b980d30006089c3c381b3058217cc2ee861b116a23fc0aa81150565034e02282270f0e001c0d982c102d62c32010c77926e61c7c50a4003820a01141138787000e06cc16085f30bba021c8b98207041627ec01089370a1605ac30d8003116a23fcaff4021808a001c1039173044e1e1c0d982c10aba008417380d30201081e022822715e1041613f8207020a08445da85f7008a001c8b98a731ac2096429d82bd0c350416082827f04be24ec4d8410584fe081c1088b8727b6055c8a980b72822082c07d85f7010e011430a800722e6056c0d980c112ca27ec2da82dd05b603dc2a582e7020a14940468f0c85cf021c022854285bb578c022808717ca122c30d88b511fe57fc1ed803485b7011449b800684ff09fc0858b1a84ff09fc49d825f05ab042c4c542b3808a0b3a13fc10b15e1081e0438daf040e076c1058211010e097c49d8b2e840f042c0438b1f15ea097c545820712762a7a12fc0451352001a11cc4a70189000e49b828d086608e45e68167079a3e540018a4484b30114499800684730cac3bb42358776125a080c101194605ac64d421b83221aca007d477001d0556022822702a9076e0438d628357021c5db4155810e2c7206bc43312ca44d2043c1550f0201140ed80d7010e1844230802124324a6443986d5223e44840e581b303560f9c2778238810f0114018808708e60bb20edc15503b608d436a802083b709640aa80450436076c00383f3008a09640aa80870436076c0038ac904222d7a0edd299019a48640bb8155004211843088087008a06cc219893703b61ad42fa82d506a22d841bc8b6284370554043821a84b31ff411ac155010e042c10dc21b1592082c5e6421b841a0854548416b8be6011449a4155808a00c40aa816b0436105a10ec31d178105ae2398155808a00c40b5808702aa086c2c74155810e1ad42f980450f62001c8b995e309f6142c2a989350c3616ec45b87cd02a9086e230861106a61e040228007126e1e9a10ccb0d063a31ba0b5c045001e06cc003413d818a045615b8ad28217011401840878faa115444d40458f82042c0438045143654cc12f4045827a042c3e080451e6254f45e84045822a021c02282151439045609e808702161f0408a8f312a7a2f3208ac13d010e042c022825917da0084277811507ce24dc2389298827b082c09e808702d504f61058087008a04f450e421383b216fa043c2130cae084c3e08087043215344d24219808a021c10589928427084c10c893b02162f4210cc21302161a844478bd08427082c085804515a5042e10982150215055649388930e361232085c1550216011410d8a4d036625443e08a1b12de08642a989d71a8a249c9ce871b0d9e4f6c8a98157016e224210dc10b02aa086c52782110425086e08581550436279414d8a1b0c2a0d4c022821301960cf43d2854b042a03dc6b18ca10a76207210dc20b042508660aa810b1a9e1f1c6ce421382aa042c0b5c04514950556109816b02aa1f0430a92108427055410980450f8205ac7dc82071535084e0228a8682d70554085816a82ab042c1a980450f821854109842b02aa4a3c2f7945b27ae4d3c228921b052658742a79389292a1c3c7bf820b0ad105561098353008a) (ReplayFast.packedGroup 6 0x4f8c0038bd50412338a067c02902fe4f8c0038ad515ae4e343c687d922a61dec5678a91273a18a405b85530d9e05ac566402980520552030d11b0b8e0f9c0b3842f068e3e541e885b106fe1b2a014c003000e00a403080cf09fe33d2067c695027a021c00182c70f82302c06280cf106901b60018da880c300a4030806d07ce4eec282911b016e17042eb94c102e607040f982070e36539c95b4207883a0c6c10387c5041a3c7c3c741f3800607cc6af41c180062bbc58c8b03155a1f1424c417380064f7c58b8d8718ee56946d6406d800e0622030c0070052062409e842f21e2018403680a9841206aa036c0030d362fac6a18d4d030217fc2a9821280c34f7c0074029800e0f6c01484292672113c3bb818902ce0d1c7ca837f04ae5602014c003000e00a488794b900da170439d911b19ba10f405440298006001c0c4842f02ce05cc3eb864b0e36003c0308029038208245fc891d181d07060018007031205cc21781670fae1c6c325800f00c200a488d85d717d6357c1908d428053000c5778b19161610743e285e100521e3a030c42f02ce0f6c1a38f951fb60aec9dd400f8006303400780608313000c67a40a980062b4467b85fd0de61eb448387ef2ada33a2030c0031aba4f7c66e400f84122c5a003c00700c24cf415385e9001e086ca3a817f031e1f043d2821102d2326c65d8107191d003e03085e9000e0a9c99e8589031202a4113800f28ea1f043d2821102d236740838d20801f089c0548007001e01842f482a7267a51d43e087a50381089e0038061054e086c10881691a9d086e03085e9000e51d43e0800f0aa614e4108421588025252108c5e90c16444c4a081e88153001c0c780618006003c0548abf00c2327c1088c91042a33143e28107260a0c744818c2111e645cc9b98cb4842b000c0548061193e0d4c55f800f000e4a643de8c21042a32d432493f0842b000c18e87790e3e1784655951b26da0ff43e842118006001c007878700c202a455f94b909b1018600180a9001e001c9478453196a1a54662806119224e843e086b880c30184003420780063624a958c788323000c1038d2e80db443c2e083db280a064422c806c841b000c68b882d1881080618c828b132d01b610d83b300da100c90681ea8153000c0078787000e02a423282010417136458a4201800610f4a5c9219253205dc066813d058e0c6c06287c1223a11a44348833109e22bc39d94870dd23d4c6ca917318e902a6001800f0f0e001c054813d09b20b1c94787c100c203140439305120623cc9b9810a8153000c34a8d5a801f001c00780a9267a0a9c2f4878d28ea05fc0c78c9519461f0466587a5020d02a60018cc1001f003c00380a9267a0a9c2f4878d28ea05fc3e08d610636063c6d7810726ae31120c7d02301be45d40608549002a063c4a44189a432062423092990f0217a430594bd291e4fc42ea40a98006003c00380a90402082c18d8dad041a31dcad28d86841b000c2fe877b22e6361c6cb85530bbe55b4a9a84f711160ff442f420b86361194105833d000610dc2f794952b1203dc2a58f69021a415a105c003058e1f049ed815b22a60c6c4b28087020e4424103c8dd1a2d0806003814d80061ff46d440a9800605346d4800328b602a46af41f39a86569462740a980060b1c3e080030151053600186950ffa3572054c8dd1a85003e0018007001e2b0c3c68abe801f003c09e85e9000e4cf43c6947502fe2b9453487c1020e2c7a007c007027a0a9c3c68af2800f05340078007015206ac5e4817f03b645cc32940a9829a003c00381ab02fe076c0548bc883b71f1460940a9801e076c18d8007029a06ac0bf8465084207cc4a384690772080419e80f511ea03dc054420181be441c5ee41f390d623cc9b98c0083b7053454d41ab8006302a0a6c14d000e003c082917308ca0cf43d28169222608243c3858906a61b8c43b95f1297e55647b381f11f8e06bc1ed81d7007608020a6c00f0412003c003814d03b606ac56041db8f8a2c720d5c14d161a26cc003414d800605fc58a40d383b210843bc834107fe544a02ac63d1805003e0078bc9001e034c0d5800703b217fc02a8429251e4f246648cb70aa61f7c770870f018a4ec40c087412a262014403877d0fda14742cc40559942003e06981ab001e01549e489ef0d5203d438788f51f1101565f6800f81a606ac003877903b2033c224800f08524f243ef83ed1dc2015406283412a262014ad1865518f901562148ee1260e056c0ab92df27924a3c22480cf0bfe076414d80c12696130c02a81d502ee07cc40280c5029a19546ce414d868223cc44988450842154c38f85e10efa246c2b883670a02126a007c0d3019e06ac003878702fe05343d2833d03b64fc462886e3001e35120edc7a518a2353c145871f2a3635120a6d1731ac6353c6a285e10641034e54d8ac103b206ac003842115e210a49e487df07da3b840a68b1d0732034c14589b715c505362148ee1260e056c9e492df251e17fc0608b0d2696154c02a81d502ee076c109814c83b7084c58441ab8006302c0018cc1000606ac9478d5a8357001c09e80450216000c22480cf0bfe0b1c3e0855326e623c440181f302ee14e4390413d80062c52003c007027a06ac0d9c209182106ae58d813d827a2f240aa817f19921dec21b8fc1016e))))) (q (q (q (ReplayFast.packedGroup 6 0x17a47a680df002600543038625134e1522026c003041500a600385b5130203d400385b5127a10cc14789c30b5242bc4f881e9005201a4026405980062b445778b1716322b8458587c5092d013649e80070b6a0a3c2474035851a10cc00385b524b647a490586f5287e035c16986dc805f065c03785a8805305940ad8820804317bc21a8015096e01d403483590052139c0108558805317bc1ac84350efe10cc8a1871902921d9c3b282fd05090086393879528f601da003c0070042059c0078451223601fc1ef88ef0b8255540038021001e01fc33585890d021d2a007c00300424f8c00383e7005200d4007911b0b8200bc22e81ff08e213bc26c402f800600d401093e3001e00a4003826509b1003e01a802107ce059c003802f000600d40078021000e19ac9f18aef155a2b840268b190f8a12ac581404d8042001c1328035800600a401083e7000e4f8c0b3823b006a4eec88d95090b8217142e384d9051a117c130911f046246bc16581a4806b000c01093e31629003e014802107ce4f8c0b38353000e003c49b802fa7761174aab911a80534f7c010c00700424f44014804d006a0164010800702fe01c467c820919f61f1401780d112ea0594206408d91e21bf2038c02915a501660108007060a00a402ac19515a5013601085e9000e4e343ec804d148601c4078934a809b1f649c680df2696023c02a40358052337a017cbd3177a53245e740298042001c9e88021005e4d2c0e28021006a00bc0468071013217a4a3a817f0052045402c4029809a04140144099805e00849a581c5004200d4017808d00e205fc2f494750c5214c46b1877b15e235846a78d4517da31442a985e106aa02e44714071a696001c2c4938d00e102360178021269600d4003858922e601c61f7807080ab17a40b98913096900a601486eb009a2c740628a670776082402a4029800e342c6b28d5315ea04040149372805f0fbc0174059831e06cc02c82ce805f00843ec87c1006a1624046813912ea06bc04c816b02da02940ab81b310ee00ba052c0a5222500be01783bb020e125c10c402f805e2b7a0b6c16d03670314104821d020d05ae0b58d60835f05a49f880a5aab206ba04cc021011a1f643e0817f1ac606cc0038099014906be88981d12be206ba0d9c00703ae0594052c0d1014a013209cc021000e00d42c481c500e10346305887a814b2c7410480d080e3103405286bd02ca056c0ea8071035e072c090407180e201cc4ff408d8042037c0468138831f06cc0b6416b8db61fcc47841398042037c0ea807100d605dc8b985e9086607a40ab8007051a0c143ec87c1006a05fc19483090e5610e4374813902d617f43d5890510a6560c062416d95ca0cb454e416b809a031411a8d9c827300848b987d90f8205fc6b185fd0f56240c479826913e504563e281b3163504160ed82091639013658f8209182900d6010804d07b6001c9a5803507b6092405288bd0d7a07e2078c0070b12454c326955902290136010804d038a05aa02cc90311e64dcc586404d8042013448a81050fb21f041ed800708ae4cf40bf85e90b12092488380df23161b8c521820704260164a4a80f105fe100c0ef83b1027205b43ad875f0cf901662fe83130dd2450c8a0873900b211043d5890311e607cc20c8877041a2c6a02cc6e30a9216240c7805902ae0704579802f15d9084e135826d2bce2102103c5e91486092422b92e306165704a4a920b2282100c889823d2a7e204a026c02107b6001c01a82071f82100c026420da6e61e442f18b00840f00842f4800707b600d4521933d0b125564905811483e7082437b41c19ac210840e0870b0bc2353a0e0cbe529922efa0c7cd612c464dcc47888ff278a2fb202cc1d7120201641b0835b211500d606f9175127a030400a803482d7152404085c90dcd01361ed8457049222f40528813076201341684105804204143ec87c1267a05fc58e8daf01a208246b1411587b6115c12480a50d7a0c4c35889fe820b442406f410195ea2fc449b8c5529923522068ca9f12aa2ffa010c00319ea001c21880208197000c16340218006032c0228021027a000c00380a9126e56d2067d5132ade0e5a065c7c1058e04f2018c00318e900a6478880301a1008600180210f4600a426c8b16805301140108007006200a40658003027a0b1c3e08105043a041c5ed40298006001c49b80288063000c003821f005304540224021800636a4003895f010d001e01493e3000e321c01493e3000e00841538429279a113c0188bd100cf19546694021805217a49f1800700620084a3a818f0f822b4c9ab8c32804300c4010802927c6001c0338101019e05ac5e6891d179d05ae1048655199904060338031004200a49f1800702021f141049357177904069f18c29105e3362067c3db0052441c06f406780524f8c0038ad2806300a40bf93e3000e33ea010c02902fe4f8c0038021054e10a49e6844f006233f45e9865519a900c69f180308043033c014817f0bd24f8c00380210f1a51d40c78cfd2a3a30d2010c0cf005205fc2f493e3000e0404219917500ce07a40e084330bd21dfc3ec9431273a0afc010410182d6033c014800727c61e9419e8101032b08245e8406787b617a49f180df032a075403383b50eaa05cc0e0cbd3041233820b9c7d906b105ae067802902fe) (ReplayFast.packedGroup 6 0xa9c110807f2a3e4a642e092890296514ca9b81a1026e07161f58192834304940a0833301ee089c10f86e3063d01fe06d8011017a030c28a82a701d20394094812b04ba47244e381931ffa040c14c86390952223c3b494070052089c0e2807f03fe28ec0f9401188a610a40f281eb0b82547c0fe80e1002205944a5409b88a60a9c214861702a207940f585c1221e547c0fe80e1013608ac01e80170285054621480c3017a2564259401d83ca07ac8cf801c815302a410d411d81f6030422987b92511040e22984290206547c0fe8151002210542e392888207114c21485c10b9a206c94440ed81f6032c0608453019206844be800701b610a44b2950b0b82173430892890a9608bc118823508ea047414680ed0206103c4bf411d88a6068407d80f7044e147c82b811d1e1908d689e80f7044e41ea118c45303420ee40e1913d01ee089c28f8f0c845f14dc0ad4189843e1b8c82a40f58f82032c09e4077883a4df2033ccb70caa031202ac18900aa33e42f3806713fa2f4202ac18900ce2f44305807719e603d42f2880d19be015456992fd0606321c97d939b0a8a33ac3e08cfb0de63394347932a80ab01541078b6881eb01dc6798cef01ea33ec2fe855300aa2da40338bd103120a9c66f87c509b6334c22c884d074210cc0668c33045e2b4c97e85eb190d08be0c4806717a201545b482a7041e337a07ac06717a206243e991bd08c21e0402a860b2432542cae4814b0c1617a432892bf222501de03b805516d206240338bd10bd20a9c66f8f4d01ea33bc1fd822e81eb06240338bd1054e337c02a8b690f0e1f0407a822f841e2b4a07ac1890bd2019c5e8860b25d603d202ac06717a2062402a8ad3054e00ba02ac18900ce2f443058055003d000e00183e8844f000cac440178006005a092c0030249036e00180da843f000cacb421d80062d0210dc00315c108660018abe842b000c610421380062d52106c0031985082e0018a58840f000c64841ff800634320fcc0031a5d07ce0018d6883d3000c58541d3800632d20e8c0031b3107160018d6c8383000c6d041b3800630c20d7c00315a106960018cf6832b000c5d9419180062eba0c7c003188106360018c628303000c636417380062a120b6c003162d05ae0018caa82b7000c6c24149800634b209cc0031b1104560018dac820b000c58c4101800631e2046c0031ae101fe0018d7280ef000c37d8cf480cf000c67a85e900ce33cc30386250fbe0232033c00319ea019c0bf8cfa80cf04145b4800700aa01dc1b1810516d2001c02a8077009e019c66f810103b233e43e2877b19de178403f407780ce337c0808c3319a6045421b8cf90f8a01da08ac74103021dec0828b690bfe07648788cef19d6177c2a984f710be1444402889f29c62732033c00319ea04145b48007279210a43708cfb1dc2019c6434105800633d4102820319be4bcc5694101800633d49b1802115a6080c5b4408d99be02341028b6880ab000c67a805517a21f7c0464055800633d42f4805519de247c17b805119ca24548c58cf319d61254256909280ab01540af928f011a2f4202ac055251e337a02ac055090e001c4be408d800633d43e98cfb0fb233e43e085e902024bac0468c33009e149c669807719e504060018cf5005e2b4a046c00319ea1f6467c8cef0bc217a43bc81d90f824bac07a860719e601fe046807f19d503d60018cf519f217843118ceb0dfa015c298854509ee23e467288830e4503c6075822281bf35d469d87c51aed00be2f4911b005d035e33491a2819f1f4c06780d188be4b52067c95727cd02e62fd85530f0902a600181911921029607d8021000e0f8c38681670b6a0d249dd893d0182074c4b240998bd25152047c1811006213c067407f8c8e33ba03bc4ab19d501c614a8c4306ae01be0bb83f480b301bc358404d80ea17a400385b51e9a14c40bf802100e200bc56980770ef2181c31287c114a201642a4804d00fe1bac5828ae315362c3427b896d07760d040ec871f11fa18f4432829f15f101fe42484e1246901de038802f163501d6001802f162901c601780070b6a17bc313813c805f001c2da80750c0e17a431287c1004201c40178d611a8a53246284075800601c40178021000e16d46278cdd1a8601d46a68169081a14aa03ac0031aba1b4ca63891a80e300bc00385b50bde189c0224059800e01c42da402f800e16d401785e900420164038d403042a4ff202cc021000e16d401786070bd218943ec87c104122f0460894c917f5013601080070b6a533487893f118ba127c20391b30ae900be01782090006001c2da864f181500be017803580061362017c021000e16d43269403015100a656c80292186134c84e402989ae57aa010c0070b6a00841f689b912662484a3b836b004a03d41474021800e16d449e80710006001c2da8029126e10cc87880210e761d3c3a484d900062b445778b1716322a6458587c50c6a4efa010c003000e16d4014804d086643c401a8021005e24f421981e903ca27744f8402f82ae13640018ad115de2b841dd8058804301340c693db22a616a4857815b12ca00bc0104035800e16d4014804d126e0a3449e843312be183422f925b0ba2284c2d394d7138600d4147404d927a10cc3ab819904de27c406081ea8053001c2da80290e921d3c49e804d00e3)) (q (ReplayFast.packedGroup 6 0x14c08887a5021904460268a9b0cc204f2086c04d1536014c578940915c61e1c234886b020723cc4b68b048203013454d813d12224f8c57183bf150d014e02680031535013609e8101150e01340038977162501365788101150e014c1a98021009a2aba080c101027a040c9e48b1c8207040c5898053085204343e0933915c60d041de8ba110960e62086c13d12862b8c082c4290d85040e09e820515e21f7c37d813c82030814578405380aa04f49f1805315e208145434053827a10943ef83e1069e29c423d8b1d15c611440808a870bd24c7c97f80531619040609e87df084a0f84080847b08a22b041a78b1d14e245340ea81030c0e4bfc2e189f10b4a1d4c27084bc82072b8c32a8b12820304f49f1813d0fbe07bc53886fb035103be07780450fb601b2077c7df0fb23582076c3e50ee503262488ef281833bcc82784cf20b102eeae88a108163182c4ce40ad8fa64bea054c55309b502069f1825080e300c46398081178201c44888031267a2d0c0018c5100aa008c3c687c118f61c4c63781c9041e2aba038c03101022f040118c4301022f0463987c100621f4c63e9305120a1fb442987df18a211040548b43000e4f8c038805481531d040be811310aa015498f8c6e810300c42f48c730bfe07649cd8c7d0ef602a45a1800727c601549798c5101021f043ec832d18f603140278c6f0aa617849b988f110c613dc6324081806231cc00392f318a217a49cd8c7d0c5218942a285c918ca020462d8c6f122a12b424a9093214e06d43e284b918f502a60188203040a2abc9798c50814f17f42c99380807f049c01f409b82ae125a03fc2270e1500ce197803302a9014e1cc8a3b162500ce19d832f1582000c5e4820316ae001c4bb8cbc803b308c3698cac802331f44ef8d8c801729245fd400380060a9c0058145002e0712005c19f000625ac153800b01961f0422980030c1e0044a3b80db070616bca0481f9022a07440c394f30349002e15380cb0852000c07d80bb292a171c00884530c1e07f4a8585af281251dc15387c100a60b7c03f9491043e1b8c035854b045e52f400580ef205206247a381e5003a029c1b681f704ea09ac13c84c321a6426c83c9001219e00cc34383aa80ff04e4080882d022901ae18c803080a701ac00182a70b5e02ec054827100a603eca3b80db043e1b8c2a5822f1f4e06f4785406b80060a9c2d780bb015209c40298513043e1b8c00e401188a6000c30781fd070602ec2d79477054e10a4008806b00a609c405581e51fce3db419a93b30f8202a2035c00328ee036c2d782a700d6071403f821f0dc6026c289801d81f6152c117801d02223d1a054c0eb02d60834a64821480ff11d4065406b81f6000c229860f03fa0a9c4f0806b0a96047a035c011054e0cac0aa4053807a00ec477401d9da20464785401185be03ec00180bb019a114c30781fd070651dc15384290c021bcc005948f297a02c40f281eb1eda171c1b4847708f60c543e0806311ba53cc0c6400388a60a9c00885b5000e01fc0c9801d021a522ca47861100a6084c0b981950006080410e4053832601fc00885b5054e02b4029821b04321d043798183147624140f48853263e05640d74053815a114c0c980110b6a001c03f810d2916523c2f88177054e014c3e080a900d6081a054c0530f8202b400e807f002216d415386f326ae063c4a18a3b03664c7c05440ad854e114c0c980110b6a001c03f810d2916523c308808681534d5c0c0406b8e82250c9828311120a4c7c3f6912503a5014e15380ca803b01fc00885b5000e114c214801d1296032402981fc803b114c21491670022064c056842908a601fc00e80c1002216d400380db03260a9c0548395108601ac944811d02da259435285d70436086408181e908860a240a383e1035d02a6214845300fe007400885b5000e036c0c982a72a3e4a642e092890296072c15c8ffd0f8202a4076819300fe00442da8007054e08640a881050de64c7c0d041cb8852114c03f801d0022064ca8f85c12512052c2e69299077216d400380db054e105419f80ed044e021c5d0821a83270cbc0c9419f854e04f200ec1eb003a1704a85419383260f840cf41a1947607a20cfcffd0f8201fc00885b5000e0a9c4478191010e01544a180c482a305cc10d81af1286041203fc07f021b4a1c22981fd0b82455c0558973008600442149495015a072c1468102815b0a9c22981fd08524a1c2e0949522ae5654076813c80ff00442da800708a60a9c214819b033e01fca8f92990b8217348ab92890086259411180ad28fe10541d38f6d073a0ea423b847b021a09e4a8390f9098603dc113822d03be089435384dd0fb6087c8708f8d21d640d484492832151043621480110b6a001c0cf807f2a3e17342e091572512010c11180ad28fe3db40cd8965045a066c0cf82a7002216d4003807f0852547c2e0915712ca17349448043044602b4a3f8f6d021a56c410f410d8852114c00885b5000e067c03f951f0b9a17048ab92890086088c0568415073a0a9c2da800701b604340e19080821b152c76c8f0b021a04f204dc277038606fc76e407f922e0a9c008884300fe1b8c10f90c5045e04f203fc011054e152a008c4290022054404d81eb0b82547c0988b24802300440d0928712e60394333807e8343004405e80c30a2a) (q (ReplayFast.packedGroup 6 0x4e04ab2829c80df01349cc80ac80c700840aa839f006b00840aa803b049a06ac10480450066114436b402180420334a0180dd0355008616f8021062a00d4035822700c501ae09287c1269e1c22031c021006a049416f808701ee4cac484880b00d606aca3b806280d7021c03789cc80c701143f084be806b00ec052806a8043021c074803528ee06ac30280ef0076032c3e080630062008488d93bb02ce26e42e185c113b22592077c0ef0f824be2077c0870c0a0b7c02e8149278a018c4838909006220dc405833705ea273407b838d207d00d607482df010e011407780350fc21c2401d80f70c0217ac8348337006103be09293df00e903a616f822680c300ec07780ca80bb01740c880a700760494026806100aa03a40228205035650240e481c102160c0438940e980ba029c01d8061002e046422786d6814f06441078f8300060112030c05d032204940308045040a06ac3da80e902461c240a84061889e220202ec11900c21f04065803b024a017400b847f008a1c243a88579035a4bac1e0806d843e01b202ec0cb00ba00ea030c0a700ba00ec0658061001e04e435a405d82320172053c055023a013400b8779009e042c2f0937311e205b404f83b7109206ac05381c103b2191a0b6c04d009e042c9b988f11066200c3bb804508421de408c803102da116ca5c81ab03b210fc11b8155062e0a2c06e825303c621720b6c777008a049408c87e1043e1b8c036411d8076032c03a87d5010e01d401d8777004200cc9ab803081d3209c074411987aa01141ed819101720f6c0c8811907aa0474092804d0e120f3c02a81c92812042c38981c0823305b41ea811882e70824022411d823a0f54022411d823a00ec0b9820f032105ce08e8465079a01d20b7c2050321047608e816d87b6064208ec115243252e40c883c5009a049423283a503460e8ca3181c1023a015438981c9021504e60b381990f3d047eae9811f02723c1209ed187231100fe09e80a1007e05020b5c007090a1ad2025c861264a012cb05415b9e8642d4284909282b321e43124151843e1b8c3f082270715051e00b905a81d303a453280170db104f60508545028504e62658f0e823f135c41e411d89f21f8208cc045022b08140d541138a4a358a088d08303723f52086c5c324ed040e0dc81c31dc904060ed8c1081ff03748c1825281e327c47a6407f809a1de409280812776059ca3580b7043e00c4145939908460ad2036c50d05c9019e1028203007601b4033931d0089019e0368067040600ec10292f30df63552036c067040a02043e0806d008a355498f842f1f82353c05b807f0f0e03ba03fc205040600ec022936318a217a46b08355273223e4441807f0a62151428784951a7501fe7a6804480db019c101803b0fbe1f040e083e100da29b419c80c7147901b64b58087084a0f849de8081009a178c092821f0062108c03f4067840600ec102808100ce1f0403680f1263e042c1a78087015229840a440f18fbe01b63e085ff03b2011498f93631a9e31442a985df01de1de44594067840600ec102931f00ce01b402680f10ff63582078c04d084a29c498580c5279217a423e8daf0caa331a033c10b1a9e4f242128a712616019c6ce406d8102178c3bc817b040600ec10281d901e2011403682cd1a7503c6101931d0075020607f8bfb014e036c04082030075020607880811a8903fe07880031a8903c605380db015a02e6107803a815b029c06d815b015a363430080b917f64bf4656802326c61f04632932b08360c5c2f5890b019a21c47a091d9109a15ca05cc0a7040a036a056c0a702b6094405380db040a2fea053c15b014e4f8c02a40a782b6029c23280ad005e00ea056c0ad17f601446c1800702b6360c0568bfb267a3464053841925fa4d8c011817f195a31943e0834b1b1902b6053815b03b210fc104803b26c631940568d830bfe05fc6c6877b0172362c3e2832d0b163464656804f08ae0f6c6be85e126e623c440188ff052e4e043d585210e764b9407f8a9508060a8c7e040b982b605fc6c68d830fb2583c8a984b90c521c9c09a854505b2359c0da8d190eb212b43a090ba815b056c2f486070c4a02b43ec8d8a815b056c05385e90c0e18943e08209007602b468c83bb0a4e35f424b81570d7d02b60ad80a7041200ec2f48f4d0a8a161a053c15b1a8a25dc6a28d8302b64bcc0034081a5e6056a036c5530c0613dc45080b880a74f8c06d404d824a01b201dc03b163604f43ec813d00762c6c2f3804d28ea2a6a01dc13d00a62bc401d87c502fe2c7201dc1011626014c578813d009a2a6c3058007150e020402a8713161a4bec0568b1d088217f44a18ae308b20e84a8581fd014e1eac1cc80eb01e216ac07e803b008e23a43b38584814f04045898007150e020402a8713161a013454d813d0c1602b458e894315c6116420887870206240a040c1011626001c543805315e2013454d813d1222020498f8ae3163a2c343a0817d014d04060868055263e04042f08b0c8203043402a813d009a2a6c49c8b1d013205bc4e58ac12656013454d810d00aa04f404c816f1396014c578810112722c74220841d1206242c479887129d21e44237871b0d9e0c5499387a4821b013454d940915c604f40298af1077604345868187092e2a1c0ab824d042104360268a9b0ac6) (ReplayFast.packedGroup 6 0x53650b9188829312940c28a2b0195051e2f4800725fe16d209cd0b92192042c85140638b8a018a080c10117d904a60949370801f1354007412d8a7e003a094c533001d0496269800e82471344007411f899e003a08ec4cd001d0466265800e822b1324007410d898e003a085c4c5001d02162ef808481ff180c07f40bba58a02ea017c0fb005d042664b852e81eb1fec00b40efa4fa56fc01440ed907e368a064c66d2599030600780c9235a0302074c2051aa9006e00b895b11721f4c00d874f274a4bfc89680d313e201cc8c7876b11be2b1a035c52d0b7214a200dc0170c1a1d3c3e9865d127203b41ba86bd01d21884035835f003503a63a787d301da0dd435e80e90a9103b63a787d305c6102420083e501da0dec13980ca81d322e43e9874f25fe034c122912313e102862a2810d01420e6c79a816509522232072c54501420754319809309ea236c33740df8c52005a05cc0b90225036677681c32035035646d84f081a7181c0ac407980f2003a032c06529f246ec0d340cb83ae23a406d40c7829e054c03340bf8fb20492033c1cf00cd02ce28b84fd016604ea056cfd5036e3c4a014c02909ea003a054d3dd0249029e5f6817b1aa902962f38016812b0254044812f026a156a04dc4ad001d024e279811f001d023eaf3800e811b125400740878b2e16dc2ca407f8fbe005a007c00f1082000c69d407ba5e6005a03ac17f002d01b64d08016801f005c420800f08ca01d43c6825101be35dc6ba806d0c1611e465386f1015901d600b91171082003c00b860b02be35ac05685df0f1a35d420e82f708f2329c3d180752656240c47993990f224dcc62d86bf0d9e015419b815d085a02fa007c841002e003c03d87110a920432007c07b08ca003c35a407b95f6083c5c9407588ca037a037c3fb1ea901b69b18c5a80d7170cb0f405d8942574402e406790da036a031c5cb0c4901863ec872f2a4a174c974930080bb1cb44f1404d8736005a022cf4d002d00fe0868016806b188c00b40338c0e005a018d2fd002d00ae2a2803e8043183c07294ea802f00842328017009a018200bc035006201740a48017032200cc0d58179088a0764010802b06821de402280cb00761b840f08154808b1de401580350062107c02e8149006606ac22281d900420d043e08081273223c442e828b0466055201ac01700ce00d43e0806a806b008406592f7007500ce00180218056005c0c8805d029200cc0aa8021007600d4022808700c6250c40081c0808b00cc0aa802100761b5401ac045002e04540c84033808a005c019806d035600d4031806b00cd01b600b816e80d701740a48017032200ac1de806a806b00cc02e8149002e064401583bd006a008401d812514a601aa01ac017006a019e053803a806b01742404033806202040198087006a018e07a81250e1100d6022805d029200ac00b8191062e0a2c1de83f1009a54d401d40338102011402e81490056005c0c88031062e08140d583bd00660fc40a6403380560d4c3e080cb0076049410f86e3028d00ae00b819100ba052402a8021007601340158045077e08140d5842f028a020401987810daa184490c929908c212040aa950b1296522c01883c307e204243e091bc8067015400b819100560114010803b040a06ac0a281c1263e042c092805d0292021c38480a88057005c0c88055004200ec03382af03550086053801787de00cc01a803b002e0cc40aa401780ba05240318045087600d401d804d00660cdc01884230ef2005c0928315004206c4105828b013e024c0d581d902ce10bc9dd807f043e1b8c05b812908d63e849678f711df20d0c06c80d50055018e01980350076005c1a78020806b008406587d500c500ce019803500c703ec0b981ab02d603ec03a4035807600d402a812500660114a35931f2776042c040821f0dc6030c257808d09461254824846720dd00d60198045009a10743bc805d029210ec0108341077600d43e0806b006201bc47888f711fa211c4388469093a055422f86d50356076442e8289053a023c38d871f0382533408540358066011402e81490776008401a904500d600c418b815500c61b540d540638066011402e8149077600d403580311ce24114031802080d7013402e8149018e557c21981e50136042a031c05d02920eec1a0804d083a1de421d831700de0554478845f27e621740e08289011d00d60198045024a00d43dd806d024a1b8a01ac0210066011401a81ab02aa076402e814907760d041a9804d08760374031807b0382034c096846d05de40fa031c155009a049402e814908761ba40318031018e557c2198291158e1d343b64063883a1de418b957e806b04941db86d5237a062c10f850c8067208c010c0210382001c0438021038201740a4803500c61f040358033002e15340524063806a018c1cf815480c700d401081c1010e01740a48063006229b422980a58caa06aa031c05d0292021c01081c1009a12ac0404035809a04940438021038201740a480450e1200d403181250e121f84022833701ee089c25f906880c7021c01081c1024a1c24022805d029201343dd8035806212ac056402180ba052404384470ef600840aa8035024a013412681ab03b2181403180450fc21c2420e81cd0f76015400b803106820eec822806f11e223dc47f885d108e)))) (q (q (ReplayFast.packedGroup 6 0x15402989110305051600b80db2812341c0378d4f0bd205143f8818700a901be0378016830b163400b413d828e501a098d39b002d039600b936318a202042a2801101ca04bc073812b01c6444c8a98fc101fa0d543718401080a245409e818a81cb005c9b18c510102151400880e5026a444c8a98fc1007a0d543718401080a0c3c0988915094a26848a040e5802e4d8c62880810a8a004409d80c301ca24542729261094a015c4d0914106aa0c348bd805c81cb005c008813b016e00c45f6860303b24d8c62885e9010213dc2a28531273605ac8bd8931146e283c186807311be46041aa80e482d7005c2f4939b1ac61dec9b18c510102023c0c28d4f25da0d540b54185802e17a42ef808d119e15442a980190c0e168c3af92fe830325940bc406980d21ac20bfc01708662e42047c4f1011d04163d7810482f345d400b41658d3a01f68c4801100d201f20a8c0110281051e008804102c904160a88ee28007005c0828171002e051c06d93c9000606a4197820307d603dc2b4811082e325dc00b4147802e03ec3ef81468213042401d416b8dc6062a0b2c0470285055e1468645061105460dc8ef6829f411c453904e8047008c00b4137a076070c779413384f2099c18541318262099c13982b1026a04bc0088107a0b60584083413185620554094412d8022050a094d09f21ae043485a4109825a0202083d09f200a42d47c38fad2059040e77b906d022a41c207ac115217903ce85190b9022a3c52076d0971e0e045485640e982d6413a072cf8703e23f4a030c7c10c3e258200cc0e9180a1e342f492eb18e603a460280031aaa00c465e831702fe23b40728d910032368c07680610d820152030c17f01d2301400180ed1b4635542f492eb18e60064030917c81d3006497980e881cb17a49758c7302fe00649768da325e63554076806103ce058c0b880e501433f0420085e903ce182c4e384b105d5018605b8081093232f41028031180900665d581dd175600646d18d910bc2014c02a871f0bd24bac639841f02fe00448d580ed0f1e23e444180610a8a03ca030c5e101021b4c046812880332eac029817f0bd24bac8a993db271a07b448980810cce36443ec82cd27120234850824b11ad004600880610032053c05080e5840a3012050c06100f63554008c017002217a43f84011803601ec0088d63066e31440a78bed062a29ac1988ca08023031400d80170c0e00640a78337062a17a431587f1026e45f40088205182100460728c13002210fc05040e588820284102800a818b237c00b40b5a74a005a04cd1530dc501de283808080c300640308185040a29bc0bc801702fe0cc400c8061040a01ec08980f721b90186030814f030a3042030c78700ee00640a78337062a0184005809908821f14050c0550f26020204cc337029e1e1c03b800b0032015460993fb00da300203bc14f00f62fb407a814f002e028403b83470cba02d40ed80f5029e0cdc00b931f013210bc8be800b1802055c09b81330aa61784ad388f7112a15b42b5871b09260df41368028816b053c6084077814203d42c480190362053c19b81a900ee2f7c1df817d00161b8c7e740778b12053c00c81b1035203d419b8017062a17a498f917d00161b8c6008137026617849b386eb03b6040c03b40a187720f3c050931f01ea00640a78337002e0c542f4939b00161bac0ed81508143053c07a8c1080c3053c03d8bec809f023c8ed805c8033036c00c83d7013e005c884896911322124065804f054605940308fc1094600947758403080210140478263076245ac09880b50ebe018a030c0e5002d017686b90b5023e3c4202bc06100b900660ac801701b6027c00c80570a8a43bc0ea80c509da024c33688db0141015e00c80db013e015c062c14f03aa032c03981c680af006406d809f0662005c06581090c521f0402981690fb2005c31586a90c120cdc18a86e3031a03140bc801100ae0eec08388d70301042606d809f002e032c00c814f03aa05dc198807b066e0614371805302d205fc0c680c502f2002c008810900ae07643bd87c501da0eec3a08071055a331a084c0f700f6042409b814f066e0c5400881790016015c3bd883103b203141dd810708d20d0446b8c7310d221741528f3c8033006406d418f9e22427c00790d6831b1f9c0c54019866e053c00b88df031a002c00d80110c0a05e4026813100f60cc4084809f03aa065c0bb80cb0c0e17a400f83f702ca1fc402b89c30032173c3df8189050650343b8873b0f52241442988af018906360268131002e151419b88df0dc6027c0ea81970196181c19885e9003e149c0b28915138600642e787bf03120a0ca0687710b42062e788909f022a42d20c4d18f0ebe168a0c2c0170fb218a409b91528307341c0898d4f1aaa28ec6b1414f802e053c81141819df641ec08e907482f718e427e417980f60cdc0b9cc5106aa02020b7cfab037e4202043c09b010d05b63d9803a82d73bcc08a904682cf1004916415f87de0a1a0aecf151dce199411488172322238446587250c621c143558f170ec63c3a003c0070b6900be017801682b30fbc06d41558a8a005a0a9d27d0cb205020a8c0770bc20814600414f802e17a4305813702621a12072c6bd01c9052630385e50c4a1554b0585810cee1d9c3ad80cb11a60522076c0ed1aa9) (q (ReplayFast.packedGroup 6 0x76097806f00020554025818f0342454c00e404b825e0554008919305010016008800102aa013c002819d0c6e002c025400580220c340378637010200040aa80fb094232dc0468f73213e407c8508f3f208e0aac002404b80660554008804b0e6e0684178801e809f002c3538011061a01bc040800102aa03ec3a98cbd0136056c85a8f77216e40948279193042e0012005c075001500860b080708017002c097809f04ce219c274827301b6000401080478322069a010c01100f60004077915303c2041a005c00b02aa01ec00080110276137c01080db0d7e0fbc064811502ea03a2010c001002204ec066807b010214c4010805117da358c0898ca1075e13dc99480ff0f82029c04381a4804306c435d81550042010e25092cd094a019c065814903b500860088155000204ec26f80e908da119c07a87690205002e0d0800a801f055435f83ef00420324081400b800200440aa800f00aa00c400580f901b5002e04c82050332454c0d3800b019210042028133031500860aa8011013e1afc064846701d1003e03d80e4800305542988011016e04d400080210be2051401980b1001e56fc07480f508da01ec0408bed03b213dc0b5400f804202c4019814502fa000409a812b02aa0044042808f001e11b493a8a3700f62fb4650811301b900860438020801f3c6486d800f214d008602192bf002204d4035800102aa018c010808f01d2062c3af807b0ed202fc02380db03c205a40284047826a032c0db800102aa045400880e903aa052c0ae402180c6140c32092bf002204d403580af000204ac0aa808322f606d4039830d215e00843af818f008e072c06d4047826a02b403d81e1030a066a021c13502aa010c0708769008e4acc0ea810501b5011e09a8047009e010c070876900fe02fc09880c70002055400880e903160534374815d82ba05d6089816988ce040a0aec135002200c40f080db03aa1cac151414d82aa04d40008769019601fc05f80c7022a03dc8a1803103c2036c1fa814d032e0a8a0a6c1e101b605a42af4115a16e04548504043823e036c0278047000204d409581550022063c070808f00863bac93a8a37033e02b403d819b02ee0782021c155000204d4047917b018e036c00885550b3a019c0218175020a019c1b88280823f05540e5404f82aa014c070404782aa005e00b80e0800313940aa92c503ba075c06d836f0c72140c0c19261008e19dc09a804f03be078c07087c1029a000408f81bd0af63e8a0a6c15506de19dc93092c50306139400881dd03ae036c09a8047009e18dc31c8503029a078c2b091931e2a373477382a90af623a476d836102b9078e03d814501621e640f0c1a10249077e09a815509ca0774962836f0c72140c0eb80db02563c3c7c290b31d4206f47d4857b0a4605f48a090d883bb0dbc31c8503258a229c0a7c033016a155400b414da0b2124c7798183023e39640a7904f0066166c0a641d782aa057a07ad0a701ea3c620cdc113040a15a201ec30728a600f422c819b0b050426046901f05d24282042c08520b103c6455806681df068404c405383ba03bc09e8325097a075c077803f13ee04343af8053021103be09e832501de032c97481dd005203b43af81b5256603c20eec1d70a9103be0eb87690a92024c01480ef2ba1076e1ec894a83af04f40d086e2823b430c8288f79249e409a02fc05f023904264be81090239074e8d684a1005a128c31b944d0125047604d90ac81db03b408e8eff02163c120e8c01109c61a2c0a040ef8326229c0774125801608140b94115822a3c4a06ec0dd1f110476076811d024a424a0e7c171013e00bc01d40d38eba1d9406941cd86ba333200ec01d198d072e04f815f07de00440fa415f813e0044047919302bd07268389077021641b20e3cd4f011a0202086c10d212e424c08c909c821b071c856810d2185071e085812321650186800810b1ff5005e03080168143028400b40198032005a02bc057002d05260a4801680cb019400b406380c6005a069c0d3002d012e0258016805700ac00b40f181e2005a0e2c62b002d033e067801681a3034400b41c3860a005a0e0c9ef002d007e00f80168373197c00b41b787ba005a0d9c247002d06be3168016835b1aa400b41218242005a0d5c241002d069e7e08016834b4bfc00b41a3a5f6005a0d0d363002d067e94080168333444c00b4195a046005a0c9cf55002d06467a08016831b0c0c00b4187a29a005a0c1c5e5002d05f6304801682ef1f3c00b41458c16005a09ec7d9002d046e3e9801681c3189400b40b38c3e005a058c61d002d021e2f48016810b411c0078ef280df0b149af832480d71b14059405980b2050202ac69722f60e14186405384f6005a028c07500a201bc02a8051802e01442f4891e80a3005c02880530f1a3582028c06b00a2036a035c01700d635540d8814511be3582035c0171ac6180401881131a9e16242a981830c2e116408d83a102ee066c06680e1138e0214029809b1ac2164445187ef0ede14c40354085802e16242a28a750279015600b8d55006202c402a80db01ee044c042809b1a0e185c8c590b6810b358c3a0817d022626b40434055802e02c46b185fd00623284225860b221e1b9c68380810a621d04089809b09ee4c82029c0171aaa353c2a9803126c63144040808d010a) (ReplayFast.packedGroup 6 0x1384474814b0302503414187b700160cf2012c001004206c4003816c8043001400680da801f003c00380db0002003c0b6801f800600048e0801f022100760028d610102532446e8c510386328200cc003014a04f40704017810e0b22008c08704850036012802e800f0704001c005000e01fc0018f80800f000401980070019003e01381d4801b00040a2816c800b00ec000c02101b600040d08018800300140d9800f0002021c022802d002200340494011801e000400281c502fa450400880c3010e01140168017095200342754017800a022c000803f01be004405e81a1005603f49ed8b6703c21d9c00e90808023003c0008005010e01140168011028604fc0cc8097038a05f40d6800d2282290425484ea801f00140d9802101b6004400080310282050c055802b002e512c007819b0159005e00b8a3f0009005e00286bd0002013401080db00220004018814101ce050c01580050352024c014832710da00440008141028602ac07e801680330064371403181460012016c001002201a402c402b80020652007c11b001d00861f78020804f027c0e78006804b05c40c38001000d0086008802b0009007e0d5921906e602e200ec1bf002205bc7cd846702e5006600080a8801b1af400640178002021c0228a092495005605c80da8027052c024802480170bec090400980021522002c009000a0104252800103a6060c005927d006a05f400c801326a24504093805e802700240028041094a19dc4fb89d5034200040e98183031a027c06d800d0026005408c81252189005609290d6802700240028041094a19dc4fb89d50016068400081d30306063404f80db24fa049485a400d800a13a4004400b800a00240168001032500160048001028e04b40058005251a024a005c183258900260008011001a037c01f800901da050409681d100661d7c3b485a7072a032a004c00101be0024093801280130004006800b10ce0022009c05300ed002e005800d80020434043800480170034433800a801f000406f400b801e002c28c9092801700040068273001e002c02d810b00c200e406f87650ebe1da409c90bb070e0722007c00f000200448289097001a002c1399001002642b412d90c500a6037a009c00f10ce0032007c00b0002425c000823f019a004408e86ff1192009c861400d819a003a005c0010016282c005800d0246004c8bd902a802703340058867001f00040a8400d801645ec80f400b80020434076800b04ce407a005c00b000203b4086810b04ce4092005c00101da0434133902680133dcc7bb810b1ef100160008011006a00cc0a94001801200140aa8001008200b4252806d22810006005800502aa0004008813b0012464c140828707b24592005c00902aa13a433680c90d7e010a004c00b001a0054018801d02aa00240008011002604bc1338167034d002e002800d002a00c400e86930d76033c37c86c92286093c01b800b0002004405880b3001e09cc04a82d72a760082007c155001a0054018801d017e002c004807b0316078400780da802b001407b81ad0236007a009c0f508da03a2006c0130009002e00281550022014c037921f230200c422f80d1001648f43719423014a043c202801d0cc6589a005c155000a01bc90f918108be00c4008935f01ae468c339801d22f6055a004c07b00a2020400281550012355404d80130016000400e8693001a46040ad400d8d761a4c04d80cf243e056a004c0050002004400680150012022400d813b102a03da006c08100f601440058005002600346a785df02aa071c27b8bed0c060764374801d018a006c06980d71ac2358c3bc844d2c2200cc3e08189262e1eaa009c00102aa0592006c0b5035e1d7c00e400b82aa464c03d800100220684077816118a10016040807b008e13dc0288bed00160014006803d02aa464c00987c1000214c400880fb00ae35842f1804b016a01b46aa8d63013626bc00b904e8097055400880bb005a57440b9805c808f002c002800d007a075c06d8155002601ec0088057008e00b423680c0808f1f040d1806d028a081408040179ff642cc1918f428027055401e9193000a002c008800d0026012c018804702aa000402080170059012e0058005001a075c06d8155232601ec0008011034203bc0b08c51040a2f02023c14505020a1c12a9178802f06640b180a08027055400080090946004c2bb81988027055400484a30306004c252817b0cee476c0eb80db002e02c40f190e2807b0014006800b0002023c0978047003b0004077801c801b00040aa807c800b0014351815522f601bc31b800b02be003400e84a1259a12940d7804101e100760aa815f01b601ec000804b025100360aa800522f6002c351863700020034250808f025e011a006c15522f6057c0d7800d011e4b3425280670376032a006c183028a055409781fb007a019400684a50aad00160088005003a04bc7ae401d8c820004008813b1402002c08f863702aa0074353808f09424b34252814f00ce032c1d2894a803b1904000801102762804066800b000a047c06d806f0c6e01ec04081550a6206740a784a1010a013c084898f00a250242de8d9d08da2512002c00b02aa072c0378637001600040aa80db000a04bc00e803101ce038c02785ab0941013e03d800102aa063c025d15303c1))) (q (ReplayFast.packedGroup 3 0x4600180050046007c474820f000e048422e887301d60e5400884890026069c04784030d7a1d7c3b280791d9e3c5c0798117026e098c06c81031dce0ec41c781cc802b06540018001000a001c00480db013a024400f8025003605e40438075002e1a142d580eb002a15f407b905c8037000400280db003e001c010801b139603dc00a905d13c215f2012c001004a00844e589e1067900960018001010e005c34285ab02f21e5a010c001037226fca29817e8017002c012401d800a001c3d94019801a0012005c00b001f05640028019000e083c03a801d1ac5002e0008007001e13040398021004a06548c780090ee2) (q (ReplayFast.packedGroup 1 0x21c00180e080030014000800d00390006007801901b6000400a800b000e007c474801100121af406a8771075a55cc141833d058605e2004c0090329) (ReplayFast.packedGroup 0 0x10f82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36266 : (runProg 6 (evenMask 217) (s36266,get4 s36266 0) p36266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2583 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h78 h80 h84 h102 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s36266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R (R Z7539 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R Z776 u77 77),Z4510,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1484 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6144 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3674,(R (R Z7713 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1038 84),(R Z4742 u102 102),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1658 u80 80),Z5510,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨Z1190,(R Z4869 u102 102),Z1190,Z1190⟩,⟨Z1930,(R Z5654 u102 102),Z1930,Z1930⟩,⟨(R (R Z2838 u103 103) u120 120),Z6847,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z531,Z4234,Z531,Z531⟩,⟨Z1357,Z5005,Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z5801 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7149,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7596,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4551,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),Z6280,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z185,Z3719,(R (R Z7750 u44 44) u108 108),Z185⟩,⟨Z1101,Z4799,Z1101,Z1101⟩,⟨(R Z1759 u102 102),(R (R Z5538 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z372,Z4006,Z372,Z372⟩,⟨(R (R Z1223 u20 20) u56 56),Z4924,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z1993 39),(R (R Z5689 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2967 u60 60),Z6893,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z556,(R Z4334 u102 102),Z556,Z556⟩,⟨Z1393,Z5037,Z1393,Z1393⟩,⟨Z2235,(R (R Z5853 u56 56) u120 120),Z2235,Z2235⟩,⟨Z3209,Z7243,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7640,(R u65 Z65 65)⟩,⟨(R Z957 u20 20),(R Z4619 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),Z5449,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3764,Z7793,(R u78 Z281 78)⟩,⟨Z1132,(R (R Z4822 u56 56) u120 120),Z1132,Z1132⟩,⟨(R Z1817 u103 103),(R (R Z5577 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z6692,Z2705,Z2705⟩⟩,⟨⟨(R Z404 u80 80),Z4055,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z4961,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R Z5719 u102 102),Z2045,Z2045⟩,⟨Z3018,Z7001,Z3018,Z3018⟩⟩,⟨⟨Z579,Z4403,Z579,Z579⟩,⟨Z1425,(R (R Z5218 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z5984,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z7323,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R (R Z7671 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1021 84),Z4703,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1595 93),(R Z5474 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z6489,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3847,(R (R Z7825 u44 44) u108 108),Z328⟩,⟨Z1149,Z4844,Z1149,Z1149⟩,⟨Z1851,Z5606,Z1851,Z1851⟩,⟨(R (R Z2783 u102 102) u120 120),Z6770,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4108 u56 56) u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1327,(R Z4982 u102 102),Z1327,Z1327⟩,⟨Z2136,(R (R Z5748 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u124 Z3085 124),Z7110,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4455 u56 56) u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u124 Z1452 124),Z5257,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2335 45),Z6060,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3314 u120 120),Z7500,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R (R Z7549 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u16 Z785 16),(R Z4519 u102 102),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1489 93),Z5302,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3680,Z7723,(R u84 Z173 84)⟩,⟨Z1042,Z4749,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2583,Z6572,Z2583,Z2583⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨Z1195,(R Z4875 u102 102),Z1195,Z1195⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨(R u49 Z2907 49),Z6857,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z539,(R (R Z4239 u56 56) u120 120),Z539,Z539⟩,⟨Z1362,Z5010,Z1362,Z1362⟩,⟨Z2189,(R Z5810 u102 102),Z2189,Z2189⟩,⟨Z3169,(R (R Z7154 u44 44) u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7607,(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z4571,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5432,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6364,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3735,Z7759,(R u1 Z195 1)⟩,⟨Z1108,(R Z4804 u102 102),Z1108,Z1108⟩,⟨(R Z1763 u102 102),(R Z5552 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2628,(R (R Z6644 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z382,(R Z4015 u102 102),Z382,Z382⟩,⟨(R u84 Z1228 84),Z4932,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z2000 39),Z5696,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2975 124),Z6951,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z561,(R (R Z4354 u56 56) u120 120),Z561,Z561⟩,⟨Z1402,Z5042,Z1402,Z1402⟩,⟨(R Z2239 u108 108),(R (R Z5864 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3234,(R (R Z7272 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3568,Z7647,(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z4659 u56 56) u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),(R Z5455 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3793,(R (R Z7800 u44 44) u108 108),(R u78 Z290 78)⟩,⟨Z1136,Z4827,Z1136,Z1136⟩,⟨Z1822,(R (R Z5583 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z6713,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4067,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u93 Z1286 93),Z4966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5724 u102 102),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3028 124),(R (R Z7016 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z599,Z4415,Z599,Z599⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5231 u56 56) u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6000,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3280,Z7341,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7684,(R u65 Z118 65)⟩,⟨(R u84 Z1026 84),(R (R Z4715 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1624,(R Z5480 u102 102),Z1624,Z1624⟩,⟨(R u113 Z2549 113),Z6517,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3857,(R (R Z7831 u44 44) u108 108),Z334⟩,⟨Z1155,Z4849,Z1155,Z1155⟩,⟨Z1860,(R Z5620 u102 102),Z1860,Z1860⟩,⟨Z2787,Z6805,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),Z4195,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1336,(R (R Z4987 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z5769,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3096 124),Z7114,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4466,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u84 Z1456 84),Z5262,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6080,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3325,(R (R Z7505 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7567,(R u65 Z23 65)⟩,⟨(R u16 Z795 16),Z4534,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1495 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6244,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3707,Z7733,(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5527,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3975,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1199,Z4888,Z1199,Z1199⟩,⟨Z1948,Z5670,Z1948,Z1948⟩,⟨(R u113 Z2928 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4251,Z544,Z544⟩,⟨Z1370,Z5016,Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R (R Z5839 u56 56) u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3182,Z7169,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,(R (R Z7615 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z922 84),Z4588,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),Z5438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z6384,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,Z7771,(R u65 Z232 65)⟩,⟨Z1117,Z4811,Z1117,Z1117⟩,⟨Z1799,(R Z5558 u102 102),Z1799,Z1799⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6656,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z389,Z4030,Z389,Z389⟩,⟨(R u84 Z1233 84),Z4952,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2030,(R (R Z5703 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u124 Z2985 124),Z6974,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z565,Z4363,Z565,Z565⟩,⟨Z1408,Z5049,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5886,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3245,Z7291,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R (R Z7660 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z979,(R (R Z4678 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1581 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6452,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3799,Z7808,(R u39 Z309 39)⟩,⟨Z1141,Z4833,Z1141,Z1141⟩,⟨Z1830,Z5593,Z1830,Z1830⟩,⟨Z2744,Z6726,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z4972,Z1304,Z1304⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u124 Z3032 124),Z7033,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4427,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u84 Z1444 84),(R (R Z5243 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2323 109),Z6012,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,(R (R Z7363 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R (R Z7698 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z1030 84),Z4731,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1643,Z5493,Z1643,Z1643⟩,⟨(R u113 Z2553 113),Z6529,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3873,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1167,(R (R Z4855 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5636,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2805,Z6821,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z503 78),Z4206,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1347,(R Z4993 u102 102),Z1347,Z1347⟩,⟨Z2161,(R (R Z5779 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7123,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4479 u102 102),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1471 29),Z5267,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6096,Z2382,Z2382⟩,⟨Z3339,Z7513,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7577,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4540 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5420,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2455 16),Z6260,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u84 Z181 84),Z3713,Z7742,(R u84 Z181 84)⟩,⟨Z1091,Z4779,Z1091,Z1091⟩,⟨Z1730,(R Z5533 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3995,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1204,Z4897,Z1204,Z1204⟩,⟨(R u39 Z1984 39),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2942,(R (R Z6868 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z548,Z4323,Z548,Z548⟩,⟨Z1382,(R Z5023 u102 102),Z1382,Z1382⟩,⟨Z2215,Z5846,Z2215,Z2215⟩,⟨Z3205,Z7227,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,Z7633,(R u1 Z45 1)⟩,⟨Z926,(R (R (R Z4606 u56 56) u102 102) u120 120),Z926,Z926⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6397,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3760,(R (R Z7779 u44 44) u108 108),Z263⟩,⟨Z1124,Z4815,Z1124,Z1124⟩,⟨(R Z1812 u103 103),Z5570,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2668 124),Z6676,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z398,(R (R Z4036 u56 56) u120 120),Z398,Z398⟩,⟨Z1241,Z4956,Z1241,Z1241⟩,⟨(R u39 Z2035 39),Z5712,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2997,(R (R Z6985 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z571 16),Z4379,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5964,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,Z7311,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R (R Z7667 u44 44) u108 108),(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),(R (R Z4693 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1591 93),Z5467,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3813,(R (R Z7819 u44 44) u108 108),Z317⟩,⟨Z1145,Z4838,Z1145,Z1145⟩,⟨(R Z1840 u44 44),(R Z5599 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2769,Z6743,Z2769,Z2769⟩⟩,⟨⟨Z475,Z4099,Z475,Z475⟩,⟨Z1319,Z4977,Z1319,Z1319⟩,⟨(R u109 Z2121 109),Z5742,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3051,(R (R Z7088 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4443,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5249 u102 102),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2330 45),Z6028,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3302 124),Z7391,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z7707,Z159⟩,⟨(R u84 Z1034 84),Z4738,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1654,Z5502,Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3877,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1173,Z4861,Z1173,Z1173⟩,⟨(R u45 Z1879 45),(R (R Z5648 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6834,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨Z1353,Z5000,Z1353,Z1353⟩,⟨Z2179,Z5788,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7145 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4498 u56 56) u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),(R Z5280 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6131,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,Z7530,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R (R Z7546 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u16 Z782 16),Z4514,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1485 93),Z5297,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6148,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3675,(R (R Z7714 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z1039 84),Z4744,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5512 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨Z1192,(R Z4871 u102 102),Z1192,Z1192⟩,⟨Z1936,Z5656,Z1936,Z1936⟩,⟨(R Z2839 u103 103),Z6848,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z535,Z4235,Z535,Z535⟩,⟨Z1358,Z5006,Z1358,Z1358⟩,⟨(R Z2185 u108 108),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7150,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7597,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4554 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6288,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3721,(R (R Z7751 u44 44) u108 108),(R u84 Z186 84)⟩,⟨Z1102,Z4800,Z1102,Z1102⟩,⟨(R Z1760 u102 102),Z5540,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z6633 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4007,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z4926,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z1996 39),Z5691,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2968 u60 60),Z6924,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z557,(R Z4335 u102 102),Z557,Z557⟩,⟨Z1394,(R (R Z5038 u56 56) u120 120),Z1394,Z1394⟩,⟨(R Z2236 u108 108),(R (R Z5858 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3211,(R (R Z7258 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,Z7641,(R u65 Z66 65)⟩,⟨(R Z958 u20 20),Z4651,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6428,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3765,(R (R Z7797 u44 44) u108 108),(R u78 Z284 78)⟩,⟨Z1133,Z4824,Z1133,Z1133⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4062,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1266 29),(R (R Z4962 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2048,(R Z5720 u102 102),Z2048,Z2048⟩,⟨(R Z3021 u60 60),(R (R Z7002 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4406 u56 56) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5221,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z5988,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,Z7331,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R Z7672 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u84 Z1022 84),Z4706,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1604,(R Z5476 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6496,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z329,Z3850,(R (R Z7826 u44 44) u108 108),Z329⟩,⟨Z1152,(R (R Z4845 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1854,Z5607,Z1854,Z1854⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z6772 u44 44) u108 108),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4118,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,Z4984,Z1329,Z1329⟩,⟨Z2144,(R (R Z5749 u56 56) u120 120),Z2144,Z2144⟩,⟨(R u124 Z3087 124),(R (R Z7111 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4456 u56 56) u120 120),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u84 Z1453 84),Z5258,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2337 45),Z6064,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z7501,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R (R Z7550 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u16 Z786 16),Z4526,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1490 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6212,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z174,Z3682,Z7724,Z174⟩,⟨(R u29 Z1044 29),Z4750,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6573 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3886,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1196,Z4884,Z1196,Z1196⟩,⟨Z1945,Z5662,Z1945,Z1945⟩,⟨(R u49 Z2908 49),Z6858,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z541,(R (R Z4240 u56 56) u120 120),Z541,Z541⟩,⟨Z1363,Z5011,Z1363,Z1363⟩,⟨Z2205,(R (R (R Z5812 u56 56) u102 102) u120 120),Z2205,Z2205⟩,⟨Z3179,(R (R Z7157 u44 44) u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R (R Z7612 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R (R Z4574 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1530 93),Z5433,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6368,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,Z7767,(R u65 Z221 65)⟩,⟨Z1111,Z4806,Z1111,Z1111⟩,⟨Z1765,(R Z5554 u102 102),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6648 u44 44) u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z383,Z4022,Z383,Z383⟩,⟨Z1229,(R (R Z4933 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u39 Z2001 39),Z5697,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2976 124),(R (R Z6952 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z562,(R (R Z4355 u56 56) u120 120),Z562,Z562⟩,⟨Z1403,(R (R Z5043 u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2240 u108 108),(R (R Z5865 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3235,(R (R Z7273 u44 44) u108 108),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,Z7651,(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R (R Z4660 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),Z5457,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6445,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3794,(R (R Z7801 u44 44) u108 108),(R Z296 u102 102)⟩,⟨Z1137,Z4828,Z1137,Z1137⟩,⟨Z1824,Z5586,Z1824,Z1824⟩,⟨(R u113 Z2720 113),Z6719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z4967,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5732,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R (R Z7017 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z605,Z4419,Z605,Z605⟩,⟨Z1440,Z5233,Z1440,Z1440⟩,⟨(R u109 Z2319 109),(R (R Z6001 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3290 u56 56) u60 60),Z7342,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7687,(R u65 Z125 65)⟩,⟨(R u84 Z1027 84),(R (R Z4716 u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1625 16),Z5488,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2550 113),Z6520,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3861,Z7833,Z340⟩,⟨Z1158,(R Z4850 u102 102),Z1158,Z1158⟩,⟨(R Z1865 u108 108),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u39 Z2801 39),Z6809,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z499,Z4198,Z499,Z499⟩,⟨Z1341,Z4989,Z1341,Z1341⟩,⟨(R Z2158 u44 44),(R (R Z5770 u56 56) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7115,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4471,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5263,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2361 109),Z6084,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,Z7507,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7570,(R u65 Z24 65)⟩,⟨(R u16 Z796 16),Z4535,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1497 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2433 u103 103),Z6248,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z178,Z3708,(R (R Z7734 u44 44) u108 108),Z178⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,(R (R Z5528 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2602 113),Z6588,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z365,Z3982,Z365,Z365⟩,⟨Z1200,(R (R Z4890 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1949,Z5671,Z1949,Z1949⟩,⟨(R u113 Z2933 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4315,Z545,Z545⟩,⟨Z1375,(R (R Z5017 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2212 u44 44),Z5841,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3183,(R (R Z7181 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R (R Z7617 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z923 84),(R Z4595 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5439 u56 56) u120 120),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2499 49),Z6388,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,(R (R Z7776 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1119,Z4812,Z1119,Z1119⟩,⟨Z1800,Z5566,Z1800,Z1800⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6660,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z391,Z4031,Z391,Z391⟩,⟨Z1235,Z4953,Z1235,Z1235⟩,⟨(R u39 Z2031 39),(R (R Z5704 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2986 124),(R (R Z6975 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4367,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,Z5050,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z5938,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,Z7307,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7661,(R u1 Z90 1)⟩,⟨Z980,(R (R Z4679 u56 56) u120 120),Z980,Z980⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6456,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3800,Z7809,(R u39 Z310 39)⟩,⟨Z1142,(R (R Z4834 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1831,(R (R Z5594 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2754,Z6736,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z4973,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z5737,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R (R Z7046 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4428,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1445,Z5245,Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6016,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3296 124),(R (R Z7378 u44 44) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7700,(R u65 Z129 65)⟩,⟨(R u84 Z1031 84),Z4734,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1647,(R (R Z5495 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u113 Z2554 113),Z6535,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3874,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1169,Z4857,Z1169,Z1169⟩,⟨(R Z1869 u108 108),(R (R Z5639 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u39 Z2807 39),(R (R Z6822 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u78 Z504 78),Z4207,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1348,Z4996,Z1348,Z1348⟩,⟨(R Z2162 u44 44),Z5782,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7130 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z750,Z4487,Z750,Z750⟩,⟨(R u29 Z1473 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6116,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R (R Z7515 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R (R Z7581 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4547,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5421,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u44 44),(R (R Z6268 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z182,Z3715,Z7743,Z182⟩,⟨Z1095,(R (R Z4780 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6608,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z369,Z3998,Z369,Z369⟩,⟨Z1209,(R (R Z4899 u56 56) u120 120),Z1209,Z1209⟩,⟨(R u39 Z1987 39),(R Z5678 u102 102),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,Z6880,Z2946,Z2946⟩⟩,⟨⟨Z550,Z4327,Z550,Z550⟩,⟨Z1383,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1383,Z1383⟩,⟨Z2229,(R (R Z5848 u56 56) u120 120),Z2229,Z2229⟩,⟨Z3206,(R (R Z7231 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R (R Z7636 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z927,(R (R (R Z4607 u56 56) u102 102) u120 120),Z927,Z927⟩,⟨(R u29 Z1554 29),Z5444,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3761,(R (R Z7780 u44 44) u108 108),Z270⟩,⟨Z1127,(R Z4817 u102 102),Z1127,Z1127⟩,⟨(R Z1813 u103 103),Z5571,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6680,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4043,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),(R Z4957 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2039 39),(R (R Z5713 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2999,Z6987,Z2999,Z2999⟩⟩,⟨⟨Z573,(R Z4387 u102 102),Z573,Z573⟩,⟨Z1414,Z5208,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z5968,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,Z7314,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R (R Z7668 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),(R (R Z4694 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1592 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6472,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3823,(R (R Z7822 u44 44) u108 108),(R u39 Z319 39)⟩,⟨Z1146,Z4839,Z1146,Z1146⟩,⟨Z1847,Z5602,Z1847,Z1847⟩,⟨Z2778,(R (R Z6757 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z486 78),Z4102,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1321,Z4978,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3079 124),Z7089,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4450,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1449 124),Z5253,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2331 45),Z6048,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3303 124),Z7492,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,Z7708,(R Z162 u20 20)⟩,⟨(R u84 Z1035 84),Z4739,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1655 u80 80),(R (R Z5504 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1180,(R (R Z4864 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z1917 109),(R (R Z5649 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),Z6835,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z519,(R Z4219 u102 102),Z519,Z519⟩,⟨Z1354,Z5001,Z1354,Z1354⟩,⟨Z2180,(R Z5796 u102 102),Z2180,Z2180⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7146,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4500 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1478 29),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6132,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3375,(R (R Z7532 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R (R Z7547 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u16 Z783 16),Z4516,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1486 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6156,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3677,(R (R Z7717 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R u84 Z1040 84),Z4746,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5516,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3883,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1193,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1193,Z1193⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R (R Z6849 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,(R (R Z4237 u56 56) u120 120),Z536,Z536⟩,⟨Z1359,Z5007,Z1359,Z1359⟩,⟨(R Z2186 u108 108),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7152 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z7598 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4563,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5430,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6352,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z187 84),Z3722,(R (R Z7752 u44 44) u108 108),(R u84 Z187 84)⟩,⟨Z1105,Z4801,Z1105,Z1105⟩,⟨(R Z1761 u102 102),Z5541,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z376,Z4010,Z376,Z376⟩,⟨(R (R Z1226 u20 20) u56 56),Z4927,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 Z1998 39),Z5692,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2970 u60 60),(R (R Z6925 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z559,Z4343,Z559,Z559⟩,⟨Z1396,Z5040,Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R Z5859 u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3232,(R (R Z7265 u44 44) u108 108),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,Z7642,(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z4655,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),Z5452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z285,Z3767,(R (R Z7798 u44 44) u108 108),Z285⟩,⟨Z1134,Z4825,Z1134,Z1134⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨(R u113 Z2713 113),Z6697,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,⟨Z1278,Z4964,Z1278,Z1278⟩,⟨Z2074,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2074,Z2074⟩,⟨(R Z3023 u60 60),(R (R Z7009 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z593,(R (R Z4407 u56 56) u120 120),Z593,Z593⟩,⟨(R (R Z1437 u20 20) u60 60),Z5224,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z5992,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3268,Z7332,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7679,(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),Z4707,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1606,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6500,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z3854,(R (R Z7828 u44 44) u108 108),Z331⟩,⟨Z1153,Z4847,Z1153,Z1153⟩,⟨Z1856,(R (R Z5613 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2785 u102 102),Z6774,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u78 Z496 78),Z4119,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1330,Z4985,Z1330,Z1330⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R u124 Z3089 124),Z7112,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4462,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5259 u102 102),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2356 109),Z6068,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z7503,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7551 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u16 Z787 16),Z4527,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1492 93),Z5305,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6220,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3684,Z7726,(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),Z4769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5523 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3887,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1197,(R (R Z4885 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1946,Z5667,Z1946,Z1946⟩,⟨(R u113 Z2921 113),Z6859,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4247,Z542,Z542⟩,⟨Z1368,(R Z5012 u102 102),Z1368,Z1368⟩,⟨Z2209,(R (R (R Z5813 u56 56) u102 102) u120 120),Z2209,Z2209⟩,⟨Z3180,Z7163,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R (R Z7613 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),(R (R Z4576 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5434 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R (R Z6376 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3738,(R (R Z7769 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1114,Z4808,Z1114,Z1114⟩,⟨(R u39 Z1770 39),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6649 u44 44) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z385,Z4023,Z385,Z385⟩,⟨Z1230,Z4935,Z1230,Z1230⟩,⟨(R u39 Z2002 39),(R (R Z5698 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2983 124),Z6963,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z563,(R (R Z4356 u56 56) u120 120),Z563,Z563⟩,⟨Z1406,Z5045,Z1406,Z1406⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨Z3237,(R (R Z7277 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,Z7652,(R u65 Z71 65)⟩,⟨(R u84 Z971 84),Z4667,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1569 29),Z5458,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z6449,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3795,(R (R Z7802 u44 44) u108 108),Z300⟩,⟨Z1139,(R Z4829 u102 102),Z1139,Z1139⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨Z2731,Z6723,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z4968,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5733,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),(R (R Z7019 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1442,Z5236,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3291 124),(R (R Z7346 u44 44) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R (R Z7690 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z1028 84),(R (R Z4718 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1626 16),Z5489,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2551 113),Z6524,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z343,Z3866,Z7845,Z343⟩,⟨Z1160,Z4852,Z1160,Z1160⟩,⟨(R Z1866 u108 108),(R Z5624 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2802,(R (R Z6811 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z501,Z4202,Z501,Z501⟩,⟨Z1343,Z4990,Z1343,Z1343⟩,⟨(R Z2159 u44 44),Z5774,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3100 124),Z7116,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4476,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u124 Z1458 124),(R (R Z5264 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6088,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3333,Z7511,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R (R Z7571 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u16 Z797 16),(R (R Z4538 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5312,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z179 84),Z3710,Z7740,(R u84 Z179 84)⟩,⟨(R u93 Z1083 93),Z4774,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z366,Z3983,Z366,Z366⟩,⟨Z1201,(R (R Z4894 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1950,(R Z5673 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2934 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4319,Z546,Z546⟩,⟨Z1380,Z5019,Z1380,Z1380⟩,⟨(R Z2213 u44 44),(R (R Z5843 u56 56) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3195,Z7206,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,Z7623,(R u1 Z43 1)⟩,⟨(R u84 Z924 84),(R Z4599 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3758,(R (R Z7777 u44 44) u108 108),(R Z244 u77 77)⟩,⟨Z1120,Z4813,Z1120,Z1120⟩,⟨Z1801,Z5567,Z1801,Z1801⟩,⟨(R u124 Z2662 124),Z6664,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z392,(R (R Z4034 u56 56) u120 120),Z392,Z392⟩,⟨(R u84 Z1238 84),Z4954,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z2032 39),Z5707,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2987 124),Z6979,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,Z4371,Z568,Z568⟩,⟨Z1410,(R (R Z5052 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z5942,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3254,Z7309,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,Z7662,(R u1 Z91 1)⟩,⟨Z988,(R (R Z4680 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1583 93),Z5463,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6460,Z2522,Z2522⟩⟩,⟨⟨Z314,Z3808,Z7811,Z314⟩,⟨Z1143,Z4836,Z1143,Z1143⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨(R Z2756 u56 56),Z6740,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4087 u102 102),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1309,Z4974,Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3034 124),Z7083,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4430,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5246,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6020,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 Z3297 124),(R (R Z7379 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7701,(R u65 Z130 65)⟩,⟨(R u84 Z1032 84),Z4736,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1650,(R (R Z5499 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3875,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1171,Z4858,Z1171,Z1171⟩,⟨(R Z1870 u108 108),(R (R Z5643 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,Z6828,Z2828,Z2828⟩⟩,⟨⟨Z509,Z4210,Z509,Z509⟩,⟨Z1349,Z4997,Z1349,Z1349⟩,⟨Z2170,(R (R Z5784 u56 56) u120 120),Z2170,Z2170⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7136,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z767,Z4494,Z767,Z767⟩,⟨(R u29 Z1474 29),(R Z5278 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6120,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7583,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4548,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5422 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,Z6272,Z2469,Z2469⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R (R Z7748 u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1096,Z4782,Z1096,Z1096⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6612,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3999,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1215,(R (R Z4900 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z1989 39),(R Z5679 u102 102),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2956,Z6882,Z2956,Z2956⟩⟩,⟨⟨Z551,Z4330,Z551,Z551⟩,⟨Z1389,(R Z5027 u102 102),Z1389,Z1389⟩,⟨Z2230,(R (R Z5849 u56 56) u120 120),Z2230,Z2230⟩,⟨Z3207,Z7233,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7638,(R u65 Z63 65)⟩,⟨Z934,(R (R (R Z4608 u56 56) u102 102) u120 120),Z934,Z934⟩,⟨(R u29 Z1555 29),(R Z5445 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3762,(R (R Z7781 u44 44) u108 108),(R u78 Z275 78)⟩,⟨Z1128,Z4819,Z1128,Z1128⟩,⟨(R Z1814 u103 103),(R (R Z5573 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6685,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4047,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),Z4959,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2041,Z5716,Z2041,Z2041⟩,⟨Z3011,Z6988,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z576 16),Z4395,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,Z5209,Z1416,Z1416⟩,⟨(R u45 Z2308 45),Z5976,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3261,Z7318,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R (R Z7669 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u84 Z1019 84),(R (R Z4695 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1593 93),Z5471,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6476,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3830,(R (R Z7823 u44 44) u108 108),(R u39 Z320 39)⟩,⟨Z1147,(R Z4840 u102 102),Z1147,Z1147⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R (R Z2781 u102 102) u120 120),Z6759,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z488,(R (R Z4106 u56 56) u120 120),Z488,Z488⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z5745,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3080 124),(R (R Z7100 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4451,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5254 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2332 45),Z6052,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,(R (R Z7494 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z163,Z3671,Z7711,Z163⟩,⟨(R u84 Z1036 84),Z4740,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1656 u80 80),(R (R Z5505 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨Z1183,Z4866,Z1183,Z1183⟩,⟨(R (R Z1920 u102 102) u103 103),Z5652,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6840,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z522,Z4227,Z522,Z522⟩,⟨Z1355,Z5002,Z1355,Z1355⟩,⟨Z2182,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7147,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4506,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1480 29),(R Z5283 u102 102),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2394 45),Z6136,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,Z7533,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z7548 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u16 Z784 16),(R Z4518 u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1488 93),Z5301,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6184,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z172,Z3679,Z7718,Z172⟩,⟨(R u84 Z1041 84),(R (R Z4747 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6568,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3884,Z359,Z359⟩,⟨Z1194,(R Z4874 u102 102),Z1194,Z1194⟩,⟨Z1940,(R (R Z5659 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u49 Z2902 49),(R (R Z6856 u44 44) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z537,(R (R Z4238 u56 56) u120 120),Z537,Z537⟩,⟨Z1360,(R (R Z5008 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2188 u108 108),(R Z5809 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3158,(R (R Z7153 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R (R Z7605 u44 44) u108 108),Z35⟩,⟨Z883,Z4568,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5431,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2485 u80 80),Z6356,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z189,Z3733,(R (R Z7753 u44 44) u108 108),Z189⟩,⟨Z1107,Z4802,Z1107,Z1107⟩,⟨Z1762,(R (R Z5547 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2626,(R (R Z6640 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4928 u102 102),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u39 Z1999 39),(R (R Z5694 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2973 124),Z6950,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z560,Z4351,Z560,Z560⟩,⟨Z1400,Z5041,Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z5862,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3233,Z7267,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7645 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),(R (R Z4658 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),Z5453,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6440,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3773,(R (R Z7799 u44 44) u108 108),(R u78 Z287 78)⟩,⟨Z1135,Z4826,Z1135,Z1135⟩,⟨Z1821,(R (R Z5582 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2714 113),Z6704,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z4965,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z5723 u102 102),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3026 124),Z7011,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,(R (R Z4408 u56 56) u120 120),Z594,Z594⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5226 u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3274,Z7338,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7681,(R u65 Z117 65)⟩,⟨(R u84 Z1025 84),(R (R Z4714 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u16 Z1623 16),(R Z5479 u102 102),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2532 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,Z3855,(R (R Z7829 u44 44) u108 108),Z332⟩,⟨Z1154,Z4848,Z1154,Z1154⟩,⟨Z1857,(R Z5618 u102 102),Z1857,Z1857⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6799 u44 44) u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z497 78),Z4194,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1332,Z4986,Z1332,Z1332⟩,⟨Z2156,(R (R (R Z5757 u56 56) u102 102) u120 120),Z2156,Z2156⟩,⟨(R u124 Z3091 124),Z7113,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4463,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u124 Z1455 124),Z5261,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2358 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,Z7504,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,Z7553,(R u65 Z22 65)⟩,⟨(R u16 Z794 16),Z4530,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6228,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3688,Z7729,Z176⟩,⟨(R u93 Z1076 93),Z4770,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5525,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z6580,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z363,Z3974,Z363,Z363⟩,⟨Z1198,Z4887,Z1198,Z1198⟩,⟨Z1947,(R (R Z5668 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u113 Z2927 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,Z4250,Z543,Z543⟩,⟨Z1369,Z5015,Z1369,Z1369⟩,⟨(R Z2210 u44 44),(R Z5816 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3181,Z7167,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R (R Z7614 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),Z4587,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5436,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2492 49),Z6380,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7770,(R u65 Z227 65)⟩,⟨Z1116,(R (R Z4809 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1789,(R Z5557 u102 102),Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6652 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z386,Z4027,Z386,Z386⟩,⟨(R u84 Z1232 84),Z4936,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z2003 39),Z5701,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2984 124),(R (R Z6964 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨Z1407,(R (R Z5047 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3242,Z7284,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7653 u44 44) u108 108),Z88⟩,⟨(R u84 Z972 84),Z4671,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1580 93),Z5459,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6451,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3797,Z7803,Z308⟩,⟨Z1140,Z4831,Z1140,Z1140⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨Z2734,(R (R Z6724 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R Z4970 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5734 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3031 124),(R (R Z7021 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4423,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R Z5238 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3293,Z7348,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7692,(R u65 Z127 65)⟩,⟨(R u84 Z1029 84),(R (R Z4719 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1628,(R (R Z5490 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z347,Z3868,Z347,Z347⟩,⟨Z1161,Z4854,Z1161,Z1161⟩,⟨Z1867,(R (R Z5634 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u39 Z2804 39),Z6817,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u78 Z502 78),Z4203,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨(R Z2160 u44 44),(R (R Z5775 u56 56) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7121 u44 44) u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z724,(R Z4478 u102 102),Z724,Z724⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5266,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6092,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3335,Z7512,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7576,(R u65 Z26 65)⟩,⟨(R u16 (R Z798 u14 14) 16),(R (R Z4539 u56 56) u120 120),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u16 Z2451 16),Z6256,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z180,Z3712,(R (R Z7741 u44 44) u108 108),Z180⟩,⟨(R u93 Z1088 93),(R Z4775 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1729,Z5531,Z1729,Z1729⟩,⟨(R u113 Z2604 113),(R (R Z6601 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3991,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1203,Z4896,Z1203,Z1203⟩,⟨(R u39 Z1983 39),(R Z5675 u102 102),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2939 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,Z4322,Z547,Z547⟩,⟨Z1381,(R Z5022 u102 102),Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z5845,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,Z7210,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z7629,(R u1 Z44 1)⟩,⟨(R u84 Z925 84),(R Z4603 u102 102),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5442,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2506 113),Z6396,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3759,(R (R Z7778 u44 44) u108 108),Z247⟩,⟨Z1122,Z4814,Z1122,Z1122⟩,⟨Z1811,(R (R Z5568 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6668,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z395,(R (R Z4035 u56 56) u120 120),Z395,Z395⟩,⟨(R u84 Z1239 84),Z4955,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u39 Z2034 39),(R Z5708 u102 102),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2988 124),Z6984,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4378,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1411,(R (R Z5053 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z5960,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,Z7310,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,Z7663,(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),Z4687,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),(R Z5464 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6464,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3811,(R (R Z7818 u44 44) u108 108),(R u39 Z316 39)⟩,⟨Z1144,Z4837,Z1144,Z1144⟩,⟨Z1837,Z5597,Z1837,Z1837⟩,⟨(R Z2757 u56 56),(R (R Z6741 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,Z4095,Z459,Z459⟩,⟨Z1316,(R (R Z4975 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z5741,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),Z7087,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4435 u102 102),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u84 Z1447 84),Z5247,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨Z3300,(R (R Z7382 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R Z7705 u44 44) u108 108),Z141⟩,⟨(R u84 Z1033 84),Z4737,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1653 u80 80),Z5501,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2556 113),Z6540,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3876,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1172,(R Z4859 u102 102),Z1172,Z1172⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5646,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2831,(R (R Z6832 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z512,Z4211,Z512,Z512⟩,⟨Z1350,(R (R Z4998 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2171,(R (R Z5785 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3105,(R (R Z7138 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z768,Z4495,Z768,Z768⟩,⟨(R u29 Z1475 29),(R Z5279 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2385 45),Z6128,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z7524 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,(R (R Z7590 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,Z6276,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z184 84),Z3718,(R (R Z7749 u44 44) u108 108),(R u84 Z184 84)⟩,⟨Z1098,Z4783,Z1098,Z1098⟩,⟨Z1753,Z5537,Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6625,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z371 16),Z4002,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1222 u20 20),Z4903,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z1990 39),Z5687,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4331,Z555,Z555⟩,⟨Z1390,(R Z5028 u102 102),Z1390,Z1390⟩,⟨Z2232,Z5852,Z2232,Z2232⟩,⟨Z3208,(R (R Z7241 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7639,(R u65 Z64 65)⟩,⟨Z936,(R Z4615 u102 102),Z936,Z936⟩,⟨(R u29 Z1556 29),Z5447,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6420,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3763,Z7787,Z276⟩,⟨Z1131,Z4821,Z1131,Z1131⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6687,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z403 u80 80),Z4054,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,Z4960,Z1254,Z1254⟩,⟨Z2043,(R Z5718 u102 102),Z2043,Z2043⟩,⟨Z3016,(R (R Z6994 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u16 Z577 16),Z4402,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z5211,Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z5980,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,Z7320,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R (R Z7670 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z1020 84),(R (R Z4696 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),Z5472,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6477,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z321,Z3843,(R (R Z7824 u44 44) u108 108),Z321⟩,⟨Z1148,Z4842,Z1148,Z1148⟩,⟨Z1850,(R (R Z5604 u56 56) u120 120),Z1850,Z1850⟩,⟨(R Z2782 u120 120),Z6766,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4107 u56 56) u120 120),Z489,Z489⟩,⟨Z1323,Z4980,Z1323,Z1323⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨(R u124 Z3083 124),Z7109,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4454 u56 56) u120 120),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1451,Z5256,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6056,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3309 124),Z7497,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3672,(R (R Z7712 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z1037 84),Z4741,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1657 u80 80),Z5508,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2575,Z6552,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z355 16),Z3880,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1184,Z4867,Z1184,Z1184⟩,⟨Z1925,Z5653,Z1925,Z1925⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6841 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z530,Z4231,Z530,Z530⟩,⟨Z1356,(R Z5003 u102 102),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R Z5800 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7148,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4507,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1483 29),(R Z5284 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6140,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,Z7535,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36266 ok36266)
